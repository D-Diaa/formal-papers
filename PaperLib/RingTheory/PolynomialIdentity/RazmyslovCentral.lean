/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.PolynomialIdentity.CharZeroMultilinear
public import PaperLib.Algebra.PolynomialIdentity.Posner
public import PaperLib.RingTheory.PolynomialIdentity.RegevCodimensionTensorPI.CapelliIdentity
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.Algebra.Central.Matrix
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CentralSimple.Wedderburn

/-!
# Razmyslov's Multilinear Central Polynomials

Characteristic-free construction of Yu. P. Razmyslov's multilinear central polynomials on matrix
rings over arbitrary commutative rings, and transfer to finite-dimensional central simple algebras
and prime `PI`-rings. Proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.PolynomialIdentity.{splitAtNone,razmyslovWordSwap,razmyslovTransform}`
* `PaperLib.RingTheory.PolynomialIdentity.{RazmyslovVar,razmyslovPrePoly,razmyslovCentralPoly}`
* `PaperLib.RingTheory.PolynomialIdentity.razmyslovCenterIdeal`

## Main results

* `PaperLib.RingTheory.PolynomialIdentity.trace_lift_razmyslovTransform_mul`
* `PaperLib.RingTheory.PolynomialIdentity.matrix_mem_center_iff_forall_trace_mul_commutator_eq_zero`
* `PaperLib.RingTheory.PolynomialIdentity.isMultilinearOn_razmyslovCentralPoly`,
  `isMonic_razmyslovCentralPoly`, `totalDegree_razmyslovCentralPoly`
* `PaperLib.RingTheory.PolynomialIdentity.razmyslovCentralPoly_eval_mem_center`,
  `satisfiesPoly_razmyslovCentralPoly_matrix_of_lt`,
  `exists_razmyslovCentralPoly_eval_eq_neg_one_pow_smul_one`
* `PaperLib.RingTheory.PolynomialIdentity.isCentralPoly_razmyslovCentralPoly_matrix`,
  `isCentralPoly_razmyslovCentralPoly_of_isSimpleRing`,
  `isCentralPoly_razmyslovCentralPoly_of_isPrimeRing`, `razmyslovCenterIdeal_ne_bot_of_isPrimeRing`

## References

* Yu. P. Razmyslov, *On a problem of Kaplansky*, Math. USSR-Izv. **7** (1973), 479--496,
  doi:10.1070/im1973v007n03abeh001952.
* E. Formanek, *Central polynomials for matrix rings*, J. Algebra **23** (1972), 129--132,
  doi:10.1016/0021-8693(72)90050-6.
* L. H. Rowen, *Polynomial Identities in Ring Theory*, Academic Press, 1980, Ch. 1 §1.4,
  doi:10.1016/s0079-8169(08)x6032-5.
* A. Braun, *The nilpotency of the radical in a finitely generated PI ring*, J. Algebra **89**
  (1984), 375--396, §2, doi:10.1016/0021-8693(84)90224-2.
* V. Drensky, *Free Algebras and PI-Algebras*, Springer-Verlag, Singapore, 2000.
-/

public section

namespace PaperLib.RingTheory.PolynomialIdentity

open scoped TensorProduct

/-! ### 1. The Razmyslov Transform and Trace-Commutator Centrality -/

/-- Splits a list over `Option Y` at the unique occurrence of `none`, returning `some (u, v)` iff
`w = u ++ none :: v` with `none ∉ u, v`, and `none` otherwise. -/
def splitAtNone {Y : Type*} : List (Option Y) → Option (List (Option Y) × List (Option Y))
  | [] => none
  | none :: t => if t.any Option.isNone then none else some ([], t)
  | some y :: t => (splitAtNone t).map fun p ↦ (some y :: p.1, p.2)

private lemma list_any_isNone_eq_false_iff {Y : Type*} (t : List (Option Y)) :
    t.any Option.isNone = false ↔ (none : Option Y) ∉ t := by
  induction t with | nil => simp | cons a _ ih => cases a <;> simp [ih]

/-- Characterization of `splitAtNone w = some (u, v)`. -/
theorem splitAtNone_eq_some_iff {Y : Type*} {w u v : List (Option Y)} :
    splitAtNone w = some (u, v) ↔ w = u ++ none :: v ∧ none ∉ u ∧ none ∉ v := by
  induction w generalizing u with
  | nil =>
    exact ⟨by simp [splitAtNone], fun ⟨h, _, _⟩ ↦ by have := congrArg List.length h; simp at this⟩
  | cons a t ih =>
    cases a with
    | none =>
      simp only [splitAtNone]; constructor
      · intro h; by_cases hm : t.any Option.isNone = true
        · simp [hm] at h
        · have hf : t.any Option.isNone = false := Bool.eq_false_iff.mpr hm
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by simp, (list_any_isNone_eq_false_iff t).mp hf⟩
      · rintro ⟨heq, hu, hv⟩; cases u with
        | nil => simp only [List.nil_append, List.cons.injEq, true_and] at heq; subst heq
                 simp [(list_any_isNone_eq_false_iff t).mpr hv]
        | cons _ _ => simp only [List.cons_append, List.cons.injEq] at heq
                      exact absurd (heq.1.symm ▸ List.mem_cons_self) hu
    | some y =>
      simp only [splitAtNone, Option.map_eq_some_iff]; constructor
      · rintro ⟨⟨u', v'⟩, ht, hp⟩; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rcases ih.mp ht with ⟨hteq, hu', hv'⟩; exact ⟨by simp [hteq], by simp [hu'], hv'⟩
      · rintro ⟨heq, hu, hv⟩; cases u with
        | nil => simp at heq
        | cons _ u' =>
          simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, hteq⟩
          exact ⟨(u', v), ih.mpr ⟨hteq, fun h ↦ hu (List.mem_cons_of_mem _ h), hv⟩, rfl⟩

private lemma splitAtNone_isSome_iff_varDegree_eq_one {Y : Type*} (w : FreeMonoid (Option Y)) :
    (splitAtNone w.toList).isSome ↔ FreeMonoid.varDegree (none : Option Y) w = 1 := by
  let _ : DecidableEq (Option Y) := Classical.decEq (Option Y)
  rw [FreeMonoid.varDegree_def]; constructor
  · intro h; obtain ⟨⟨u, v⟩, huv⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hw, hu, hv⟩ := splitAtNone_eq_some_iff.mp huv
    rw [hw, List.count_append, List.count_cons_self, List.count_eq_zero.mpr hu,
      List.count_eq_zero.mpr hv]
  · suffices ∀ l : List (Option Y), l.count none = 1 → (splitAtNone l).isSome from this w.toList
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      cases a with
      | none => intro hc; rw [List.count_cons_self] at hc
                simp [splitAtNone, (list_any_isNone_eq_false_iff t).mpr
                  (List.count_eq_zero.mp (by omega))]
      | some _ => intro hc; rw [List.count_cons_of_ne (by simp)] at hc
                  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (ih hc); simp [splitAtNone, hp]

/-- The **Razmyslov word swap** on `FreeMonoid (Option Y)`: maps `u * of none * v`
(`none ∉ u, v`) to `some (v * of none * u)`, and returns `none` otherwise. -/
def razmyslovWordSwap {Y : Type*} (w : FreeMonoid (Option Y)) : Option (FreeMonoid (Option Y)) :=
  (splitAtNone w.toList).map fun p ↦ FreeMonoid.ofList (p.2 ++ none :: p.1)

/-- Definitional expansion of `razmyslovWordSwap`. -/
theorem razmyslovWordSwap_def {Y : Type*} (w : FreeMonoid (Option Y)) :
    razmyslovWordSwap w =
      (splitAtNone w.toList).map fun p ↦ FreeMonoid.ofList (p.2 ++ none :: p.1) := by
  unfold razmyslovWordSwap; rfl

private lemma razmyslovWordSwap_eq_some_iff {Y : Type*} {w w' : FreeMonoid (Option Y)} :
    razmyslovWordSwap w = some w' ↔ ∃ u v : List (Option Y),
      w.toList = u ++ none :: v ∧ none ∉ u ∧ none ∉ v ∧ w'.toList = v ++ none :: u := by
  simp only [razmyslovWordSwap, Option.map_eq_some_iff]; constructor
  · rintro ⟨⟨u, v⟩, hsp, rfl⟩
    obtain ⟨hw, hu, hv⟩ := splitAtNone_eq_some_iff.mp hsp; exact ⟨u, v, hw, hu, hv, rfl⟩
  · rintro ⟨u, v, hw, hu, hv, hw'⟩
    exact ⟨(u, v), splitAtNone_eq_some_iff.mpr ⟨hw, hu, hv⟩, FreeMonoid.ext hw'.symm⟩

/-- `razmyslovWordSwap` is involutive on words where it is defined. -/
theorem razmyslovWordSwap_involutive {Y : Type*} {w w' : FreeMonoid (Option Y)}
    (h : razmyslovWordSwap w = some w') : razmyslovWordSwap w' = some w := by
  obtain ⟨u, v, hw, hu, hv, hw'⟩ := razmyslovWordSwap_eq_some_iff.mp h
  exact razmyslovWordSwap_eq_some_iff.mpr ⟨v, u, hw', hv, hu, hw⟩

/-- Whenever `razmyslovWordSwap w = some w'`, `w'` is a list permutation of `w`. -/
theorem razmyslovWordSwap_perm {Y : Type*} {w w' : FreeMonoid (Option Y)}
    (h : razmyslovWordSwap w = some w') : w'.toList.Perm w.toList := by
  obtain ⟨u, v, hw, _, _, hw'⟩ := razmyslovWordSwap_eq_some_iff.mp h; rw [hw, hw']
  exact List.perm_append_comm.trans <| by
    simpa [List.cons_append] using
      (List.perm_middle (a := (none : Option Y)) (l₁ := u) (l₂ := v)).symm

/-- `razmyslovWordSwap` preserves word length. -/
theorem razmyslovWordSwap_length {Y : Type*} {w w' : FreeMonoid (Option Y)}
    (h : razmyslovWordSwap w = some w') : w'.toList.length = w.toList.length :=
  (razmyslovWordSwap_perm h).length_eq

/-- `razmyslovWordSwap` preserves variable multiplicities (`FreeMonoid.varDegree`). -/
theorem razmyslovWordSwap_varDegree {Y : Type*} {w w' : FreeMonoid (Option Y)}
    (h : razmyslovWordSwap w = some w') (x : Option Y) :
    FreeMonoid.varDegree x w' = FreeMonoid.varDegree x w := by
  let _ : DecidableEq (Option Y) := Classical.decEq (Option Y)
  rw [FreeMonoid.varDegree_def, FreeMonoid.varDegree_def]
  exact (razmyslovWordSwap_perm h).count_eq x

private lemma razmyslovWordSwap_isSome_iff {Y : Type*} (w : FreeMonoid (Option Y)) :
    (razmyslovWordSwap w).isSome ↔ FreeMonoid.varDegree (none : Option Y) w = 1 := by
  simp [razmyslovWordSwap, splitAtNone_isSome_iff_varDegree_eq_one]

private noncomputable def razmyslovTransformAux (R : Type*) [CommSemiring R] {Y : Type*}
    (f : FreeAlgebra R (Option Y)) : FreeAlgebra R (Option Y) :=
  ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
    match razmyslovWordSwap w with
    | some w' => FreeAlgebra.wordCoeff f w • (w'.toList.map (FreeAlgebra.ι R)).prod | none => 0

private lemma wordCoeff_razmyslovTransformAux {R Y : Type*} [CommSemiring R]
    (f : FreeAlgebra R (Option Y)) (w : FreeMonoid (Option Y)) :
    FreeAlgebra.wordCoeff (razmyslovTransformAux R f) w =
      match razmyslovWordSwap w with | some w' => FreeAlgebra.wordCoeff f w' | none => 0 := by
  let _ : DecidableEq (Option Y) := Classical.decEq (Option Y)
  rw [razmyslovTransformAux, FreeAlgebra.wordCoeff_sum]
  have hz : ∀ u, razmyslovWordSwap w ≠ some u →
      FreeAlgebra.wordCoeff (match razmyslovWordSwap u with
        | some u' => FreeAlgebra.wordCoeff f u • (u'.toList.map (FreeAlgebra.ι R)).prod
        | none => 0) w = 0 := fun u hne ↦ by
    cases hu : razmyslovWordSwap u with
    | none => simp
    | some u' => simp [show w.toList ≠ u'.toList from fun h ↦
        hne (by rw [FreeMonoid.ext h, razmyslovWordSwap_involutive hu])]
  cases hw : razmyslovWordSwap w with
  | none => exact Finset.sum_eq_zero fun u _ ↦ hz u (by simp [hw])
  | some w' =>
    dsimp only; by_cases hm : w' ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
    · rw [Finset.sum_eq_single w' (fun u _ hne ↦ hz u (by simp [hw, hne.symm]))
        (fun h ↦ absurd hm h), razmyslovWordSwap_involutive hw]; simp
    · rw [show FreeAlgebra.wordCoeff f w' = 0 by simpa [FreeAlgebra.wordCoeff_def] using hm]
      exact Finset.sum_eq_zero fun u hu ↦
        hz u (by rw [hw]; exact fun h ↦ hm ((Option.some.inj h).symm ▸ hu))

/-- The **Razmyslov linear transform** `f ↦ f*` on `FreeAlgebra R (Option Y)`. -/
noncomputable def razmyslovTransform (R : Type*) [CommSemiring R] {Y : Type*} :
    FreeAlgebra R (Option Y) →ₗ[R] FreeAlgebra R (Option Y) where
  toFun := razmyslovTransformAux R
  map_add' _ _ := FreeAlgebra.ext fun w ↦ by
    simp only [FreeAlgebra.wordCoeff_add, wordCoeff_razmyslovTransformAux]
    cases razmyslovWordSwap w <;> simp
  map_smul' _ _ := FreeAlgebra.ext fun w ↦ by
    simp only [RingHom.id_apply, FreeAlgebra.wordCoeff_smul, wordCoeff_razmyslovTransformAux]
    cases razmyslovWordSwap w <;> simp

/-- Definitional formula for `razmyslovTransform`. -/
theorem razmyslovTransform_def {R Y : Type*} [CommSemiring R] (f : FreeAlgebra R (Option Y)) :
    razmyslovTransform R f = ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
      match razmyslovWordSwap w with
      | some w' => FreeAlgebra.wordCoeff f w • (w'.toList.map (FreeAlgebra.ι R)).prod
      | none => 0 := by unfold razmyslovTransform razmyslovTransformAux; rfl

/-- Word-coefficient formula for `razmyslovTransform`. -/
theorem wordCoeff_razmyslovTransform {R Y : Type*} [CommSemiring R]
    (f : FreeAlgebra R (Option Y)) (w : FreeMonoid (Option Y)) :
    FreeAlgebra.wordCoeff (razmyslovTransform R f) w =
      match razmyslovWordSwap w with | some w' => FreeAlgebra.wordCoeff f w' | none => 0 :=
  wordCoeff_razmyslovTransformAux f w

/-- Every polynomial in the image of `razmyslovTransform` is linear in `none`. -/
theorem isLinearIn_razmyslovTransform {R Y : Type*} [CommSemiring R]
    (f : FreeAlgebra R (Option Y)) : (razmyslovTransform R f).IsLinearIn (none : Option Y) := by
  intro w hw; rw [wordCoeff_razmyslovTransform] at hw
  cases h : razmyslovWordSwap w with
  | none => simp [h] at hw | some _ => exact (razmyslovWordSwap_isSome_iff w).mp (by simp [h])

/-- `razmyslovTransform` is an involution on polynomials linear in `none`. -/
theorem razmyslovTransform_involutive {R Y : Type*} [CommSemiring R]
    {f : FreeAlgebra R (Option Y)} (hf : f.IsLinearIn (none : Option Y)) :
    razmyslovTransform R (razmyslovTransform R f) = f := by
  refine FreeAlgebra.ext fun w ↦ ?_; rw [wordCoeff_razmyslovTransform]
  cases h : razmyslovWordSwap w with
  | some _ => dsimp only; rw [wordCoeff_razmyslovTransform, razmyslovWordSwap_involutive h]
  | none => symm; by_contra hne
            have := (razmyslovWordSwap_isSome_iff w).mpr (hf w hne); simp [h] at this

/-- `razmyslovTransform` preserves `FreeAlgebra.IsMultilinearOn S`. -/
theorem isMultilinearOn_razmyslovTransform {R Y : Type*} [CommSemiring R]
    {S : Finset (Option Y)} {f : FreeAlgebra R (Option Y)} (hf : FreeAlgebra.IsMultilinearOn S f) :
    FreeAlgebra.IsMultilinearOn S (razmyslovTransform R f) := by
  intro w hw; rw [wordCoeff_razmyslovTransform] at hw
  cases h : razmyslovWordSwap w with
  | none => simp [h] at hw
  | some w' => simp only [h] at hw; obtain ⟨hnd, hm⟩ := hf w' hw
               have hp := razmyslovWordSwap_perm h
               exact ⟨hp.nodup_iff.mp hnd, fun x ↦ hp.mem_iff.symm.trans (hm x)⟩

/-- The constant term of `razmyslovTransform R f` is always `0`. -/
@[simp] theorem wordCoeff_one_razmyslovTransform {R Y : Type*} [CommSemiring R]
    (f : FreeAlgebra R (Option Y)) : FreeAlgebra.wordCoeff (razmyslovTransform R f) 1 = 0 := by
  rw [wordCoeff_razmyslovTransform]; simp [razmyslovWordSwap, splitAtNone]

/-- `razmyslovTransform` commutes with `FreeAlgebra.mapRingHom`. -/
theorem mapRingHom_razmyslovTransform {R S Y : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : FreeAlgebra R (Option Y)) :
    FreeAlgebra.mapRingHom φ (razmyslovTransform R f) =
      razmyslovTransform S (FreeAlgebra.mapRingHom φ f) := by
  refine FreeAlgebra.ext fun w ↦ ?_
  rw [FreeAlgebra.wordCoeff_mapRingHom, wordCoeff_razmyslovTransform, wordCoeff_razmyslovTransform]
  cases razmyslovWordSwap w <;> simp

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

private lemma list_map_option_elim_eq_of_notMem {Y A : Type*} (X Z : A) (v : Y → A)
    {l : List (Option Y)} (hl : none ∉ l) : l.map (Option.elim' X v) = l.map (Option.elim' Z v) :=
  List.map_congr_left fun a ha ↦ by cases a with | none => exact absurd ha hl | some _ => rfl

private lemma lift_list_prod_map_ι {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (v : X → A) (l : List X) :
    FreeAlgebra.lift R v ((l.map (FreeAlgebra.ι R)).prod) = (l.map v).prod := by
  induction l with | nil => simp | cons _ _ ih => simp [map_mul, ih]

/-- **Trace-adjointness of the Razmyslov transform**: for `f` linear in `none`,
`tr(lift (Option.elim' Z v) (razmyslovTransform R f) * X) = tr(Z * lift (Option.elim' X v) f)`. -/
theorem trace_lift_razmyslovTransform_mul {R Y : Type*} [CommRing R] {n : ℕ}
    {f : FreeAlgebra R (Option Y)} (hf : f.IsLinearIn (none : Option Y))
    (v : Y → Matrix (Fin n) (Fin n) R) (X Z : Matrix (Fin n) (Fin n) R) :
    (FreeAlgebra.lift R (Option.elim' Z v) (razmyslovTransform R f) * X).trace =
      (Z * FreeAlgebra.lift R (Option.elim' X v) f).trace := by
  conv_rhs => rw [freeAlgebra_eq_sum_wordCoeff f]
  rw [razmyslovTransform_def, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum,
    Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨w', hww'⟩ := Option.isSome_iff_exists.mp
    ((razmyslovWordSwap_isSome_iff w).mpr (hf w (by simpa [FreeAlgebra.wordCoeff_def] using hw)))
  obtain ⟨u, v', hwl, hu, hv', hw'l⟩ := razmyslovWordSwap_eq_some_iff.mp hww'
  simp only [hww', map_smul, smul_mul_assoc, mul_smul_comm, lift_list_prod_map_ι,
    Matrix.trace_smul]
  congr 1; rw [hwl, hw'l]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, Option.elim'_none]
  rw [list_map_option_elim_eq_of_notMem Z X v hv', list_map_option_elim_eq_of_notMem Z X v hu]
  set A := (u.map (Option.elim' X v)).prod; set B := (v'.map (Option.elim' X v)).prod
  calc (B * (Z * A) * X).trace = (B * (Z * A * X)).trace := by simp [mul_assoc]
    _ = ((Z * A * X) * B).trace := Matrix.trace_mul_comm B (Z * A * X)
    _ = (Z * (A * (X * B))).trace := by simp [mul_assoc]

/-- **Trace nondegeneracy on matrices**: `M = 0` iff `(M * X).trace = 0` for all `X`. -/
theorem matrix_eq_zero_iff_forall_trace_mul_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M = 0 ↔ ∀ X : Matrix (Fin n) (Fin n) R, (M * X).trace = 0 := by
  refine ⟨by rintro rfl X; simp, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  have htr : (M * Matrix.single j i (1 : R)).trace = M i j := by
    rw [Matrix.trace, Finset.sum_eq_single i]
    · simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    · intro k _ hki; simp [Matrix.diag_apply, Matrix.mul_apply, hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simpa [htr] using h (Matrix.single j i (1 : R))

/-- **Trace-commutator centrality**: `M ∈ Z(M_n(R))` iff `tr(M * [X, Y]) = 0` for all `X, Y`. -/
theorem matrix_mem_center_iff_forall_trace_mul_commutator_eq_zero {R : Type*} [CommRing R]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M ∈ Subalgebra.center R (Matrix (Fin n) (Fin n) R) ↔
      ∀ X Y : Matrix (Fin n) (Fin n) R, (M * (X * Y - Y * X)).trace = 0 := by
  have htr : ∀ X Y : Matrix (Fin n) (Fin n) R,
      (M * (X * Y - Y * X)).trace = ((M * X - X * M) * Y).trace := fun X Y ↦ by
    rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub]; congr 1
    · rw [mul_assoc]
    · rw [← mul_assoc, Matrix.trace_mul_comm (M * Y) X, mul_assoc]
  simp_rw [htr, Subalgebra.mem_center_iff]
  refine ⟨fun hM X Y ↦ by rw [hM X, sub_self, zero_mul, Matrix.trace_zero], fun h X ↦ ?_⟩
  exact (sub_eq_zero.mp ((matrix_eq_zero_iff_forall_trace_mul_eq_zero _).mpr (h X))).symm

/-! ### 2. Razmyslov's Explicit Multilinear Central Polynomial -/

/-- The finite variable alphabet for Razmyslov's degree-`n` central polynomial. -/
abbrev RazmyslovVar (n : ℕ) : Type := Option ((Fin (n ^ 2 - 1) × Bool) ⊕ Fin (n ^ 2 - 1))

private noncomputable def razmyslovSubst (R : Type*) [CommRing R] (n : ℕ) :
    Fin (n ^ 2 - 1 + 1) ⊕ Fin (n ^ 2 - 1) → FreeAlgebra R (RazmyslovVar n)
  | Sum.inl k => Fin.cases (FreeAlgebra.ι R none) (fun i ↦
      FreeAlgebra.ι R (some (Sum.inl (i, false))) * FreeAlgebra.ι R (some (Sum.inl (i, true))) -
      FreeAlgebra.ι R (some (Sum.inl (i, true))) * FreeAlgebra.ι R (some (Sum.inl (i, false)))) k
  | Sum.inr j => FreeAlgebra.ι R (some (Sum.inr j))

/-- Razmyslov's pre-central polynomial `P_n ∈ FreeAlgebra R (RazmyslovVar n)`. -/
noncomputable def razmyslovPrePoly (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra R (RazmyslovVar n) :=
  if n = 0 then 0 else FreeAlgebra.lift R (razmyslovSubst R n) (capelliFreePoly R (n ^ 2 - 1))

/-- At `n = 0`, `razmyslovPrePoly R 0 = 0`. -/
@[simp] theorem razmyslovPrePoly_zero (R : Type*) [CommRing R] : razmyslovPrePoly R 0 = 0 := by
  simp [razmyslovPrePoly]

/-- At `n = 1`, `razmyslovPrePoly R 1 = FreeAlgebra.ι R none`. -/
@[simp] theorem razmyslovPrePoly_one (R : Type*) [CommRing R] :
    razmyslovPrePoly R 1 = FreeAlgebra.ι R none := by simp [razmyslovPrePoly, razmyslovSubst]

/-- **Razmyslov's multilinear central polynomial** `g_n := (razmyslovPrePoly R n)*`. -/
noncomputable def razmyslovCentralPoly (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra R (RazmyslovVar n) := razmyslovTransform R (razmyslovPrePoly R n)

/-- Definitional expansion of `razmyslovCentralPoly`. -/
theorem razmyslovCentralPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    razmyslovCentralPoly R n = razmyslovTransform R (razmyslovPrePoly R n) := by
  unfold razmyslovCentralPoly; rfl

/-- At `n = 0`, `razmyslovCentralPoly R 0 = 0`. -/
@[simp] theorem razmyslovCentralPoly_zero (R : Type*) [CommRing R] :
    razmyslovCentralPoly R 0 = 0 := by simp [razmyslovCentralPoly]

/-- At `n = 1`, `razmyslovCentralPoly R 1 = FreeAlgebra.ι R none`. -/
@[simp] theorem razmyslovCentralPoly_one (R : Type*) [CommRing R] :
    razmyslovCentralPoly R 1 = FreeAlgebra.ι R none := by
  refine FreeAlgebra.ext fun w ↦ ?_
  rw [razmyslovCentralPoly, razmyslovPrePoly_one, wordCoeff_razmyslovTransform]
  cases h : razmyslovWordSwap w with
  | none =>
    symm; rw [FreeAlgebra.wordCoeff_ι]; split_ifs with hw
    · have hs : razmyslovWordSwap w = some (FreeMonoid.of (none : RazmyslovVar 1)) :=
        razmyslovWordSwap_eq_some_iff.mpr ⟨[], [], hw, by simp, by simp, rfl⟩
      simp [h] at hs
    · rfl
  | some w' =>
    have hp := razmyslovWordSwap_perm h; simp [show w'.toList = [none] ↔ w.toList = [none] from
      ⟨fun h1 ↦ List.perm_singleton.mp (h1 ▸ hp.symm), fun h1 ↦ List.perm_singleton.mp (h1 ▸ hp)⟩]

private lemma mapRingHom_razmyslovPrePoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) : FreeAlgebra.mapRingHom φ (razmyslovPrePoly R n) = razmyslovPrePoly S n := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [razmyslovPrePoly, hn, ↓reduceIte]
    have hcap : FreeAlgebra.mapRingHom φ (capelliFreePoly R (n ^ 2 - 1)) =
        capelliFreePoly S (n ^ 2 - 1) := by
      rw [capelliFreePoly_def, capelliFreePoly_def, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_zsmul, map_mul, map_list_prod, List.map_ofFn]
      simp [Function.comp_def, FreeAlgebra.mapRingHom_ι]
    rw [← hcap]; generalize capelliFreePoly R (n ^ 2 - 1) = f
    induction f using FreeAlgebra.induction with
    | grade0 _ => simp [AlgHom.commutes]
    | grade1 x =>
      rcases x with k | _
      · exact Fin.cases (by simp [razmyslovSubst]) (fun _ ↦ by simp [razmyslovSubst]) k
      · simp [razmyslovSubst]
    | add _ _ iha ihb => simp [map_add, iha, ihb] | mul _ _ iha ihb => simp [map_mul, iha, ihb]

/-- `razmyslovCentralPoly` is compatible with coefficient base-ring change. -/
theorem mapRingHom_razmyslovCentralPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) : FreeAlgebra.mapRingHom φ (razmyslovCentralPoly R n) = razmyslovCentralPoly S n := by
  rw [razmyslovCentralPoly, mapRingHom_razmyslovTransform, mapRingHom_razmyslovPrePoly,
    ← razmyslovCentralPoly]

private lemma lift_razmyslovPrePoly {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {n : ℕ} (hn : n ≠ 0) (v : RazmyslovVar n → A) :
    FreeAlgebra.lift R v (razmyslovPrePoly R n) = capelliEval (n ^ 2 - 1)
      (Fin.cases (v none) fun i ↦ v (some (Sum.inl (i, false))) * v (some (Sum.inl (i, true))) -
        v (some (Sum.inl (i, true))) * v (some (Sum.inl (i, false))))
      (fun j ↦ v (some (Sum.inr j))) := by
  simp only [razmyslovPrePoly, hn, ↓reduceIte]
  have hc : (FreeAlgebra.lift R v).comp (FreeAlgebra.lift R (razmyslovSubst R n)) =
      FreeAlgebra.lift R (fun x ↦ FreeAlgebra.lift R v (razmyslovSubst R n x)) := by
    apply FreeAlgebra.hom_ext; ext x; simp
  rw [← AlgHom.comp_apply, hc, lift_capelliFreePoly]; congr 1
  · ext k; refine Fin.cases ?_ (fun _ ↦ ?_) k <;> simp [razmyslovSubst]
  · ext j; simp [razmyslovSubst]

private def razmyslovBlock (n : ℕ) (ε : Fin (n ^ 2 - 1) → Bool) :
    Fin (n ^ 2 - 1 + 1) → List (RazmyslovVar n) :=
  Fin.cases [none] fun i ↦ if ε i then [some (Sum.inl (i, true)), some (Sum.inl (i, false))]
    else [some (Sum.inl (i, false)), some (Sum.inl (i, true))]

private def razmyslovWordList (n : ℕ) (σ : Equiv.Perm (Fin (n ^ 2 - 1 + 1)))
    (ε : Fin (n ^ 2 - 1) → Bool) : List (RazmyslovVar n) :=
  (List.ofFn fun j : Fin (n ^ 2 - 1) ↦
    razmyslovBlock n ε (σ j.castSucc) ++ [some (Sum.inr j)]).flatten ++
      razmyslovBlock n ε (σ (Fin.last (n ^ 2 - 1)))

private def razmyslovSign (n : ℕ) (σ : Equiv.Perm (Fin (n ^ 2 - 1 + 1)))
    (ε : Fin (n ^ 2 - 1) → Bool) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin (n ^ 2 - 1), if ε i then (-1 : ℤ) else 1

private lemma list_split_at_pred {α : Type*} (p : α → Bool) :
    ∀ {u₁ u₂ v₁ v₂ : List α} {y : α}, (∀ x ∈ u₁, p x = false) → (∀ x ∈ u₂, p x = false) →
      p y = true → u₁ ++ y :: v₁ = u₂ ++ y :: v₂ → u₁ = u₂ ∧ v₁ = v₂
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], z :: _, _, _, _, _, hu₂, hy, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := hu₂ z List.mem_cons_self; rw [← h.1, hy] at this; exact Bool.noConfusion this
  | z :: _, [], _, _, _, hu₁, _, hy, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := hu₁ z List.mem_cons_self; rw [h.1, hy] at this; exact Bool.noConfusion this
  | z₁ :: _, _ :: _, _, _, _, hu₁, hu₂, hy, h => by
    simp only [List.cons_append, List.cons.injEq] at h; rcases h with ⟨rfl, ht⟩
    have ⟨hu, hv⟩ := list_split_at_pred p (fun x hx ↦ hu₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hu₂ x (List.mem_cons_of_mem _ hx)) hy ht
    exact ⟨congrArg (z₁ :: ·) hu, hv⟩

private lemma ofFn_flatten_blocks_inj {α : Type*} (p : α → Bool) :
    ∀ (r : ℕ) (a b : Fin r → List α) (c : Fin r → α) (al bl : List α),
      (∀ i, ∀ x ∈ a i, p x = false) → (∀ i, ∀ x ∈ b i, p x = false) → (∀ i, p (c i) = true) →
      (List.ofFn fun i : Fin r ↦ a i ++ [c i]).flatten ++ al =
        (List.ofFn fun i : Fin r ↦ b i ++ [c i]).flatten ++ bl → a = b ∧ al = bl
  | 0, _, _, _, _, _, _, _, _, h => ⟨funext fun i ↦ i.elim0, by simpa using h⟩
  | r + 1, a, b, c, al, bl, ha, hb, hc, h => by
    simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨h0, ht⟩ := list_split_at_pred p (ha 0) (hb 0) (hc 0) h
    have ⟨hr, hl⟩ := ofFn_flatten_blocks_inj p r (a ∘ Fin.succ) (b ∘ Fin.succ) (c ∘ Fin.succ)
      al bl (fun i ↦ ha i.succ) (fun i ↦ hb i.succ) (fun i ↦ hc i.succ) ht
    exact ⟨funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hr j) i, hl⟩

private lemma razmyslovWordList_inj {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (n ^ 2 - 1 + 1))}
    {ε₁ ε₂ : Fin (n ^ 2 - 1) → Bool}
    (h : razmyslovWordList n σ₁ ε₁ = razmyslovWordList n σ₂ ε₂) : σ₁ = σ₂ ∧ ε₁ = ε₂ := by
  let p : RazmyslovVar n → Bool | some (Sum.inr _) => true | _ => false
  have hp : ∀ (ε : Fin (n ^ 2 - 1) → Bool) (k : Fin (n ^ 2 - 1 + 1)) (x : RazmyslovVar n),
      x ∈ razmyslovBlock n ε k → p x = false := fun ε k x ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · intro h0; simp only [razmyslovBlock, Fin.cases_zero, List.mem_singleton] at h0; subst h0; rfl
    · intro hi; cases hε : ε i <;> simp only [razmyslovBlock, Fin.cases_succ, hε, ↓reduceIte,
        Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hi <;>
        rcases hi with rfl | rfl <;> rfl
  obtain ⟨hmid, hlast⟩ := ofFn_flatten_blocks_inj p (n ^ 2 - 1)
    (fun j ↦ razmyslovBlock n ε₁ (σ₁ j.castSucc)) (fun j ↦ razmyslovBlock n ε₂ (σ₂ j.castSucc))
    (fun j ↦ some (Sum.inr j)) (razmyslovBlock n ε₁ (σ₁ (Fin.last _)))
    (razmyslovBlock n ε₂ (σ₂ (Fin.last _)))
    (fun j ↦ hp ε₁ (σ₁ j.castSucc)) (fun j ↦ hp ε₂ (σ₂ j.castSucc)) (fun _ ↦ rfl) h
  have hall : ∀ k, razmyslovBlock n ε₁ (σ₁ k) = razmyslovBlock n ε₂ (σ₂ k) :=
    fun k ↦ Fin.lastCases hlast (fun j ↦ congrFun hmid j) k
  have hblk : ∀ {k₁ k₂}, razmyslovBlock n ε₁ k₁ = razmyslovBlock n ε₂ k₂ →
      k₁ = k₂ ∧ (∀ i, k₁ = i.succ → ε₁ i = ε₂ i) := by
    intro k₁ k₂; refine Fin.cases ?_ (fun i₁ ↦ ?_) k₁ <;> refine Fin.cases ?_ (fun i₂ ↦ ?_) k₂
    · exact fun _ ↦ ⟨rfl, fun _ h ↦ absurd h.symm (Fin.succ_ne_zero _)⟩
    · intro h; cases hε : ε₂ i₂ <;> simp [razmyslovBlock, hε] at h
    · intro h; cases hε : ε₁ i₁ <;> simp [razmyslovBlock, hε] at h
    · intro h; cases h1 : ε₁ i₁ <;> cases h2 : ε₂ i₂ <;>
        simp only [razmyslovBlock, Fin.cases_succ, h1, h2, ↓reduceIte, Bool.false_eq_true,
          List.cons.injEq, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, and_true,
          Bool.true_eq_false, and_false] at h
      · rcases h with ⟨⟨rfl, _⟩, _⟩
        exact ⟨rfl, fun i hi ↦ by have := Fin.succ_injective _ hi.symm; subst this; rw [h1, h2]⟩
      · rcases h with ⟨⟨rfl, _⟩, _⟩
        exact ⟨rfl, fun i hi ↦ by have := Fin.succ_injective _ hi.symm; subst this; rw [h1, h2]⟩
  have hσ : σ₁ = σ₂ := Equiv.ext fun k ↦ (hblk (hall k)).1
  subst hσ; refine ⟨rfl, funext fun i ↦ ?_⟩
  have hs := hall (σ₁.symm i.succ); rw [Equiv.apply_symm_apply] at hs; exact (hblk hs).2 i rfl

private lemma razmyslovWordList_length (n : ℕ) (σ : Equiv.Perm (Fin (n ^ 2 - 1 + 1)))
    (ε : Fin (n ^ 2 - 1) → Bool) : (razmyslovWordList n σ ε).length = 3 * (n ^ 2 - 1) + 1 := by
  have hlen : ∀ k : Fin (n ^ 2 - 1 + 1),
      (razmyslovBlock n ε k).length = Fin.cases 1 (fun _ ↦ 2) k := fun k ↦
    Fin.cases (by simp [razmyslovBlock]) (fun i ↦ by cases h : ε i <;> simp [razmyslovBlock, h]) k
  rw [razmyslovWordList, List.length_append, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, List.length_append, List.length_singleton]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  have hsum : (∑ j : Fin (n ^ 2 - 1), (razmyslovBlock n ε (σ j.castSucc)).length) +
      (razmyslovBlock n ε (σ (Fin.last (n ^ 2 - 1)))).length = 2 * (n ^ 2 - 1) + 1 := by
    rw [← Fin.sum_univ_castSucc (f := fun k ↦ (razmyslovBlock n ε (σ k)).length),
      Equiv.sum_comp σ fun k ↦ (razmyslovBlock n ε k).length]
    simp_rw [hlen]; rw [Fin.sum_univ_succ]; simp [Nat.mul_comm, Nat.add_comm]
  omega

private lemma mem_razmyslovWordList (n : ℕ) (σ : Equiv.Perm (Fin (n ^ 2 - 1 + 1)))
    (ε : Fin (n ^ 2 - 1) → Bool) (x : RazmyslovVar n) : x ∈ razmyslovWordList n σ ε := by
  have hbm : ∀ k, ∀ z ∈ razmyslovBlock n ε (σ k), z ∈ razmyslovWordList n σ ε := fun k ↦
    Fin.lastCases (fun _ hz ↦ List.mem_append_right _ hz) (fun j _ hz ↦
      List.mem_append_left _ (List.mem_flatten.mpr
        ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_append_left _ hz⟩)) k
  cases x with
  | none => exact hbm (σ.symm 0) none (by rw [Equiv.apply_symm_apply]; simp [razmyslovBlock])
  | some s =>
    rcases s with ⟨i, b⟩ | j
    · refine hbm (σ.symm i.succ) _ ?_
      rw [Equiv.apply_symm_apply]; cases b <;> cases hε : ε i <;> simp [razmyslovBlock, hε]
    · exact List.mem_append_left _ (List.mem_flatten.mpr
        ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_append_right _ List.mem_cons_self⟩)

private lemma card_razmyslovVar (n : ℕ) : Fintype.card (RazmyslovVar n) = 3 * (n ^ 2 - 1) + 1 := by
  simp [RazmyslovVar, Fintype.card_option, Fintype.card_sum, Fintype.card_prod]; omega

private lemma razmyslovWordList_nodup (n : ℕ) (σ : Equiv.Perm (Fin (n ^ 2 - 1 + 1)))
    (ε : Fin (n ^ 2 - 1) → Bool) : (razmyslovWordList n σ ε).Nodup := by
  classical
  have hfs : (razmyslovWordList n σ ε).toFinset = Finset.univ := by
    ext x; simp [mem_razmyslovWordList]
  have hdedup : (razmyslovWordList n σ ε).dedup.length = (razmyslovWordList n σ ε).length := by
    have h1 := (List.dedup_sublist (razmyslovWordList n σ ε)).length_le
    have h2 : (razmyslovWordList n σ ε).toFinset.card = (razmyslovWordList n σ ε).dedup.length := by
      rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    rw [hfs, Finset.card_univ, card_razmyslovVar, ← razmyslovWordList_length n σ ε] at h2; omega
  exact ((List.dedup_sublist _).eq_of_length hdedup) ▸ List.nodup_dedup _

private lemma list_ofFn_prod_fin_sum {A : Type*} [Ring A] :
    ∀ (r : ℕ) (S : Fin r → Finset Bool) (f : Fin r → Bool → A),
      (List.ofFn fun j : Fin r ↦ ∑ b ∈ S j, f j b).prod =
        ∑ g ∈ Fintype.piFinset S, (List.ofFn fun j : Fin r ↦ f j (g j)).prod
  | 0, _, _ => by simp
  | r + 1, S, f => by
    rw [List.ofFn_succ, List.prod_cons,
      show (List.ofFn fun i : Fin r ↦ ∑ b ∈ S i.succ, f i.succ b) =
        List.ofFn fun j : Fin r ↦ ∑ b ∈ (S ∘ Fin.succ) j, (f ∘ Fin.succ) j b from rfl,
      list_ofFn_prod_fin_sum r (S ∘ Fin.succ) (f ∘ Fin.succ), Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2)
      (fun p hp ↦ Fintype.mem_piFinset.mpr (Fin.cases (Finset.mem_product.mp hp).1
        (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2)))
      (fun _ _ _ _ heq ↦ Prod.ext (by simpa using congrFun heq 0)
        (funext fun j ↦ by simpa using congrFun heq j.succ))
      (fun g hg ↦ ⟨(g 0, g ∘ Fin.succ), Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hg 0, Fintype.mem_piFinset.mpr fun j ↦
          Fintype.mem_piFinset.mp hg j.succ⟩, Fin.cons_self_tail g⟩)
      (fun _ _ ↦ by simp [List.ofFn_succ])

private lemma list_ofFn_prod_zsmul {A : Type*} [Ring A] :
    ∀ (r : ℕ) (c : Fin r → ℤ) (a : Fin r → A),
      (List.ofFn fun j : Fin r ↦ c j • a j).prod = (∏ j : Fin r, c j) • (List.ofFn a).prod
  | 0, _, _ => by simp
  | r + 1, c, a => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      show (List.ofFn fun i : Fin r ↦ c i.succ • a i.succ) =
        List.ofFn fun j : Fin r ↦ (c ∘ Fin.succ) j • (a ∘ Fin.succ) j from rfl,
      list_ofFn_prod_zsmul r (c ∘ Fin.succ) (a ∘ Fin.succ), Fin.prod_univ_succ,
      smul_mul_assoc, mul_smul_comm, smul_smul]; rfl

private lemma razmyslovPrePoly_term_expand {R : Type*} [CommRing R] (n : ℕ)
    (σ : Equiv.Perm (Fin (n ^ 2 - 1 + 1))) :
    (List.ofFn fun j : Fin (n ^ 2 - 1) ↦
        razmyslovSubst R n (Sum.inl (σ j.castSucc)) * FreeAlgebra.ι R (some (Sum.inr j))).prod *
      razmyslovSubst R n (Sum.inl (σ (Fin.last (n ^ 2 - 1)))) =
      ∑ ε : Fin (n ^ 2 - 1) → Bool, (∏ i : Fin (n ^ 2 - 1), if ε i then (-1 : ℤ) else 1) •
        ((razmyslovWordList n σ ε).map (FreeAlgebra.ι R)).prod := by
  classical
  let S : Fin (n ^ 2 - 1 + 1) → Finset Bool := fun k ↦ if σ k = 0 then {false} else Finset.univ
  let sep : Fin (n ^ 2 - 1 + 1) → FreeAlgebra R (RazmyslovVar n) :=
    Fin.lastCases 1 fun j ↦ FreeAlgebra.ι R (some (Sum.inr j))
  let blk : Fin (n ^ 2 - 1 + 1) → Bool → FreeAlgebra R (RazmyslovVar n) := fun k b ↦
    ((if b then (-1 : ℤ) else 1) •
      ((razmyslovBlock n (fun _ ↦ b) (σ k)).map (FreeAlgebra.ι R)).prod) * sep k
  have hsum_k : ∀ k, ∑ b ∈ S k, blk k b = razmyslovSubst R n (Sum.inl (σ k)) * sep k := fun k ↦ by
    dsimp only [S, blk]; generalize σ k = t
    refine Fin.cases (by simp [razmyslovSubst, razmyslovBlock]) (fun _ ↦ ?_) t
    simp only [Fin.succ_ne_zero, ↓reduceIte, Fintype.sum_bool, razmyslovSubst, razmyslovBlock,
      Fin.cases_succ, one_zsmul, Bool.false_eq_true, neg_smul, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, sub_eq_add_neg, add_mul, neg_mul]; rw [add_comm]
  rw [show (List.ofFn fun j : Fin (n ^ 2 - 1) ↦
      razmyslovSubst R n (Sum.inl (σ j.castSucc)) * FreeAlgebra.ι R (some (Sum.inr j))).prod *
      razmyslovSubst R n (Sum.inl (σ (Fin.last (n ^ 2 - 1)))) =
      (List.ofFn fun k : Fin (n ^ 2 - 1 + 1) ↦ ∑ b ∈ S k, blk k b).prod by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp_rw [hsum_k]; simp only [sep, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one],
    list_ofFn_prod_fin_sum]
  refine Finset.sum_bij (fun g _ i ↦ g (σ.symm i.succ)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro g₁ hg₁ g₂ hg₂ heq; ext k
    have h0 : ∀ g ∈ Fintype.piFinset S, g (σ.symm 0) = false := fun g hg ↦ by
      simpa [S] using Fintype.mem_piFinset.mp hg (σ.symm 0)
    rcases Fin.eq_zero_or_eq_succ (σ k) with hσ | ⟨i, hσ⟩
    · rw [← Equiv.symm_apply_apply σ k, hσ, h0 g₁ hg₁, h0 g₂ hg₂]
    · rw [← Equiv.symm_apply_apply σ k, hσ]; exact congrFun heq i
  · intro ε _
    exact ⟨fun k ↦ Fin.cases false ε (σ k),
      Fintype.mem_piFinset.mpr fun k ↦ by dsimp only [S]; split_ifs with h0 <;> simp [h0],
      funext fun i ↦ by simp⟩
  · intro g hg; let ε : Fin (n ^ 2 - 1) → Bool := fun i ↦ g (σ.symm i.succ)
    have hb : ∀ k, blk k (g k) = (if g k then (-1 : ℤ) else 1) •
        (((razmyslovBlock n ε (σ k)).map (FreeAlgebra.ι R)).prod * sep k) := fun k ↦ by
      dsimp only [blk]; rw [smul_mul_assoc]; congr 2
      rcases Fin.eq_zero_or_eq_succ (σ k) with hσ | ⟨i, hσ⟩
      · rw [hσ]; simp [razmyslovBlock]
      · have hk : g k = ε i := by dsimp only [ε]; rw [← hσ, Equiv.symm_apply_apply]
        rw [hσ]; simp [razmyslovBlock, hk]
    simp_rw [hb, list_ofFn_prod_zsmul]; congr 1
    · rw [← Equiv.prod_comp σ.symm fun k ↦ if g k then (-1 : ℤ) else 1, Fin.prod_univ_succ]
      simp [show g (σ.symm 0) = false by simpa [S] using Fintype.mem_piFinset.mp hg (σ.symm 0)]
    · rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        razmyslovWordList, List.map_append, List.prod_append, List.map_flatten, List.prod_flatten,
        List.map_ofFn, List.map_ofFn]
      simp only [sep, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, Function.comp_def,
        List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil]; rfl

private lemma razmyslovPrePoly_expand {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    razmyslovPrePoly R n =
      ∑ p : Equiv.Perm (Fin (n ^ 2 - 1 + 1)) × (Fin (n ^ 2 - 1) → Bool),
        razmyslovSign n p.1 p.2 • ((razmyslovWordList n p.1 p.2).map (FreeAlgebra.ι R)).prod := by
  simp only [razmyslovPrePoly, hn, ↓reduceIte, capelliFreePoly_def, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [map_zsmul, map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
    FreeAlgebra.lift_ι_apply]
  have hterm := razmyslovPrePoly_term_expand (R := R) n σ
  simp only [razmyslovSubst] at hterm ⊢; rw [hterm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, razmyslovSign]

private lemma wordCoeff_razmyslovPrePoly_word {R : Type*} [CommRing R] {n : ℕ} (hn : n ≠ 0)
    (σ : Equiv.Perm (Fin (n ^ 2 - 1 + 1))) (ε : Fin (n ^ 2 - 1) → Bool) :
    FreeAlgebra.wordCoeff (razmyslovPrePoly R n) (FreeMonoid.ofList (razmyslovWordList n σ ε)) =
      (razmyslovSign n σ ε : R) := by
  classical rw [razmyslovPrePoly_expand hn, FreeAlgebra.wordCoeff_sum, Finset.sum_eq_single (σ, ε)]
  · rw [← Int.cast_smul_eq_zsmul R]; simp
  · rintro ⟨σ', ε'⟩ _ hne
    rw [← Int.cast_smul_eq_zsmul R, FreeAlgebra.wordCoeff_smul,
      FreeAlgebra.wordCoeff_list_prod_map_ι, smul_eq_mul]
    simp [show razmyslovWordList n σ ε ≠ razmyslovWordList n σ' ε' from
      fun heq ↦ hne (by obtain ⟨rfl, rfl⟩ := razmyslovWordList_inj heq; rfl)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_razmyslovWordList_of_wordCoeff_prePoly_ne_zero {R : Type*} [CommRing R]
    {n : ℕ} (hn : n ≠ 0) {w : FreeMonoid (RazmyslovVar n)}
    (hw : FreeAlgebra.wordCoeff (razmyslovPrePoly R n) w ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin (n ^ 2 - 1 + 1))) (ε : Fin (n ^ 2 - 1) → Bool),
      w.toList = razmyslovWordList n σ ε := by
  classical rw [razmyslovPrePoly_expand hn, FreeAlgebra.wordCoeff_sum] at hw
  obtain ⟨⟨σ, ε⟩, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [← Int.cast_smul_eq_zsmul R, FreeAlgebra.wordCoeff_smul,
    FreeAlgebra.wordCoeff_list_prod_map_ι, smul_eq_mul] at hne
  exact ⟨σ, ε, by by_contra hneq; simp [hneq] at hne⟩

private lemma isMultilinearOn_razmyslovPrePoly (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra.IsMultilinearOn Finset.univ (razmyslovPrePoly R n) := by
  by_cases hn : n = 0
  · subst hn; simp
  · intro w hw; obtain ⟨σ, ε, hwl⟩ := exists_razmyslovWordList_of_wordCoeff_prePoly_ne_zero hn hw
    rw [hwl]
    exact ⟨razmyslovWordList_nodup n σ ε,
      fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ mem_razmyslovWordList n σ ε x⟩⟩

private lemma isLinearIn_razmyslovPrePoly (R : Type*) [CommRing R] (n : ℕ) :
    (razmyslovPrePoly R n).IsLinearIn (none : RazmyslovVar n) := by
  classical intro w hw
  simpa using (FreeAlgebra.isMultilinearOn_iff_varDegree.mp
    (isMultilinearOn_razmyslovPrePoly R n)) w hw none

/-- `razmyslovCentralPoly R n` is multilinear on `Finset.univ : Finset (RazmyslovVar n)`. -/
theorem isMultilinearOn_razmyslovCentralPoly (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra.IsMultilinearOn Finset.univ (razmyslovCentralPoly R n) :=
  isMultilinearOn_razmyslovTransform (isMultilinearOn_razmyslovPrePoly R n)

/-- The constant term of `razmyslovCentralPoly R n` is `0`. -/
@[simp] theorem wordCoeff_one_razmyslovCentralPoly (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra.wordCoeff (razmyslovCentralPoly R n) 1 = 0 :=
  wordCoeff_one_razmyslovTransform (razmyslovPrePoly R n)

private lemma word_length_of_isMultilinearOn_univ {R X : Type*} [CommSemiring R] [Fintype X]
    {f : FreeAlgebra R X} (hf : FreeAlgebra.IsMultilinearOn Finset.univ f)
    {w : FreeMonoid X} (hw : FreeAlgebra.wordCoeff f w ≠ 0) : w.toList.length = Fintype.card X := by
  let _ : DecidableEq X := Classical.decEq X; obtain ⟨hnd, hm⟩ := hf w hw
  have hfs : w.toList.toFinset = Finset.univ := by ext x; simp [hm x]
  rw [← List.toFinset_card_of_nodup hnd, hfs, Finset.card_univ]

/-- For every `n ≥ 1`, `razmyslovCentralPoly R n` is monic (`FreeAlgebra.IsMonic`). -/
theorem isMonic_razmyslovCentralPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (razmyslovCentralPoly R n).IsMonic := by
  have hn0 : n ≠ 0 := by omega
  rcases subsingleton_or_nontrivial R with _ | _
  · exact FreeAlgebra.isMonic_iff.mpr ⟨1, by
      simp [show razmyslovCentralPoly R n = 0 from FreeAlgebra.ext fun _ ↦ Subsingleton.elim _ _],
      Subsingleton.elim _ _⟩
  · let w₀ := FreeMonoid.ofList (razmyslovWordList n 1 (fun _ ↦ false))
    have hw₀ : FreeAlgebra.wordCoeff (razmyslovPrePoly R n) w₀ = 1 := by
      rw [wordCoeff_razmyslovPrePoly_word hn0]; simp [razmyslovSign]
    obtain ⟨w₁, hw₁⟩ := Option.isSome_iff_exists.mp ((razmyslovWordSwap_isSome_iff w₀).mpr
      (isLinearIn_razmyslovPrePoly R n w₀ (hw₀ ▸ one_ne_zero)))
    have hw₁c : FreeAlgebra.wordCoeff (razmyslovCentralPoly R n) w₁ = 1 := by
      rw [razmyslovCentralPoly, wordCoeff_razmyslovTransform, razmyslovWordSwap_involutive hw₁]
      exact hw₀
    have hml := isMultilinearOn_razmyslovCentralPoly R n
    have hle : (razmyslovCentralPoly R n).totalDegree ≤ Fintype.card (RazmyslovVar n) :=
      FreeAlgebra.totalDegree_le_iff.mpr fun _ hw ↦ (word_length_of_isMultilinearOn_univ hml hw).le
    have hlen₁ := word_length_of_isMultilinearOn_univ hml (hw₁c ▸ one_ne_zero)
    have hge := FreeAlgebra.length_le_totalDegree (hw₁c ▸ one_ne_zero)
    exact FreeAlgebra.isMonic_iff.mpr ⟨w₁, by omega, hw₁c⟩

/-- For every `n ≥ 1`, `razmyslovCentralPoly R n` has a unit word coefficient. -/
theorem hasUnitWordCoeff_razmyslovCentralPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (razmyslovCentralPoly R n).HasUnitWordCoeff :=
  (isMonic_razmyslovCentralPoly R hn).hasUnitWordCoeff

/-- Over any nontrivial commutative ring `R` and `n ≥ 1`, `razmyslovCentralPoly R n` has total
degree `3 * n ^ 2 - 2`. -/
theorem totalDegree_razmyslovCentralPoly (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 1 ≤ n) : (razmyslovCentralPoly R n).totalDegree = 3 * n ^ 2 - 2 := by
  have hnsq : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
  obtain ⟨w, hlen, hc⟩ := FreeAlgebra.isMonic_iff.mp (isMonic_razmyslovCentralPoly R hn)
  rw [← hlen, word_length_of_isMultilinearOn_univ (isMultilinearOn_razmyslovCentralPoly R n)
    (hc ▸ one_ne_zero), card_razmyslovVar]; omega

/-! ### 3. Centrality, Lower-Rank Vanishing, Nonvanishing, and Surjectivity on Matrix Rings -/

/-- **Vanishing of `capelliEval` on `m`-generated submodules**. -/
theorem capelliEval_eq_zero_of_mem_span_fin {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {m : ℕ} (b : Fin m → A) {x : Fin (m + 1) → A}
    (hx : ∀ k : Fin (m + 1), x k ∈ Submodule.span R (Set.range b)) (y : Fin m → A) :
    capelliEval m x y = 0 := by
  classical
  let Φ : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) A :=
    MultilinearMap.mk' (fun w ↦ capelliEval m w y)
      (fun w k a c ↦ capelliEval_update_add w k a c y)
      (fun w k r a ↦ capelliEval_update_smul w k r a y)
  have hc : ∀ k, ∃ c : Fin m → R, ∑ r : Fin m, c r • b r = x k := fun k ↦ by
    simpa [Finsupp.linearCombination_apply] using
      (Submodule.mem_span_range_iff_exists_fun R).mp (hx k)
  choose c hceq using hc; change Φ x = 0
  rw [show x = fun k ↦ ∑ r : Fin m, c k r • b r from funext fun k ↦ (hceq k).symm,
    Φ.map_sum_finset (fun k r ↦ c k r • b r) (fun _ ↦ Finset.univ)]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [Φ.map_smul_univ (fun k ↦ c k (f k)) (fun k ↦ b (f k))]
  obtain ⟨i, j, hij, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
  rw [show Φ (fun k ↦ b (f k)) = capelliEval m (fun k ↦ b (f k)) y from rfl,
    capelliEval_eq_zero_of_eq hij (congrArg b hfeq) y, smul_zero]

private def matrixPairEquiv {n : ℕ} (hn : 1 ≤ n) : Fin (n ^ 2 - 1 + 1) ≃ Fin n × Fin n :=
  ((finCongr (Nat.sub_add_cancel (Nat.one_le_pow 2 n (by omega)))).trans
    (finCongr (sq n))).trans finProdFinEquiv.symm

private lemma matrixPairEquiv_zero {n : ℕ} (hn : 1 ≤ n) :
    matrixPairEquiv hn 0 = (⟨0, hn⟩, ⟨0, hn⟩) :=
  finProdFinEquiv.injective (by simp [matrixPairEquiv, finProdFinEquiv])

private lemma matrixPairEquiv_succ_ne_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin (n ^ 2 - 1)) :
    matrixPairEquiv hn i.succ ≠ (⟨0, hn⟩, ⟨0, hn⟩) := fun h ↦
  Fin.succ_ne_zero i ((matrixPairEquiv hn).injective (h.trans (matrixPairEquiv_zero hn).symm))

private lemma matrixPairEquiv_symm_ne_zero {n : ℕ} (hn : 1 ≤ n) {p q : Fin n}
    (h : (p, q) ≠ (⟨0, hn⟩, ⟨0, hn⟩)) : (matrixPairEquiv hn).symm (p, q) ≠ 0 := fun h0 ↦
  h (by simpa [matrixPairEquiv_zero] using congrArg (matrixPairEquiv hn) h0)

private def tracelessBasis (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Fin (n ^ 2 - 1) → Matrix (Fin n) (Fin n) R := fun i ↦
  let pq := matrixPairEquiv hn i.succ
  if pq.1 = pq.2 then Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1 - Matrix.single pq.1 pq.1 1
  else Matrix.single pq.1 pq.2 1

private lemma mem_span_tracelessBasis_of_trace_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) R} (hA : A.trace = 0) :
    A ∈ Submodule.span R (Set.range (tracelessBasis R hn)) := by
  classical let z0 : Fin n := ⟨0, hn⟩; let e := matrixPairEquiv hn
  let c : Fin (n ^ 2 - 1) → R := fun i ↦
    if (e i.succ).1 = (e i.succ).2 then -A (e i.succ).1 (e i.succ).1
    else A (e i.succ).1 (e i.succ).2
  suffices hsum : ∑ i : Fin (n ^ 2 - 1), c i • tracelessBasis R hn i = A by
    rw [← hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  ext r s; rw [Matrix.sum_apply]
  by_cases hrs : (r, s) = (z0, z0)
  · rcases Prod.mk.inj hrs with ⟨rfl, rfl⟩
    have ht : ∀ i : Fin (n ^ 2 - 1), (c i • tracelessBasis R hn i) z0 z0 =
        if (e i.succ).1 = (e i.succ).2 then -A (e i.succ).1 (e i.succ).1 else 0 := fun i ↦ by
      have hne0 := matrixPairEquiv_succ_ne_zero hn i; dsimp only [c, tracelessBasis, e]
      split_ifs with heq
      · simp [z0, show (matrixPairEquiv hn i.succ).1 ≠ ⟨0, hn⟩ from
          fun hp ↦ hne0 (Prod.ext hp (heq.symm.trans hp))]
      · simp [z0, show ¬ ((matrixPairEquiv hn i.succ).1 = ⟨0, hn⟩ ∧
          (matrixPairEquiv hn i.succ).2 = ⟨0, hn⟩) from fun h ↦ hne0 (Prod.ext h.1 h.2)]
    simp_rw [ht]
    have hd : ∑ i : Fin (n ^ 2 - 1),
        (if (e i.succ).1 = (e i.succ).2 then -A (e i.succ).1 (e i.succ).1 else 0) =
        ∑ p ∈ Finset.univ.erase z0, -A p p := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ ↦ (e i.succ).1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_erase.mpr ⟨fun hp ↦
          matrixPairEquiv_succ_ne_zero hn i (Prod.ext hp (hi.symm.trans hp)), Finset.mem_univ _⟩
      · intro _ h1 _ h2 heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Fin.succ_injective _ (e.injective (Prod.ext heq (h1.symm.trans (heq.trans h2))))
      · intro p hp
        obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero (matrixPairEquiv_symm_ne_zero hn (p := p) (q := p)
          fun h ↦ (Finset.mem_erase.mp hp).1 (Prod.mk.inj h).1)
        exact ⟨i, by simp [e, ← hi], by simp [e, ← hi]⟩
    rw [hd, Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ z0),
      show ∑ p : Fin n, A p p = 0 from hA, zero_sub, neg_neg]
  · obtain ⟨i₀, hi₀⟩ := Fin.eq_succ_of_ne_zero (matrixPairEquiv_symm_ne_zero hn hrs)
    have he0 : e i₀.succ = (r, s) := by rw [← hi₀]; exact e.apply_symm_apply _
    rw [Finset.sum_eq_single i₀]
    · dsimp only [c, tracelessBasis, e]; rw [he0]; by_cases heq : r = s
      · subst heq; simp [show (⟨0, hn⟩ : Fin n) ≠ r from fun h ↦ hrs (Prod.ext h.symm h.symm)]
      · simp [heq]
    · intro i _ hine; dsimp only [c, tracelessBasis, e]
      have hne : e i.succ ≠ (r, s) := fun h ↦
        hine (Fin.succ_injective _ (e.injective (h.trans he0.symm)))
      split_ifs with heq
      · simp [show ¬ ((⟨0, hn⟩ : Fin n) = r ∧ (⟨0, hn⟩ : Fin n) = s) from
          fun ⟨a, b⟩ ↦ hrs (Prod.ext a.symm b.symm),
          show ¬ ((matrixPairEquiv hn i.succ).1 = r ∧ (matrixPairEquiv hn i.succ).1 = s) from
            fun ⟨a, b⟩ ↦ hne (Prod.ext a (heq.symm.trans b))]
      · simp [show ¬ ((matrixPairEquiv hn i.succ).1 = r ∧ (matrixPairEquiv hn i.succ).2 = s) from
          fun ⟨a, b⟩ ↦ hne (Prod.ext a b)]
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- **Vanishing of `razmyslovPrePoly` on commutators**. -/
theorem razmyslovPrePoly_eval_commutator_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (v : RazmyslovVar n → Matrix (Fin n) (Fin n) R) {X Y : Matrix (Fin n) (Fin n) R}
    (hv : v none = X * Y - Y * X) : FreeAlgebra.lift R v (razmyslovPrePoly R n) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := by omega
    rw [lift_razmyslovPrePoly hn]
    refine capelliEval_eq_zero_of_mem_span_fin (R := R) (tracelessBasis R hn1) (fun k ↦ ?_) _
    refine Fin.cases ?_ (fun _ ↦ ?_) k
    · rw [Fin.cases_zero, hv]; exact mem_span_tracelessBasis_of_trace_eq_zero hn1
        (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])
    · rw [Fin.cases_succ]; exact mem_span_tracelessBasis_of_trace_eq_zero hn1
        (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])

/-- **Centrality on matrix rings**. -/
theorem razmyslovCentralPoly_eval_mem_center {R : Type*} [CommRing R] {n : ℕ}
    (v : RazmyslovVar n → Matrix (Fin n) (Fin n) R) :
    FreeAlgebra.lift R v (razmyslovCentralPoly R n) ∈
      Subalgebra.center R (Matrix (Fin n) (Fin n) R) := by
  rw [matrix_mem_center_iff_forall_trace_mul_commutator_eq_zero]; intro X Y
  have hv : v = Option.elim' (v none) (v ∘ some) := by ext x; cases x <;> rfl
  rw [hv, razmyslovCentralPoly,
    trace_lift_razmyslovTransform_mul (isLinearIn_razmyslovPrePoly R n),
    razmyslovPrePoly_eval_commutator_eq_zero (X := X) (Y := Y) _ rfl, mul_zero, Matrix.trace_zero]

/-- Every evaluation of `razmyslovCentralPoly R n` on `Matrix (Fin n) (Fin n) R` is scalar. -/
theorem exists_razmyslovCentralPoly_eval_eq_smul_one {R : Type*} [CommRing R] {n : ℕ}
    (v : RazmyslovVar n → Matrix (Fin n) (Fin n) R) :
    ∃ c : R, FreeAlgebra.lift R v (razmyslovCentralPoly R n) = c • 1 := by
  have hm := Subalgebra.mem_center_iff.mp (razmyslovCentralPoly_eval_mem_center v)
  by_cases hn : n = 0
  · subst hn; exact ⟨0, Subsingleton.elim _ _⟩
  · have hn1 : 1 ≤ n := by omega
    set M := FreeAlgebra.lift R v (razmyslovCentralPoly R n)
    refine ⟨M ⟨0, hn1⟩ ⟨0, hn1⟩, Matrix.ext fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hc := congrFun (congrFun (hm (Matrix.single ⟨0, hn1⟩ i (1 : R))) ⟨0, hn1⟩) i
      simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, true_and, and_true, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hc; simp [hc]
    · have hc := congrFun (congrFun (hm (Matrix.single j j (1 : R))) i) j
      simp only [Matrix.mul_apply, Matrix.single_apply, zero_mul, mul_ite, mul_one, mul_zero,
        Ne.symm hij, false_and, ↓reduceIte, Finset.sum_const_zero, and_true, Finset.sum_ite_eq,
        Finset.mem_univ] at hc; simp [hc.symm, hij]

/-- **Lower-rank vanishing on matrix rings** (`k < n`). -/
theorem satisfiesPoly_razmyslovCentralPoly_matrix_of_lt (R : Type*) [CommRing R]
    {k n : ℕ} (hkn : k < n) :
    Algebra.SatisfiesPoly R (Matrix (Fin k) (Fin k) R) (razmyslovCentralPoly R n) := by
  intro v; have hn0 : n ≠ 0 := by omega
  have hksq : k ^ 2 ≤ n ^ 2 - 1 := by
    have : (k + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hkn 2
    have : k ^ 2 + 1 ≤ n ^ 2 := by nlinarith
    omega
  rw [matrix_eq_zero_iff_forall_trace_mul_eq_zero]; intro A
  rw [show v = Option.elim' (v none) (v ∘ some) by ext x; cases x <;> rfl, razmyslovCentralPoly,
    trace_lift_razmyslovTransform_mul (isLinearIn_razmyslovPrePoly R n)]
  suffices hpre : FreeAlgebra.lift R (Option.elim' A (v ∘ some)) (razmyslovPrePoly R n) = 0 by
    rw [hpre, mul_zero, Matrix.trace_zero]
  rw [lift_razmyslovPrePoly hn0]
  let b : Fin (n ^ 2 - 1) → Matrix (Fin k) (Fin k) R := fun i ↦
    if hi : i.1 < k ^ 2 then
      let pq := finProdFinEquiv.symm ⟨i.1, (sq k) ▸ hi⟩; Matrix.single pq.1 pq.2 1
    else 0
  refine capelliEval_eq_zero_of_mem_span_fin (R := R) b (fun _ ↦ ?_) _
  have htop : Submodule.span R (Set.range b) = ⊤ := eq_top_iff.mpr fun M _ ↦ by
    have hM : M = ∑ p : Fin k × Fin k, M p.1 p.2 • Matrix.single p.1 p.2 (1 : R) := by
      ext r s; rw [Matrix.sum_apply, Finset.sum_eq_single (r, s)]
      · simp
      · rintro ⟨a, c⟩ _ hne; simp [show ¬ (a = r ∧ c = s) from fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hM]; refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    let idx := finProdFinEquiv p; have hlt' : idx.1 < k ^ 2 := by rw [sq]; exact idx.2
    refine Submodule.subset_span ⟨⟨idx.1, lt_of_lt_of_le hlt' hksq⟩, ?_⟩
    simp only [b, hlt', ↓reduceDIte]
    exact congrArg (fun q : Fin k × Fin k ↦ Matrix.single q.1 q.2 (1 : R))
      (Equiv.symm_apply_apply finProdFinEquiv p)
  rw [htop]; trivial

private lemma capelliEval_replace_diag {R : Type*} [CommRing R] {n m : ℕ}
    (x₀ : Matrix (Fin n) (Fin n) R) (a : Fin (m + 1) → Matrix (Fin n) (Fin n) R)
    (y : Fin m → Matrix (Fin n) (Fin n) R) (ha0 : a 0 = x₀) :
    ∀ (S : Finset (Fin (m + 1))), (0 : Fin (m + 1)) ∉ S →
      capelliEval m (fun k ↦ if k ∈ S then x₀ - a k else a k) y =
        (-1 : R) ^ S.card • capelliEval m a y := by
  intro S; induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert k₀ S hk₀ ih =>
    intro h0; have hk0_ne : k₀ ≠ 0 := fun h ↦ h0 (h ▸ Finset.mem_insert_self _ _)
    have h0S : (0 : Fin (m + 1)) ∉ S := fun h ↦ h0 (Finset.mem_insert_of_mem h)
    let f : Fin (m + 1) → Matrix (Fin n) (Fin n) R := fun k ↦ if k ∈ S then x₀ - a k else a k
    rw [show (fun k ↦ if k ∈ insert k₀ S then x₀ - a k else a k) =
        Function.update f k₀ (x₀ + (-1 : R) • a k₀) from
      funext fun k ↦ by by_cases hkk : k = k₀ <;> simp [f, hkk, sub_eq_add_neg],
      capelliEval_update_add, capelliEval_update_smul,
      capelliEval_eq_zero_of_eq hk0_ne.symm
        (by rw [Function.update_of_ne hk0_ne.symm, Function.update_self]; simp [f, h0S, ha0]) y,
      zero_add,
      show Function.update f k₀ (a k₀) = f from
        funext fun k ↦ by by_cases hkk : k = k₀ <;> simp [f, hkk, hk₀],
      ih h0S, smul_smul, Finset.card_insert_of_notMem hk₀, pow_succ']

private lemma trace_single_mul_single {R : Type*} [CommRing R] {n : ℕ} (a b c d : Fin n) :
    (Matrix.single a b (1 : R) * Matrix.single c d (1 : R)).trace =
      if b = c ∧ d = a then 1 else 0 := by
  by_cases hbc : b = c
  · subst hbc; rw [Matrix.single_mul_single_same, one_mul]
    by_cases hda : d = a
    · subst hda; simp
    · simp [Matrix.trace_single_eq_of_ne a d (1 : R) (Ne.symm hda), hda]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ hbc, Matrix.trace_zero]; simp [hbc]

private lemma trace_capelli_matrix_units {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    let m := n ^ 2 - 1; let e := matrixPairEquiv hn
    (Matrix.single (e (Fin.last m)).2 (e 0).1 (1 : R) *
      capelliEval m (fun k ↦ Matrix.single (e k).1 (e k).2 1)
        (fun j ↦ Matrix.single (e j.castSucc).2 (e j.succ).1 1)).trace = 1 := by
  intro m e; rw [capelliEval_def, Finset.mul_sum, Matrix.trace_sum]
  have hchain : ∀ (r : ℕ) (p q : Fin (r + 1) → Fin n) (u v : Fin r → Fin n),
      (List.ofFn fun j : Fin r ↦ Matrix.single (p j.castSucc) (q j.castSucc) (1 : R) *
          Matrix.single (u j) (v j) (1 : R)).prod *
        Matrix.single (p (Fin.last r)) (q (Fin.last r)) (1 : R) =
      if ∀ j : Fin r, q j.castSucc = u j ∧ v j = p j.succ then
        Matrix.single (p 0) (q (Fin.last r)) (1 : R) else 0 := by
    intro r; induction r with
    | zero => intro _ _ _ _; simp
    | succ r ih =>
      intro p q u v; rw [List.ofFn_succ, List.prod_cons, mul_assoc]
      have hih := ih (p ∘ Fin.succ) (q ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ)
      simp only [Function.comp_apply, Fin.succ_castSucc, Fin.succ_last] at hih
      rw [hih, Fin.castSucc_zero]
      by_cases h0 : q 0 = u 0
      · rw [h0, Matrix.single_mul_single_same, one_mul]; split_ifs with htail hall₁ hall₂
        · rw [(hall₁ 0).2, Matrix.single_mul_single_same, one_mul]
        · by_cases hv0 : v 0 = p (Fin.succ 0)
          · exact absurd (fun j ↦ Fin.cases ⟨h0, hv0⟩ (fun j' ↦ htail j') j) hall₁
          · exact Matrix.single_mul_single_of_ne _ _ _ _ hv0 _
        · exact absurd (fun j' : Fin r ↦ hall₂ j'.succ) htail
        · rw [mul_zero]
      · rw [Matrix.single_mul_single_of_ne _ _ _ _ h0, zero_mul]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (h 0).1 h0).symm
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
  · simp only [map_one, Units.val_one, one_zsmul, Equiv.Perm.coe_one, id_eq]
    have h1 := hchain m (fun k ↦ (e k).1) (fun k ↦ (e k).2)
      (fun j ↦ (e j.castSucc).2) (fun j ↦ (e j.succ).1)
    simp only [and_self, implies_true, ↓reduceIte] at h1; rw [h1, trace_single_mul_single]; simp
  · intro σ _ hσ; rw [mul_smul_comm, ← Int.cast_smul_eq_zsmul R, Matrix.trace_smul,
      hchain m (fun k ↦ (e (σ k)).1) (fun k ↦ (e (σ k)).2)
        (fun j ↦ (e j.castSucc).2) (fun j ↦ (e j.succ).1)]
    split_ifs with hc
    · rw [trace_single_mul_single]; split_ifs with hend
      · exfalso; apply hσ; ext k; exact congrArg Fin.val (e.injective (Prod.ext
          (Fin.cases hend.1.symm (fun j ↦ (hc j).2.symm) k)
          (Fin.lastCases hend.2 (fun j ↦ (hc j).1) k)))
      · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- **Universal nonvanishing on `Matrix (Fin n) (Fin n) R`**: attains `(-1 : R) ^ (n - 1) • 1`. -/
theorem exists_razmyslovCentralPoly_eval_eq_neg_one_pow_smul_one (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ v : RazmyslovVar n → Matrix (Fin n) (Fin n) R,
      FreeAlgebra.lift R v (razmyslovCentralPoly R n) = (-1 : R) ^ (n - 1) • 1 := by
  classical have hn0 : n ≠ 0 := by omega
  let m := n ^ 2 - 1; let e := matrixPairEquiv hn; let z0 : Fin n := ⟨0, hn⟩
  let Z : Matrix (Fin n) (Fin n) R := Matrix.single (e (Fin.last m)).2 z0 1
  let vRest : ((Fin m × Bool) ⊕ Fin m) → Matrix (Fin n) (Fin n) R
    | Sum.inl (i, b) =>
      if (e i.succ).1 = (e i.succ).2 then
        if b then Matrix.single (e i.succ).1 z0 1 else Matrix.single z0 (e i.succ).1 1
      else if b then Matrix.single (e i.succ).1 (e i.succ).2 1
        else Matrix.single (e i.succ).1 (e i.succ).1 1
    | Sum.inr j => Matrix.single (e j.castSucc).2 (e j.succ).1 1
  let v₀ : RazmyslovVar n → Matrix (Fin n) (Fin n) R := Option.elim' Z vRest
  refine ⟨v₀, ?_⟩; obtain ⟨c, hc⟩ := exists_razmyslovCentralPoly_eval_eq_smul_one v₀; rw [hc]
  congr 1
  have htr_lhs : (FreeAlgebra.lift R v₀ (razmyslovCentralPoly R n) *
      Matrix.single z0 z0 (1 : R)).trace = c := by
    rw [hc, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]; simp
  let D : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ k ≠ 0 ∧ (e k).1 = (e k).2
  have hD_card : D.card = n - 1 := by
    have hbij : D.card = (Finset.univ.erase z0).card := by
      refine Finset.card_bij (fun k _ ↦ (e k).1) ?_ ?_ ?_
      · intro k hk; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_erase.mpr ⟨fun hp ↦ hk.1 (e.injective
          (by rw [matrixPairEquiv_zero hn]; exact Prod.ext hp (hk.2.symm.trans hp))),
          Finset.mem_univ _⟩
      · intro _ h1 _ h2 heq; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact e.injective (Prod.ext heq (h1.2.symm.trans (heq.trans h2.2)))
      · intro p hp; refine ⟨e.symm (p, p), ?_, by simp⟩
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply,
          and_true]
        exact matrixPairEquiv_symm_ne_zero hn (p := p) (q := p)
          fun h ↦ (Finset.mem_erase.mp hp).1 (Prod.mk.inj h).1
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]
  have hpre : FreeAlgebra.lift R (Option.elim' (Matrix.single z0 z0 1) vRest)
      (razmyslovPrePoly R n) = (-1 : R) ^ (n - 1) • capelliEval m
        (fun k ↦ Matrix.single (e k).1 (e k).2 (1 : R))
        (fun j ↦ Matrix.single (e j.castSucc).2 (e j.succ).1 (1 : R)) := by
    rw [lift_razmyslovPrePoly hn0]; simp only [Option.elim'_none, Option.elim'_some]
    have hx : (Fin.cases (Matrix.single z0 z0 (1 : R)) fun i : Fin m ↦
          vRest (Sum.inl (i, false)) * vRest (Sum.inl (i, true)) -
            vRest (Sum.inl (i, true)) * vRest (Sum.inl (i, false))) =
        fun k : Fin (m + 1) ↦ if k ∈ D then Matrix.single z0 z0 1 -
          Matrix.single (e k).1 (e k).2 1 else Matrix.single (e k).1 (e k).2 1 := by
      funext k; refine Fin.cases (by simp [D, e, matrixPairEquiv_zero hn, z0]) (fun i ↦ ?_) k
      simp only [Fin.cases_succ, vRest, D, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.false_eq_true, ↓reduceIte]
      by_cases heq : (e i.succ).1 = (e i.succ).2
      · simp only [heq, Fin.succ_ne_zero i, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul]
      · simp only [heq, ↓reduceIte, and_false]; rw [Matrix.single_mul_single_same, one_mul,
          Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm heq), sub_zero]
    rw [hx, ← hD_card]; exact capelliEval_replace_diag (Matrix.single z0 z0 1)
      (fun k ↦ Matrix.single (e k).1 (e k).2 1)
      (fun j ↦ Matrix.single (e j.castSucc).2 (e j.succ).1 1)
      (by simp [e, matrixPairEquiv_zero hn, z0]) D (by simp [D])
  have htr_Z : (Z * capelliEval m (fun k ↦ Matrix.single (e k).1 (e k).2 (1 : R))
      (fun j ↦ Matrix.single (e j.castSucc).2 (e j.succ).1 (1 : R))).trace = 1 := by
    simpa [Z, m, e, show (e 0).1 = z0 by simp [e, matrixPairEquiv_zero hn, z0]]
      using trace_capelli_matrix_units (R := R) hn
  rw [← htr_lhs, razmyslovCentralPoly,
    trace_lift_razmyslovTransform_mul (isLinearIn_razmyslovPrePoly R n), hpre, mul_smul_comm,
    Matrix.trace_smul, htr_Z, smul_eq_mul, mul_one]

private lemma lift_option_elim_center_mul_of_isLinearIn {R Y A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {f : FreeAlgebra R (Option Y)} (hf : f.IsLinearIn (none : Option Y))
    {c : A} (hc : c ∈ Subring.center A) (X : A) (v : Y → A) :
    FreeAlgebra.lift R (Option.elim' (c * X) v) f =
      c * FreeAlgebra.lift R (Option.elim' X v) f := by
  conv_lhs => rw [freeAlgebra_eq_sum_wordCoeff f]
  conv_rhs => rw [freeAlgebra_eq_sum_wordCoeff f]
  rw [map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨w', hww'⟩ := Option.isSome_iff_exists.mp
    ((razmyslovWordSwap_isSome_iff w).mpr (hf w (by simpa [FreeAlgebra.wordCoeff_def] using hw)))
  obtain ⟨u, v', hwl, hu, hv', _⟩ := razmyslovWordSwap_eq_some_iff.mp hww'
  rw [map_smul, map_smul, lift_list_prod_map_ι, lift_list_prod_map_ι, hwl]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, Option.elim'_none]
  rw [list_map_option_elim_eq_of_notMem (c * X) X v hu,
    list_map_option_elim_eq_of_notMem (c * X) X v hv', mul_smul_comm]; congr 1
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

/-- **Center surjectivity on matrix rings**: evaluations of `razmyslovCentralPoly R n` on
`Matrix (Fin n) (Fin n) R` fill `Set.range (fun c : R ↦ c • 1)`. -/
theorem range_razmyslovCentralPoly_eval_eq_range_smul_one (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    Set.range (fun v : RazmyslovVar n → Matrix (Fin n) (Fin n) R ↦
        FreeAlgebra.lift R v (razmyslovCentralPoly R n)) =
      Set.range (fun c : R ↦ c • (1 : Matrix (Fin n) (Fin n) R)) := by
  ext M; constructor
  · rintro ⟨v, rfl⟩; obtain ⟨c, hc⟩ := exists_razmyslovCentralPoly_eval_eq_smul_one v
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨v₀, hv₀⟩ := exists_razmyslovCentralPoly_eval_eq_neg_one_pow_smul_one R hn
    refine ⟨Option.elim' (((-1 : R) ^ (n - 1) * c) • v₀ none) (v₀ ∘ some), ?_⟩; dsimp only
    rw [razmyslovCentralPoly, lift_option_elim_smul_of_isLinearIn (isLinearIn_razmyslovTransform _),
      ← show v₀ = Option.elim' (v₀ none) (v₀ ∘ some) by ext x; cases x <;> rfl,
      ← razmyslovCentralPoly, hv₀, smul_smul]; congr 1
    calc (-1 : R) ^ (n - 1) * c * (-1 : R) ^ (n - 1)
        = ((-1 : R) * (-1 : R)) ^ (n - 1) * c := by rw [mul_pow]; ring
      _ = c := by simp

/-- **Razmyslov's central polynomial theorem for matrix rings**. -/
theorem isCentralPoly_razmyslovCentralPoly_matrix (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) :
    Algebra.IsCentralPoly R (Matrix (Fin n) (Fin n) R) (razmyslovCentralPoly R n) := by
  refine ⟨wordCoeff_one_razmyslovCentralPoly R n, razmyslovCentralPoly_eval_mem_center,
    fun hsat ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_razmyslovCentralPoly_eval_eq_neg_one_pow_smul_one R hn
  have h0 : ((-1 : R) ^ (n - 1) • (1 : Matrix (Fin n) (Fin n) R)) ⟨0, hn⟩ ⟨0, hn⟩ = 0 := by
    rw [← hv, hsat v]; rfl
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  exact ((isUnit_one.neg).pow (n - 1)).ne_zero h0

/-! ### 4. Transfer to Central Simple Algebras and Prime PI-Rings -/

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

private lemma lift_mapRingHom_algebraMap {R S A X : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    (v : X → A) (f : FreeAlgebra R X) :
    FreeAlgebra.lift S v (FreeAlgebra.mapRingHom (algebraMap R S) f) = FreeAlgebra.lift R v f := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    simp only [FreeAlgebra.mapRingHom_algebraMap, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply R S A r).symm
  | grade1 _ => simp | add _ _ iha ihb => simp [map_add, iha, ihb]
  | mul _ _ iha ihb => simp [map_mul, iha, ihb]

private lemma ringHom_map_lift_int {A B X : Type*} [Ring A] [Ring B] [Algebra ℤ B] (φ : A →+* B)
    (v : X → A) (f : FreeAlgebra ℤ X) :
    φ (FreeAlgebra.lift ℤ v f) = FreeAlgebra.lift ℤ (φ ∘ v) f := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [eq_intCast] | grade1 _ => simp
  | add _ _ iha ihb => simp [map_add, iha, ihb] | mul _ _ iha ihb => simp [map_mul, iha, ihb]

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
theorem satisfiesPoly_razmyslovCentralPoly_of_deg_lt (Z S : Type*) [Field Z] [Ring S]
    [IsSimpleRing S] [Algebra Z S] [Algebra.IsCentral Z S] [FiniteDimensional Z S]
    {n : ℕ} (h : TauCeti.Algebra.deg Z S < n) :
    Algebra.SatisfiesPoly Z S (razmyslovCentralPoly Z n) := by
  let L := AlgebraicClosure Z
  obtain ⟨eSplit⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed Z L S
  have : Module.Flat Z L := Module.Flat.of_free
  have hLS := eSplit.satisfiesPoly_iff.mpr (satisfiesPoly_razmyslovCentralPoly_matrix_of_lt L h)
  exact (show Algebra.SatisfiesPoly Z (L ⊗[Z] S) (razmyslovCentralPoly Z n) from fun v ↦ by
    rw [← lift_mapRingHom_algebraMap (S := L), mapRingHom_razmyslovCentralPoly]; exact hLS v
  ).of_injective Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.includeRight_injective (algebraMap Z L).injective)

/-- **Razmyslov's central polynomial theorem for central simple algebras**. -/
theorem isCentralPoly_razmyslovCentralPoly_of_isSimpleRing (Z S : Type*) [Field Z] [Ring S]
    [IsSimpleRing S] [Algebra Z S] [Algebra.IsCentral Z S] [FiniteDimensional Z S]
    {n : ℕ} (h : TauCeti.Algebra.deg Z S = n) :
    Algebra.IsCentralPoly Z S (razmyslovCentralPoly Z n) := by
  let L := AlgebraicClosure Z; have hn : 1 ≤ n := h ▸ TauCeti.Algebra.deg_pos Z S
  obtain ⟨eSplit⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed Z L S
  have : Module.Flat Z L := Module.Flat.of_free
  let φ := (eSplit.restrictScalars Z).toAlgHom.comp
    (Algebra.TensorProduct.includeRight : S →ₐ[Z] L ⊗[Z] S)
  have hinj : Function.Injective φ :=
    eSplit.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap Z L).injective)
  refine ⟨wordCoeff_one_razmyslovCentralPoly Z n, fun v ↦ ?_, fun hsat ↦ ?_⟩
  · rw [Subalgebra.mem_center_iff]; intro s; apply hinj; rw [map_mul, map_mul]
    have hφ : φ (FreeAlgebra.lift Z v (razmyslovCentralPoly Z n)) =
        FreeAlgebra.lift L (φ ∘ v) (razmyslovCentralPoly L n) := by
      have h1 : φ (FreeAlgebra.lift Z v (razmyslovCentralPoly Z n)) =
          FreeAlgebra.lift Z (φ ∘ v) (razmyslovCentralPoly Z n) := by
        rw [← AlgHom.comp_apply]; congr 1; apply FreeAlgebra.hom_ext; ext x; simp
      rw [h1, ← mapRingHom_razmyslovCentralPoly (algebraMap Z L), lift_mapRingHom_algebraMap]
    rw [hφ]; subst h
    exact (Subalgebra.mem_center_iff.mp (razmyslovCentralPoly_eval_mem_center (φ ∘ v))) (φ s)
  · have hLS_Z := satisfiesPoly_of_isMultilinearOn_transfer (B := L ⊗[Z] S)
      (isMultilinearOn_razmyslovCentralPoly Z n) (fun _ h ↦ h.baseChange_of_multilinear L) hsat
    have hLS : Algebra.SatisfiesPoly L (L ⊗[Z] S) (razmyslovCentralPoly L n) := fun v ↦ by
      rw [← mapRingHom_razmyslovCentralPoly (algebraMap Z L), lift_mapRingHom_algebraMap]
      exact hLS_Z v
    have hmat := eSplit.satisfiesPoly_iff.mp hLS; subst h
    exact (isCentralPoly_razmyslovCentralPoly_matrix L hn).2.2 hmat

/-- **Center surjectivity on central simple algebras**. -/
theorem range_razmyslovCentralPoly_eval_isSimpleRing (Z S : Type*) [Field Z] [Ring S]
    [IsSimpleRing S] [Algebra Z S] [Algebra.IsCentral Z S] [FiniteDimensional Z S]
    {n : ℕ} (h : TauCeti.Algebra.deg Z S = n) :
    Set.range (fun v : RazmyslovVar n → S ↦ FreeAlgebra.lift Z v (razmyslovCentralPoly Z n)) =
      Set.range (fun c : Z ↦ c • (1 : S)) := by
  have hcp := isCentralPoly_razmyslovCentralPoly_of_isSimpleRing Z S h
  ext x; constructor
  · rintro ⟨v, rfl⟩
    have hm := hcp.2.1 v; rw [Algebra.IsCentral.center_eq_bot (K := Z) (D := S)] at hm
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hm
    exact ⟨c, by dsimp only; rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩
    have hne : ∃ v₀ : RazmyslovVar n → S, FreeAlgebra.lift Z v₀ (razmyslovCentralPoly Z n) ≠ 0 := by
      by_contra hall; push Not at hall; exact hcp.2.2 hall
    obtain ⟨v₀, hv₀⟩ := hne
    have hm := hcp.2.1 v₀; rw [Algebra.IsCentral.center_eq_bot (K := Z) (D := S)] at hm
    obtain ⟨c₀, hc₀⟩ := Algebra.mem_bot.mp hm
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hv₀ (by rw [← hc₀, h0, map_zero])
    refine ⟨Option.elim' ((c * c₀⁻¹) • v₀ none) (v₀ ∘ some), ?_⟩; dsimp only
    rw [razmyslovCentralPoly, lift_option_elim_smul_of_isLinearIn (isLinearIn_razmyslovTransform _),
      ← show v₀ = Option.elim' (v₀ none) (v₀ ∘ some) by ext y; cases y <;> rfl,
      ← razmyslovCentralPoly, ← hc₀, Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc,
      inv_mul_cancel₀ hc₀_ne, mul_one]

/-- The **Razmyslov central ideal** of a ring `A` at degree `n` inside `Subring.center A`. -/
noncomputable def razmyslovCenterIdeal (A : Type*) [Ring A] (n : ℕ) : Ideal (Subring.center A) :=
  Ideal.span {z : Subring.center A |
    ∃ v : RazmyslovVar n → A, FreeAlgebra.lift ℤ v (razmyslovCentralPoly ℤ n) = z.1}

/-- Definitional expansion of `razmyslovCenterIdeal`. -/
theorem razmyslovCenterIdeal_def (A : Type*) [Ring A] (n : ℕ) :
    razmyslovCenterIdeal A n = Ideal.span {z : Subring.center A |
      ∃ v : RazmyslovVar n → A, FreeAlgebra.lift ℤ v (razmyslovCentralPoly ℤ n) = z.1} := by
  unfold razmyslovCenterIdeal; rfl

/-- The underlying additive subgroup of `razmyslovCenterIdeal A n` is generated by the central
evaluations of `razmyslovCentralPoly ℤ n` on `A`. -/
theorem razmyslovCenterIdeal_toAddSubgroup_eq_closure (A : Type*) [Ring A] (n : ℕ) :
    (razmyslovCenterIdeal A n).toAddSubgroup = AddSubgroup.closure {z : Subring.center A |
      ∃ v : RazmyslovVar n → A, FreeAlgebra.lift ℤ v (razmyslovCentralPoly ℤ n) = z.1} := by
  let S : Set (Subring.center A) := {z : Subring.center A |
    ∃ v : RazmyslovVar n → A, FreeAlgebra.lift ℤ v (razmyslovCentralPoly ℤ n) = z.1}
  have hmul : ∀ (c : Subring.center A) {z : Subring.center A}, z ∈ S → c * z ∈ S := by
    rintro c z ⟨v, hv⟩; refine ⟨Option.elim' (c.1 * v none) (v ∘ some), ?_⟩
    rw [razmyslovCentralPoly,
      lift_option_elim_center_mul_of_isLinearIn (isLinearIn_razmyslovTransform _) c.2,
      ← show v = Option.elim' (v none) (v ∘ some) by ext x; cases x <;> rfl,
      ← razmyslovCentralPoly, hv]; rfl
  let I : Ideal (Subring.center A) :=
    { carrier := (AddSubgroup.closure S : Set (Subring.center A))
      add_mem' := AddSubgroup.add_mem _, zero_mem' := AddSubgroup.zero_mem _
      smul_mem' := fun c z hz ↦ by
        change c * z ∈ AddSubgroup.closure S
        induction hz using AddSubgroup.closure_induction with
        | mem _ hx => exact AddSubgroup.subset_closure (hmul c hx)
        | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
        | add _ _ _ _ ihx ihy => rw [mul_add]; exact AddSubgroup.add_mem _ ihx ihy
        | neg _ _ ihx => rw [mul_neg]; exact AddSubgroup.neg_mem _ ihx }
  have hle1 : razmyslovCenterIdeal A n ≤ I :=
    Ideal.span_le.mpr fun _ hz ↦ AddSubgroup.subset_closure hz
  refine le_antisymm (fun _ hx ↦ hle1 hx) fun _ hx ↦ ?_
  induction hx using AddSubgroup.closure_induction with
  | mem _ h => exact Ideal.subset_span h | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2 | neg _ _ h1 => exact neg_mem h1

/-- **Razmyslov's central polynomial theorem for prime `PI`-rings**. -/
theorem isCentralPoly_razmyslovCentralPoly_of_isPrimeRing (A : Type*) [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] :
    Algebra.IsCentralPoly ℤ A (razmyslovCentralPoly ℤ (Algebra.piDegree A)) := by
  let Q := IsPrimeRing.PosnerQuotient A; let ZQ := Subring.center Q
  let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
  have _ : IsSimpleRing Q := IsPrimeRing.isSimpleRing_posnerQuotient
  obtain ⟨_, _, _, _, hdeg, _⟩ := IsPrimeRing.posner_theorem (A := A)
  have hQ := isCentralPoly_razmyslovCentralPoly_of_isSimpleRing ZQ Q hdeg
  let ιQ : A →+* Q := OreLocalization.numeratorRingHom
  have hlift_Q : ∀ v : RazmyslovVar (Algebra.piDegree A) → Q,
      FreeAlgebra.lift ZQ v (razmyslovCentralPoly ZQ (Algebra.piDegree A)) =
        FreeAlgebra.lift ℤ v (razmyslovCentralPoly ℤ (Algebra.piDegree A)) := fun v ↦ by
    rw [← mapRingHom_razmyslovCentralPoly (Int.castRingHom ZQ)]
    generalize razmyslovCentralPoly ℤ (Algebra.piDegree A) = f
    induction f using FreeAlgebra.induction with
    | grade0 _ => simp | grade1 _ => simp
    | add _ _ iha ihb => simp [map_add, iha, ihb] | mul _ _ iha ihb => simp [map_mul, iha, ihb]
  refine ⟨wordCoeff_one_razmyslovCentralPoly ℤ _, fun v ↦ ?_, fun hsat ↦ ?_⟩
  · rw [Subalgebra.mem_center_iff]; intro a
    apply IsPrimeRing.numeratorRingHom_centerNonZero_injective A
    rw [map_mul, map_mul, ringHom_map_lift_int ιQ v (razmyslovCentralPoly ℤ _), ← hlift_Q (ιQ ∘ v)]
    exact (Subalgebra.mem_center_iff.mp (hQ.2.1 (ιQ ∘ v))) (ιQ a)
  · have hsatQ := satisfiesPoly_of_isMultilinearOn_transfer (B := Q)
      (isMultilinearOn_razmyslovCentralPoly ℤ (Algebra.piDegree A))
      (fun _ ↦ IsPrimeRing.satisfiesPoly_posnerQuotient_of_multilinear) hsat
    exact hQ.2.2 fun v ↦ by rw [hlift_Q v]; exact hsatQ v

/-- For every prime `PI`-ring `A`, `razmyslovCenterIdeal A (Algebra.piDegree A)` is nonzero. -/
theorem razmyslovCenterIdeal_ne_bot_of_isPrimeRing (A : Type*) [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] : razmyslovCenterIdeal A (Algebra.piDegree A) ≠ ⊥ := by
  have hcp := isCentralPoly_razmyslovCentralPoly_of_isPrimeRing A
  have hne : ∃ v : RazmyslovVar (Algebra.piDegree A) → A,
      FreeAlgebra.lift ℤ v (razmyslovCentralPoly ℤ (Algebra.piDegree A)) ≠ 0 := by
    by_contra hall; push Not at hall; exact hcp.2.2 hall
  obtain ⟨v, hv⟩ := hne
  let z : Subring.center A :=
    ⟨_, Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (hcp.2.1 v))⟩
  intro hbot
  have hmem : z ∈ razmyslovCenterIdeal A (Algebra.piDegree A) := Ideal.subset_span ⟨v, rfl⟩
  rw [hbot] at hmem; exact hv (congrArg Subtype.val (Ideal.mem_bot.mp hmem))

/-! ### 5. Concrete Non-Degenerate Examples -/

example : Algebra.IsCentralPoly ℤ (Matrix (Fin 2) (Fin 2) ℤ) (razmyslovCentralPoly ℤ 2) :=
  isCentralPoly_razmyslovCentralPoly_matrix ℤ (by omega)

example :
    Algebra.IsCentralPoly (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))
      (razmyslovCentralPoly (ZMod 2) 2) :=
  isCentralPoly_razmyslovCentralPoly_matrix (ZMod 2) (by omega)

example : Algebra.SatisfiesPoly ℤ (Matrix (Fin 1) (Fin 1) ℤ) (razmyslovCentralPoly ℤ 2) :=
  satisfiesPoly_razmyslovCentralPoly_matrix_of_lt ℤ (by omega)

end PaperLib.RingTheory.PolynomialIdentity
