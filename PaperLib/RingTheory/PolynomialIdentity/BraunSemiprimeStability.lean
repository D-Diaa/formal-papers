/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.PolynomialIdentity.MinimalDegree
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.RingTheory.PolynomialIdentity.ArtinProcesi
import PaperLib.RingTheory.PolynomialIdentity.CayleyHamiltonTrace
import PaperLib.RingTheory.PolynomialIdentity.PosnerOrder
import PaperLib.RingTheory.PolynomialIdentity.ShirshovFiniteness
import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Prime-Quotient PI-Degree Bounds and Semiprime Chain Stabilization

This module isolates the two technical pillars of the Braun–Schelter ascending chain condition for
semiprime two-sided ideals in finitely generated polynomial identity (`PI`) algebras over a
commutative Noetherian ring (Schelter 1978, Braun 1984 §4, McConnell–Robson 2001 §13.10):

1. A uniform prime-quotient PI-degree bound `piDegree_prime_quotient_le_of_satisfiesPoly`: if a
   ring `A` satisfies a `ℤ`-polynomial identity with a unit word coefficient of total degree `D`,
   then every prime quotient `A ⧸ P` has `Algebra.piDegree (A ⧸ P) ≤ D`.
2. Chain stabilization `stabilizes_of_piDegree_le`: if a finitely generated `R`-algebra `B` over a
   commutative Noetherian ring `R` has `Algebra.piDegree (B ⧸ P) ≤ n` for every prime two-sided
   ideal `P`, then every monotone sequence of semiprime two-sided ideals of `B` stabilizes, proved
   by strong induction on `n` via diagonal embedding into a product of Posner quotients and a
   product Noetherian trace ring with uniform Razmyslov central conductor.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* W. Schelter, *Non-commutative affine PI rings are catenary*, J. Algebra 51 (1978), 12–18.
  DOI: `10.1016/0021-8693(78)90131-x`.
* A. Braun, *The nilpotency of the radical in a finitely generated PI ring*, J. Algebra 89 (1984),
  375–396, §4. DOI: `10.1016/0021-8693(84)90224-2`.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics, vol. 30, Amer. Math. Soc., Providence, RI, 2001, §13.10.
  DOI: `10.1090/gsm/030`.
-/

public section

open scoped TensorProduct Polynomial

namespace PaperLib.RingTheory.PolynomialIdentity

universe u v

/-! ### 1. Local Helpers -/

section Helpers

private lemma ringHom_lift_int {B C : Type*} [Ring B] [Ring C] (φ : B →+* C) {X : Type*}
    (v : X → B) (f : FreeAlgebra ℤ X) :
    φ (@FreeAlgebra.lift ℤ X _ B _ (Ring.toIntAlgebra B) v f) =
      @FreeAlgebra.lift ℤ X _ C _ (Ring.toIntAlgebra C) (φ ∘ v) f := by
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  let _ : Algebra ℤ C := Ring.toIntAlgebra C
  let φa : B →ₐ[ℤ] C := { φ with commutes' := fun _ ↦ by simp }
  change φa (FreeAlgebra.lift ℤ v f) = FreeAlgebra.lift ℤ (φa ∘ v) f
  exact AlgHom.congr_fun
    (FreeAlgebra.hom_ext (funext fun _ ↦ by simp) :
      φa.comp (FreeAlgebra.lift ℤ v) = FreeAlgebra.lift ℤ (φa ∘ v)) f

private lemma satisfiesPoly_int_of_subalgebra {R₀ B : Type*} [CommRing R₀] [Ring B] [Algebra R₀ B]
    (T : Subalgebra R₀ B) {X : Type*} {f : FreeAlgebra ℤ X}
    (hf : @Algebra.SatisfiesPoly ℤ X B _ _ (Ring.toIntAlgebra B) f) :
    @Algebra.SatisfiesPoly ℤ X T _ _ (Ring.toIntAlgebra T) f := fun v ↦ by
  apply Subtype.val_injective
  rw [ZeroMemClass.coe_zero, ← hf (T.val.toRingHom ∘ v)]
  exact ringHom_lift_int T.val.toRingHom v f

private noncomputable def quotientMkAlgHom (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (P : TwoSidedIdeal A) : A →ₐ[R] A ⧸ P :=
  { TwoSidedIdeal.Quotient.mkRingHom P with
    commutes' := fun r ↦ by
      change TwoSidedIdeal.Quotient.mkRingHom P (algebraMap R A r) = algebraMap R (A ⧸ P) r
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom,
        ← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
      rfl }

private lemma quotientMkAlgHom_surjective (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (P : TwoSidedIdeal A) : Function.Surjective (quotientMkAlgHom R P) := by
  intro y
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective P y
  refine ⟨a, ?_⟩
  change TwoSidedIdeal.Quotient.mkRingHom P a = TwoSidedIdeal.Quotient.mk P a
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom]

private lemma satisfiesPoly_standardPoly_of_piDegree_le {Q : Type*} [Ring Q] [IsPrimeRing Q]
    [Algebra.IsPI ℤ Q] {n : ℕ} (hn : Algebra.piDegree Q ≤ n) :
    @Algebra.SatisfiesPoly ℤ (Fin (2 * n)) Q _ _ (Ring.toIntAlgebra Q)
      (FreeAlgebra.standardPoly ℤ (2 * n)) := by
  rw [FreeAlgebra.standardPoly_eq_multilinearPoly]
  have hmat := satisfiesMatrixMultilinearIdentities_of_isPrimeRing Q
  rw [satisfiesMatrixMultilinearIdentities_def] at hmat
  refine hmat (2 * n) (fun σ ↦ ((Equiv.Perm.sign σ : ℤ))) fun M ↦ ?_
  have hs := PaperLib.Matrix.standardIdentity_eq_zero_of_two_mul_le ℤ
    (by omega : 2 * Algebra.piDegree Q ≤ 2 * n) M
  rw [← FreeAlgebra.lift_standardPoly (R := ℤ), FreeAlgebra.standardPoly_eq_multilinearPoly,
    FreeAlgebra.lift_multilinearPoly] at hs
  rw [FreeAlgebra.lift_multilinearPoly]
  exact hs

private lemma isPI_of_ringEquiv {A B : Type*} [Ring A] [Ring B] [Algebra.IsPI ℤ A]
    (e : A ≃+* B) : @Algebra.IsPI ℤ B _ _ (Ring.toIntAlgebra B) := by
  let _ : Algebra ℤ A := Ring.toIntAlgebra A
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  exact Algebra.IsPI.of_surjective (A := A) (B := B)
    { e.toRingHom with commutes' := fun _ ↦ by simp } e.surjective

end Helpers

/-! ### 2. Product Trace Ring and Semiprime Stabilization at Fixed PI Degree -/

section ProductTraceStabilization

private noncomputable def prodTraceElem (R : Type u) [CommRing R] {B : Type v} [Ring B]
    [Algebra R B] (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v)
    [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [hPI : ∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) (n : ℕ) :
    (Σ k : Fin (2 * n), Fin k → S) × Fin (n ^ 2 + 1) →
      Subalgebra.center R (∀ i, IsPrimeRing.PosnerQuotient (Q i)) := fun ⟨⟨_, f⟩, j⟩ ↦
  ⟨fun i ↦ (@primeLeftCharpolyCoeff (Q i) _ _ (hPI i) j
      (π i (List.ofFn fun r ↦ (f r).1).prod) : IsPrimeRing.PosnerQuotient (Q i)),
    Subalgebra.mem_center_iff.mpr fun q ↦ funext fun i ↦
      Subring.mem_center_iff.mp (@primeLeftCharpolyCoeff (Q i) _ _ (hPI i) j
        (π i (List.ofFn fun r ↦ (f r).1).prod)).2 (q i)⟩

private noncomputable def prodTraceCenter (R : Type u) [CommRing R] {B : Type v} [Ring B]
    [Algebra R B] (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v)
    [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) (n : ℕ) :
    Subalgebra R (Subalgebra.center R (∀ i, IsPrimeRing.PosnerQuotient (Q i))) :=
  Algebra.adjoin R (Set.range (prodTraceElem R S Q π n))

private noncomputable def prodTraceEmbed (R : Type u) [CommRing R] {B : Type v} [Ring B]
    [Algebra R B] {ιIdx : Type*} (Q : ιIdx → Type v) [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) :
    B →ₐ[R] (∀ i, IsPrimeRing.PosnerQuotient (Q i)) where
  toFun b i := OreLocalization.numeratorRingHom (π i b)
  map_one' := funext fun i ↦ by rw [map_one, map_one]; rfl
  map_mul' _ _ := funext fun i ↦ by simp
  map_zero' := funext fun i ↦ by simp
  map_add' _ _ := funext fun i ↦ by simp
  commutes' r := funext fun i ↦ by
    change OreLocalization.numeratorRingHom (π i (algebraMap R B r)) =
      algebraMap R (IsPrimeRing.PosnerQuotient (Q i)) r
    rw [(π i).commutes]
    rfl

private noncomputable def prodTraceRing (R : Type u) [CommRing R] {B : Type v} [Ring B]
    [Algebra R B] (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v)
    [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) (n : ℕ) :
    Subalgebra R (∀ i, IsPrimeRing.PosnerQuotient (Q i)) :=
  Algebra.adjoin R (Set.range ((Subalgebra.center R _).val.comp (prodTraceCenter R S Q π n).val) ∪
    Set.range (prodTraceEmbed R Q π))

private noncomputable instance instCommRingProdTraceCenter (R : Type u) [CommRing R]
    {B : Type v} [Ring B] [Algebra R B] (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v)
    [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) (n : ℕ) :
    CommRing (prodTraceCenter R S Q π n) :=
  { (inferInstance : Ring (prodTraceCenter R S Q π n)) with
    mul_comm := fun x y ↦ Subtype.ext <| Subtype.ext <|
      (Subalgebra.mem_center_iff.mp x.1.2 y.1.1).symm }

private noncomputable instance instAlgebraProdTraceCenterRing (R : Type u) [CommRing R]
    {B : Type v} [Ring B] [Algebra R B] (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v)
    [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) (n : ℕ) :
    Algebra (prodTraceCenter R S Q π n) (prodTraceRing R S Q π n) :=
  let Cval : prodTraceCenter R S Q π n →ₐ[R] (∀ i, IsPrimeRing.PosnerQuotient (Q i)) :=
    (Subalgebra.center R _).val.comp (prodTraceCenter R S Q π n).val
  let ιC : prodTraceCenter R S Q π n →+* prodTraceRing R S Q π n :=
    Cval.toRingHom.codRestrict (prodTraceRing R S Q π n).toSubring
      fun x ↦ Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)
  { smul := fun c b ↦ ιC c * b
    algebraMap := ιC
    commutes' := fun c b ↦ Subtype.ext (Subalgebra.mem_center_iff.mp c.1.2 b.1).symm
    smul_def' := fun _ _ ↦ rfl }

private instance instIsScalarTowerProdTraceCenterRing (R : Type u) [CommRing R]
    {B : Type v} [Ring B] [Algebra R B] (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v)
    [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) (n : ℕ) :
    IsScalarTower R (prodTraceCenter R S Q π n) (prodTraceRing R S Q π n) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl

private lemma isNoetherianRing_prodTraceCenter (R : Type u) [CommRing R] [IsNoetherianRing R]
    {B : Type v} [Ring B] [Algebra R B] (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v)
    [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) (n : ℕ) :
    IsNoetherianRing (prodTraceCenter R S Q π n) := by
  classical
  let C := prodTraceCenter R S Q π n
  let φ := prodTraceElem R S Q π n
  have hfg : (⊤ : Subalgebra R C).FG := by
    let gens : Finset C := Finset.univ.image fun i ↦ ⟨φ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    refine ⟨gens, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hsub : C ≤ Subalgebra.map C.val (Algebra.adjoin R (gens : Set C)) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨φ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩,
        Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
        rfl⟩
    obtain ⟨y, hy, hyx⟩ := hsub x.2
    have hy' : y = x := Subtype.ext hyx
    rwa [← hy']
  have _ : Algebra.FiniteType R C := ⟨hfg⟩
  exact Algebra.FiniteType.isNoetherianRing R C

private lemma prodTrace_satisfiesStd (R : Type u) [CommRing R] {B : Type v} [Ring B] [Algebra R B]
    (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v) [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [hPI : ∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) {n : ℕ}
    (hdeg : ∀ i, Algebra.piDegree (Q i) = n) :
    @Algebra.SatisfiesPoly ℤ (Fin (2 * n)) (prodTraceRing R S Q π n) _ _
      (Ring.toIntAlgebra (prodTraceRing R S Q π n)) (FreeAlgebra.standardPoly ℤ (2 * n)) := by
  have hsatQ : @Algebra.SatisfiesPoly ℤ (Fin (2 * n)) (∀ i, IsPrimeRing.PosnerQuotient (Q i)) _ _
      (Ring.toIntAlgebra (∀ i, IsPrimeRing.PosnerQuotient (Q i)))
      (FreeAlgebra.standardPoly ℤ (2 * n)) := by
    intro v
    funext i
    let _ := hPI i
    have hsatP := satisfiesPoly_standardPoly_of_piDegree_le (hdeg i).le
    have hsatPQ := (satisfiesPoly_posnerQuotient_iff (R := ℤ)
      (FreeAlgebra.standardPoly ℤ (2 * n))).mpr hsatP
    change (Pi.evalRingHom (fun j ↦ IsPrimeRing.PosnerQuotient (Q j)) i)
        (@FreeAlgebra.lift ℤ (Fin (2 * n)) _ (∀ j, IsPrimeRing.PosnerQuotient (Q j)) _
          (Ring.toIntAlgebra _) v (FreeAlgebra.standardPoly ℤ (2 * n))) = 0
    rw [ringHom_lift_int (Pi.evalRingHom (fun j ↦ IsPrimeRing.PosnerQuotient (Q j)) i) v]
    have heq : (OreLocalization.instAlgebra :
        Algebra ℤ (IsPrimeRing.PosnerQuotient (Q i))) = Ring.toIntAlgebra _ :=
      Subsingleton.elim _ _
    rw [← heq]
    exact hsatPQ (fun k ↦ v k i)
  exact satisfiesPoly_int_of_subalgebra (prodTraceRing R S Q π n) hsatQ

private noncomputable def localAltRazmyslovMap (K : Type*) {B : Type*} [CommRing K] [Ring B]
    [Algebra K B] (n : ℕ) (y : Fin (n ^ 2 - 1) → B) (w : AltRazmyslovRestVar n → B) :
    AlternatingMap K B B (Fin (n ^ 2)) where
  toFun x := altRazmyslovEval n x y w
  map_update_add' := @fun _ x i a b ↦ by convert altRazmyslovEval_update_add x i a b y w
  map_update_smul' := @fun _ x i r a ↦ by convert altRazmyslovEval_update_smul x i r a y w
  map_eq_zero_of_eq' x i j hxy hij := altRazmyslovEval_eq_zero_of_eq hij hxy y w

private lemma exists_altRazmyslovEval_ne_zero_of_isPrimeRing (A : Type v) [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] :
    ∃ (x : Fin (Algebra.piDegree A ^ 2) → A) (y : Fin (Algebra.piDegree A ^ 2 - 1) → A)
      (w : AltRazmyslovRestVar (Algebra.piDegree A) → A),
      altRazmyslovEval (Algebra.piDegree A) x y w ≠ 0 := by
  by_contra! hzero
  apply altRazmyslovCenterIdeal_ne_bot_of_isPrimeRing A
  rw [altRazmyslovCenterIdeal_def, eq_bot_iff, Ideal.span_le]
  rintro z ⟨x, y, w, hzw⟩
  exact Ideal.mem_bot.mpr (Subtype.ext (hzw.symm.trans (hzero x y w)))

private lemma primeLeftCharpolyCoeff_eq (A : Type v) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    {k : ℕ} (hk : k ≤ Algebra.piDegree A ^ 2) (a : A) :
    primeLeftCharpolyCoeff A k a =
      (-1) ^ k * (primeLeftCharpoly A a).coeff (Algebra.piDegree A ^ 2 - k) := by
  let Q := IsPrimeRing.PosnerQuotient A
  let K := Subring.center Q
  let ι := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)
  let _ : Field K := IsPrimeRing.isField_center_posnerQuotient.toField
  have _ : IsSimpleRing Q := IsPrimeRing.isSimpleRing_posnerQuotient
  have hpos := IsPrimeRing.posner_theorem (A := A)
  have _ := hpos.1
  have _ := hpos.2.1
  obtain ⟨x, y, w, hne⟩ := exists_altRazmyslovEval_ne_zero_of_isPrimeRing A
  have hneQ : ι (altRazmyslovEval (Algebra.piDegree A) x y w) ≠ 0 := fun h0 ↦
    hne (IsPrimeRing.numeratorRingHom_centerNonZero_injective A (h0.trans (map_zero ι).symm))
  have h1 := altRazmyslovZubrilinLeft_primeRing a x y w k
  have h2 := alternatingZubrilin_eq_coeff_charpoly_smul
    (Module.finBasisOfFinrankEq K Q hpos.2.2.2.2.2)
    (localAltRazmyslovMap K (Algebra.piDegree A) (ι ∘ y) (ι ∘ w))
    (LinearMap.mulLeft K (ι a)) (ι ∘ x) hk
  have hlhs : ι (altRazmyslovZubrilinLeft (Algebra.piDegree A) a x y w k) =
      alternatingZubrilin (localAltRazmyslovMap K (Algebra.piDegree A) (ι ∘ y) (ι ∘ w))
        (LinearMap.mulLeft K (ι a)) (ι ∘ x) k := by
    rw [map_altRazmyslovZubrilinLeft, altRazmyslovZubrilinLeft_def, alternatingZubrilin_def]
    rfl
  have hrhs : localAltRazmyslovMap K (Algebra.piDegree A) (ι ∘ y) (ι ∘ w) (ι ∘ x) =
      ι (altRazmyslovEval (Algebra.piDegree A) x y w) :=
    (map_altRazmyslovEval ι (Algebra.piDegree A) x y w).symm
  rw [← hlhs, h1, hrhs, ← primeLeftCharpoly_eq_charpoly_mulLeft A a] at h2
  exact smul_left_injective K hneQ h2

private lemma primeLeftCharpoly_coeff_eq_signed_coeff (A : Type v) [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (u : A) {j : ℕ} (hj : j < Algebra.piDegree A ^ 2) :
    (primeLeftCharpoly A u).coeff j =
      ((-1 : ℤ) ^ (Algebra.piDegree A ^ 2 - j) : ℤ) •
        primeLeftCharpolyCoeff A (Algebra.piDegree A ^ 2 - j) u := by
  have hk : Algebra.piDegree A ^ 2 - j ≤ Algebra.piDegree A ^ 2 := Nat.sub_le _ _
  rw [primeLeftCharpolyCoeff_eq A hk u, Nat.sub_sub_self (le_of_lt hj), zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← mul_pow]
  simp

private lemma prodTrace_word_isIntegral (R : Type u) [CommRing R] {B : Type v} [Ring B]
    [Algebra R B] (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v) [∀ i, Ring (Q i)]
    [∀ i, IsPrimeRing (Q i)]
    [hPI : ∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) {n : ℕ}
    (hdeg : ∀ i, Algebra.piDegree (Q i) = n)
    (eS : Fin S.card ≃ S) (w : List (Fin S.card)) (hw : w.length < 2 * n) :
    IsIntegral (prodTraceCenter R S Q π n)
      (⟨prodTraceEmbed R Q π (w.map fun i ↦ (eS i).1).prod,
        Algebra.subset_adjoin (Or.inr ⟨(w.map fun i ↦ (eS i).1).prod, rfl⟩)⟩ :
        prodTraceRing R S Q π n) := by
  classical
  let C := prodTraceCenter R S Q π n
  let T := prodTraceRing R S Q π n
  let uB : B := (w.map fun i ↦ (eS i).1).prod
  let f_w : Fin w.length → S := fun i ↦ eS (w.get ⟨i.1, i.2⟩)
  have hf_w : (List.ofFn fun i ↦ (f_w i).1).prod = uB := by
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [f_w]
  let cCoeff : ℕ → C := fun j ↦
    if hj : j < n ^ 2 then
      (-1 : ℤ) ^ (n ^ 2 - j) •
        ⟨prodTraceElem R S Q π n (⟨⟨w.length, hw⟩, f_w⟩, ⟨n ^ 2 - j, by omega⟩),
          Algebra.subset_adjoin ⟨(⟨⟨w.length, hw⟩, f_w⟩, ⟨n ^ 2 - j, by omega⟩), rfl⟩⟩
    else 0
  let p : C[X] := Polynomial.X ^ n ^ 2 + ∑ j ∈ Finset.range (n ^ 2), Polynomial.C (cCoeff j) *
    Polynomial.X ^ j
  refine ⟨p, ?_, ?_⟩
  · have hp_deg : (∑ j ∈ Finset.range (n ^ 2), Polynomial.C (cCoeff j) * Polynomial.X ^ j).degree <
        ((n ^ 2 : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe (n ^ 2))).mpr fun j hj ↦
        (Polynomial.degree_C_mul_X_pow_le j (cCoeff j)).trans_lt
          (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
    exact Polynomial.monic_X_pow_add hp_deg
  · apply Subtype.val_injective
    funext i
    let _ := hPI i
    have hdegi : Algebra.piDegree (Q i) = n := hdeg i
    let evalP : C →+* Subring.center (IsPrimeRing.PosnerQuotient (Q i)) :=
      { toFun := fun z ↦ ⟨z.1.1 i, Subring.mem_center_iff.mpr fun q ↦ by
          have h := congrFun (Subalgebra.mem_center_iff.mp z.1.2 (fun j ↦
            if h' : j = i then h' ▸ q else 0)) i
          simpa using h⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl }
    have hmap : p.map evalP = primeLeftCharpoly (Q i) (π i uB) := by
      refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun m ↦ ?_)
      change (p.map evalP).coeff m = (primeLeftCharpoly (Q i) (π i uB)).coeff m
      rw [Polynomial.coeff_map]
      rcases lt_trichotomy m (n ^ 2) with hm | rfl | hm
      · have hne : m ≠ n ^ 2 := ne_of_lt hm
        have hpm : (∑ j ∈ Finset.range (n ^ 2),
            Polynomial.C (cCoeff j) * Polynomial.X ^ j).coeff m = cCoeff m := by
          rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single m]
          · simp
          · intro j _ hjm; simp [hjm.symm]
          · intro hm'; exact absurd (Finset.mem_range.mpr hm) hm'
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, hne, ↓reduceIte, zero_add, hpm]
        have hco := primeLeftCharpoly_coeff_eq_signed_coeff (Q i) (π i uB) (j := m) (hdegi ▸ hm)
        rw [hco]
        apply Subtype.ext
        dsimp only [cCoeff]
        split_ifs with h
        · change ((((-1 : ℤ) ^ (n ^ 2 - m) •
              (prodTraceElem R S Q π n (⟨⟨w.length, hw⟩, f_w⟩, ⟨n ^ 2 - m, by omega⟩)).1) :
                ∀ j, IsPrimeRing.PosnerQuotient (Q j)) i) = _
          rw [Pi.smul_apply]
          simp only [prodTraceElem, hf_w, hdegi, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
            Int.cast_one]
          rfl
        · exact absurd hm h
      · have hmon := monic_primeLeftCharpoly (Q i) (π i uB)
        have hnd : (primeLeftCharpoly (Q i) (π i uB)).natDegree = n ^ 2 := by
          rw [natDegree_primeLeftCharpoly, hdegi]
        have htop : (primeLeftCharpoly (Q i) (π i uB)).coeff (n ^ 2) = 1 := by
          rw [← hnd]; exact hmon.leadingCoeff
        have h0 : (∑ x ∈ Finset.range (n ^ 2),
            (Polynomial.C (cCoeff x) * Polynomial.X ^ x)).coeff (n ^ 2) = 0 := by
          rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
          intro j hj; simp [ne_of_gt (Finset.mem_range.mp hj)]
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte, h0, add_zero,
          map_one]
        exact htop.symm
      · have hne : m ≠ n ^ 2 := ne_of_gt hm
        have hnd : (primeLeftCharpoly (Q i) (π i uB)).natDegree = n ^ 2 := by
          rw [natDegree_primeLeftCharpoly, hdegi]
        have hzero : (primeLeftCharpoly (Q i) (π i uB)).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hnd ▸ hm)
        have h0 : (∑ j ∈ Finset.range (n ^ 2),
            (Polynomial.C (cCoeff j) * Polynomial.X ^ j)).coeff m = 0 := by
          rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
          intro j hj; simp [ne_of_gt ((Finset.mem_range.mp hj).trans hm)]
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, hne, ↓reduceIte, zero_add, h0,
          map_zero]
        exact hzero.symm
    let evalT : T →+* IsPrimeRing.PosnerQuotient (Q i) :=
      { toFun := fun b ↦ b.1 i
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have h1 : evalT (Polynomial.eval₂ (algebraMap C T)
          ⟨prodTraceEmbed R Q π uB, Algebra.subset_adjoin (Or.inr ⟨uB, rfl⟩)⟩ p) =
        Polynomial.eval₂ (evalT.comp (algebraMap C T))
          (evalT ⟨prodTraceEmbed R Q π uB, Algebra.subset_adjoin (Or.inr ⟨uB, rfl⟩)⟩) p :=
      Polynomial.hom_eval₂ p (algebraMap C T) evalT _
    have h2 : evalT.comp (algebraMap C T) =
        (algebraMap (Subring.center (IsPrimeRing.PosnerQuotient (Q i)))
          (IsPrimeRing.PosnerQuotient (Q i))).comp evalP :=
      RingHom.ext fun _ ↦ rfl
    change evalT (Polynomial.eval₂ (algebraMap C T) _ p) = 0
    rw [h1, h2, ← Polynomial.eval₂_map evalP]
    have hae : Polynomial.eval₂
          (algebraMap (Subring.center (IsPrimeRing.PosnerQuotient (Q i)))
            (IsPrimeRing.PosnerQuotient (Q i)))
          (evalT ⟨prodTraceEmbed R Q π uB, Algebra.subset_adjoin (Or.inr ⟨uB, rfl⟩)⟩)
          (p.map evalP) =
        Polynomial.aeval (OreLocalization.numeratorRingHom (π i uB)) (p.map evalP) := rfl
    rw [hae, hmap]
    exact aeval_primeLeftCharpoly (Q i) (π i uB)

private lemma moduleFinite_prodTraceRing (R : Type u) [CommRing R]
    {B : Type v} [Ring B] [Algebra R B] (S : Finset B) (hS : Algebra.adjoin R (S : Set B) = ⊤)
    {ιIdx : Type*} (Q : ιIdx → Type v) [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ i, Algebra.piDegree (Q i) = n) :
    Module.Finite (prodTraceCenter R S Q π n) (prodTraceRing R S Q π n) := by
  classical
  let C := prodTraceCenter R S Q π n
  let T := prodTraceRing R S Q π n
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let g : Fin S.card → T := fun i ↦
    ⟨prodTraceEmbed R Q π (eS i).1, Algebra.subset_adjoin (Or.inr ⟨(eS i).1, rfl⟩)⟩
  have hg : Algebra.adjoin C (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨b, hb⟩ _
    let ιT : B →ₐ[R] T :=
      { (prodTraceEmbed R Q π).toRingHom.codRestrict T.toSubring
          (fun x ↦ Algebra.subset_adjoin (Or.inr ⟨x, rfl⟩)) with
        commutes' := fun r ↦ Subtype.ext ((prodTraceEmbed R Q π).commutes r) }
    have hB_mem : ∀ a : B, ιT a ∈ Algebra.adjoin C (Set.range g) := fun a ↦ by
      have ha : a ∈ Algebra.adjoin R (S : Set B) := hS ▸ Algebra.mem_top
      refine Algebra.adjoin_induction
        (p := fun x _ ↦ ιT x ∈ Algebra.adjoin C (Set.range g))
        (fun s hs ↦ Algebra.subset_adjoin ⟨eS.symm ⟨s, hs⟩, Subtype.ext <| by
          change prodTraceEmbed R Q π (eS (eS.symm ⟨s, hs⟩)).1 = prodTraceEmbed R Q π s
          rw [Equiv.apply_symm_apply]⟩)
        (fun r ↦ by
          have h1 : ιT (algebraMap R B r) = algebraMap C T (algebraMap R C r) :=
            Subtype.ext ((prodTraceEmbed R Q π).commutes r)
          rw [h1]; exact Subalgebra.algebraMap_mem _ _)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Subalgebra.add_mem _ hx hy)
        (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ hx hy) ha
    have hT_le : T ≤ Subalgebra.map T.val ((Algebra.adjoin C (Set.range g)).restrictScalars R) := by
      refine Algebra.adjoin_le ?_
      rintro q (⟨c, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨algebraMap C T c, Subalgebra.algebraMap_mem (Algebra.adjoin C (Set.range g)) _, rfl⟩
      · exact ⟨ιT a, hB_mem a, rfl⟩
    obtain ⟨y, hy, hyb⟩ := hT_le hb
    have hy' : (⟨b, hb⟩ : T) = y := Subtype.ext hyb.symm
    exact hy' ▸ hy
  refine moduleFinite_of_satisfiesPoly_int_multilinear_of_isIntegral_words g hg
    (by omega : 1 ≤ 2 * n) (fun σ ↦ ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) (by simp)
    (by
      have hstd := prodTrace_satisfiesStd R S Q π hdeg
      rwa [FreeAlgebra.standardPoly_eq_multilinearPoly] at hstd) ?_
  intro w _ hw2
  let uB : B := (w.map fun i ↦ (eS i).1).prod
  have huT : (w.map g).prod = ⟨prodTraceEmbed R Q π uB,
      Algebra.subset_adjoin (Or.inr ⟨uB, rfl⟩)⟩ := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_list_prod, List.map_map]
    change (w.map (⇑(prodTraceEmbed R Q π) ∘ fun i ↦ (eS i).1)).prod =
      prodTraceEmbed R Q π uB
    rw [← List.map_map, map_list_prod]
  rw [huT]
  exact prodTrace_word_isIntegral R S Q π hdeg eS w (by simpa using hw2)

private lemma isNoetherianRing_prodTraceRing (R : Type u) [CommRing R] [IsNoetherianRing R]
    {B : Type v} [Ring B] [Algebra R B] (S : Finset B) (hS : Algebra.adjoin R (S : Set B) = ⊤)
    {ιIdx : Type*} (Q : ιIdx → Type v) [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ i, Algebra.piDegree (Q i) = n) :
    IsNoetherianRing (prodTraceRing R S Q π n) := by
  have _ := isNoetherianRing_prodTraceCenter R S Q π n
  have _ := moduleFinite_prodTraceRing R S hS Q π hn hdeg
  exact isNoetherianRing_iff.mpr (isNoetherian_of_tower (prodTraceCenter R S Q π n) inferInstance)

private lemma prodTrace_conductor (R : Type u) [CommRing R] {B : Type v} [Ring B] [Algebra R B]
    (S : Finset B) {ιIdx : Type*} (Q : ιIdx → Type v) [∀ i, Ring (Q i)] [∀ i, IsPrimeRing (Q i)]
    [hPI : ∀ i, @Algebra.IsPI ℤ (Q i) _ _ (Ring.toIntAlgebra (Q i))]
    [∀ i, Algebra R (Q i)] (π : ∀ i, B →ₐ[R] Q i) {n : ℕ}
    (hdeg : ∀ i, Algebra.piDegree (Q i) = n)
    (hCent : ∀ x y w, altRazmyslovEval n x y w ∈ Subring.center B) :
    let ι := prodTraceEmbed R Q π
    let JC : Ideal (Subring.center B) :=
      Ideal.span {z : Subring.center B | ∃ x y w, altRazmyslovEval n x y w = z.1}
    let I_J : AddSubgroup B :=
      AddSubgroup.closure {y : B | ∃ (d : Subring.center B) (r : B), d ∈ JC ∧ d.1 * r = y}
    ∀ b ∈ prodTraceRing R S Q π n,
      (∀ y ∈ I_J, ∃ y' ∈ I_J, ι y * b = ι y') ∧
      (∀ y ∈ I_J, ∃ y' ∈ I_J, b * ι y = ι y') := by
  dsimp only
  let ι := prodTraceEmbed R Q π
  let JC : Ideal (Subring.center B) :=
    Ideal.span {z : Subring.center B | ∃ x y w, altRazmyslovEval n x y w = z.1}
  let I_J : AddSubgroup B :=
    AddSubgroup.closure {y : B | ∃ (d : Subring.center B) (r : B), d ∈ JC ∧ d.1 * r = y}
  have hIJ_mul_right : ∀ y ∈ I_J, ∀ a : B, y * a ∈ I_J := fun y hy a ↦ by
    refine AddSubgroup.closure_induction (p := fun z _ ↦ z * a ∈ I_J) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨d, r, hd, rfl⟩
      exact AddSubgroup.subset_closure ⟨d, r * a, hd, by rw [mul_assoc]⟩
    · simp [I_J.zero_mem]
    · intro _ _ _ _ h1 h2; rw [add_mul]; exact I_J.add_mem h1 h2
    · intro _ _ h1; rw [neg_mul]; exact I_J.neg_mem h1
  have hJC_mul_gen : ∀ (d : Subring.center B) (hd : d ∈ JC) (u : B) (j : ℕ),
      ∃ d' ∈ JC, ι d.1 * (fun i ↦
        let _ := hPI i
        (@primeLeftCharpolyCoeff (Q i) _ _ (hPI i) j (π i u) :
          IsPrimeRing.PosnerQuotient (Q i))) = ι d'.1 := by
    intro d hd u j
    refine Submodule.span_induction
      (p := fun z _ ↦ ∃ d' ∈ JC, ι z.1 * (fun i ↦
        let _ := hPI i
        (@primeLeftCharpolyCoeff (Q i) _ _ (hPI i) j (π i u) :
          IsPrimeRing.PosnerQuotient (Q i))) = ι d'.1)
      ?_ ?_ ?_ ?_ hd
    · rintro z ⟨x, y, w, hzw⟩
      let d' : Subring.center B :=
        ⟨altRazmyslovZubrilinLeft n u x y w j, by
          rw [altRazmyslovZubrilinLeft_def]
          exact Subring.sum_mem _ fun _ _ ↦ hCent _ y w⟩
      have hd' : d' ∈ JC := by
        have hsum : d' = ∑ J ∈ (Finset.univ : Finset (Fin (n ^ 2))).powersetCard j,
            (⟨altRazmyslovEval n (fun i ↦ if i ∈ J then u * x i else x i) y w,
              hCent _ y w⟩ : Subring.center B) :=
          Subtype.ext (by simp [d', altRazmyslovZubrilinLeft_def])
        rw [hsum]
        exact Ideal.sum_mem _ fun _ _ ↦ Ideal.subset_span ⟨_, y, w, rfl⟩
      refine ⟨d', hd', funext fun i ↦ ?_⟩
      let _ := hPI i
      have hdegi : Algebra.piDegree (Q i) = n := hdeg i
      let castRest : AltRazmyslovRestVar (Algebra.piDegree (Q i)) → AltRazmyslovRestVar n :=
        match Algebra.piDegree (Q i), hdegi with
        | _, rfl => id
      have htrace := altRazmyslovZubrilinLeft_primeRing (π i u)
        (fun k ↦ π i (x (Fin.cast (by rw [hdegi]) k)))
        (fun k ↦ π i (y (Fin.cast (by rw [hdegi]) k)))
        (fun k ↦ π i (w (castRest k))) j
      have hcomm := (Subring.mem_center_iff.mp (@primeLeftCharpolyCoeff (Q i) _ _ (hPI i) j
        (π i u)).2 (ι z.1 i)).symm
      change ι z.1 i * (@primeLeftCharpolyCoeff (Q i) _ _ (hPI i) j (π i u) :
          IsPrimeRing.PosnerQuotient (Q i)) = ι d'.1 i
      rw [← hcomm, ← hzw]
      have hl : π i (altRazmyslovZubrilinLeft n u x y w j) =
          altRazmyslovZubrilinLeft (Algebra.piDegree (Q i)) (π i u)
            (fun k ↦ π i (x (Fin.cast (by rw [hdegi]) k)))
            (fun k ↦ π i (y (Fin.cast (by rw [hdegi]) k)))
            (fun k ↦ π i (w (castRest k))) j := by
        cases hdegi
        exact map_altRazmyslovZubrilinLeft (π i).toRingHom _ _ _ _ _ _
      have hr : π i (altRazmyslovEval n x y w) =
          altRazmyslovEval (Algebra.piDegree (Q i))
            (fun k ↦ π i (x (Fin.cast (by rw [hdegi]) k)))
            (fun k ↦ π i (y (Fin.cast (by rw [hdegi]) k)))
            (fun k ↦ π i (w (castRest k))) := by
        cases hdegi
        exact map_altRazmyslovEval (π i).toRingHom _ _ _ _
      change (@primeLeftCharpolyCoeff (Q i) _ _ (hPI i) j (π i u) :
          IsPrimeRing.PosnerQuotient (Q i)) *
          OreLocalization.numeratorRingHom (π i (altRazmyslovEval n x y w)) =
        OreLocalization.numeratorRingHom (π i (altRazmyslovZubrilinLeft n u x y w j))
      rw [hl, hr, htrace, Algebra.smul_def]
      rfl
    · exact ⟨0, Ideal.zero_mem _, by simp⟩
    · rintro _ _ _ _ ⟨c₁, hc₁, e₁⟩ ⟨c₂, hc₂, e₂⟩
      exact ⟨c₁ + c₂, Ideal.add_mem _ hc₁ hc₂,
        by simp only [Subring.coe_add, map_add, add_mul, e₁, e₂]⟩
    · rintro r c _ ⟨c', hc', e⟩
      exact ⟨r * c', Ideal.mul_mem_left _ r hc', by
        simp only [smul_eq_mul, Subring.coe_mul, map_mul, mul_assoc, e]⟩
  let Qprod := ∀ i, IsPrimeRing.PosnerQuotient (Q i)
  let M_alg : Subalgebra R Qprod :=
    { carrier := {q | ∀ y ∈ I_J, ∃ y' ∈ I_J, ι y * q = ι y'}
      one_mem' := fun y hy ↦ ⟨y, hy, mul_one _⟩
      zero_mem' := fun _ _ ↦ ⟨0, I_J.zero_mem, by simp⟩
      add_mem' := fun {q₁ q₂} h₁ h₂ y hy ↦ by
        obtain ⟨y₁, hy₁, e₁⟩ := h₁ y hy; obtain ⟨y₂, hy₂, e₂⟩ := h₂ y hy
        exact ⟨y₁ + y₂, I_J.add_mem hy₁ hy₂, by rw [mul_add, e₁, e₂, map_add]⟩
      mul_mem' := fun {q₁ q₂} h₁ h₂ y hy ↦ by
        obtain ⟨y₁, hy₁, e₁⟩ := h₁ y hy; obtain ⟨y₂, hy₂, e₂⟩ := h₂ y₁ hy₁
        exact ⟨y₂, hy₂, by rw [← mul_assoc, e₁, e₂]⟩
      algebraMap_mem' := fun r y hy ↦ by
        refine AddSubgroup.closure_induction
          (p := fun z _ ↦ ∃ z' ∈ I_J, ι z * algebraMap R Qprod r = ι z') ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨d, r', hd, rfl⟩
          refine ⟨d.1 * (r • r'), AddSubgroup.subset_closure ⟨d, r • r', hd, by
            rw [Algebra.smul_def]⟩, ?_⟩
          have h1 : ι (d.1 * (r • r')) = ι d.1 * (algebraMap R Qprod r * ι r') := by
            rw [Algebra.smul_def, map_mul, map_mul, ι.commutes]
          rw [h1, map_mul, mul_assoc (ι d.1), Algebra.commutes r (ι r'), ← mul_assoc]
        · exact ⟨0, I_J.zero_mem, by simp⟩
        · rintro _ _ _ _ ⟨z₁, hz₁, e₁⟩ ⟨z₂, hz₂, e₂⟩
          exact ⟨z₁ + z₂, I_J.add_mem hz₁ hz₂, by rw [map_add, add_mul, e₁, e₂, map_add]⟩
        · rintro _ _ ⟨z₁, hz₁, e₁⟩
          exact ⟨-z₁, I_J.neg_mem hz₁, by rw [map_neg, neg_mul, e₁, map_neg]⟩ }
  have hC_le_M : Set.range ((Subalgebra.center R Qprod).val.comp
      (prodTraceCenter R S Q π n).val) ⊆ M_alg := by
    rintro q ⟨c, rfl⟩
    have hsub : prodTraceCenter R S Q π n ≤
        { carrier := {w : Subalgebra.center R Qprod | w.1 ∈ M_alg}
          one_mem' := M_alg.one_mem
          zero_mem' := M_alg.zero_mem
          add_mem' := fun hx hy ↦ M_alg.add_mem hx hy
          mul_mem' := fun hx hy ↦ M_alg.mul_mem hx hy
          algebraMap_mem' := fun r ↦ M_alg.algebraMap_mem r } := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨⟨k, f⟩, j⟩, rfl⟩ y hy
      refine AddSubgroup.closure_induction
        (p := fun z _ ↦ ∃ z' ∈ I_J, ι z * (prodTraceElem R S Q π n ⟨⟨k, f⟩, j⟩).1 = ι z')
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨d, r, hd, rfl⟩
        obtain ⟨d', hd', hd'eq⟩ := hJC_mul_gen d hd (List.ofFn fun r ↦ (f r).1).prod j
        refine ⟨d'.1 * r, AddSubgroup.subset_closure ⟨d', r, hd', rfl⟩, ?_⟩
        have hcomm : (prodTraceElem R S Q π n ⟨⟨k, f⟩, j⟩).1 * ι r =
            ι r * (prodTraceElem R S Q π n ⟨⟨k, f⟩, j⟩).1 :=
          (Subalgebra.mem_center_iff.mp (prodTraceElem R S Q π n ⟨⟨k, f⟩, j⟩).2 (ι r)).symm
        rw [map_mul, mul_assoc, ← hcomm, ← mul_assoc]
        exact (congrArg (· * ι r) hd'eq).trans (map_mul ι d'.1 r).symm
      · exact ⟨0, I_J.zero_mem, by simp⟩
      · rintro _ _ _ _ ⟨z₁, hz₁, e₁⟩ ⟨z₂, hz₂, e₂⟩
        exact ⟨z₁ + z₂, I_J.add_mem hz₁ hz₂, by rw [map_add, add_mul, e₁, e₂, map_add]⟩
      · rintro _ _ ⟨z₁, hz₁, e₁⟩
        exact ⟨-z₁, I_J.neg_mem hz₁, by rw [map_neg, neg_mul, e₁, map_neg]⟩
    exact hsub c.2
  have hT_le_M : prodTraceRing R S Q π n ≤ M_alg := by
    refine Algebra.adjoin_le ?_
    rintro q (hq | ⟨a, rfl⟩)
    · exact hC_le_M hq
    · intro y hy; exact ⟨y * a, hIJ_mul_right y hy a, by rw [map_mul]⟩
  intro b hb
  refine ⟨hT_le_M hb, fun y hy ↦ ?_⟩
  refine AddSubgroup.closure_induction
    (p := fun z _ ↦ ∃ z' ∈ I_J, b * ι z = ι z') ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨d, r, hd, rfl⟩
    have hcomm : b * ι d.1 = ι d.1 * b := by
      refine Algebra.adjoin_induction (R := R) (A := Qprod)
        (p := fun q _ ↦ q * ι d.1 = ι d.1 * q)
        (fun q hq ↦ ?_)
        (fun s ↦ by
          change algebraMap R Qprod s * ι d.1 = ι d.1 * algebraMap R Qprod s
          exact Algebra.commutes s (ι d.1))
        (fun _ _ _ _ h1 h2 ↦ by simp only [add_mul, mul_add, h1, h2])
        (fun _ _ _ _ h1 h2 ↦ by rw [mul_assoc _ _ (ι d.1), h2, ← mul_assoc, h1, mul_assoc]) hb
      rcases hq with ⟨c, rfl⟩ | ⟨a, rfl⟩
      · exact (Subalgebra.mem_center_iff.mp c.1.2 (ι d.1)).symm
      · rw [← map_mul, ← map_mul, (Subring.mem_center_iff.mp d.2 a).symm]
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := hT_le_M hb d.1
      (AddSubgroup.subset_closure ⟨d, 1, hd, mul_one _⟩)
    refine ⟨y₁ * r, hIJ_mul_right y₁ hy₁ r, ?_⟩
    rw [map_mul, ← mul_assoc, hcomm, hy₁_eq, map_mul]
  · exact ⟨0, I_J.zero_mem, by simp⟩
  · rintro _ _ _ _ ⟨z₁, hz₁, e₁⟩ ⟨z₂, hz₂, e₂⟩
    exact ⟨z₁ + z₂, I_J.add_mem hz₁ hz₂, by rw [map_add, mul_add, e₁, e₂, map_add]⟩
  · rintro _ _ ⟨z₁, hz₁, e₁⟩
    exact ⟨-z₁, I_J.neg_mem hz₁, by rw [map_neg, mul_neg, e₁, map_neg]⟩

private lemma stabilizes_of_isInf_primes_piDegree_eq (R : Type u) (B : Type v) [CommRing R]
    [IsNoetherianRing R] [Ring B] [Algebra R B] [Algebra.FiniteType R B]
    {n : ℕ} (hn : 1 ≤ n) (h : ℕ → TwoSidedIdeal B) (hh_mono : Monotone h)
    (hh_inf : ∀ k : ℕ, ∃ ps : Set (TwoSidedIdeal B),
      (∀ P ∈ ps, ∃ hP : P.IsPrime,
        let _ := @TwoSidedIdeal.Quotient.instIsPrimeRing B _ P hP
        ∃ _ : @Algebra.IsPI ℤ (B ⧸ P) _ _ (Ring.toIntAlgebra (B ⧸ P)),
          Algebra.piDegree (B ⧸ P) = n) ∧
      h k = sInf ps) :
    ∃ N : ℕ, ∀ m ≥ N, h m = h N := by
  classical
  let B₁ := B ⧸ h 0
  have _ : Algebra.FiniteType R B₁ :=
    Algebra.FiniteType.of_surjective (quotientMkAlgHom R (h 0))
      (quotientMkAlgHom_surjective R (h 0))
  obtain ⟨ps₀, hps₀_mem, hps₀_eq⟩ := hh_inf 0
  let ps₁ : Set (TwoSidedIdeal B₁) :=
    {Q : TwoSidedIdeal B₁ | ∃ hQ : Q.IsPrime,
      let _ := @TwoSidedIdeal.Quotient.instIsPrimeRing B₁ _ Q hQ
      ∃ _ : @Algebra.IsPI ℤ (B₁ ⧸ Q) _ _ (Ring.toIntAlgebra (B₁ ⧸ Q)),
        Algebra.piDegree (B₁ ⧸ Q) = n}
  let Q : ps₁ → Type v := fun P ↦ B₁ ⧸ P.1
  let _ : ∀ P : ps₁, IsPrimeRing (Q P) := fun P ↦
    @TwoSidedIdeal.Quotient.instIsPrimeRing B₁ _ P.1 P.2.1
  let _ : ∀ P : ps₁, @Algebra.IsPI ℤ (Q P) _ _ (Ring.toIntAlgebra (Q P)) := fun P ↦ P.2.2.1
  let π : ∀ P : ps₁, B₁ →ₐ[R] Q P := fun P ↦ quotientMkAlgHom R P.1
  have hbot₁ : (⊥ : TwoSidedIdeal B₁) = sInf ps₁ := by
    refine le_antisymm bot_le fun x hx ↦ ?_
    rw [TwoSidedIdeal.mem_bot]
    obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (h 0) x
    change TwoSidedIdeal.Quotient.mk (h 0) b = 0
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, hps₀_eq, TwoSidedIdeal.mem_sInf]
    intro P hP
    obtain ⟨hP_prime, hP_pi, hP_deg⟩ := hps₀_mem P hP
    have h0P : h 0 ≤ P := hps₀_eq ▸ sInf_le hP
    let Q₀ : TwoSidedIdeal B₁ := P.map (TwoSidedIdeal.Quotient.mk (h 0))
    have eQ : B₁ ⧸ Q₀ ≃+* B ⧸ P := TwoSidedIdeal.quotientQuotientEquivQuotient h0P
    have hQ_prime : Q₀.IsPrime := by
      have _ : P.IsPrime := hP_prime
      exact TwoSidedIdeal.isPrime_iff_isPrimeRing_quotient.mpr
        (RingEquiv.isPrimeRing eQ.symm (TwoSidedIdeal.Quotient.instIsPrimeRing P))
    have hQ_mem : Q₀ ∈ ps₁ := ⟨hQ_prime, @isPI_of_ringEquiv (B ⧸ P) (B₁ ⧸ Q₀) _ _ hP_pi eQ.symm,
      (RingEquiv.piDegree_eq eQ).trans hP_deg⟩
    have hxQ : TwoSidedIdeal.Quotient.mk (h 0) b ∈ Q₀ :=
      (TwoSidedIdeal.mem_sInf (S := ps₁)).mp hx Q₀ hQ_mem
    have hb_comap : b ∈ (P.map (TwoSidedIdeal.Quotient.mk (h 0))).comap
        (TwoSidedIdeal.Quotient.mk (h 0)) :=
      (TwoSidedIdeal.mem_comap (TwoSidedIdeal.Quotient.mk (h 0))).mpr hxQ
    rwa [TwoSidedIdeal.comap_map_eq_self_of_ker_le (TwoSidedIdeal.Quotient.mk (h 0))
      (TwoSidedIdeal.Quotient.mk_surjective (h 0))
      (fun _ hx ↦ h0P (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
        ((TwoSidedIdeal.mem_ker _).mp hx)))] at hb_comap
  let ι := prodTraceEmbed R Q π
  have hι_inj : Function.Injective ι := by
    intro a₁ a₂ ha
    rw [← sub_eq_zero, ← TwoSidedIdeal.mem_bot, hbot₁, TwoSidedIdeal.mem_sInf]
    intro P hP
    let P' : ps₁ := ⟨P, hP⟩
    have h0 : (ι (a₁ - a₂)) P' = 0 := by
      rw [map_sub, Pi.sub_apply, congrFun ha P', sub_self]
    let _ : P.IsPrime := P'.2.1
    have h1 := IsPrimeRing.numeratorRingHom_centerNonZero_injective (B₁ ⧸ P)
      (h0.trans (map_zero _).symm)
    change quotientMkAlgHom R P (a₁ - a₂) = 0 at h1
    change TwoSidedIdeal.Quotient.mkRingHom P (a₁ - a₂) = 0 at h1
    rwa [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at h1
  obtain ⟨S₁, hS₁⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R B₁).FG)
  let T := prodTraceRing R S₁ Q π n
  have _ : IsNoetherianRing T :=
    isNoetherianRing_prodTraceRing R S₁ hS₁ Q π hn (fun P ↦ P.2.2.2)
  have hB₁_center : ∀ x y w, altRazmyslovEval n x y w ∈ Subring.center B₁ := fun x y w ↦ by
    rw [Subring.mem_center_iff]
    intro b
    apply hι_inj
    rw [map_mul, map_mul]
    funext P
    let _ : P.1.IsPrime := P.2.1
    have hsatP := satisfiesMatrixMultilinearIdentities_of_isPrimeRing (Q P)
    rw [P.2.2.2] at hsatP
    have hcP := altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hsatP
      (fun i ↦ π P (x i)) (fun i ↦ π P (y i)) (fun i ↦ π P (w i))
    have hcomm := Subring.mem_center_iff.mp hcP (π P b)
    have hl : (ι b * ι (altRazmyslovEval n x y w)) P =
        OreLocalization.numeratorRingHom (π P b * π P (altRazmyslovEval n x y w)) := by
      simp [ι, prodTraceEmbed, map_mul]
    have hr : (ι (altRazmyslovEval n x y w) * ι b) P =
        OreLocalization.numeratorRingHom
          (π P (altRazmyslovEval n x y w) * π P b) := by
      simp [ι, prodTraceEmbed, map_mul]
    have hmap : π P (altRazmyslovEval n x y w) =
        altRazmyslovEval n (fun i ↦ π P (x i)) (fun i ↦ π P (y i)) (fun i ↦ π P (w i)) :=
      map_altRazmyslovEval (π P).toRingHom n x y w
    rw [hl, hr, hmap, hcomm]
  have hcond := prodTrace_conductor R S₁ Q π (fun P ↦ P.2.2.2) hB₁_center
  dsimp only at hcond
  let JC : Ideal (Subring.center B₁) :=
    Ideal.span {z : Subring.center B₁ | ∃ x y w, altRazmyslovEval n x y w = z.1}
  let I_J : AddSubgroup B₁ :=
    AddSubgroup.closure {y : B₁ | ∃ (d : Subring.center B₁) (r : B₁), d ∈ JC ∧ d.1 * r = y}
  let ιT : B₁ →ₐ[R] T :=
    { ι.toRingHom.codRestrict T.toSubring (fun x ↦ Algebra.subset_adjoin (Or.inr ⟨x, rfl⟩)) with
      commutes' := fun r ↦ Subtype.ext (ι.commutes r) }
  let H : ℕ → TwoSidedIdeal B₁ := fun k ↦ (h k).map (TwoSidedIdeal.Quotient.mk (h 0))
  let J : ℕ → TwoSidedIdeal T := fun k ↦ TwoSidedIdeal.span (ιT '' (H k : Set B₁))
  have hJ_mono : Monotone J := fun _ _ hkl ↦
    TwoSidedIdeal.span_mono (Set.image_mono
      (TwoSidedIdeal.map_mono (f := TwoSidedIdeal.Quotient.mk (h 0)) (hh_mono hkl)))
  have hJ_comap : ∀ k : ℕ, ∀ x : B₁, ιT x ∈ J k → x ∈ H k := by
    intro k x hxJ
    let K : TwoSidedIdeal T := TwoSidedIdeal.mk'
      {z : T | ∀ x₁ ∈ I_J, ∀ x₂ ∈ I_J, ∃ y ∈ H k, ιT x₁ * z * ιT x₂ = ιT y}
      (fun _ _ _ _ ↦ ⟨0, (H k).zero_mem, by simp⟩)
      (fun {a b} ha hb x₁ hx₁ x₂ hx₂ ↦ by
        obtain ⟨y₁, hy₁, e₁⟩ := ha x₁ hx₁ x₂ hx₂
        obtain ⟨y₂, hy₂, e₂⟩ := hb x₁ hx₁ x₂ hx₂
        exact ⟨y₁ + y₂, (H k).add_mem hy₁ hy₂, by rw [mul_add, add_mul, e₁, e₂, map_add]⟩)
      (fun {a} ha x₁ hx₁ x₂ hx₂ ↦ by
        obtain ⟨y, hy, e⟩ := ha x₁ hx₁ x₂ hx₂
        refine ⟨-y, (H k).neg_mem hy, Subtype.ext ?_⟩
        simp only [Subalgebra.coe_mul, Subalgebra.coe_neg, mul_neg, neg_mul, map_neg]
        exact congrArg (fun t : T ↦ -t.1) e)
      (fun {b z} hz x₁ hx₁ x₂ hx₂ ↦ by
        obtain ⟨x₁', hx₁', e₁⟩ := (hcond b.1 b.2).1 x₁ hx₁
        obtain ⟨y, hy, ey⟩ := hz x₁' hx₁' x₂ hx₂
        have e₁' : ιT x₁ * b = ιT x₁' := Subtype.ext e₁
        exact ⟨y, hy, by rw [← mul_assoc, e₁', ey]⟩)
      (fun {z b} hz x₁ hx₁ x₂ hx₂ ↦ by
        obtain ⟨x₂', hx₂', e₂⟩ := (hcond b.1 b.2).2 x₂ hx₂
        obtain ⟨y, hy, ey⟩ := hz x₁ hx₁ x₂' hx₂'
        have e₂' : b * ιT x₂ = ιT x₂' := Subtype.ext e₂
        exact ⟨y, hy, by
          calc ιT x₁ * (z * b) * ιT x₂ = ιT x₁ * z * (b * ιT x₂) := by simp only [mul_assoc]
            _ = ιT y := by rw [e₂', ey]⟩)
    have hJK : J k ≤ K := TwoSidedIdeal.span_le.mpr <| by
      rintro _ ⟨y, hy, rfl⟩ x₁ hx₁ x₂ hx₂
      exact ⟨x₁ * y * x₂, (H k).mul_mem_right _ _ ((H k).mul_mem_left _ _ hy), by simp [map_mul]⟩
    have hxK := hJK hxJ
    obtain ⟨b, hb⟩ := TwoSidedIdeal.Quotient.mk_surjective (h 0) x
    rw [← hb]
    have hcx : ∀ d ∈ JC, d.1 * x * d.1 ∈ H k := fun d hd ↦ by
      obtain ⟨y, hy, ey⟩ := hxK d.1 (AddSubgroup.subset_closure ⟨d, 1, hd, mul_one _⟩)
        d.1 (AddSubgroup.subset_closure ⟨d, 1, hd, mul_one _⟩)
      have ey' : ι (d.1 * x * d.1) = ι y := by simpa [ιT, map_mul] using congrArg Subtype.val ey
      rwa [hι_inj ey']
    obtain ⟨psk, hpsk_mem, hpsk_eq⟩ := hh_inf k
    have hb_hk : b ∈ h k := by
      rw [hpsk_eq, TwoSidedIdeal.mem_sInf]
      intro P hP
      obtain ⟨hP_prime, hP_pi, hP_deg⟩ := hpsk_mem P hP
      have h0P : h 0 ≤ P := (hh_mono (Nat.zero_le k)).trans (hpsk_eq ▸ sInf_le hP)
      let Q₀ : TwoSidedIdeal B₁ := P.map (TwoSidedIdeal.Quotient.mk (h 0))
      have eQ : B₁ ⧸ Q₀ ≃+* B ⧸ P := TwoSidedIdeal.quotientQuotientEquivQuotient h0P
      have hQ_prime : Q₀.IsPrime := by
        have _ : P.IsPrime := hP_prime
        exact TwoSidedIdeal.isPrime_iff_isPrimeRing_quotient.mpr
          (RingEquiv.isPrimeRing eQ.symm (TwoSidedIdeal.Quotient.instIsPrimeRing P))
      have hQ_pi : @Algebra.IsPI ℤ (B₁ ⧸ Q₀) _ _ (Ring.toIntAlgebra (B₁ ⧸ Q₀)) :=
        @isPI_of_ringEquiv (B ⧸ P) (B₁ ⧸ Q₀) _ _ hP_pi eQ.symm
      have hQ_deg : Algebra.piDegree (B₁ ⧸ Q₀) = n := (RingEquiv.piDegree_eq eQ).trans hP_deg
      have hne : by
          let _ := hQ_prime; let _ := TwoSidedIdeal.Quotient.instIsPrimeRing Q₀
          exact altRazmyslovCenterIdeal (B₁ ⧸ Q₀) (Algebra.piDegree (B₁ ⧸ Q₀)) ≠ ⊥ := by
        let _ := hQ_prime; let _ := TwoSidedIdeal.Quotient.instIsPrimeRing Q₀; let _ := hQ_pi
        exact altRazmyslovCenterIdeal_ne_bot_of_isPrimeRing (B₁ ⧸ Q₀)
      have hex_c : ∃ d ∈ JC, d.1 ∉ Q₀ := by
        by_contra! hall; apply hne
        rw [altRazmyslovCenterIdeal_def, eq_bot_iff, Ideal.span_le]
        rintro z ⟨xQ, yQ, wQ, hzw⟩
        choose xf hxf using fun i ↦ TwoSidedIdeal.Quotient.mk_surjective Q₀ (xQ i)
        choose yf hyf using fun i ↦ TwoSidedIdeal.Quotient.mk_surjective Q₀ (yQ i)
        choose wf hwf using fun i ↦ TwoSidedIdeal.Quotient.mk_surjective Q₀ (wQ i)
        let nQ := Algebra.piDegree (B₁ ⧸ Q₀)
        have hwf' : (TwoSidedIdeal.Quotient.mkRingHom Q₀) ∘ wf = wQ := funext fun i ↦ by
          rw [Function.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom, hwf]
        let xf0 : Fin (n ^ 2) → B₁ := fun i ↦ xf (Fin.cast (by rw [hQ_deg]) i)
        let yf0 : Fin (n ^ 2 - 1) → B₁ := fun i ↦ yf (Fin.cast (by rw [hQ_deg]) i)
        let wf0 : AltRazmyslovRestVar n → B₁ :=
          match n, hQ_deg with
          | _, rfl => wf
        let d₀ : Subring.center B₁ := ⟨altRazmyslovEval n xf0 yf0 wf0, hB₁_center _ _ _⟩
        have hz0 : TwoSidedIdeal.Quotient.mkRingHom Q₀ d₀.1 = 0 := by
          rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
          exact hall d₀ (Ideal.subset_span ⟨xf0, yf0, wf0, rfl⟩)
        have hmap_eval : TwoSidedIdeal.Quotient.mkRingHom Q₀ d₀.1 = z.1 := by
          rw [← hzw]
          dsimp only [d₀]
          cases hQ_deg
          change TwoSidedIdeal.Quotient.mkRingHom Q₀ (altRazmyslovEval nQ xf0 yf0 wf) =
            altRazmyslovEval nQ xQ yQ wQ
          rw [map_altRazmyslovEval]
          have hx_eq : TwoSidedIdeal.Quotient.mkRingHom Q₀ ∘ xf0 = xQ :=
            funext fun i ↦ by simp [xf0, TwoSidedIdeal.Quotient.coe_mkRingHom, hxf]
          have hy_eq : TwoSidedIdeal.Quotient.mkRingHom Q₀ ∘ yf0 = yQ :=
            funext fun i ↦ by simp [yf0, TwoSidedIdeal.Quotient.coe_mkRingHom, hyf]
          rw [hx_eq, hy_eq, hwf']
        exact (Submodule.mem_bot _).mpr (Subtype.ext (hmap_eval ▸ hz0))
      obtain ⟨d, hd, hdQ⟩ := hex_c
      have hHKQ : H k ≤ Q₀ := by
        intro z hz
        obtain ⟨c, hc, rfl⟩ := (TwoSidedIdeal.mem_map_iff_of_surjective
          (TwoSidedIdeal.Quotient.mk (h 0))
          (TwoSidedIdeal.Quotient.mk_surjective (h 0))).mp hz
        exact (TwoSidedIdeal.mem_map_iff_of_surjective (TwoSidedIdeal.Quotient.mk (h 0))
          (TwoSidedIdeal.Quotient.mk_surjective (h 0))).mpr ⟨c, (hpsk_eq ▸ sInf_le hP) hc, rfl⟩
      have hdxQ : d.1 * x * d.1 ∈ Q₀ := hHKQ (hcx d hd)
      have hxd : x * d.1 ∈ Q₀ := (hQ_prime.mem_or_mem_of_forall_mul_mul_mem fun r ↦ by
        have heq : d.1 * r * (x * d.1) = r * (d.1 * x * d.1) := by
          rw [← Subring.mem_center_iff.mp d.2 r]; simp only [mul_assoc]
        rw [heq]
        exact Q₀.mul_mem_left r (d.1 * x * d.1) hdxQ).resolve_left hdQ
      have hxQ : x ∈ Q₀ := (hQ_prime.mem_or_mem_of_forall_mul_mul_mem fun r ↦ by
        have heq : x * r * d.1 = x * d.1 * r := by
          rw [mul_assoc x r d.1, Subring.mem_center_iff.mp d.2 r, ← mul_assoc]
        rw [heq]
        exact Q₀.mul_mem_right (x * d.1) r hxd).resolve_right hdQ
      have hbQ₀ : TwoSidedIdeal.Quotient.mk (h 0) b ∈ Q₀ := by rwa [← hb] at hxQ
      have hbP : b ∈ (P.map (TwoSidedIdeal.Quotient.mk (h 0))).comap
          (TwoSidedIdeal.Quotient.mk (h 0)) :=
        (TwoSidedIdeal.mem_comap (TwoSidedIdeal.Quotient.mk (h 0))).mpr hbQ₀
      rwa [TwoSidedIdeal.comap_map_eq_self_of_ker_le (TwoSidedIdeal.Quotient.mk (h 0))
        (TwoSidedIdeal.Quotient.mk_surjective (h 0))
        (fun _ hx ↦ h0P (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp
          ((TwoSidedIdeal.mem_ker _).mp hx)))] at hbP
    exact (TwoSidedIdeal.mem_map_iff_of_surjective (TwoSidedIdeal.Quotient.mk (h 0))
      (TwoSidedIdeal.Quotient.mk_surjective (h 0))).mpr ⟨b, hb_hk, rfl⟩
  have hwf : WellFoundedGT (TwoSidedIdeal T) := by
    rw [wellFoundedGT_iff_monotone_chain_condition]
    intro a
    let ch : ℕ →o Ideal T :=
      ⟨fun k ↦ (a k).asIdeal, fun _ _ hkl y hy ↦
        TwoSidedIdeal.mem_asIdeal.mpr (a.mono hkl (TwoSidedIdeal.mem_asIdeal.mp hy))⟩
    obtain ⟨N, hN⟩ := wellFoundedGT_iff_monotone_chain_condition.mp
      (inferInstance : WellFoundedGT (Ideal T)) ch
    refine ⟨N, fun m hm ↦ TwoSidedIdeal.ext fun y ↦ ?_⟩
    exact eq_iff_iff.mp (congrArg (fun L : Ideal T ↦ y ∈ L) (hN m hm))
  let chJ : ℕ →o TwoSidedIdeal T := ⟨J, hJ_mono⟩
  obtain ⟨N, hN⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hwf chJ
  refine ⟨N, fun m hm ↦ le_antisymm ?_ (hh_mono hm)⟩
  intro b hb
  have hJN : J N = J m := hN m hm
  have hxJ : ιT (TwoSidedIdeal.Quotient.mk (h 0) b) ∈ J N := by
    rw [hJN]
    exact TwoSidedIdeal.subset_span ⟨_, (TwoSidedIdeal.mem_map_iff_of_surjective
      (TwoSidedIdeal.Quotient.mk (h 0))
      (TwoSidedIdeal.Quotient.mk_surjective (h 0))).mpr ⟨b, hb, rfl⟩, rfl⟩
  have hb_comap : b ∈ ((h N).map (TwoSidedIdeal.Quotient.mk (h 0))).comap
      (TwoSidedIdeal.Quotient.mk (h 0)) :=
    (TwoSidedIdeal.mem_comap (TwoSidedIdeal.Quotient.mk (h 0))).mpr (hJ_comap N _ hxJ)
  rwa [TwoSidedIdeal.comap_map_eq_self_of_ker_le (TwoSidedIdeal.Quotient.mk (h 0))
    (TwoSidedIdeal.Quotient.mk_surjective (h 0))
    (fun _ hx ↦ hh_mono (Nat.zero_le N)
      (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp ((TwoSidedIdeal.mem_ker _).mp hx)))] at hb_comap

/-- Stabilization of monotone sequences of semiprime two-sided ideals under a uniform bound on
the PI degrees of prime quotients. -/
theorem stabilizes_of_piDegree_le :
    ∀ (n : ℕ) (R : Type u) (B : Type v) [CommRing R] [IsNoetherianRing R] [Ring B]
      [Algebra R B] [Algebra.FiniteType R B],
      (∀ (P : TwoSidedIdeal B) [P.IsPrime],
        let _ := TwoSidedIdeal.Quotient.instIsPrimeRing P
        ∃ _ : @Algebra.IsPI ℤ (B ⧸ P) _ _ (Ring.toIntAlgebra (B ⧸ P)),
          Algebra.piDegree (B ⧸ P) ≤ n) →
      ∀ (f : ℕ → TwoSidedIdeal B), Monotone f → (∀ k, (f k).IsSemiprime) →
        ∃ N : ℕ, ∀ m ≥ N, f m = f N := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R B _ _ _ _ _ hdeg f hf_mono hf_semi
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, fun m _ ↦ ?_⟩
      have hall_top : ∀ k, f k = ⊤ := fun k ↦ by
        rw [← TwoSidedIdeal.isSemiprime_iff_primeRadical_eq_self.mp (hf_semi k),
          TwoSidedIdeal.primeRadical_def, eq_top_iff, le_sInf_iff]
        intro P ⟨hP, _⟩
        obtain ⟨hpi, hle⟩ := hdeg P
        have hpos := @exists_monic_multilinear_satisfiesPoly_of_isPrimeRing (B ⧸ P) _
          (TwoSidedIdeal.Quotient.instIsPrimeRing P) hpi
        omega
      rw [hall_top m, hall_top 0]
    · let W₁ : ℕ → TwoSidedIdeal B := fun k ↦
        sInf {P : TwoSidedIdeal B | P.IsPrime ∧ f k ≤ P ∧
          ∃ (_ : @Algebra.IsPI ℤ (B ⧸ P) _ _ (Ring.toIntAlgebra (B ⧸ P))),
            Algebra.piDegree (B ⧸ P) < n}
      let W₂ : ℕ → TwoSidedIdeal B := fun k ↦
        sInf {P : TwoSidedIdeal B | P.IsPrime ∧ f k ≤ P ∧
          ∃ (_ : @Algebra.IsPI ℤ (B ⧸ P) _ _ (Ring.toIntAlgebra (B ⧸ P))),
            Algebra.piDegree (B ⧸ P) = n}
      have hf_eq : ∀ k, f k = W₁ k ⊓ W₂ k := fun k ↦ by
        refine le_antisymm (le_inf (le_sInf fun _ h ↦ h.2.1) (le_sInf fun _ h ↦ h.2.1)) ?_
        rw [← TwoSidedIdeal.isSemiprime_iff_primeRadical_eq_self.mp (hf_semi k),
          TwoSidedIdeal.primeRadical_def]
        refine le_sInf fun P ⟨hP, hfkP⟩ ↦ ?_
        have _ : P.IsPrime := hP
        obtain ⟨hpi, hle⟩ := hdeg P
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact inf_le_of_left_le (sInf_le ⟨hP, hfkP, hpi, hlt⟩)
        · exact inf_le_of_right_le (sInf_le ⟨hP, hfkP, hpi, heq⟩)
      have hW₁_mono : Monotone W₁ := fun _ _ hkl ↦
        sInf_le_sInf fun P ⟨hP, hfkP, h⟩ ↦ ⟨hP, (hf_mono hkl).trans hfkP, h⟩
      have hW₂_mono : Monotone W₂ := fun _ _ hkl ↦
        sInf_le_sInf fun P ⟨hP, hfkP, h⟩ ↦ ⟨hP, (hf_mono hkl).trans hfkP, h⟩
      have hW₁_stab : ∃ N₁ : ℕ, ∀ m ≥ N₁, W₁ m = W₁ N₁ := by
        by_cases h1 : n = 1
        · subst h1; refine ⟨0, fun m _ ↦ ?_⟩
          have htop : ∀ k, W₁ k = ⊤ := fun k ↦ by
            rw [eq_top_iff, le_sInf_iff]
            intro P ⟨hP, _, hpi, hlt⟩
            have _ : P.IsPrime := hP
            have hpos := @exists_monic_multilinear_satisfiesPoly_of_isPrimeRing (B ⧸ P) _
              (TwoSidedIdeal.Quotient.instIsPrimeRing P) hpi
            omega
          rw [htop m, htop 0]
        · have hn2 : 2 ≤ n := by omega
          let B' := B ⧸ W₁ 0
          have _ : Algebra.FiniteType R B' := Algebra.FiniteType.of_surjective
            (quotientMkAlgHom R (W₁ 0)) (quotientMkAlgHom_surjective R (W₁ 0))
          have hB'_sat : @Algebra.SatisfiesPoly ℤ (Fin (2 * (n - 1))) B' _ _
              (Ring.toIntAlgebra B') (FreeAlgebra.standardPoly ℤ (2 * (n - 1))) := fun v ↦ by
            choose bf hbf using fun i ↦ TwoSidedIdeal.Quotient.mk_surjective (W₁ 0) (v i)
            have hmem : @FreeAlgebra.lift ℤ (Fin (2 * (n - 1))) _ B _ (Ring.toIntAlgebra B) bf
                (FreeAlgebra.standardPoly ℤ (2 * (n - 1))) ∈ W₁ 0 := by
              rw [TwoSidedIdeal.mem_sInf]
              rintro P ⟨hP, _, hpi, hlt⟩
              have _ : P.IsPrime := hP
              let _ := TwoSidedIdeal.Quotient.instIsPrimeRing P
              let _ := hpi
              have h0 := satisfiesPoly_standardPoly_of_piDegree_le (Q := B ⧸ P)
                (by omega : Algebra.piDegree (B ⧸ P) ≤ n - 1)
                (fun i ↦ TwoSidedIdeal.Quotient.mkRingHom P (bf i))
              have hbfP : TwoSidedIdeal.Quotient.mkRingHom P ∘ bf =
                  fun i ↦ TwoSidedIdeal.Quotient.mkRingHom P (bf i) := rfl
              rwa [← hbfP, ← ringHom_lift_int (TwoSidedIdeal.Quotient.mkRingHom P) bf,
                TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at h0
            have hmk0 : TwoSidedIdeal.Quotient.mkRingHom (W₁ 0)
                (@FreeAlgebra.lift ℤ (Fin (2 * (n - 1))) _ B _ (Ring.toIntAlgebra B) bf
                  (FreeAlgebra.standardPoly ℤ (2 * (n - 1)))) = 0 := by
              rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
              exact hmem
            have hbf' : TwoSidedIdeal.Quotient.mkRingHom (W₁ 0) ∘ bf = v := funext fun i ↦ by
              rw [Function.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom, hbf]
            rwa [ringHom_lift_int (TwoSidedIdeal.Quotient.mkRingHom (W₁ 0)) bf, hbf'] at hmk0
          let g' : ℕ → TwoSidedIdeal B' := fun k ↦ (W₁ k).map (TwoSidedIdeal.Quotient.mk (W₁ 0))
          have hg'_mono : Monotone g' := fun _ _ hkl ↦
            TwoSidedIdeal.map_mono (f := TwoSidedIdeal.Quotient.mk (W₁ 0)) (hW₁_mono hkl)
          have hg'_semi : ∀ k, (g' k).IsSemiprime := fun k ↦ by
            rw [← TwoSidedIdeal.comap_isSemiprime_iff_of_surjective
              (TwoSidedIdeal.Quotient.mk (W₁ 0)) (TwoSidedIdeal.Quotient.mk_surjective (W₁ 0))]
            dsimp only [g']
            rw [TwoSidedIdeal.comap_map_eq_self_of_ker_le (TwoSidedIdeal.Quotient.mk (W₁ 0))
                (TwoSidedIdeal.Quotient.mk_surjective (W₁ 0))
                (fun _ hx ↦ hW₁_mono (Nat.zero_le k)
                  (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp ((TwoSidedIdeal.mem_ker _).mp hx)))]
            exact TwoSidedIdeal.isSemiprime_sInf fun P ⟨hP, _⟩ ↦ hP.isSemiprime
          obtain ⟨N₁, hN₁⟩ := ih (n - 1) (by omega) R B' (fun Q hQ ↦ by
            let P := Q.comap (TwoSidedIdeal.Quotient.mk (W₁ 0))
            have hP_prime : P.IsPrime := (TwoSidedIdeal.comap_isPrime_iff_of_surjective
              (TwoSidedIdeal.Quotient.mk (W₁ 0))
              (TwoSidedIdeal.Quotient.mk_surjective (W₁ 0))).mpr hQ
            obtain ⟨hpi, _⟩ := hdeg P
            have h0P : W₁ 0 ≤ P := fun x hx ↦ by
              rw [TwoSidedIdeal.mem_comap]
              rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hx]; exact Q.zero_mem
            have eQ : B' ⧸ Q ≃+* B ⧸ P := by
              rw [← TwoSidedIdeal.map_comap_of_surjective (TwoSidedIdeal.Quotient.mk (W₁ 0))
                (TwoSidedIdeal.Quotient.mk_surjective (W₁ 0)) Q]
              exact TwoSidedIdeal.quotientQuotientEquivQuotient h0P
            have hQ_pi := @isPI_of_ringEquiv (B ⧸ P) (B' ⧸ Q) _ _ hpi eQ.symm
            have hQ_sat : @Algebra.SatisfiesPoly ℤ (Fin (2 * (n - 1))) (B' ⧸ Q) _ _
                (Ring.toIntAlgebra (B' ⧸ Q))
                (FreeAlgebra.standardPoly ℤ (2 * (n - 1))) := fun v ↦ by
              have hv : ∀ i, ∃ b : B', TwoSidedIdeal.Quotient.mkRingHom Q b = v i := fun i ↦ by
                obtain ⟨b, hb⟩ := TwoSidedIdeal.Quotient.mk_surjective Q (v i)
                exact ⟨b, by rw [TwoSidedIdeal.Quotient.coe_mkRingHom, hb]⟩
              choose bf hbf using hv
              have hbf' : TwoSidedIdeal.Quotient.mkRingHom Q ∘ bf = v := funext hbf
              rw [← hbf', ← ringHom_lift_int (TwoSidedIdeal.Quotient.mkRingHom Q) bf,
                hB'_sat bf, map_zero]
            have hle := Algebra.minPIDegree_le_of_satisfiesPoly (A := B' ⧸ Q) (by omega)
              (FreeAlgebra.isMonic_standardPoly ℤ _) (FreeAlgebra.totalDegree_standardPoly ℤ _)
              hQ_sat
            exact ⟨hQ_pi, by rw [Algebra.piDegree_def]; omega⟩) g' hg'_mono hg'_semi
          refine ⟨N₁, fun m hm ↦ ?_⟩
          have hcm : ((W₁ m).map (TwoSidedIdeal.Quotient.mk (W₁ 0))).comap
              (TwoSidedIdeal.Quotient.mk (W₁ 0)) = W₁ m :=
            TwoSidedIdeal.comap_map_eq_self_of_ker_le (TwoSidedIdeal.Quotient.mk (W₁ 0))
              (TwoSidedIdeal.Quotient.mk_surjective (W₁ 0))
              (fun _ hx ↦ hW₁_mono (Nat.zero_le m)
                (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp ((TwoSidedIdeal.mem_ker _).mp hx)))
          have hcN : ((W₁ N₁).map (TwoSidedIdeal.Quotient.mk (W₁ 0))).comap
              (TwoSidedIdeal.Quotient.mk (W₁ 0)) = W₁ N₁ :=
            TwoSidedIdeal.comap_map_eq_self_of_ker_le (TwoSidedIdeal.Quotient.mk (W₁ 0))
              (TwoSidedIdeal.Quotient.mk_surjective (W₁ 0))
              (fun _ hx ↦ hW₁_mono (Nat.zero_le N₁)
                (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp ((TwoSidedIdeal.mem_ker _).mp hx)))
          have := congrArg (TwoSidedIdeal.comap (TwoSidedIdeal.Quotient.mk (W₁ 0))) (hN₁ m hm)
          dsimp only [g'] at this
          rwa [hcm, hcN] at this
      have hW₂_stab : ∃ N₂ : ℕ, ∀ m ≥ N₂, W₂ m = W₂ N₂ :=
        stabilizes_of_isInf_primes_piDegree_eq R B hn W₂ hW₂_mono fun k ↦
          ⟨{P : TwoSidedIdeal B | P.IsPrime ∧ f k ≤ P ∧
              ∃ (_ : @Algebra.IsPI ℤ (B ⧸ P) _ _ (Ring.toIntAlgebra (B ⧸ P))),
                Algebra.piDegree (B ⧸ P) = n},
            fun P ⟨hP, _, hpi, heq⟩ ↦ ⟨hP, hpi, heq⟩, rfl⟩
      obtain ⟨N₁, hN₁⟩ := hW₁_stab
      obtain ⟨N₂, hN₂⟩ := hW₂_stab
      refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
      rw [hf_eq m, hf_eq (max N₁ N₂), hN₁ m (le_trans (le_max_left _ _) hm),
        hN₁ (max N₁ N₂) (le_max_left _ _), hN₂ m (le_trans (le_max_right _ _) hm),
        hN₂ (max N₁ N₂) (le_max_right _ _)]

end ProductTraceStabilization

/-! ### 3. Prime-Quotient PI-Degree Bound from an Integer Identity -/

section PrimePIDegreeBound

private lemma piDegree_le_of_satisfiesPoly_field {K Q : Type*} [Field K] [Ring Q]
    [IsPrimeRing Q] [Algebra.IsPI ℤ Q] [Algebra K Q] {d : ℕ} {f : FreeAlgebra K (Fin d)}
    (hf_ne : f ≠ 0) (hsat : Algebra.SatisfiesPoly K Q f) :
    2 * Algebra.piDegree Q ≤ f.totalDegree := by
  classical
  have hpos := IsPrimeRing.posner_theorem (A := Q)
  obtain ⟨⟨c, hc1, hsat_c⟩, _, hdeg_bounds⟩ :=
    Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf_ne le_rfl hsat
  have hf_pos : 1 ≤ f.totalDegree := (hdeg_bounds inferInstance).1
  let PosQ := IsPrimeRing.PosnerQuotient Q
  let ZQ := Subring.center PosQ
  let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
  let φZQ : K →+* ZQ := (algebraMap K PosQ).codRestrict ZQ fun x ↦
    Subring.mem_center_iff.mpr fun q ↦ (Algebra.commutes x q).symm
  let _ : Algebra K ZQ := φZQ.toAlgebra
  have _ : IsScalarTower K ZQ PosQ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsat_PosQ : Algebra.SatisfiesPoly K PosQ (FreeAlgebra.multilinearPoly K c) :=
    (satisfiesPoly_posnerQuotient_iff (FreeAlgebra.multilinearPoly K c)).mpr hsat_c
  have hsat_PosQ_ZQ : Algebra.SatisfiesPoly ZQ PosQ
      (FreeAlgebra.multilinearPoly ZQ (algebraMap K ZQ ∘ c)) := fun v ↦ by
    have hv := hsat_PosQ v
    rw [FreeAlgebra.lift_multilinearPoly] at hv ⊢
    convert hv using 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, Function.comp_apply, ← RingHom.comp_apply,
      ← IsScalarTower.algebraMap_eq K ZQ PosQ]
  let L := AlgebraicClosure ZQ
  have _ : IsScalarTower K ZQ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsat_L : Algebra.SatisfiesPoly L (L ⊗[ZQ] PosQ)
      (FreeAlgebra.multilinearPoly L (algebraMap K L ∘ c)) := by
    have hbc := (Algebra.SatisfiesPoly.baseChange_algebra_of_multilinear (R := ZQ) L hsat_PosQ_ZQ).1
    have hcoeff : algebraMap ZQ L ∘ (algebraMap K ZQ ∘ c) = algebraMap K L ∘ c :=
      funext fun σ ↦ (IsScalarTower.algebraMap_apply K ZQ L (c σ)).symm
    rwa [hcoeff] at hbc
  have _ : Algebra.IsCentral ZQ PosQ := hpos.1
  have _ : FiniteDimensional ZQ PosQ := hpos.2.1
  have _ : IsSimpleRing PosQ := IsPrimeRing.isSimpleRing_posnerQuotient
  obtain ⟨eSplit⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed ZQ L PosQ
  have hdeg_ZQ : TauCeti.Algebra.deg ZQ PosQ = Algebra.piDegree Q := hpos.2.2.2.2.1
  rw [hdeg_ZQ] at eSplit
  have hsat_mat := eSplit.satisfiesPoly_iff.mp hsat_L
  by_contra! hlt
  have hc0 := Matrix.multilinear_eq_zero_imp_coeff_eq_zero hf_pos hlt
    (fun M ↦ by have hM := hsat_mat M; rw [FreeAlgebra.lift_multilinearPoly] at hM; exact hM) 1
  rw [Function.comp_apply, hc1, map_one] at hc0
  exact one_ne_zero hc0

private lemma piDegree_prime_quotient_le_of_satisfiesPoly_charP {Q : Type*} [Ring Q] [IsPrimeRing Q]
    [Algebra.IsPI ℤ Q] {d p : ℕ} [Fact p.Prime] [CharP (Subring.center Q) p]
    {f : FreeAlgebra ℤ (Fin d)} {w₀ : FreeMonoid (Fin d)} (hw₀ : IsUnit (f.wordCoeff w₀))
    (hsatQ : @Algebra.SatisfiesPoly ℤ (Fin d) Q _ _ (Ring.toIntAlgebra Q) f) :
    Algebra.piDegree Q ≤ f.totalDegree := by
  classical
  let φp : ZMod p →+* Subring.center Q := ZMod.castHom dvd_rfl (Subring.center Q)
  let algQ : Algebra (ZMod p) Q := ((Subring.center Q).subtype.comp φp).toAlgebra' fun c q ↦
    (Subring.mem_center_iff.mp (φp c).2 q).symm
  let fp : FreeAlgebra (ZMod p) (Fin d) := FreeAlgebra.mapRingHom (Int.castRingHom (ZMod p)) f
  have hfp_ne : fp ≠ 0 := fun h0 ↦ by
    have hwc : FreeAlgebra.wordCoeff fp w₀ = 0 := by rw [h0]; simp
    rw [FreeAlgebra.wordCoeff_mapRingHom] at hwc
    exact (hw₀.map (Int.castRingHom (ZMod p))).ne_zero hwc
  have hfp_sat : @Algebra.SatisfiesPoly (ZMod p) (Fin d) Q _ _ algQ fp := fun v ↦ by
    let _ : Algebra ℤ Q := Ring.toIntAlgebra Q
    let L₁ : FreeAlgebra ℤ (Fin d) →ₐ[ℤ] Q :=
      { (@FreeAlgebra.lift (ZMod p) (Fin d) _ Q _ algQ v).toRingHom.comp
          (FreeAlgebra.mapRingHom (Int.castRingHom (ZMod p))) with
        commutes' := fun z ↦ by simp }
    have heq : L₁ = @FreeAlgebra.lift ℤ (Fin d) _ Q _ (Ring.toIntAlgebra Q) v := by
      apply FreeAlgebra.hom_ext; ext i; simp [L₁, FreeAlgebra.mapRingHom_ι]
    have hval := DFunLike.congr_fun heq f
    change @FreeAlgebra.lift (ZMod p) (Fin d) _ Q _ algQ v fp =
      @FreeAlgebra.lift ℤ (Fin d) _ Q _ (Ring.toIntAlgebra Q) v f at hval
    rw [hval]; exact hsatQ v
  have hfp_deg : fp.totalDegree ≤ f.totalDegree := FreeAlgebra.totalDegree_le_iff.mpr fun w hw ↦ by
    rw [FreeAlgebra.wordCoeff_mapRingHom] at hw
    exact FreeAlgebra.length_le_totalDegree fun h0 ↦ hw (by simp [h0])
  let _ : Field (ZMod p) := ZMod.instField p
  have h2t := @piDegree_le_of_satisfiesPoly_field (ZMod p) Q (ZMod.instField p)
    _ _ _ algQ d fp hfp_ne hfp_sat
  omega

private lemma piDegree_prime_quotient_le_of_satisfiesPoly_charZero {Q : Type*} [Ring Q]
    [IsPrimeRing Q] [Algebra.IsPI ℤ Q] [CharZero (Subring.center Q)] {d : ℕ}
    {f : FreeAlgebra ℤ (Fin d)} {w₀ : FreeMonoid (Fin d)} (hw₀ : IsUnit (f.wordCoeff w₀))
    (hsatQ : @Algebra.SatisfiesPoly ℤ (Fin d) Q _ _ (Ring.toIntAlgebra Q) f) :
    Algebra.piDegree Q ≤ f.totalDegree := by
  classical
  have hpos := IsPrimeRing.posner_theorem (A := Q)
  let PosQ := IsPrimeRing.PosnerQuotient Q
  let ZQ := Subring.center PosQ
  let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
  have _ : CharZero ZQ := ⟨fun a b hab ↦ by
    have h1 : OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero Q) (a : Q) =
        OreLocalization.numeratorRingHom (b : Q) := by simpa using congrArg Subtype.val hab
    exact Nat.cast_injective (Subtype.ext
      (IsPrimeRing.numeratorRingHom_centerNonZero_injective Q h1) : (a : Subring.center Q) = b)⟩
  have _ : FiniteDimensional ZQ PosQ := hpos.2.1
  let bQ := Module.finBasis ZQ PosQ
  let ιQ := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero Q) (R := Q)
  let D := f.totalDegree; let k₀ := w₀.toList.length
  have hk₀_le : k₀ ≤ D := FreeAlgebra.length_le_totalDegree hw₀.ne_zero
  let u₀ := FreeAlgebra.wordCoeff f w₀
  have hu₀_sq : u₀ * u₀ = 1 := by rcases Int.isUnit_iff.mp hw₀ with h | h <;> simp [u₀, h]
  let homK : FreeAlgebra ℤ (Fin d) :=
    ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support.filter
      (fun w ↦ w.toList.length = k₀),
      FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι ℤ)).prod
  have hl_prod : ∀ (v : Fin d → Q) (l : List (Fin d)),
      @FreeAlgebra.lift ℤ (Fin d) _ (Polynomial Q) _ (Ring.toIntAlgebra (Polynomial Q))
        (fun i ↦ Polynomial.X * Polynomial.C (v i)) ((l.map (FreeAlgebra.ι ℤ)).prod) =
        Polynomial.X ^ l.length * Polynomial.C ((l.map v).prod) := fun v l ↦ by
    let _ : Algebra ℤ (Polynomial Q) := Ring.toIntAlgebra (Polynomial Q)
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply, ih,
        List.length_cons]
      rw [← mul_assoc (Polynomial.X * Polynomial.C (v a)), Polynomial.X_mul_C,
        mul_assoc (Polynomial.C (v a)), ← pow_succ', ← mul_assoc,
        ((Polynomial.commute_X (Polynomial.C (v a))).symm.pow_right (as.length + 1)).eq,
        mul_assoc, ← map_mul]
  have hsat_hom : @Algebra.SatisfiesPoly ℤ (Fin d) Q _ _ (Ring.toIntAlgebra Q) homK := fun v ↦ by
    let _ : Algebra ℤ Q := Ring.toIntAlgebra Q
    let _ : Algebra ℤ (Polynomial Q) := Ring.toIntAlgebra (Polynomial Q)
    let P_poly : Polynomial Q := FreeAlgebra.lift ℤ (fun i ↦ Polynomial.X * Polynomial.C (v i)) f
    have hP_deg : P_poly.natDegree ≤ D := by
      refine Polynomial.natDegree_le_of_degree_le ?_
      dsimp only [P_poly]; rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f, map_sum]
      refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun w hw ↦ ?_)
      rw [map_smul, hl_prod v w.toList, Algebra.smul_def]
      have halg : (algebraMap ℤ (Polynomial Q)) (f.wordCoeff w) =
          Polynomial.C ((f.wordCoeff w : ℤ) : Q) := rfl
      rw [halg]
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hmul := Polynomial.degree_mul_le ((Polynomial.X : Polynomial Q) ^ w.toList.length)
        (Polynomial.C ((w.toList.map v).prod))
      have hC : (Polynomial.C (w.toList.map v).prod).degree ≤ 0 := Polynomial.degree_C_le
      have hX : ((Polynomial.X : Polynomial Q) ^ w.toList.length).degree ≤ w.toList.length :=
        Polynomial.degree_X_pow_le _
      have hwD : w.toList.length ≤ D :=
        FreeAlgebra.length_le_totalDegree (Finsupp.mem_support_iff.mp hw)
      calc (Polynomial.C ((f.wordCoeff w : ℤ) : Q)).degree +
            (Polynomial.X ^ w.toList.length * Polynomial.C (List.map v w.toList).prod).degree
        _ ≤ 0 + ((w.toList.length : WithBot ℕ) + 0) :=
            add_le_add (Polynomial.degree_C_le (a := ((f.wordCoeff w : ℤ) : Q)))
              (hmul.trans (add_le_add hX hC))
        _ ≤ (D : WithBot ℕ) := by rw [zero_add, add_zero]; exact WithBot.coe_le_coe.mpr hwD
    have hP_coeff : P_poly.coeff k₀ = FreeAlgebra.lift ℤ v homK := by
      have hsc : ∀ (z : ℤ) (p : Polynomial Q), (z • p).coeff k₀ = z • p.coeff k₀ := fun _ _ ↦ rfl
      dsimp only [P_poly]
      rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f, map_sum, ← Polynomial.lcoeff_apply,
        map_sum]
      dsimp only [homK]
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Polynomial.lcoeff_apply, map_smul, map_smul, hsc, hl_prod v w.toList,
        Polynomial.coeff_X_pow_mul']
      by_cases hk : w.toList.length = k₀
      · have hsub : k₀ - w.toList.length = 0 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk.le h), hsub, Polynomial.coeff_C_zero,
          ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        simp [map_list_prod, zsmul_eq_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
        split_ifs with hlen
        · have hne0 : k₀ - w.toList.length ≠ 0 := by omega
          simp [Polynomial.coeff_C, hne0]
        · simp
    have hP_eval : ∀ m : ℕ, P_poly.eval (m : Q) = 0 := fun m ↦ by
      let evM : Polynomial Q →ₐ[ℤ] Q :=
        { toRingHom := Polynomial.eval₂RingHom' (RingHom.id Q) (m : Q) fun q ↦
            (Nat.cast_commute m q).symm
          commutes' := fun z ↦ by
            change Polynomial.eval₂ (RingHom.id Q) (m : Q) (Polynomial.C (algebraMap ℤ Q z)) = _
            simp }
      have hcomp : evM.comp (FreeAlgebra.lift ℤ (fun i ↦ Polynomial.X * Polynomial.C (v i))) =
          FreeAlgebra.lift ℤ (fun i ↦ (m : ℤ) • v i) := by
        apply FreeAlgebra.hom_ext; ext i
        simp only [Function.comp_apply, AlgHom.coe_comp, FreeAlgebra.lift_ι_apply]
        rw [map_mul]
        have hX : evM Polynomial.X = (m : Q) := Polynomial.eval₂_X (RingHom.id Q) (m : Q)
        have hC : evM (Polynomial.C (v i)) = v i := Polynomial.eval₂_C (RingHom.id Q) (m : Q)
        rw [hX, hC, zsmul_eq_mul, Int.cast_natCast]
      have hev0 : evM P_poly = 0 := by
        change (evM.comp (FreeAlgebra.lift ℤ (fun i ↦ Polynomial.X * Polynomial.C (v i)))) f = 0
        rw [hcomp]; exact hsatQ (fun i ↦ (m : ℤ) • v i)
      simpa [evM, Polynomial.eval_eq_sum_range] using hev0
    have hcoeff0 : P_poly.coeff k₀ = 0 := by
      apply IsPrimeRing.numeratorRingHom_centerNonZero_injective Q; rw [map_zero]
      apply bQ.repr.injective; rw [map_zero]; ext j; rw [Finsupp.coe_zero, Pi.zero_apply]
      let PZ : Polynomial ZQ :=
        ∑ r ∈ Finset.range (D + 1), Polynomial.monomial r (bQ.repr (ιQ (P_poly.coeff r)) j)
      have hPZ_deg : PZ.natDegree ≤ D := (Polynomial.natDegree_sum_le _ _).trans
        (Finset.sup_le fun r hr ↦ (Polynomial.natDegree_monomial_le _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
      have hPZ_eval : ∀ m : ℕ, PZ.eval (m : ZQ) = 0 := fun m ↦ by
        have hmQ : ∑ r ∈ Finset.range (D + 1), P_poly.coeff r * (m : Q) ^ r = 0 := by
          rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]; exact hP_eval m
        have hm_smul : ∑ r ∈ Finset.range (D + 1), ((m : ZQ) ^ r) • ιQ (P_poly.coeff r) = 0 := by
          have := congrArg ιQ hmQ; rw [map_zero, map_sum] at this; rw [← this]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Algebra.smul_def]
          change ((m : PosQ) ^ r) * ιQ (P_poly.coeff r) = ιQ (P_poly.coeff r * (m : Q) ^ r)
          rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow]
          exact (Nat.cast_commute (m ^ r) _).eq
        have hcoord := congrArg (bQ.coord j) hm_smul
        rw [map_zero, map_sum] at hcoord
        simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply] at hcoord
        have hsum : PZ.eval (m : ZQ) =
            ∑ r ∈ Finset.range (D + 1), (m : ZQ) ^ r * (bQ.repr (ιQ (P_poly.coeff r))) j := by
          dsimp only [PZ]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by
            simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]
        exact hsum.trans hcoord
      have hPZ0 : PZ = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' PZ
        ((Finset.range (D + 1)).image (Nat.cast : ℕ → ZQ))
        (fun z hz ↦ let ⟨m, _, hm⟩ := Finset.mem_image.mp hz; hm ▸ hPZ_eval m)
        (by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]; omega)
      have hcoeffZ := congrArg (fun p : Polynomial ZQ ↦ p.coeff k₀) hPZ0
      dsimp only [PZ] at hcoeffZ
      rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero] at hcoeffZ
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
        Finsupp.single_apply] at hcoeffZ
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le)) h] at hcoeffZ
      exact congrArg Subtype.val hcoeffZ
    exact hP_coeff.symm.trans hcoeff0
  let g := u₀ • homK
  have hwc_g : ∀ w, FreeAlgebra.wordCoeff g w =
      if w.toList.length = k₀ then u₀ * FreeAlgebra.wordCoeff f w else 0 := fun w ↦ by
    have hu : ∀ u : FreeMonoid (Fin d),
        FreeAlgebra.wordCoeff (FreeAlgebra.wordCoeff f u •
          (u.toList.map (FreeAlgebra.ι ℤ)).prod) w =
          if u = w then FreeAlgebra.wordCoeff f u else 0 := fun u ↦ by
      rw [FreeAlgebra.wordCoeff_def, map_zsmul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        smul_eq_mul, ← FreeAlgebra.wordCoeff_def, FreeAlgebra.wordCoeff_list_prod_map_ι,
        mul_ite, mul_one, mul_zero]
      by_cases huw : u = w
      · subst huw; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (FreeMonoid.ext h.symm) huw,
          ite_eq_right_iff.mpr fun h ↦ absurd h huw]
    dsimp only [g, homK]
    rw [FreeAlgebra.wordCoeff_def, map_zsmul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul, ← FreeAlgebra.wordCoeff_def, FreeAlgebra.wordCoeff_sum]
    simp_rw [hu, Finset.sum_ite_eq', Finset.mem_filter, Finsupp.mem_support_iff,
      ← FreeAlgebra.wordCoeff_def]
    by_cases hw : FreeAlgebra.wordCoeff f w = 0 <;> by_cases hk : w.toList.length = k₀ <;>
      simp [hw, hk]
  have hw₀_g : FreeAlgebra.wordCoeff g w₀ = 1 := by
    rw [hwc_g, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact hu₀_sq
  have hdeg_g : g.totalDegree = k₀ := le_antisymm
    (FreeAlgebra.totalDegree_le_iff.mpr fun w hw ↦ by
      rw [hwc_g] at hw; split_ifs at hw with h; exacts [h.le, absurd rfl hw])
    (FreeAlgebra.length_le_totalDegree (hw₀_g ▸ one_ne_zero))
  have hk₀_pos : 1 ≤ k₀ := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hw1 : w₀ = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero hk0)
    have hhom0 : homK = u₀ • 1 := by
      dsimp only [homK]
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr (hw1 ▸ hw₀.ne_zero), by simp [hk0]⟩)]
      · simp [u₀, hw1]
      · intro w hw hne
        exact absurd (FreeMonoid.ext (List.eq_nil_of_length_eq_zero
          ((Finset.mem_filter.mp hw).2.trans hk0))) hne
    have hg1 : g = 1 := by dsimp only [g]; rw [hhom0, smul_smul, hu₀_sq, one_smul]
    have h10 := (hsat_hom.smul u₀) (fun _ ↦ 0)
    change FreeAlgebra.lift ℤ (fun _ ↦ 0) g = 0 at h10
    rw [hg1, map_one] at h10
    exact one_ne_zero h10
  have hle := Algebra.minPIDegree_le_of_satisfiesPoly hk₀_pos
    (FreeAlgebra.isMonic_iff.mpr ⟨w₀, hdeg_g.symm, hw₀_g⟩) hdeg_g (hsat_hom.smul u₀)
  have hmin : Algebra.minPIDegree Q = 2 * Algebra.piDegree Q := hpos.2.2.2.1
  have hle2 : Algebra.minPIDegree Q ≤ k₀ := hle.2
  have hkD : k₀ ≤ f.totalDegree := hk₀_le
  omega

/-- If a ring `A` satisfies an integer polynomial identity `f` with a unit word coefficient, then
every prime quotient `A ⧸ P` has PI degree bounded above by `f.totalDegree`. -/
theorem piDegree_prime_quotient_le_of_satisfiesPoly {A : Type*} [Ring A] {d : ℕ}
    {f : FreeAlgebra ℤ (Fin d)} (hf : f.HasUnitWordCoeff)
    (hsat : @Algebra.SatisfiesPoly ℤ (Fin d) A _ _ (Ring.toIntAlgebra A) f)
    (P : TwoSidedIdeal A) [P.IsPrime] :
    let _ := TwoSidedIdeal.Quotient.instIsPrimeRing P
    let _ := @Algebra.IsPI.of_satisfiesPoly_fin ℤ (A ⧸ P) _ _ (Ring.toIntAlgebra (A ⧸ P)) d f hf
      (fun v ↦ by
        have hv : ∀ i, ∃ a : A, TwoSidedIdeal.Quotient.mkRingHom P a = v i := fun i ↦ by
          obtain ⟨a, ha⟩ := TwoSidedIdeal.Quotient.mk_surjective P (v i)
          exact ⟨a, by rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ha]⟩
        choose af haf using hv
        have haf' : TwoSidedIdeal.Quotient.mkRingHom P ∘ af = v := funext haf
        rw [← haf', ← ringHom_lift_int (TwoSidedIdeal.Quotient.mkRingHom P) af, hsat af, map_zero])
    Algebra.piDegree (A ⧸ P) ≤ f.totalDegree := by
  classical
  let Q := A ⧸ P
  have hsatQ : @Algebra.SatisfiesPoly ℤ (Fin d) Q _ _ (Ring.toIntAlgebra Q) f := fun v ↦ by
    have hv : ∀ i, ∃ a : A, TwoSidedIdeal.Quotient.mkRingHom P a = v i := fun i ↦ by
      obtain ⟨a, ha⟩ := TwoSidedIdeal.Quotient.mk_surjective P (v i)
      exact ⟨a, by rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ha]⟩
    choose af haf using hv
    have haf' : TwoSidedIdeal.Quotient.mkRingHom P ∘ af = v := funext haf
    rw [← haf', ← ringHom_lift_int (TwoSidedIdeal.Quotient.mkRingHom P) af, hsat af, map_zero]
  have _ : IsPrimeRing Q := TwoSidedIdeal.Quotient.instIsPrimeRing P
  have _ : @Algebra.IsPI ℤ Q _ _ (Ring.toIntAlgebra Q) :=
    @Algebra.IsPI.of_satisfiesPoly_fin ℤ Q _ _ (Ring.toIntAlgebra Q) d f hf hsatQ
  obtain ⟨w₀, hw₀⟩ := hf
  obtain ⟨p, hp_char⟩ := CharP.exists (Subring.center Q)
  rcases CharP.char_is_prime_or_zero (Subring.center Q) p with hp_prime | rfl
  · exact @piDegree_prime_quotient_le_of_satisfiesPoly_charP Q _ _ _ d p ⟨hp_prime⟩ _ f w₀ hw₀ hsatQ
  · have : CharZero (Subring.center Q) := CharP.charP_to_charZero (Subring.center Q)
    exact piDegree_prime_quotient_le_of_satisfiesPoly_charZero hw₀ hsatQ

end PrimePIDegreeBound

end PaperLib.RingTheory.PolynomialIdentity
