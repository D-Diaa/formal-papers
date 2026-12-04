/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PolynomialIdentity.CayleyHamiltonTrace
public import PaperLib.RingTheory.TwoSidedIdeal.MinimalPrime
public import PaperLib.RingTheory.TwoSidedIdeal.PrimeRadical
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.Algebra.BrauerGroup.Azumaya.Characterization
import PaperLib.RingTheory.Noetherian.ArtinTate
import PaperLib.RingTheory.PolynomialIdentity.ArtinProcesi
import PaperLib.RingTheory.PolynomialIdentity.BraunSemiprimeStability
import PaperLib.RingTheory.PolynomialIdentity.PosnerOrder
import PaperLib.RingTheory.PolynomialIdentity.ShirshovFiniteness
import PaperLib.RingTheory.SimpleRing.Primitive
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Braun's Trace Ring, Amitsur's Radical Theorem, and the Braun–Schelter ACC

This module establishes the trace-ring and radical-reduction machinery for finitely generated
associative polynomial identity (`PI`) algebras over commutative Noetherian rings, following
Amitsur (1957), Schelter (1978), Braun (1984, §§3–4), and McConnell–Robson (2001, §§13.7–13.10).
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.PolynomialIdentity.noetherianTraceCenter`: the finite-type central trace
  subalgebra of `IsPrimeRing.PosnerQuotient A` generated over `R` by `primeLeftCharpolyCoeff` of
  words in a finite set `S : Finset A` of length `< 2 * Algebra.piDegree A`.
* `PaperLib.RingTheory.PolynomialIdentity.noetherianTraceRing`: the Noetherian trace ring
  generated over `R` by `noetherianTraceCenter R A S` and the image of `A` in its Posner
  quotient.

## Main results

* `isNoetherianRing_noetherianTraceCenter`, `moduleFinite_noetherianTraceRing`,
  `isNoetherianRing_noetherianTraceRing`, `isNoetherianRing_mulOpposite_noetherianTraceRing`,
  `altRazmyslovCenterIdeal_mul_noetherianTraceRing_le`, `exists_noetherianTraceRing_of_isPrimeRing`:
  Braun's left- and right-Noetherian trace ring for prime affine `PI`-algebras with central
  Razmyslov conductor.
* `ring_jacobson_eq_bot_of_isPrimeRing_of_finiteType`,
  `twoSidedIdeal_jacobson_bot_eq_primeRadical_of_finiteType`,
  `ring_jacobson_eq_asIdeal_primeRadical_bot_of_finiteType`, `isNil_jacobson_of_finiteType`:
  Amitsur's theorem on the vanishing of the Jacobson radical in prime affine `PI`-algebras over
  Noetherian Jacobson rings and nilness of the Jacobson radical for general affine `PI`-algebras.
* `acc_isSemiprime_twoSidedIdeal_of_finiteType_isPI`,
  `exists_eq_of_monotone_isSemiprime_twoSidedIdeal`, `finite_minimalPrimes_of_acc_isSemiprime`,
  `finite_minimalPrimes_of_finiteType_isPI`,
  `exists_finset_minimalPrimes_inf_eq_primeRadical_of_finiteType_isPI`: Braun–Schelter ACC on
  semiprime two-sided ideals and finiteness of minimal primes.
* `isNilpotent_primeRadical_bot_of_isNoetherianRing`,
  `jacobson_eq_finset_inf_minimalPrimes_of_finiteType`: Levitzki's theorem for left-Noetherian
  rings and prime-quotient reduction for nilpotency of the Jacobson radical.

## References

* S. A. Amitsur, *A generalization of Hilbert's Nullstellensatz*, Proc. Amer. Math. Soc. 8 (1957),
  649–656. DOI: `10.1090/s0002-9939-1957-0087644-2`.
* W. Schelter, *Non-commutative affine PI rings are catenary*, J. Algebra 51 (1978), 12–18.
  DOI: `10.1016/0021-8693(78)90131-x`.
* A. Braun, *The nilpotency of the radical in a finitely generated PI ring*, J. Algebra 89 (1984),
  375–396, §§3–4. DOI: `10.1016/0021-8693(84)90224-2`.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics, vol. 30, Amer. Math. Soc., Providence, RI, 2001, §§13.7–13.10.
  DOI: `10.1090/gsm/030`.
-/

public section

open scoped TensorProduct Polynomial

namespace PaperLib.RingTheory.PolynomialIdentity

universe u v

/-! ### 1. Braun's Noetherian Trace Ring for Prime Affine PI Algebras -/

section NoetherianTraceRing

variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]
  [IsPrimeRing A] [Algebra.IsPI ℤ A] (S : Finset A)

/-- The finite-type central trace subalgebra `noetherianTraceCenter R A S` inside
`IsPrimeRing.PosnerQuotient A`, generated over `R` by `primeLeftCharpolyCoeff A k w.prod` for
all words `w` in `S` of length `< 2 * Algebra.piDegree A` and all `k ≤ Algebra.piDegree A ^ 2`. -/
noncomputable def noetherianTraceCenter : Subalgebra R (IsPrimeRing.PosnerQuotient A) :=
  Algebra.adjoin R
    {q : IsPrimeRing.PosnerQuotient A |
      ∃ (w : List A), (∀ a ∈ w, a ∈ S) ∧ w.length < 2 * Algebra.piDegree A ∧
        ∃ k ≤ Algebra.piDegree A ^ 2,
          (primeLeftCharpolyCoeff A k w.prod : IsPrimeRing.PosnerQuotient A) = q}

/-- Braun's Noetherian trace ring `noetherianTraceRing R A S` inside
`IsPrimeRing.PosnerQuotient A`, generated over `R` by `noetherianTraceCenter R A S` and the
image of `A` under `OreLocalization.numeratorRingHom`. -/
noncomputable def noetherianTraceRing : Subalgebra R (IsPrimeRing.PosnerQuotient A) :=
  Algebra.adjoin R
    ((noetherianTraceCenter R A S : Set (IsPrimeRing.PosnerQuotient A)) ∪
      Set.range (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)))

/-- Every element of `noetherianTraceCenter R A S` lies in the center of
`IsPrimeRing.PosnerQuotient A`. -/
theorem noetherianTraceCenter_le_center :
    noetherianTraceCenter R A S ≤ Subalgebra.center R (IsPrimeRing.PosnerQuotient A) := by
  refine Algebra.adjoin_le ?_
  rintro q ⟨w, _, _, k, _, rfl⟩
  exact Subring.mem_center_iff.mpr (Subring.mem_center_iff.mp (primeLeftCharpolyCoeff A k w.prod).2)

/-- `noetherianTraceCenter R A S` is a commutative ring. -/
noncomputable instance instCommRingNoetherianTraceCenter :
    CommRing (noetherianTraceCenter R A S) :=
  { (inferInstance : Ring (noetherianTraceCenter R A S)) with
    mul_comm := fun x y ↦ Subtype.ext <|
      (Subring.mem_center_iff.mp
        (noetherianTraceCenter_le_center R A S x.2) y.1).symm }

/-- `noetherianTraceCenter R A S` is contained in `noetherianTraceRing R A S`. -/
theorem noetherianTraceCenter_le_noetherianTraceRing :
    noetherianTraceCenter R A S ≤ noetherianTraceRing R A S :=
  fun _ hx ↦ Algebra.subset_adjoin (Or.inl hx)

/-- Canonical `Algebra` structure on `noetherianTraceRing R A S` over its central subalgebra
`noetherianTraceCenter R A S`. -/
noncomputable instance instAlgebraNoetherianTraceCenterRing :
    Algebra (noetherianTraceCenter R A S) (noetherianTraceRing R A S) :=
  let ιC : noetherianTraceCenter R A S →+* noetherianTraceRing R A S :=
    (Subalgebra.inclusion (noetherianTraceCenter_le_noetherianTraceRing R A S)).toRingHom
  { smul := fun c b ↦ ιC c * b
    algebraMap := ιC
    commutes' := fun c b ↦ Subtype.ext <| by
      change c.1 * b.1 = b.1 * c.1
      exact (Subring.mem_center_iff.mp (noetherianTraceCenter_le_center R A S c.2) b.1).symm
    smul_def' := fun _ _ ↦ rfl }

/-- Scalar tower `IsScalarTower R (noetherianTraceCenter R A S) (noetherianTraceRing R A S)`. -/
instance instIsScalarTowerNoetherianTraceCenterRing :
    IsScalarTower R (noetherianTraceCenter R A S) (noetherianTraceRing R A S) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl

/-- Every element of `A` maps into `noetherianTraceRing R A S`. -/
theorem numeratorRingHom_mem_noetherianTraceRing (a : A) :
    (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) a :
      IsPrimeRing.PosnerQuotient A) ∈ noetherianTraceRing R A S :=
  Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)

private lemma primeLeftCharpolyCoeff_mem_noetherianTraceCenter {w : List A}
    (hwS : ∀ a ∈ w, a ∈ S) (hwlen : w.length < 2 * Algebra.piDegree A)
    {k : ℕ} (hk : k ≤ Algebra.piDegree A ^ 2) :
    (primeLeftCharpolyCoeff A k w.prod : IsPrimeRing.PosnerQuotient A) ∈
      noetherianTraceCenter R A S :=
  Algebra.subset_adjoin ⟨w, hwS, hwlen, k, hk, rfl⟩

/-- If `R` is Noetherian, then `noetherianTraceCenter R A S` is a Noetherian commutative ring. -/
theorem isNoetherianRing_noetherianTraceCenter [IsNoetherianRing R] :
    IsNoetherianRing (noetherianTraceCenter R A S) := by
  classical
  let n := Algebra.piDegree A
  let idx := (Σ k : Fin (2 * n), (Fin k → S)) × Fin (n ^ 2 + 1)
  let φ : idx → noetherianTraceCenter R A S := fun ⟨⟨k, f⟩, j⟩ ↦
    ⟨(primeLeftCharpolyCoeff A j (List.ofFn fun i ↦ (f i).1).prod : IsPrimeRing.PosnerQuotient A),
      primeLeftCharpolyCoeff_mem_noetherianTraceCenter R A S (fun a ha ↦ by
        rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; exact (f i).2)
        (by simp [n]) (Nat.le_of_lt_succ j.2)⟩
  have hfg : (⊤ : Subalgebra R (noetherianTraceCenter R A S)).FG := by
    refine ⟨Finset.univ.image φ, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx : x.1 ∈ noetherianTraceCenter R A S := x.2
    have hsub : noetherianTraceCenter R A S ≤
        Subalgebra.map (noetherianTraceCenter R A S).val
          (Algebra.adjoin R (Finset.univ.image φ : Set (noetherianTraceCenter R A S))) := by
      refine Algebra.adjoin_le ?_
      rintro q ⟨w, hwS, hwlen, k, hk, rfl⟩
      let i₀ : idx := ⟨⟨⟨w.length, hwlen⟩, fun i ↦ ⟨w[i.1], hwS _ (List.getElem_mem i.2)⟩⟩,
        ⟨k, Nat.lt_succ_of_le hk⟩⟩
      have hof : (List.ofFn fun i : Fin w.length ↦ w[i.1]) = w := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp
      refine ⟨φ i₀, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ
        (Finset.mem_univ i₀))), ?_⟩
      change (primeLeftCharpolyCoeff A k (List.ofFn fun i : Fin w.length ↦ w[i.1]).prod :
        IsPrimeRing.PosnerQuotient A) = _
      rw [hof]
    obtain ⟨y, hy, hyx⟩ := hsub hx
    have hy' : y = x := Subtype.ext hyx
    rwa [← hy']
  have _ : Algebra.FiniteType R (noetherianTraceCenter R A S) := ⟨hfg⟩
  exact Algebra.FiniteType.isNoetherianRing R (noetherianTraceCenter R A S)

private lemma ringHom_lift_int {B C : Type*} [Ring B] [Ring C] (φ : B →+* C) {X : Type*}
    (v : X → B) (f : FreeAlgebra ℤ X) :
    φ (@FreeAlgebra.lift ℤ X _ B _ (Ring.toIntAlgebra B) v f) =
      @FreeAlgebra.lift ℤ X _ C _ (Ring.toIntAlgebra C) (φ ∘ v) f := by
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  let _ : Algebra ℤ C := Ring.toIntAlgebra C
  let φa : B →ₐ[ℤ] C :=
    { φ with commutes' := fun _ ↦ by simp }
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

private noncomputable def localAltRazmyslovMap (K : Type*) {B : Type*} [CommRing K] [Ring B]
    [Algebra K B] (n : ℕ) (y : Fin (n ^ 2 - 1) → B) (w : AltRazmyslovRestVar n → B) :
    AlternatingMap K B B (Fin (n ^ 2)) where
  toFun x := altRazmyslovEval n x y w
  map_update_add' := @fun _ x i a b ↦ by convert altRazmyslovEval_update_add x i a b y w
  map_update_smul' := @fun _ x i r a ↦ by convert altRazmyslovEval_update_smul x i r a y w
  map_eq_zero_of_eq' x i j hxy hij := altRazmyslovEval_eq_zero_of_eq hij hxy y w

private lemma exists_altRazmyslovEval_ne_zero_of_isPrimeRing :
    ∃ (x : Fin (Algebra.piDegree A ^ 2) → A) (y : Fin (Algebra.piDegree A ^ 2 - 1) → A)
      (w : AltRazmyslovRestVar (Algebra.piDegree A) → A),
      altRazmyslovEval (Algebra.piDegree A) x y w ≠ 0 := by
  by_contra! hzero
  apply altRazmyslovCenterIdeal_ne_bot_of_isPrimeRing A
  rw [altRazmyslovCenterIdeal_def, eq_bot_iff, Ideal.span_le]
  rintro z ⟨x, y, w, hzw⟩
  exact Ideal.mem_bot.mpr (Subtype.ext (hzw.symm.trans (hzero x y w)))

private lemma primeLeftCharpolyCoeff_eq {k : ℕ} (hk : k ≤ Algebra.piDegree A ^ 2) (a : A) :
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

private lemma primeLeftCharpoly_coeff_eq_signed_coeff (u : A) {j : ℕ}
    (hj : j < Algebra.piDegree A ^ 2) :
    (primeLeftCharpoly A u).coeff j =
      ((-1 : ℤ) ^ (Algebra.piDegree A ^ 2 - j) : ℤ) •
        primeLeftCharpolyCoeff A (Algebra.piDegree A ^ 2 - j) u := by
  have hk : Algebra.piDegree A ^ 2 - j ≤ Algebra.piDegree A ^ 2 := Nat.sub_le _ _
  rw [primeLeftCharpolyCoeff_eq A hk u, Nat.sub_sub_self (le_of_lt hj), zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← mul_pow]
  simp

/-- If `S` generates `A` as an `R`-algebra, then `noetherianTraceRing R A S` is finitely generated
as a module over `noetherianTraceCenter R A S`. -/
theorem moduleFinite_noetherianTraceRing (hS : Algebra.adjoin R (S : Set A) = ⊤) :
    Module.Finite (noetherianTraceCenter R A S) (noetherianTraceRing R A S) := by
  classical
  let C₀ := noetherianTraceCenter R A S
  let B := noetherianTraceRing R A S
  let ι := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)
  let n := Algebra.piDegree A
  obtain ⟨hn, hmin, c, hc1, hsat⟩ := exists_monic_multilinear_satisfiesPoly_of_isPrimeRing (A := A)
  let eMin : Fin (Algebra.minPIDegree A) ≃ Fin (2 * n) := finCongr hmin
  let c' : Equiv.Perm (Fin (2 * n)) → ℤ := fun σ ↦ c (eMin.symm.permCongr σ)
  have hc'1 : c' 1 = 1 := by
    change c (eMin.symm.permCongr 1) = 1
    rw [show eMin.symm.permCongr 1 = 1 from Equiv.ext fun i ↦ by simp, hc1]
  have hsat' : @Algebra.SatisfiesPoly ℤ (Fin (2 * n)) A _ _ (Ring.toIntAlgebra A)
      (FreeAlgebra.multilinearPoly ℤ c') := by
    intro v
    rw [FreeAlgebra.lift_multilinearPoly]
    have hsatv := hsat (v ∘ eMin)
    rw [FreeAlgebra.lift_multilinearPoly] at hsatv
    have heq : (∑ σ : Equiv.Perm (Fin (2 * n)), c' σ •
        (List.ofFn fun i : Fin (2 * n) ↦ v (σ i)).prod) =
        ∑ τ : Equiv.Perm (Fin (Algebra.minPIDegree A)), c τ •
          (List.ofFn fun i : Fin (Algebra.minPIDegree A) ↦ v (eMin (τ i))).prod := by
      refine Fintype.sum_equiv eMin.symm.permCongr _ _ fun σ ↦ ?_
      congr 1
      have hlist : (List.ofFn fun i : Fin (2 * n) ↦ v (σ i)) =
          List.ofFn fun i : Fin (Algebra.minPIDegree A) ↦
            v (eMin ((eMin.symm.permCongr σ) i)) := by
        apply List.ext_getElem
        · dsimp only [n]; simp [hmin]
        · intro i hi₁ hi₂
          simp only [List.getElem_ofFn, Equiv.permCongr_apply, Equiv.symm_symm,
            Equiv.apply_symm_apply]
          congr 2
      rw [hlist]
    rw [heq]; exact hsatv
  have hsatQ : @Algebra.SatisfiesPoly ℤ (Fin (2 * n)) (IsPrimeRing.PosnerQuotient A) _ _
      (Ring.toIntAlgebra (IsPrimeRing.PosnerQuotient A)) (FreeAlgebra.multilinearPoly ℤ c') := by
    have hsatQ0 := IsPrimeRing.satisfiesPoly_posnerQuotient_of_multilinear hsat'
    have heq : (OreLocalization.instAlgebra :
        Algebra ℤ (IsPrimeRing.PosnerQuotient A)) =
        Ring.toIntAlgebra (IsPrimeRing.PosnerQuotient A) := Subsingleton.elim _ _
    rwa [← heq]
  have hsatB : @Algebra.SatisfiesPoly ℤ (Fin (2 * n)) B _ _ (Ring.toIntAlgebra B)
      (FreeAlgebra.multilinearPoly ℤ c') :=
    satisfiesPoly_int_of_subalgebra B hsatQ
  let l := S.card
  let eS : Fin l ≃ S := S.equivFin.symm
  let g : Fin l → B := fun i ↦ ⟨ι (eS i).1, numeratorRingHom_mem_noetherianTraceRing R A S _⟩
  have hg : Algebra.adjoin C₀ (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨b, hb⟩ _
    let ιB : A →ₐ[R] B :=
      { toRingHom := (OreLocalization.numeratorRingHom
          (S := IsPrimeRing.centerNonZero A)).codRestrict B.toSubring
          (numeratorRingHom_mem_noetherianTraceRing R A S)
        commutes' := fun _ ↦ Subtype.ext rfl }
    have hA_mem : ∀ a : A, ιB a ∈ Algebra.adjoin C₀ (Set.range g) := fun a ↦ by
      have ha : a ∈ Algebra.adjoin R (S : Set A) := hS ▸ Algebra.mem_top
      refine Algebra.adjoin_induction (p := fun x _ ↦ ιB x ∈ Algebra.adjoin C₀ (Set.range g))
        (fun s hs ↦ Algebra.subset_adjoin ⟨eS.symm ⟨s, hs⟩, Subtype.ext <| by
          change ι (eS (eS.symm ⟨s, hs⟩)).1 = ι s
          rw [Equiv.apply_symm_apply]⟩)
        (fun r ↦ by
          have h1 : ιB (algebraMap R A r) = algebraMap C₀ B (algebraMap R C₀ r) :=
            Subtype.ext rfl
          rw [h1]
          exact Subalgebra.algebraMap_mem _ _)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Subalgebra.add_mem _ hx hy)
        (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ hx hy) ha
    have hB_le : noetherianTraceRing R A S ≤
        Subalgebra.map B.val ((Algebra.adjoin C₀ (Set.range g)).restrictScalars R) := by
      refine Algebra.adjoin_le ?_
      rintro q (hq | ⟨a, rfl⟩)
      · exact ⟨algebraMap C₀ B ⟨q, hq⟩,
          Subalgebra.algebraMap_mem (Algebra.adjoin C₀ (Set.range g)) _, rfl⟩
      · exact ⟨ιB a, hA_mem a, rfl⟩
    obtain ⟨y, hy, hyb⟩ := hB_le hb
    have hy' : y = ⟨b, hb⟩ := Subtype.ext hyb
    rwa [← hy']
  refine moduleFinite_of_satisfiesPoly_int_multilinear_of_isIntegral_words g hg
    (by omega : 1 ≤ 2 * n) c' hc'1 hsatB ?_
  intro w hw1 hw2
  let uA : A := (w.map fun i ↦ (eS i).1).prod
  have hprod : (w.map g).prod =
      ⟨ι uA, numeratorRingHom_mem_noetherianTraceRing R A S uA⟩ := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_list_prod, List.map_map]
    change (w.map (ι ∘ fun i ↦ (eS i).1)).prod = ι uA
    rw [← List.map_map, map_list_prod]
  rw [hprod]
  have hw'S : ∀ a ∈ w.map (fun i ↦ (eS i).1), a ∈ S := fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact (eS i).2
  have hw'len : (w.map fun i ↦ (eS i).1).length < 2 * n := by simpa using hw2
  let cCoeff : ℕ → C₀ := fun j ↦
    if hj : j < n ^ 2 then
      ⟨((-1 : ℤ) ^ (n ^ 2 - j) : ℤ) •
          (primeLeftCharpolyCoeff A (n ^ 2 - j) uA : IsPrimeRing.PosnerQuotient A),
        Subalgebra.zsmul_mem C₀
          (primeLeftCharpolyCoeff_mem_noetherianTraceCenter R A S hw'S hw'len
            (Nat.sub_le _ _)) _⟩
    else 0
  let p : Polynomial C₀ :=
    Polynomial.X ^ (n ^ 2) + ∑ j ∈ Finset.range (n ^ 2), Polynomial.C (cCoeff j) * Polynomial.X ^ j
  refine ⟨p, ?_, ?_⟩
  · have hdeg : (∑ j ∈ Finset.range (n ^ 2),
        Polynomial.C (cCoeff j) * Polynomial.X ^ j).degree < ((n ^ 2 : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe (n ^ 2))).mpr fun j hj ↦
        (Polynomial.degree_C_mul_X_pow_le j (cCoeff j)).trans_lt
          (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
    exact Polynomial.monic_X_pow_add hdeg
  · apply Subtype.ext
    let ιC : C₀ →+* Subring.center (IsPrimeRing.PosnerQuotient A) :=
      { toFun := fun z ↦ ⟨z.1, Subring.mem_center_iff.mpr fun q ↦
          (Subring.mem_center_iff.mp (noetherianTraceCenter_le_center R A S z.2) q)⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl }
    have hmap : p.map ιC = primeLeftCharpoly A uA := by
      refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun j ↦ ?_)
      change (p.map ιC).coeff j = (primeLeftCharpoly A uA).coeff j
      rw [Polynomial.coeff_map]
      rcases lt_trichotomy j (n ^ 2) with hj | rfl | hj
      · have hne : j ≠ n ^ 2 := ne_of_lt hj
        have hsum : (∑ k ∈ Finset.range (n ^ 2),
            Polynomial.C (cCoeff k) * Polynomial.X ^ k).coeff j = cCoeff j := by
          rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            simp [hkj.symm]
          · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, hne, ↓reduceIte, zero_add, hsum]
        rw [primeLeftCharpoly_coeff_eq_signed_coeff A uA hj]
        apply Subtype.ext
        dsimp only [cCoeff]
        split_ifs with h
        · simp [ιC, n, zsmul_eq_mul]
        · exact absurd hj h
      · have hmon := monic_primeLeftCharpoly A uA
        have hnd : (primeLeftCharpoly A uA).natDegree = n ^ 2 := natDegree_primeLeftCharpoly A uA
        have htop : (primeLeftCharpoly A uA).coeff (n ^ 2) = 1 := by
          rw [← hnd]; exact hmon.leadingCoeff
        have hsum : (∑ k ∈ Finset.range (n ^ 2),
            Polynomial.C (cCoeff k) * Polynomial.X ^ k).coeff (n ^ 2) = 0 := by
          rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
          intro k hk
          simp [ne_of_gt (Finset.mem_range.mp hk)]
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte, hsum, add_zero,
          map_one]
        exact htop.symm
      · have hne : j ≠ n ^ 2 := ne_of_gt hj
        have hnd : (primeLeftCharpoly A uA).natDegree = n ^ 2 := natDegree_primeLeftCharpoly A uA
        have hzero : (primeLeftCharpoly A uA).coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hnd ▸ hj)
        have hsum : (∑ k ∈ Finset.range (n ^ 2),
            Polynomial.C (cCoeff k) * Polynomial.X ^ k).coeff j = 0 := by
          rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_zero]
          intro k hk
          simp [ne_of_gt ((Finset.mem_range.mp hk).trans hj)]
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, hne, ↓reduceIte, zero_add, hsum,
          map_zero]
        exact hzero.symm
    have hval : ((Polynomial.aeval (⟨ι uA,
        numeratorRingHom_mem_noetherianTraceRing R A S uA⟩ : B) p : B) :
        IsPrimeRing.PosnerQuotient A) =
        Polynomial.aeval (ι uA) (p.map ιC) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      change B.val.toRingHom
          (Polynomial.eval₂ (algebraMap C₀ B) ⟨ι uA,
            numeratorRingHom_mem_noetherianTraceRing R A S uA⟩ p) =
          Polynomial.eval₂ (algebraMap (Subring.center (IsPrimeRing.PosnerQuotient A))
            (IsPrimeRing.PosnerQuotient A)) (ι uA) (p.map ιC)
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
      rfl
    change ((Polynomial.aeval (⟨ι uA,
        numeratorRingHom_mem_noetherianTraceRing R A S uA⟩ : B) p : B) :
        IsPrimeRing.PosnerQuotient A) = 0
    rw [hval, hmap, aeval_primeLeftCharpoly]

/-- If `R` is Noetherian and `S` generates `A` as an `R`-algebra, then `noetherianTraceRing R A S`
is left Noetherian. -/
theorem isNoetherianRing_noetherianTraceRing [IsNoetherianRing R]
    (hS : Algebra.adjoin R (S : Set A) = ⊤) :
    IsNoetherianRing (noetherianTraceRing R A S) := by
  have _ := isNoetherianRing_noetherianTraceCenter R A S
  have _ := moduleFinite_noetherianTraceRing R A S hS
  exact isNoetherianRing_iff.mpr (isNoetherian_of_tower (noetherianTraceCenter R A S) inferInstance)

/-- If `R` is Noetherian and `S` generates `A` as an `R`-algebra, then `noetherianTraceRing R A S`
is right Noetherian (`IsNoetherianRing (noetherianTraceRing R A S)ᵐᵒᵖ`). -/
theorem isNoetherianRing_mulOpposite_noetherianTraceRing [IsNoetherianRing R]
    (hS : Algebra.adjoin R (S : Set A) = ⊤) :
    IsNoetherianRing (noetherianTraceRing R A S)ᵐᵒᵖ := by
  have _ := isNoetherianRing_noetherianTraceCenter R A S
  have _ := moduleFinite_noetherianTraceRing R A S hS
  have _ : Module.Finite (noetherianTraceCenter R A S) (noetherianTraceRing R A S)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv (noetherianTraceCenter R A S))
  exact isNoetherianRing_iff.mpr (isNoetherian_of_tower (noetherianTraceCenter R A S) inferInstance)

variable {R A S}

private lemma noetherianTraceRing_toSubring_le_leftTraceRing :
    (noetherianTraceRing R A S).toSubring ≤ leftTraceRing A := by
  let L : Subalgebra R (IsPrimeRing.PosnerQuotient A) :=
    { (leftTraceRing A) with
      algebraMap_mem' := fun r ↦ by
        change (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
          (algebraMap R A r) : IsPrimeRing.PosnerQuotient A) ∈ leftTraceRing A
        exact numeratorRingHom_mem_leftTraceRing (algebraMap R A r) }
  change noetherianTraceRing R A S ≤ L
  refine Algebra.adjoin_le ?_
  rintro q (hq | ⟨a, rfl⟩)
  · have hC : noetherianTraceCenter R A S ≤ L := by
      refine Algebra.adjoin_le ?_
      rintro q ⟨w, _, _, k, hk, rfl⟩
      exact primeLeftCharpolyCoeff_mem_leftTraceRing k w.prod
    exact hC hq
  · exact numeratorRingHom_mem_leftTraceRing a

/-- **Braun's trace-ring conductor property**: for every
`c ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A)` and every `b ∈ noetherianTraceRing R A S`,
`ι c.1 * b ∈ Set.range ι`. -/
theorem altRazmyslovCenterIdeal_mul_noetherianTraceRing_le {c : Subring.center A}
    (hc : c ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A))
    {b : IsPrimeRing.PosnerQuotient A} (hb : b ∈ noetherianTraceRing R A S) :
    (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) c.1 :
      IsPrimeRing.PosnerQuotient A) * b ∈
      Set.range (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)) :=
  altRazmyslovCenterIdeal_mul_leftTraceRing_le hc
    (noetherianTraceRing_toSubring_le_leftTraceRing hb)

end NoetherianTraceRing

/-- **Existence of a Noetherian trace ring for prime affine `PI`-algebras**: every prime
finite-type `PI`-algebra `A` over a commutative Noetherian ring `R` admits a finite generating set
`S : Finset A` whose trace ring `noetherianTraceRing R A S` is module-finite over the Noetherian
central subalgebra `noetherianTraceCenter R A S`, both left and right Noetherian, contains `A`, and
satisfies the Razmyslov–Braun central conductor property. -/
theorem exists_noetherianTraceRing_of_isPrimeRing (R : Type u) (A : Type v) [CommRing R]
    [IsNoetherianRing R] [Ring A] [Algebra R A] [Algebra.FiniteType R A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] :
    ∃ (S : Finset A),
      Algebra.adjoin R (S : Set A) = ⊤ ∧
        IsNoetherianRing (noetherianTraceCenter R A S) ∧
        Module.Finite (noetherianTraceCenter R A S) (noetherianTraceRing R A S) ∧
        IsNoetherianRing (noetherianTraceRing R A S) ∧
        IsNoetherianRing (noetherianTraceRing R A S)ᵐᵒᵖ ∧
        (∀ a : A, (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) a :
          IsPrimeRing.PosnerQuotient A) ∈ noetherianTraceRing R A S) ∧
        ∀ c ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A),
          ∀ b ∈ noetherianTraceRing R A S,
            (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) c.1 :
              IsPrimeRing.PosnerQuotient A) * b ∈
              Set.range (OreLocalization.numeratorRingHom
                (S := IsPrimeRing.centerNonZero A) (R := A)) := by
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R A).FG)
  exact ⟨S, hS, isNoetherianRing_noetherianTraceCenter R A S,
    moduleFinite_noetherianTraceRing R A S hS,
    isNoetherianRing_noetherianTraceRing R A S hS,
    isNoetherianRing_mulOpposite_noetherianTraceRing R A S hS,
    numeratorRingHom_mem_noetherianTraceRing R A S,
    fun _ hc _ hb ↦ altRazmyslovCenterIdeal_mul_noetherianTraceRing_le hc hb⟩

scoped instance instIsPIQuotient {A : Type*} [Ring A] [Algebra.IsPI ℤ A] (P : TwoSidedIdeal A) :
    @Algebra.IsPI ℤ (A ⧸ P) _ _ (Ring.toIntAlgebra (A ⧸ P)) := by
  let _ : Algebra ℤ A := Ring.toIntAlgebra A
  let _ : Algebra ℤ (A ⧸ P) := Ring.toIntAlgebra (A ⧸ P)
  refine Algebra.IsPI.of_surjective (A := A) (B := A ⧸ P)
    { TwoSidedIdeal.Quotient.mkRingHom P with commutes' := fun _ ↦ by simp }
    (fun y ↦ by
      obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective P y
      exact ⟨a, TwoSidedIdeal.Quotient.coe_mkRingHom P ▸ rfl⟩)

/-! ### 2. Jacobson Radical of Finitely Generated PI Algebras (Amitsur 1957, Braun 1984 §3) -/

section JacobsonRadicalPI

private lemma jacobson_map_le_of_surjective {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (hφ : Function.Surjective φ) {x : A} (hx : x ∈ Ring.jacobson A) :
    φ x ∈ Ring.jacobson B := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff] at hx ⊢
  intro y
  obtain ⟨a, rfl⟩ := hφ y
  obtain ⟨z, hz⟩ := hx a
  refine ⟨φ z, ?_⟩
  rw [Ideal.mem_bot] at hz ⊢
  simpa [map_sub, map_add, map_mul] using congrArg φ hz

@[instance_reducible]
private def subringCenterAlgebra (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    Algebra R (Subring.center A) :=
  { smul := fun r z ↦ ⟨algebraMap R A r * z.1,
      Subring.mul_mem _ (Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes r a).symm) z.2⟩
    algebraMap :=
      { toFun := fun r ↦ ⟨algebraMap R A r,
          Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes r a).symm⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    commutes' := fun _ _ ↦ mul_comm _ _
    smul_def' := fun _ _ ↦ rfl }

private lemma finiteType_localizationAway (R A : Type*) [CommRing R] [IsNoetherianRing R]
    [Ring A] [Algebra R A] [Algebra.FiniteType R A] (c : Subring.center A)
    {m : ℕ} (hm : 1 ≤ m)
    (b : Module.Basis (Fin m) (Localization.Away c) (Localization.Away c ⊗[Subring.center A] A)) :
    let _ := subringCenterAlgebra R A
    Algebra.FiniteType R (Localization.Away c) := by
  classical
  let Z := Subring.center A
  let Zc := Localization.Away c
  let Ac := Zc ⊗[Z] A
  let _ : Algebra R Z := subringCenterAlgebra R A
  have _ : IsScalarTower R Z A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra R Ac := Algebra.TensorProduct.leftAlgebra
  have hAc_fg : (⊤ : Subalgebra R Ac).FG := by
    obtain ⟨S₀, hS₀⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R A).FG)
    let ιA : A →ₐ[R] Ac :=
      { (Algebra.TensorProduct.includeRight : A →ₐ[Z] Ac) with
        commutes' := fun r ↦ by
          change (1 : Zc) ⊗ₜ[Z] (algebraMap Z A (algebraMap R Z r)) =
            (algebraMap Z Zc (algebraMap R Z r)) ⊗ₜ[Z] (1 : A)
          rw [← mul_one (algebraMap Z A _), ← Algebra.smul_def]
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one] }
    let uc : Ac := (IsLocalization.Away.invSelf c : Zc) ⊗ₜ[Z] (1 : A)
    let SAc : Finset Ac := insert uc (S₀.image ιA)
    refine ⟨SAc, eq_top_iff.mpr fun t _ ↦ ?_⟩
    have hA_mem : ∀ a : A, ιA a ∈ Algebra.adjoin R (SAc : Set Ac) := fun a ↦ by
      have ha : a ∈ Algebra.adjoin R (S₀ : Set A) := hS₀ ▸ Algebra.mem_top
      refine Algebra.adjoin_induction
        (p := fun v _ ↦ ιA v ∈ Algebra.adjoin R (SAc : Set Ac))
        (fun s hs ↦ Algebra.subset_adjoin
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ιA hs))))
        (fun r ↦ by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _)
        (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Subalgebra.add_mem _ hx hy)
        (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ hx hy) ha
    have huc_mem : uc ∈ Algebra.adjoin R (SAc : Set Ac) :=
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    refine TensorProduct.inductionOn t
      (fun z a ↦ ?_)
      (fun _ _ hx hy ↦ Subalgebra.add_mem _ hx hy)
    obtain ⟨k, z₀, hk⟩ := IsLocalization.Away.surj c z
    have hzk : z = algebraMap Z Zc z₀ * (IsLocalization.Away.invSelf c : Zc) ^ k := by
      have hk' := congrArg (· * (IsLocalization.Away.invSelf c : Zc) ^ k) hk
      rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one] at hk'
      exact hk'
    have hpow : ∀ m : ℕ, ((IsLocalization.Away.invSelf c : Zc) ^ m) ⊗ₜ[Z] (1 : A) = uc ^ m := by
      intro m
      induction m with
      | zero => rfl
      | succ s ih =>
        rw [pow_succ, pow_succ, ← ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hmul : z ⊗ₜ[Z] a = uc ^ k * ιA (z₀.1 * a) := by
      rw [hzk, show algebraMap Z Zc z₀ * (IsLocalization.Away.invSelf c : Zc) ^ k =
          (IsLocalization.Away.invSelf c : Zc) ^ k * algebraMap Z Zc z₀ from mul_comm _ _]
      calc ((IsLocalization.Away.invSelf c : Zc) ^ k * algebraMap Z Zc z₀) ⊗ₜ[Z] a
        _ = ((IsLocalization.Away.invSelf c : Zc) ^ k * algebraMap Z Zc z₀) ⊗ₜ[Z] (1 * a) := by
            rw [one_mul]
        _ = (((IsLocalization.Away.invSelf c : Zc) ^ k) ⊗ₜ[Z] (1 : A)) *
              (algebraMap Z Zc z₀ ⊗ₜ[Z] a) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul]
        _ = uc ^ k * ((algebraMap Z Zc z₀ * (1 : Zc)) ⊗ₜ[Z] a) := by
            rw [hpow k, mul_one]
        _ = uc ^ k * ((1 : Zc) ⊗ₜ[Z] (z₀ • a)) := by
            rw [← Algebra.smul_def, TensorProduct.smul_tmul]
        _ = uc ^ k * ιA (z₀.1 * a) := rfl
    rw [hmul]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ huc_mem k) (hA_mem _)
  have hZc_inj : Function.Injective (algebraMap Zc Ac) := by
    intro r₁ r₂ hr
    have h0 : algebraMap Zc Ac (r₁ - r₂) = 0 := by rw [map_sub, hr, sub_self]
    have i₀ : Fin m := ⟨0, hm⟩
    have h1 := congrArg (fun u ↦ b.repr u i₀) (congrArg (· * b i₀) h0)
    rw [zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, ← Algebra.smul_def,
      map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one] at h1
    exact sub_eq_zero.mp h1
  have _ : Module.Finite Zc Ac := Module.Finite.of_basis b
  exact ⟨PaperLib.Algebra.fg_of_fg_of_fg_noncomm R Zc Ac hAc_fg
    (Module.Finite.fg_top (R := Zc) (M := Ac)) hZc_inj⟩

private lemma localization_tensor_ne_zero {A : Type*} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (c : Subring.center A) (hc0 : c ≠ 0) {j : A} (hj0 : j ≠ 0) :
    (1 : Localization.Away c) ⊗ₜ[Subring.center A] j ≠ 0 := by
  let Z := Subring.center A
  let Zc := Localization.Away c
  let ι := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)
  let Q := IsPrimeRing.PosnerQuotient A
  let ZQ := Subring.center Q
  let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
  let fZ : Z →+* ZQ :=
    { toFun := fun z ↦ ⟨ι z.1, OreLocalization.numeratorRingHom_mem_center z.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hfc : IsUnit (fZ c) := by
    refine IsUnit.mk0 (fZ c) fun h0 ↦ hc0 (Subtype.ext ?_)
    have h0' : ι c.1 = 0 := congrArg Subtype.val h0
    exact IsPrimeRing.numeratorRingHom_centerNonZero_injective A (h0'.trans (map_zero ι).symm)
  let fZc : Zc →+* ZQ := IsLocalization.Away.lift c hfc
  let fZcAlg : Zc →ₐ[Z] Q :=
    { (Subring.center Q).subtype.comp fZc with
      commutes' := fun z ↦ by
        change ((fZc (algebraMap Z Zc z) : ZQ) : Q) = algebraMap Z Q z
        rw [IsLocalization.Away.lift_eq]
        rfl }
  let ιAlg : A →ₐ[Z] Q := { ι with commutes' := fun _ ↦ rfl }
  let ψQ : Zc ⊗[Z] A →ₐ[Z] Q :=
    Algebra.TensorProduct.lift fZcAlg ιAlg fun zc a ↦ by
      change (fZc zc).1 * ι a = ι a * (fZc zc).1
      exact (Subring.mem_center_iff.mp (fZc zc).2 (ι a)).symm
  intro h0
  have h0' := congrArg ψQ h0
  have hval : ψQ ((1 : Zc) ⊗ₜ[Z] j) = ι j := by
    change fZcAlg 1 * ιAlg j = ι j
    rw [map_one, one_mul]; rfl
  rw [map_zero, hval] at h0'
  exact hj0 (IsPrimeRing.numeratorRingHom_centerNonZero_injective A
    (h0'.trans (map_zero ι).symm))

private lemma maximal_fiber_ne_zero {Zc Ac : Type*} [CommRing Zc] [Ring Ac] [Algebra Zc Ac]
    {m : ℕ} (b : Module.Basis (Fin m) Zc Ac) (𝔪 : Ideal Zc)
    {u : Ac} {i₀ : Fin m} (hr₀ : b.repr u i₀ ∉ 𝔪) :
    (1 : Zc ⧸ 𝔪) ⊗ₜ[Zc] u ≠ 0 := by
  let K := Zc ⧸ 𝔪
  let gK : Ac →ₗ[Zc] K := (Ideal.Quotient.mkₐ Zc 𝔪).toLinearMap.comp (b.coord i₀)
  let ψK : K ⊗[Zc] Ac →ₗ[Zc] K :=
    TensorProduct.lift
      { toFun := fun k ↦
          { toFun := fun v ↦ k * gK v
            map_add' := fun _ _ ↦ by rw [map_add, mul_add]
            map_smul' := fun r v ↦ by
              change k * gK (r • v) = r • (k * gK v)
              rw [map_smul, Algebra.smul_def, Algebra.smul_def, ← mul_assoc,
                mul_comm k (algebraMap Zc K r), mul_assoc] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
        map_smul' := fun r k ↦ LinearMap.ext fun v ↦ by
          change (r • k) * gK v = r • (k * gK v)
          rw [smul_mul_assoc] }
  intro h0
  have h0' := congrArg ψK h0
  rw [map_zero] at h0'
  change (1 : K) * Ideal.Quotient.mk 𝔪 (b.repr u i₀) = 0 at h0'
  rw [one_mul, Ideal.Quotient.eq_zero_iff_mem] at h0'
  exact hr₀ h0'

private lemma maximal_fiber_ubar_eq (R A : Type*) [CommRing R] [IsJacobsonRing R]
    [Ring A] [Algebra R A] (c : Subring.center A)
    (𝔪 : Ideal (Localization.Away c)) [𝔪.IsMaximal] :
    let _ := subringCenterAlgebra R A
    Algebra.FiniteType R (Localization.Away c) →
    ∃ p : Polynomial R, 1 ≤ p.natDegree ∧
      Ideal.Quotient.mk 𝔪 (IsLocalization.Away.invSelf c : Localization.Away c) =
        - ∑ k ∈ Finset.range p.natDegree,
          algebraMap R (Localization.Away c ⧸ 𝔪) (p.coeff k) *
            (Ideal.Quotient.mk 𝔪 (algebraMap (Subring.center A) (Localization.Away c) c)) ^
              (p.natDegree - 1 - k) := by
  dsimp only
  intro hft
  let Z := Subring.center A
  let Zc := Localization.Away c
  let K := Zc ⧸ 𝔪
  let _ : Algebra R Z := subringCenterAlgebra R A
  let _ : Field K := Ideal.Quotient.field 𝔪
  have _ : Algebra.FiniteType R K :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R 𝔪) Ideal.Quotient.mk_surjective
  have _ : Module.Finite R K := finite_of_finite_type_of_isJacobsonRing R K
  let ubar : K := Ideal.Quotient.mk 𝔪 (IsLocalization.Away.invSelf c : Zc)
  obtain ⟨p, hp_mon, hp_eval⟩ := (Algebra.IsIntegral.isIntegral ubar : IsIntegral R ubar)
  have hm_pos : 1 ≤ p.natDegree := by
    by_contra! hm0
    have hdeg0 : p.natDegree = 0 := by omega
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hdeg0
    rw [hp1, Polynomial.eval₂_one] at hp_eval
    exact one_ne_zero hp_eval
  let cbar : K := Ideal.Quotient.mk 𝔪 (algebraMap Z Zc c)
  have hcu : cbar * ubar = 1 := by
    change Ideal.Quotient.mk 𝔪 (algebraMap Z Zc c) *
        Ideal.Quotient.mk 𝔪 (IsLocalization.Away.invSelf c : Zc) = 1
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  refine ⟨p, hm_pos, ?_⟩
  have hp_split : p = Polynomial.X ^ p.natDegree +
      ∑ k ∈ Finset.range p.natDegree, Polynomial.C (p.coeff k) * Polynomial.X ^ k := by
    have h1 := Polynomial.as_sum_range_C_mul_X_pow p
    rw [Finset.sum_range_succ, ← Polynomial.leadingCoeff, hp_mon.leadingCoeff, map_one,
      one_mul, add_comm] at h1
    exact h1
  have hev := congrArg (cbar ^ (p.natDegree - 1) * ·) hp_eval
  rw [mul_zero] at hev
  have hev2 : cbar ^ (p.natDegree - 1) * Polynomial.eval₂ (algebraMap R K) ubar p =
      ubar + ∑ k ∈ Finset.range p.natDegree,
        algebraMap R K (p.coeff k) * cbar ^ (p.natDegree - 1 - k) := by
    conv_lhs => rhs; rw [hp_split]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      ← Polynomial.coe_eval₂RingHom, map_sum]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_add, Finset.mul_sum]
    congr 1
    · calc cbar ^ (p.natDegree - 1) * ubar ^ p.natDegree
        _ = cbar ^ (p.natDegree - 1) * (ubar ^ (p.natDegree - 1) * ubar) := by
            rw [← pow_succ, Nat.sub_add_cancel hm_pos]
        _ = (cbar * ubar) ^ (p.natDegree - 1) * ubar := by
            rw [← mul_assoc, ← mul_pow]
        _ = ubar := by rw [hcu, one_pow, one_mul]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < p.natDegree := Finset.mem_range.mp hk
      calc cbar ^ (p.natDegree - 1) * (algebraMap R K (p.coeff k) * ubar ^ k)
        _ = algebraMap R K (p.coeff k) * (cbar ^ (p.natDegree - 1) * ubar ^ k) := by ring
        _ = algebraMap R K (p.coeff k) *
              (cbar ^ (p.natDegree - 1 - k) * (cbar * ubar) ^ k) := by
            congr 1
            rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        _ = algebraMap R K (p.coeff k) * cbar ^ (p.natDegree - 1 - k) := by
            rw [hcu, one_pow, mul_one]
  rw [hev2] at hev
  exact eq_neg_of_add_eq_zero_left hev

private lemma tmul_localization_mul {A : Type*} [Ring A] (c z₀ : Subring.center A)
    (m : ℕ) (a : A) :
    let Z := Subring.center A
    let Zc := Localization.Away c
    ((IsLocalization.Away.invSelf c : Zc) ^ m * algebraMap Z Zc z₀) ⊗ₜ[Z] a =
      (((IsLocalization.Away.invSelf c : Zc) ^ m) ⊗ₜ[Z] (1 : A)) *
        ((1 : Zc) ⊗ₜ[Z] (z₀.1 * a)) := by
  dsimp only
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm,
    ← Algebra.smul_def, TensorProduct.smul_tmul]
  rfl

private lemma tmul_alg_elem {A : Type*} [Ring A] (c z : Subring.center A) :
    (algebraMap (Subring.center A) (Localization.Away c) z) ⊗ₜ[Subring.center A] (1 : A) =
      (1 : Localization.Away c) ⊗ₜ[Subring.center A] z.1 := by
  let Z := Subring.center A
  let Zc := Localization.Away c
  change (algebraMap Z Zc z) ⊗ₜ[Z] (1 : A) = (1 : Zc) ⊗ₜ[Z] z.1
  rw [← mul_one (algebraMap Z Zc z), ← Algebra.smul_def, TensorProduct.smul_tmul]
  change (1 : Zc) ⊗ₜ[Z] (z.1 * 1) = (1 : Zc) ⊗ₜ[Z] z.1
  rw [mul_one]

private lemma tmul_K_mul_cbar_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (c : Subring.center A) (𝔪 : Ideal (Localization.Away c)) (r : R) (m : ℕ) :
    let _ := subringCenterAlgebra R A
    let Z := Subring.center A
    let Zc := Localization.Away c
    let K := Zc ⧸ 𝔪
    let cbar : K := Ideal.Quotient.mk 𝔪 (algebraMap Z Zc c)
    (algebraMap R K r * cbar ^ m) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (1 : A)) =
      ((1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] algebraMap R A r)) *
        ((cbar ^ m) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (1 : A))) := by
  dsimp only
  let Z := Subring.center A
  let Zc := Localization.Away c
  let K := Zc ⧸ 𝔪
  let _ : Algebra R Z := subringCenterAlgebra R A
  let cbar : K := Ideal.Quotient.mk 𝔪 (algebraMap Z Zc c)
  have hr1 : algebraMap R K r = (algebraMap Z Zc (algebraMap R Z r)) • (1 : K) := by
    rw [← (Ideal.Quotient.mk 𝔪).map_one]
    change Ideal.Quotient.mk 𝔪 (algebraMap Z Zc (algebraMap R Z r)) =
      (algebraMap Z Zc (algebraMap R Z r)) • Submodule.Quotient.mk (p := 𝔪) 1
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]; rfl
  rw [hr1, smul_mul_assoc, one_mul, TensorProduct.smul_tmul]
  have hr2 : algebraMap Z Zc (algebraMap R Z r) • ((1 : Zc) ⊗ₜ[Z] (1 : A)) =
      (1 : Zc) ⊗ₜ[Z] algebraMap R A r := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact tmul_alg_elem c (algebraMap R Z r)
  rw [hr2]
  calc (cbar ^ m) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] algebraMap R A r)
    _ = ((1 : K) * cbar ^ m) ⊗ₜ[Zc]
          (((1 : Zc) ⊗ₜ[Z] algebraMap R A r) * ((1 : Zc) ⊗ₜ[Z] (1 : A))) := by
        rw [one_mul]; congr 1
        exact (mul_one ((1 : Zc) ⊗ₜ[Z] algebraMap R A r)).symm
    _ = ((1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] algebraMap R A r)) *
          ((cbar ^ m) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (1 : A))) :=
        (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm

private lemma maximal_fiber_tmul_mem {A : Type*} [Ring A] (c : Subring.center A)
    (𝔪 : Ideal (Localization.Away c))
    (πSq : A →+* (Localization.Away c ⧸ 𝔪) ⊗[Localization.Away c]
      (Localization.Away c ⊗[Subring.center A] A))
    (hπ : ∀ a : A, πSq a = (1 : Localization.Away c ⧸ 𝔪) ⊗ₜ[Localization.Away c]
      ((1 : Localization.Away c) ⊗ₜ[Subring.center A] a))
    (huc : (1 : Localization.Away c ⧸ 𝔪) ⊗ₜ[Localization.Away c]
      ((IsLocalization.Away.invSelf c : Localization.Away c) ⊗ₜ[Subring.center A] (1 : A)) ∈
      Set.range πSq) :
    Function.Surjective πSq := by
  let Z := Subring.center A
  let Zc := Localization.Away c
  let K := Zc ⧸ 𝔪
  intro y
  refine TensorProduct.inductionOn y (fun k t ↦ ?_) ?_
  · obtain ⟨zk, rfl⟩ := Ideal.Quotient.mk_surjective k
    have hk_eq : Ideal.Quotient.mk 𝔪 zk ⊗ₜ[Zc] t = (1 : K) ⊗ₜ[Zc] (zk • t) := by
      have h1 : Ideal.Quotient.mk 𝔪 zk = zk • (1 : K) := by
        rw [← (Ideal.Quotient.mk 𝔪).map_one]
        change Ideal.Quotient.mk 𝔪 zk = zk • Submodule.Quotient.mk (p := 𝔪) 1
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]; rfl
      rw [h1, TensorProduct.smul_tmul]
    rw [hk_eq]
    refine TensorProduct.inductionOn (zk • t) (fun z a ↦ ?_) ?_
    · obtain ⟨m, z₀, hm⟩ := IsLocalization.Away.surj c z
      have hzm : z = (IsLocalization.Away.invSelf c : Zc) ^ m * algebraMap Z Zc z₀ := by
        have hm' := congrArg (· * (IsLocalization.Away.invSelf c : Zc) ^ m) hm
        rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one] at hm'
        rw [hm', mul_comm]
      have hpow1 : ∀ s : ℕ,
          ((1 : K) ⊗ₜ[Zc] ((IsLocalization.Away.invSelf c : Zc) ⊗ₜ[Z] (1 : A))) ^ s =
            (1 : K) ⊗ₜ[Zc] (((IsLocalization.Away.invSelf c : Zc) ^ s) ⊗ₜ[Z] (1 : A)) := by
        intro s
        induction s with
        | zero =>
          rw [pow_zero, pow_zero]
          rfl
        | succ s ih =>
          rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have htm : (1 : K) ⊗ₜ[Zc] (z ⊗ₜ[Z] a) =
          ((1 : K) ⊗ₜ[Zc] ((IsLocalization.Away.invSelf c : Zc) ⊗ₜ[Z] (1 : A))) ^ m *
            πSq (z₀.1 * a) := by
        rw [hpow1 m, hπ (z₀.1 * a), Algebra.TensorProduct.tmul_mul_tmul, one_mul, hzm,
          tmul_localization_mul]
      obtain ⟨u, hu⟩ := huc
      refine ⟨u ^ m * (z₀.1 * a), ?_⟩
      rw [map_mul, map_pow, hu, ← htm]
    · rintro _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, TensorProduct.tmul_add]⟩
  · rintro _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩

private lemma maximal_fiber_surjective (R A : Type*) [CommRing R] [IsJacobsonRing R]
    [Ring A] [Algebra R A] (c : Subring.center A)
    (𝔪 : Ideal (Localization.Away c)) [𝔪.IsMaximal] :
    let _ := subringCenterAlgebra R A
    let Z := Subring.center A
    let Zc := Localization.Away c
    let K := Zc ⧸ 𝔪
    let πSq : A →+* K ⊗[Zc] (Zc ⊗[Z] A) :=
      { toFun := fun a ↦ (1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] a)
        map_one' := rfl
        map_mul' := fun a₁ a₂ ↦ by
          change (1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (a₁ * a₂)) =
            ((1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] a₁)) * ((1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] a₂))
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        map_zero' := by simp
        map_add' := fun a₁ a₂ ↦ by simp [TensorProduct.tmul_add] }
    Algebra.FiniteType R Zc → Function.Surjective πSq := by
  dsimp only
  intro hft
  let Z := Subring.center A
  let Zc := Localization.Away c
  let K := Zc ⧸ 𝔪
  let _ : Algebra R Z := subringCenterAlgebra R A
  let πSq : A →+* K ⊗[Zc] (Zc ⊗[Z] A) :=
    { toFun := fun a ↦ (1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] a)
      map_one' := rfl
      map_mul' := fun a₁ a₂ ↦ by
        change (1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (a₁ * a₂)) =
          ((1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] a₁)) * ((1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] a₂))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by simp
      map_add' := fun a₁ a₂ ↦ by simp [TensorProduct.tmul_add] }
  change Function.Surjective πSq
  let ubar : K := Ideal.Quotient.mk 𝔪 (IsLocalization.Away.invSelf c : Zc)
  let cbar : K := Ideal.Quotient.mk 𝔪 (algebraMap Z Zc c)
  obtain ⟨p, _, hubar_eq⟩ := maximal_fiber_ubar_eq R A c 𝔪 hft
  have hcbar_pow : ∀ m : ℕ,
      (cbar ^ m) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (1 : A)) = πSq (c.1 ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      rfl
    | succ m ih =>
      calc (cbar ^ (m + 1)) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (1 : A))
        _ = (cbar ^ m * cbar) ⊗ₜ[Zc] (((1 : Zc) ⊗ₜ[Z] (1 : A)) * ((1 : Zc) ⊗ₜ[Z] (1 : A))) := by
            rw [pow_succ, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
        _ = ((cbar ^ m) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (1 : A))) *
              (cbar ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (1 : A))) := by
            rw [← Algebra.TensorProduct.tmul_mul_tmul]
        _ = πSq (c.1 ^ m) * ((algebraMap Z Zc c • (1 : K)) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (1 : A))) := by
            rw [ih]
            congr 2
            change Ideal.Quotient.mk 𝔪 (algebraMap Z Zc c) = algebraMap Zc K (algebraMap Z Zc c) * 1
            rw [mul_one]; rfl
        _ = πSq (c.1 ^ m) * ((1 : K) ⊗ₜ[Zc] ((c • (1 : Zc)) ⊗ₜ[Z] (1 : A))) := by
            rw [TensorProduct.smul_tmul]
            congr 2
            change algebraMap Z Zc c • ((1 : Zc) ⊗ₜ[Z] (1 : A)) = (c • (1 : Zc)) ⊗ₜ[Z] (1 : A)
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def, mul_one]
        _ = πSq (c.1 ^ m) * πSq c.1 := by
            congr 1
            rw [TensorProduct.smul_tmul]
            change (1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (c.1 * 1)) =
              (1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] c.1)
            rw [mul_one]
        _ = πSq (c.1 ^ (m + 1)) := by rw [← map_mul, pow_succ]
  have huc_mem : (1 : K) ⊗ₜ[Zc] ((IsLocalization.Away.invSelf c : Zc) ⊗ₜ[Z] (1 : A)) ∈
      Set.range πSq := by
    have hu1 : (1 : K) ⊗ₜ[Zc] ((IsLocalization.Away.invSelf c : Zc) ⊗ₜ[Z] (1 : A)) =
        ubar ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (1 : A)) := by
      have hsmul : ubar = (IsLocalization.Away.invSelf c : Zc) • (1 : K) := by
        rw [← (Ideal.Quotient.mk 𝔪).map_one]
        change Ideal.Quotient.mk 𝔪 (IsLocalization.Away.invSelf c) =
          (IsLocalization.Away.invSelf c : Zc) • Submodule.Quotient.mk (p := 𝔪) 1
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]; rfl
      rw [hsmul, TensorProduct.smul_tmul]
      change (1 : K) ⊗ₜ[Zc] ((IsLocalization.Away.invSelf c : Zc) ⊗ₜ[Z] (1 : A)) =
        (1 : K) ⊗ₜ[Zc] ((IsLocalization.Away.invSelf c : Zc) • ((1 : Zc) ⊗ₜ[Z] (1 : A)))
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    let uA : A := - ∑ k ∈ Finset.range p.natDegree,
      algebraMap R A (p.coeff k) * c.1 ^ (p.natDegree - 1 - k)
    refine ⟨uA, ?_⟩
    rw [hu1]
    dsimp only [ubar]
    rw [hubar_eq]
    simp only [uA, map_neg, map_sum, map_mul, TensorProduct.neg_tmul, TensorProduct.sum_tmul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tmul_K_mul_cbar_pow c 𝔪 (p.coeff k) (p.natDegree - 1 - k), hcbar_pow]
    rfl
  exact maximal_fiber_tmul_mem c 𝔪 πSq (fun _ ↦ rfl) huc_mem

/-- **Amitsur–Braun theorem for prime affine `PI`-algebras**: over any commutative Noetherian
Jacobson ring `R`, the Jacobson radical of any finitely generated prime `PI` `R`-algebra `A`
vanishes (`Ring.jacobson A = ⊥`). -/
theorem ring_jacobson_eq_bot_of_isPrimeRing_of_finiteType (R : Type u) (A : Type v) [CommRing R]
    [IsNoetherianRing R] [IsJacobsonRing R] [Ring A] [Algebra R A] [Algebra.FiniteType R A]
    [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    Ring.jacobson A = ⊥ := by
  classical
  let n := Algebra.piDegree A
  have hn : 1 ≤ n := (IsPrimeRing.posner_theorem (A := A)).2.2.1
  have hmat : SatisfiesMatrixMultilinearIdentities A n :=
    satisfiesMatrixMultilinearIdentities_of_isPrimeRing A
  obtain ⟨x, y, w, hne0⟩ := exists_altRazmyslovEval_ne_zero_of_isPrimeRing A
  let c : Subring.center A :=
    ⟨altRazmyslovEval n x y w,
      altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hmat x y w⟩
  have hc0 : c ≠ 0 := fun h ↦ hne0 (congrArg Subtype.val h)
  let Z := Subring.center A
  let Zc := Localization.Away c
  let Ac := Zc ⊗[Z] A
  have hc_nzd : c ∈ nonZeroDivisors Z := mem_nonZeroDivisors_of_ne_zero hc0
  have hM : Submonoid.powers c ≤ nonZeroDivisors Z := by
    rintro s ⟨k, rfl⟩; exact pow_mem hc_nzd k
  have _ : IsDomain Zc := IsLocalization.isDomain_of_le_nonZeroDivisors Zc hM
  have _ : IsAzumaya Zc Ac := isAzumaya_localizationAway_of_altRazmyslovEval hn hmat x y w
  obtain ⟨b⟩ := nonempty_basis_localizationAway_of_altRazmyslovEval hn hmat x y w
  let _ : Algebra R Z := subringCenterAlgebra R A
  have hftZc : Algebra.FiniteType R Zc :=
    finiteType_localizationAway R A c (one_le_pow₀ hn) b
  have _ : IsJacobsonRing Zc := isJacobsonRing_of_finiteType (A := R) (B := Zc)
  have hsInf : sInf {𝔪 : Ideal Zc | 𝔪.IsMaximal} = ⊥ := by
    rw [← Ring.jacobson_eq_sInf_isMaximal, ← Ideal.jacobson_bot, ← Ideal.radical_eq_jacobson,
      eq_bot_iff]
    intro r hr
    rw [Ideal.mem_radical_iff] at hr
    obtain ⟨k, hk⟩ := hr
    rw [Ideal.mem_bot] at hk ⊢
    exact IsNilpotent.eq_zero ⟨k, hk⟩
  rw [eq_bot_iff]
  intro j hj
  by_contra hj0
  have h1j_ne : (1 : Zc) ⊗ₜ[Z] j ≠ 0 := localization_tensor_ne_zero c hc0 hj0
  have hex_i : ∃ i : Fin (n ^ 2), b.repr ((1 : Zc) ⊗ₜ[Z] j) i ≠ 0 := by
    by_contra! hall
    apply h1j_ne
    apply b.repr.injective
    ext i
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hex_m : ∃ 𝔪 : Ideal Zc, 𝔪.IsMaximal ∧ b.repr ((1 : Zc) ⊗ₜ[Z] j) i₀ ∉ 𝔪 := by
    by_contra! hall
    have hmem : b.repr ((1 : Zc) ⊗ₜ[Z] j) i₀ ∈ sInf {𝔪 : Ideal Zc | 𝔪.IsMaximal} :=
      Ideal.mem_sInf.mpr hall
    rw [hsInf, Ideal.mem_bot] at hmem
    exact hi₀ hmem
  obtain ⟨𝔪, h𝔪, hr₀⟩ := hex_m
  let _ : 𝔪.IsMaximal := h𝔪
  let K := Zc ⧸ 𝔪
  let Sq := K ⊗[Zc] Ac
  have hSq_simple : IsSimpleRing Sq :=
    (PaperLib.IsAzumaya.isCentral_and_isSimpleRing_baseChange_of_isMaximal Zc Ac 𝔪).2
  have hSq_jac : Ring.jacobson Sq = ⊥ := IsLeftPrimitiveRing.jacobson_eq_bot Sq
  let πSq : A →+* Sq :=
    { toFun := fun a ↦ (1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] a)
      map_one' := rfl
      map_mul' := fun a₁ a₂ ↦ by
        change (1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] (a₁ * a₂)) =
          ((1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] a₁)) * ((1 : K) ⊗ₜ[Zc] ((1 : Zc) ⊗ₜ[Z] a₂))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by simp
      map_add' := fun a₁ a₂ ↦ by simp [TensorProduct.tmul_add] }
  have hπ_ne : πSq j ≠ 0 := maximal_fiber_ne_zero b 𝔪 hr₀
  have hπ_surj : Function.Surjective πSq := maximal_fiber_surjective R A c 𝔪 hftZc
  have hmem_jac : πSq j ∈ Ring.jacobson Sq := jacobson_map_le_of_surjective πSq hπ_surj hj
  rw [hSq_jac, Ideal.mem_bot] at hmem_jac
  exact hπ_ne hmem_jac

private def quotientMkAlgHom (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (P : TwoSidedIdeal A) : A →ₐ[R] A ⧸ P :=
  { TwoSidedIdeal.Quotient.mkRingHom P with
    commutes' := fun r ↦ by
      change TwoSidedIdeal.Quotient.mkRingHom P (algebraMap R A r) = algebraMap R (A ⧸ P) r
      rw [TwoSidedIdeal.Quotient.coe_mkRingHom,
        ← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
      rfl }

private lemma quotientMkAlgHom_surjective (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (P : TwoSidedIdeal A) : Function.Surjective (quotientMkAlgHom R P) :=
  fun y ↦ by
    obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective P y
    refine ⟨a, ?_⟩
    change TwoSidedIdeal.Quotient.mkRingHom P a = TwoSidedIdeal.Quotient.mk P a
    rw [TwoSidedIdeal.Quotient.coe_mkRingHom]

/-- Over any commutative Noetherian Jacobson ring `R` and finitely generated `PI` `R`-algebra `A`,
`(⊥ : TwoSidedIdeal A).jacobson = (⊥ : TwoSidedIdeal A).primeRadical`. -/
theorem twoSidedIdeal_jacobson_bot_eq_primeRadical_of_finiteType (R : Type u) (A : Type v)
    [CommRing R] [IsNoetherianRing R] [IsJacobsonRing R] [Ring A] [Algebra R A]
    [Algebra.FiniteType R A] [Algebra.IsPI ℤ A] :
    (⊥ : TwoSidedIdeal A).jacobson = (⊥ : TwoSidedIdeal A).primeRadical := by
  refine le_antisymm ?_ (TwoSidedIdeal.primeRadical_le_jacobson ⊥)
  intro x hx
  rw [TwoSidedIdeal.mem_primeRadical_iff]
  intro P hP _
  have _ : P.IsPrime := hP
  have _ : IsPrimeRing (A ⧸ P) := TwoSidedIdeal.Quotient.instIsPrimeRing P
  have _ : Algebra.IsPI ℤ (A ⧸ P) := instIsPIQuotient P
  have _ : Algebra.FiniteType R (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (quotientMkAlgHom R P) (quotientMkAlgHom_surjective R P)
  have hjac : Ring.jacobson (A ⧸ P) = ⊥ :=
    ring_jacobson_eq_bot_of_isPrimeRing_of_finiteType R (A ⧸ P)
  have hx' : x ∈ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot, ← TwoSidedIdeal.bot_asIdeal, ← TwoSidedIdeal.asIdeal_jacobson]
    exact TwoSidedIdeal.mem_asIdeal.mpr hx
  have hmk : quotientMkAlgHom R P x ∈ Ring.jacobson (A ⧸ P) :=
    jacobson_map_le_of_surjective (quotientMkAlgHom R P).toRingHom
      (quotientMkAlgHom_surjective R P) hx'
  rw [hjac, Ideal.mem_bot] at hmk
  change TwoSidedIdeal.Quotient.mkRingHom P x = 0 at hmk
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem] at hmk
  exact hmk

/-- Over any commutative Noetherian Jacobson ring `R` and finitely generated `PI` `R`-algebra `A`,
`Ring.jacobson A = (⊥ : TwoSidedIdeal A).primeRadical.asIdeal`. -/
theorem ring_jacobson_eq_asIdeal_primeRadical_bot_of_finiteType (R : Type u) (A : Type v)
    [CommRing R] [IsNoetherianRing R] [IsJacobsonRing R] [Ring A] [Algebra R A]
    [Algebra.FiniteType R A] [Algebra.IsPI ℤ A] :
    Ring.jacobson A = (⊥ : TwoSidedIdeal A).primeRadical.asIdeal := by
  rw [← Ideal.jacobson_bot, ← TwoSidedIdeal.bot_asIdeal, ← TwoSidedIdeal.asIdeal_jacobson,
    twoSidedIdeal_jacobson_bot_eq_primeRadical_of_finiteType R A]

private lemma isNilpotent_of_mem_primeRadical_bot {A : Type*} [Ring A] {x : A}
    (hx : x ∈ (⊥ : TwoSidedIdeal A).primeRadical) : IsNilpotent x := by
  by_contra hnil
  let S : Set A := {y : A | ∃ n : ℕ, x ^ (n + 1) = y}
  have hS : Ring.IsMSystem S := by
    rw [Ring.isMSystem_iff]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine ⟨1, a + b + 1, ?_⟩
    rw [mul_one, ← pow_add]
    congr 1; omega
  have hxS : x ∈ S := ⟨0, by simp⟩
  obtain ⟨y, ⟨m, rfl⟩, hy0⟩ :=
    (TwoSidedIdeal.mem_primeRadical_iff_forall_isMSystem.mp hx) S hS hxS
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_bot] at hy0
  exact hnil ⟨m + 1, hy0⟩

/-- **Amitsur's nilness theorem (1957)**: over any commutative Noetherian Jacobson ring `R`, every
element of the Jacobson radical of a finitely generated `PI` `R`-algebra `A` is nilpotent. -/
theorem isNil_jacobson_of_finiteType (R : Type u) (A : Type v) [CommRing R] [IsNoetherianRing R]
    [IsJacobsonRing R] [Ring A] [Algebra R A] [Algebra.FiniteType R A] [Algebra.IsPI ℤ A]
    {x : A} (hx : x ∈ Ring.jacobson A) :
    IsNilpotent x := by
  rw [ring_jacobson_eq_asIdeal_primeRadical_bot_of_finiteType R A,
    TwoSidedIdeal.mem_asIdeal] at hx
  exact isNilpotent_of_mem_primeRadical_bot hx

end JacobsonRadicalPI

/-! ### 3. Braun–Schelter ACC on Semiprime Ideals & Finitely Many Minimal Primes -/

section BraunSchelterACC

/-- Chain-stabilization form of the Braun–Schelter ACC: every monotone sequence of semiprime
two-sided ideals in a finitely generated `PI`-algebra over a commutative Noetherian ring
stabilizes. -/
theorem exists_eq_of_monotone_isSemiprime_twoSidedIdeal (R : Type u) (A : Type v) [CommRing R]
    [IsNoetherianRing R] [Ring A] [Algebra R A] [Algebra.FiniteType R A] [Algebra.IsPI ℤ A]
    (f : ℕ → TwoSidedIdeal A) (hf_mono : Monotone f) (hf_semi : ∀ k, (f k).IsSemiprime) :
    ∃ N : ℕ, ∀ m ≥ N, f m = f N := by
  obtain ⟨d, g, hg_unit, hgsat⟩ := (Algebra.isPI_iff_exists_fin (R := ℤ) (A := A)).mp inferInstance
  refine stabilizes_of_piDegree_le g.totalDegree R A (fun P hP ↦ ?_) f hf_mono hf_semi
  exact ⟨instIsPIQuotient P, piDegree_prime_quotient_le_of_satisfiesPoly hg_unit hgsat P⟩

/-- **Braun–Schelter ACC on semiprime ideals**: over any commutative Noetherian ring `R`, the poset
of semiprime two-sided ideals of any finitely generated `PI` `R`-algebra `A` satisfies the
ascending chain condition (`WellFoundedGT`). -/
theorem acc_isSemiprime_twoSidedIdeal_of_finiteType_isPI (R : Type u) (A : Type v) [CommRing R]
    [IsNoetherianRing R] [Ring A] [Algebra R A] [Algebra.FiniteType R A] [Algebra.IsPI ℤ A] :
    WellFoundedGT {I : TwoSidedIdeal A // I.IsSemiprime} := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro f
  obtain ⟨N, hN⟩ := exists_eq_of_monotone_isSemiprime_twoSidedIdeal R A
    (fun k ↦ (f k).1) (fun _ _ h ↦ f.mono h) (fun k ↦ (f k).2)
  exact ⟨N, fun m hm ↦ Subtype.ext (hN m hm).symm⟩

/-- In any associative unital ring `A` satisfying ACC on semiprime two-sided ideals, every
two-sided ideal `I` has only finitely many minimal prime two-sided ideals. -/
theorem finite_minimalPrimes_of_acc_isSemiprime {A : Type*} [Ring A]
    (hacc : WellFoundedGT {I : TwoSidedIdeal A // I.IsSemiprime}) (I : TwoSidedIdeal A) :
    I.minimalPrimes.Finite := by
  by_contra hinf
  let bad : Set {J : TwoSidedIdeal A // J.IsSemiprime} :=
    {J | ¬ J.1.minimalPrimes.Finite}
  have hbad_ne : bad.Nonempty := by
    refine ⟨⟨I.primeRadical, inferInstance⟩, ?_⟩
    simpa [bad, TwoSidedIdeal.minimalPrimes_primeRadical] using hinf
  have hwf_gt : WellFounded (fun a b : {J : TwoSidedIdeal A // J.IsSemiprime} ↦ b < a) :=
    ⟨hacc.1⟩
  obtain ⟨M, hM_bad, hM_max⟩ := WellFounded.has_min hwf_gt bad hbad_ne
  have hM_ne_top : M.1 ≠ ⊤ := fun htop ↦
    hM_bad (by simp [htop, TwoSidedIdeal.minimalPrimes_top])
  have hM_not_prime : ¬ M.1.IsPrime := fun hP ↦
    hM_bad (by simp [TwoSidedIdeal.minimalPrimes_eq_singleton_of_isPrime hP])
  rw [TwoSidedIdeal.isPrime_iff] at hM_not_prime
  push Not at hM_not_prime
  obtain ⟨A₁, A₂, hmul, hA₁, hA₂⟩ := hM_not_prime hM_ne_top
  let J₁ : {J : TwoSidedIdeal A // J.IsSemiprime} :=
    ⟨(M.1 ⊔ A₁).primeRadical, inferInstance⟩
  let J₂ : {J : TwoSidedIdeal A // J.IsSemiprime} :=
    ⟨(M.1 ⊔ A₂).primeRadical, inferInstance⟩
  have hM_lt₁ : M < J₁ := lt_of_le_of_ne
    (le_sup_left.trans (TwoSidedIdeal.le_primeRadical _))
    (fun heq ↦ hA₁ ((le_sup_right.trans (TwoSidedIdeal.le_primeRadical _)).trans heq.symm.le))
  have hM_lt₂ : M < J₂ := lt_of_le_of_ne
    (le_sup_left.trans (TwoSidedIdeal.le_primeRadical _))
    (fun heq ↦ hA₂ ((le_sup_right.trans (TwoSidedIdeal.le_primeRadical _)).trans heq.symm.le))
  have hfin₁ : J₁.1.minimalPrimes.Finite := by_contra fun h ↦ hM_max J₁ h hM_lt₁
  have hfin₂ : J₂.1.minimalPrimes.Finite := by_contra fun h ↦ hM_max J₂ h hM_lt₂
  apply hM_bad
  refine (hfin₁.union hfin₂).subset fun P hP ↦ ?_
  have hP_prime : P.IsPrime := TwoSidedIdeal.isPrime_of_mem_minimalPrimes hP
  have hMP : M.1 ≤ P := TwoSidedIdeal.le_of_mem_minimalPrimes hP
  rcases hP_prime.le_or_le (hmul.trans hMP) with hAP | hAP
  · refine Or.inl (TwoSidedIdeal.mem_minimalPrimes_iff.mpr ⟨hP_prime,
      TwoSidedIdeal.primeRadical_le_of_isPrime hP_prime (sup_le hMP hAP), fun Q hQ hJQ hQP ↦ ?_⟩)
    exact TwoSidedIdeal.eq_of_mem_minimalPrimes_of_le hP hQ
      ((Subtype.coe_le_coe.mpr hM_lt₁.le).trans hJQ) hQP
  · refine Or.inr (TwoSidedIdeal.mem_minimalPrimes_iff.mpr ⟨hP_prime,
      TwoSidedIdeal.primeRadical_le_of_isPrime hP_prime (sup_le hMP hAP), fun Q hQ hJQ hQP ↦ ?_⟩)
    exact TwoSidedIdeal.eq_of_mem_minimalPrimes_of_le hP hQ
      ((Subtype.coe_le_coe.mpr hM_lt₂.le).trans hJQ) hQP

/-- Every two-sided ideal of a finitely generated `PI`-algebra over a commutative Noetherian ring
has only finitely many minimal prime two-sided ideals. -/
theorem finite_minimalPrimes_of_finiteType_isPI (R : Type u) (A : Type v) [CommRing R]
    [IsNoetherianRing R] [Ring A] [Algebra R A] [Algebra.FiniteType R A] [Algebra.IsPI ℤ A]
    (I : TwoSidedIdeal A) :
    I.minimalPrimes.Finite :=
  finite_minimalPrimes_of_acc_isSemiprime
    (acc_isSemiprime_twoSidedIdeal_of_finiteType_isPI R A) I

/-- For every two-sided ideal `I` of a finitely generated `PI`-algebra over a commutative
Noetherian ring, `I.primeRadical` equals the finite infimum of the minimal primes above `I`. -/
theorem exists_finset_minimalPrimes_inf_eq_primeRadical_of_finiteType_isPI (R : Type u)
    (A : Type v) [CommRing R] [IsNoetherianRing R] [Ring A] [Algebra R A]
    [Algebra.FiniteType R A] [Algebra.IsPI ℤ A] (I : TwoSidedIdeal A) :
    ∃ s : Finset (TwoSidedIdeal A),
      (s : Set (TwoSidedIdeal A)) = I.minimalPrimes ∧ s.inf id = I.primeRadical := by
  have hfin := finite_minimalPrimes_of_finiteType_isPI R A I
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  rw [Finset.inf_id_eq_sInf, hfin.coe_toFinset, ← TwoSidedIdeal.primeRadical_eq_sInf_minimalPrimes]

end BraunSchelterACC

/-! ### 4. Jacobson-Radical Nilpotency Reduction Across Prime Quotients -/

section RadicalReduction

/-- **Levitzki's theorem for left-Noetherian rings**: in any left-Noetherian ring `B`, the
Baer–McCoy prime radical `(⊥ : TwoSidedIdeal B).primeRadical` is nilpotent. -/
theorem isNilpotent_primeRadical_bot_of_isNoetherianRing (B : Type*) [Ring B] [IsNoetherianRing B] :
    IsNilpotent (⊥ : TwoSidedIdeal B).primeRadical := by
  have hwf : WellFoundedGT (TwoSidedIdeal B) := by
    rw [wellFoundedGT_iff_monotone_chain_condition]
    intro a
    let ch : ℕ →o Ideal B :=
      ⟨fun k ↦ (a k).asIdeal, fun _ _ h y hy ↦
        TwoSidedIdeal.mem_asIdeal.mpr (a.mono h (TwoSidedIdeal.mem_asIdeal.mp hy))⟩
    obtain ⟨N, hN⟩ := wellFoundedGT_iff_monotone_chain_condition.mp
      (inferInstance : WellFoundedGT (Ideal B)) ch
    refine ⟨N, fun m hm ↦ TwoSidedIdeal.ext fun y ↦ ?_⟩
    have hmem := congrArg (fun L : Ideal B ↦ y ∈ L) (hN m hm)
    exact eq_iff_iff.mp hmem
  let nilSet : Set (TwoSidedIdeal B) := {I | IsNilpotent I}
  have hne : nilSet.Nonempty := ⟨⊥, ⟨1, pow_one _⟩⟩
  have hwf_gt : WellFounded (fun a b : TwoSidedIdeal B ↦ b < a) := ⟨hwf.1⟩
  obtain ⟨M, ⟨k, hk⟩, hM_max⟩ := WellFounded.has_min hwf_gt nilSet hne
  have hM_semi : M.IsSemiprime := by
    rw [TwoSidedIdeal.isSemiprime_iff]
    intro J hJ
    have hJM_sq : (J ⊔ M) ^ 2 ≤ M := by
      rw [sq, TwoSidedIdeal.mul_le]
      intro a ha b hb
      rcases (TwoSidedIdeal.mem_sup.mp ha) with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rcases (TwoSidedIdeal.mem_sup.mp hb) with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      rw [add_mul, mul_add, mul_add]
      refine M.add_mem (M.add_mem (hJ (TwoSidedIdeal.mul_mem_mul ha₁ hb₁))
        (M.mul_mem_left a₁ b₂ hb₂))
        (M.add_mem (M.mul_mem_right a₂ b₁ ha₂) (M.mul_mem_left a₂ b₂ hb₂))
    have hJM_nil : IsNilpotent (J ⊔ M) := by
      refine ⟨2 * k, ?_⟩
      rw [show (0 : TwoSidedIdeal B) = ⊥ from rfl, ← le_bot_iff, pow_mul]
      exact (pow_le_pow_left' hJM_sq k).trans (le_of_eq hk)
    exact le_sup_left.trans (eq_of_le_of_not_lt le_sup_right (hM_max (J ⊔ M) hJM_nil)).ge
  have hrad_le : (⊥ : TwoSidedIdeal B).primeRadical ≤ M := by
    rw [← TwoSidedIdeal.isSemiprime_iff_primeRadical_eq_self.mp hM_semi]
    exact TwoSidedIdeal.primeRadical_mono bot_le
  refine ⟨k, le_bot_iff.mp ?_⟩
  calc ((⊥ : TwoSidedIdeal B).primeRadical) ^ k ≤ M ^ k := pow_le_pow_left' hrad_le k
    _ = ⊥ := hk

/-- **Braun's prime-quotient radical reduction**: over a commutative Noetherian Jacobson ring `R`,
for any finitely generated `PI` `R`-algebra `A`:
1. `(⊥ : TwoSidedIdeal A).jacobson` is the finite infimum of the minimal primes of `A`;
2. `(⊥ : TwoSidedIdeal A).jacobson` is nilpotent iff `(⊥ : TwoSidedIdeal A).primeRadical` is
   nilpotent;
3. every prime quotient `A ⧸ P` embeds into a left- and right-Noetherian trace ring inside
   `IsPrimeRing.PosnerQuotient (A ⧸ P)` with nonzero central Razmyslov conductor. -/
theorem jacobson_eq_finset_inf_minimalPrimes_of_finiteType (R : Type u) (A : Type v) [CommRing R]
    [IsNoetherianRing R] [IsJacobsonRing R] [Ring A] [Algebra R A] [Algebra.FiniteType R A]
    [Algebra.IsPI ℤ A] :
    (∃ s : Finset (TwoSidedIdeal A),
        (s : Set (TwoSidedIdeal A)) = (⊥ : TwoSidedIdeal A).minimalPrimes ∧
          (⊥ : TwoSidedIdeal A).jacobson = s.inf id) ∧
      (IsNilpotent (⊥ : TwoSidedIdeal A).jacobson ↔
        IsNilpotent (⊥ : TwoSidedIdeal A).primeRadical) ∧
      (∀ (P : TwoSidedIdeal A) [P.IsPrime],
        ∃ (S : Finset (A ⧸ P)),
          Algebra.adjoin R (S : Set (A ⧸ P)) = ⊤ ∧
            IsNoetherianRing (noetherianTraceCenter R (A ⧸ P) S) ∧
            Module.Finite (noetherianTraceCenter R (A ⧸ P) S)
              (noetherianTraceRing R (A ⧸ P) S) ∧
            IsNoetherianRing (noetherianTraceRing R (A ⧸ P) S) ∧
            IsNoetherianRing (noetherianTraceRing R (A ⧸ P) S)ᵐᵒᵖ ∧
            altRazmyslovCenterIdeal (A ⧸ P) (Algebra.piDegree (A ⧸ P)) ≠ ⊥ ∧
            ∀ c ∈ altRazmyslovCenterIdeal (A ⧸ P) (Algebra.piDegree (A ⧸ P)),
              ∀ b ∈ noetherianTraceRing R (A ⧸ P) S,
                (OreLocalization.numeratorRingHom
                  (S := IsPrimeRing.centerNonZero (A ⧸ P)) c.1 :
                    IsPrimeRing.PosnerQuotient (A ⧸ P)) * b ∈
                  Set.range (OreLocalization.numeratorRingHom
                    (S := IsPrimeRing.centerNonZero (A ⧸ P)) (R := A ⧸ P))) := by
  have hjac := twoSidedIdeal_jacobson_bot_eq_primeRadical_of_finiteType R A
  obtain ⟨s, hs_set, hs_inf⟩ :=
    exists_finset_minimalPrimes_inf_eq_primeRadical_of_finiteType_isPI R A ⊥
  refine ⟨⟨s, hs_set, hjac.trans hs_inf.symm⟩, by rw [hjac], fun P hP ↦ ?_⟩
  have _ : IsPrimeRing (A ⧸ P) := TwoSidedIdeal.Quotient.instIsPrimeRing P
  have _ : Algebra.IsPI ℤ (A ⧸ P) := instIsPIQuotient P
  have _ : Algebra.FiniteType R (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (quotientMkAlgHom R P) (quotientMkAlgHom_surjective R P)
  obtain ⟨S, hS, hC, hM, hT, hTop, _, hcond⟩ := exists_noetherianTraceRing_of_isPrimeRing R (A ⧸ P)
  exact ⟨S, hS, hC, hM, hT, hTop, altRazmyslovCenterIdeal_ne_bot_of_isPrimeRing (A ⧸ P), hcond⟩

end RadicalReduction

/-! ### 5. Concrete Non-Degenerate Witness -/

section Witnesses

/-- Non-degenerate witness instantiating `jacobson_eq_finset_inf_minimalPrimes_of_finiteType`
on the noncommutative matrix algebra `Matrix (Fin 2) (Fin 2) ℚ` over `ℚ`. -/
example :
    (∃ s : Finset (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)),
        (s : Set (TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ))) =
          (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)).minimalPrimes ∧
          (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)).jacobson = s.inf id) ∧
      (IsNilpotent (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)).jacobson ↔
        IsNilpotent (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ)).primeRadical) := by
  have hPI : Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) ℚ) :=
    Algebra.IsPI.of_satisfiesPoly_fin
      (PaperLib.FreeAlgebra.hasUnitWordCoeff_standardPoly ℤ 4) fun v ↦ by
      rw [FreeAlgebra.lift_standardPoly]
      exact PaperLib.Matrix.standardIdentity_two_mul ℚ 2 v
  have h := @jacobson_eq_finset_inf_minimalPrimes_of_finiteType ℚ (Matrix (Fin 2) (Fin 2) ℚ)
    _ _ _ _ _ _ hPI
  exact ⟨h.1, h.2.1⟩

end Witnesses

end PaperLib.RingTheory.PolynomialIdentity
