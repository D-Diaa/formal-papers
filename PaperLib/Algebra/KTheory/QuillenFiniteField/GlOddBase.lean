/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlOddSetup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Prime Rank-`r` Base Exterior Class for `GL_r(𝔽_q)`

Classifies `F`-algebra automorphisms of `FiniteExtField F r` as Frobenius powers, proves
`GL_r(F)`-stability of `x^{r-1} y` on the cyclic Sylow `ℓ`-subgroup `P_r ≅ CyclicGrp (ℓ^a)`,
and descends the base exterior class `oddBaseE ∈ H^{2r-1}(GL_r(F); ZMod ℓ)`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–5.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Frobenius Automorphism Classification and Base Exterior Class `oddBaseE` -/

section OddBaseExterior

variable (F : Type) [Field F] [Fintype F]
variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- Every `F`-algebra endomorphism `φ : FiniteExtField F r →ₐ[F] FiniteExtField F r` equals a
Frobenius power `x ↦ x ^ (q ^ t)` for some `t : Fin r`. -/
private theorem exists_frob_pow_of_algHom (r : ℕ) (hr : 1 ≤ r)
    (φ : FiniteExtField F r →ₐ[F] FiniteExtField F r) :
    ∃ t : Fin r, ∀ x : FiniteExtField F r, φ x = x ^ (Fintype.card F ^ t.val) := by
  classical
  let _ := fintypeFiniteExtField F r hr
  have : Module.Finite F (FiniteExtField F r) := Module.Finite.of_finite
  let α : FiniteExtField F r := (extPrimElem F r hr).1
  let f : Polynomial F := minpoly F α
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hf_ne : f ≠ 0 := minpoly.ne_zero hint
  have hdeg_le : f.natDegree ≤ r := by
    calc f.natDegree
        = Module.finrank F (IntermediateField.adjoin F ({α} : Set (FiniteExtField F r))) :=
          (IntermediateField.adjoin.finrank hint).symm
      _ ≤ Module.finrank F (FiniteExtField F r) :=
          Submodule.finrank_le
            (IntermediateField.adjoin F ({α} : Set (FiniteExtField F r))).toSubmodule
      _ = r := finrank_finiteExtField F r hr
  let fA : Polynomial (AlgebraicClosure F) := f.map (algebraMap F (AlgebraicClosure F))
  have hfA_ne : fA ≠ 0 := Polynomial.map_ne_zero hf_ne
  have hfA_deg : fA.natDegree ≤ r := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F (AlgebraicClosure F)).injective]
    exact hdeg_le
  have hconj_root : ∀ t : Fin r, extPrimConj F r hr t ∈ fA.roots := fun t ↦ by
    rw [Polynomial.mem_roots hfA_ne, Polynomial.IsRoot]
    have h0 : Polynomial.aeval α f = 0 := minpoly.aeval F α
    have h0A : Polynomial.eval (α : AlgebraicClosure F) fA = 0 := by
      have h1 : Polynomial.eval (α : AlgebraicClosure F) fA =
          ((Polynomial.aeval α f : FiniteExtField F r) : AlgebraicClosure F) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
          AddSubmonoidClass.coe_finsetSum]
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F (AlgebraicClosure F)).injective]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.coeff_map, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
          coe_algebraMap_finiteExtField]
      rw [h1, h0, ZeroMemClass.coe_zero]
    have hfrob := congrArg ((algClosFrob F) ^ t.val) h0A
    rw [map_zero, Polynomial.eval_eq_sum_range, map_sum] at hfrob
    rw [Polynomial.eval_eq_sum_range]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hfrob
    rw [map_mul, map_pow, Polynomial.coeff_map, algClosFrob_pow_apply, algClosFrob_pow_apply,
      ← map_pow, FiniteField.pow_card_pow t.val _, extPrimConj_eq]
  have hφα_root : (φ α : AlgebraicClosure F) ∈ fA.roots := by
    rw [Polynomial.mem_roots hfA_ne, Polynomial.IsRoot]
    have h0 : Polynomial.aeval (φ α) f = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval F α, map_zero]
    have h1 : Polynomial.eval (φ α : AlgebraicClosure F) fA =
        ((Polynomial.aeval (φ α) f : FiniteExtField F r) : AlgebraicClosure F) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
        AddSubmonoidClass.coe_finsetSum,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F (AlgebraicClosure F)).injective]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_map, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
        coe_algebraMap_finiteExtField]
    rw [h1, h0, ZeroMemClass.coe_zero]
  -- If `φ α` were distinct from all `r` conjugates `extPrimConj F r hr t`, `fA` would have `r+1`
  -- distinct roots, contradicting `fA.roots.card ≤ fA.natDegree ≤ r`!
  have hex : ∃ t : Fin r, (φ α : AlgebraicClosure F) = extPrimConj F r hr t := by
    by_contra hnot
    push Not at hnot
    let S : Finset (AlgebraicClosure F) := Finset.univ.image (extPrimConj F r hr)
    have hScard : S.card = r := by
      rw [Finset.card_image_of_injective _ (extPrimConj_injective F r hr), Finset.card_univ,
        Fintype.card_fin]
    have hnotmem : (φ α : AlgebraicClosure F) ∉ S := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩; exact hnot t ht.symm
    let S' : Finset (AlgebraicClosure F) := insert (φ α : AlgebraicClosure F) S
    have hS'card : S'.card = r + 1 := by rw [Finset.card_insert_of_notMem hnotmem, hScard]
    have hsub : S'.val ⊆ fA.roots := by
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_def.mpr hx) with rfl | hxS
      · exact hφα_root
      · rcases Finset.mem_image.mp hxS with ⟨t, _, rfl⟩; exact hconj_root t
    have hle : S'.card ≤ fA.roots.card := by
      have hnd := S'.nodup
      exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub)
    have hroots_le : fA.roots.card ≤ fA.natDegree := Polynomial.card_roots' fA
    omega
  rcases hex with ⟨t, ht⟩
  refine ⟨t, fun x ↦ ?_⟩
  have hα_eq : φ α = ((extFrobEquiv F r hr) ^ t.val) α := by
    apply Subtype.ext
    refine ht.trans ?_
    have hfrob_pow : ∀ k : ℕ, ∀ y : FiniteExtField F r,
        ((extFrobEquiv F r hr) ^ k) y = y ^ (Fintype.card F ^ k) := fun k ↦ by
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [pow_succ', AlgEquiv.mul_apply, ih, extFrobEquiv_apply, ← pow_mul, ← pow_succ]
    rw [hfrob_pow t.val α, SubmonoidClass.coe_pow, extPrimConj_eq]
  have hmem : x ∈ Algebra.adjoin F ({α} : Set (FiniteExtField F r)) := by
    rw [extPrimElem_adjoin_eq_top F r hr]; trivial
  have hpow_eq : φ x = ((extFrobEquiv F r hr) ^ t.val) x := by
    refine Algebra.adjoin_induction (p := fun y _ ↦ φ y = ((extFrobEquiv F r hr) ^ t.val) y)
      ?_ ?_ ?_ ?_ hmem
    · intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hα_eq
    · intro c; rw [AlgHom.commutes, AlgEquiv.commutes]
    · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
    · intro a b _ _ ha hb; rw [map_mul, map_mul, ha, hb]
  have hfrob_pow : ∀ k : ℕ, ∀ y : FiniteExtField F r,
      ((extFrobEquiv F r hr) ^ k) y = y ^ (Fintype.card F ^ k) := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y; rw [pow_succ', AlgEquiv.mul_apply, ih, extFrobEquiv_apply, ← pow_mul, ← pow_succ]
  exact hpow_eq.trans (hfrob_pow t.val x)

/-- Rank-`r` cyclic embedding `CyclicGrp (ℓ^a) →* GL (Fin r) F`. -/
def oddBaseHom (hndvd : ¬ ℓ ∣ Fintype.card F) :
    CyclicGrp (oddTorusOrder F ℓ hndvd) →*
      Matrix.GeneralLinearGroup
        (Fin (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) F :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let hr := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  (extBlockHom F r hr).comp (oddCyclicHom F ℓ hndvd)

@[simp]
theorem oddBaseHom_apply (hndvd : ¬ ℓ ∣ Fintype.card F)
    (x : CyclicGrp (oddTorusOrder F ℓ hndvd)) :
    oddBaseHom F ℓ hndvd x =
      extBlockHom F (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        (LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd)
        (oddCyclicHom F ℓ hndvd x) := by rfl

theorem oddBaseHom_injective (hndvd : ¬ ℓ ∣ Fintype.card F) :
    Function.Injective (oddBaseHom F ℓ hndvd) :=
  (extBlockHom_injective F _ _).comp (oddCyclicHom_injective F ℓ hndvd)

/-- Cyclic Sylow `ℓ`-subgroup `P_r = oddBaseHom.range ≤ GL (Fin r) F`. -/
def oddBaseSubgroup (hndvd : ¬ ℓ ∣ Fintype.card F) :
    Subgroup (Matrix.GeneralLinearGroup
      (Fin (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) F) :=
  (oddBaseHom F ℓ hndvd).range

theorem oddBaseSubgroup_coprime_index (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    Nat.Coprime (oddBaseSubgroup F ℓ hndvd).index ℓ := by
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  refine coprime_index_of_card_eq_prime_pow_padicValNat ℓ (oddBaseSubgroup F ℓ hndvd) ?_
  have heq : Nat.card (oddBaseSubgroup F ℓ hndvd) =
      Nat.card (CyclicGrp (oddTorusOrder F ℓ hndvd)) :=
    Nat.card_congr (Equiv.ofBijective (oddBaseHom F ℓ hndvd).rangeRestrict
      ⟨fun a b h ↦ oddBaseHom_injective F ℓ hndvd (congrArg Subtype.val h),
        (oddBaseHom F ℓ hndvd).rangeRestrict_surjective⟩).symm
  rw [heq, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    padicValNat_card_GL_odd F r ℓ hodd hndvd, Nat.div_self (by omega),
    oddTorusOrder_eq, oddSylowExp_eq]
  simp [multiplicity_eq_zero_of_not_dvd hℓ.out.not_dvd_one]

/-- Multiplicative equivalence `CyclicGrp (ℓ^a) ≃* oddBaseSubgroup F ℓ hndvd`. -/
def oddBaseMulEquiv (hndvd : ¬ ℓ ∣ Fintype.card F) :
    CyclicGrp (oddTorusOrder F ℓ hndvd) ≃* oddBaseSubgroup F ℓ hndvd :=
  MulEquiv.ofBijective (oddBaseHom F ℓ hndvd).rangeRestrict
    ⟨fun _ _ h ↦ oddBaseHom_injective F ℓ hndvd (congrArg Subtype.val h),
      (oddBaseHom F ℓ hndvd).rangeRestrict_surjective⟩

/-- Candidate generator `ξ₀Ring ∈ CohomologyRing (ZMod ℓ) P_r` corresponding to `x^{r-1} y`. -/
private def oddBaseCandRing (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    groupCohomology.CohomologyRing (ZMod ℓ) (oddBaseSubgroup F ℓ hndvd) :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let n := oddTorusOrder F ℓ hndvd
  groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddBaseMulEquiv F ℓ hndvd).symm.toMonoidHom
    (cyclicCohomologyRingEquivPolyExt ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
      (weylPowerHom (ZMod ℓ) 1 r (PolyExtAlg.yGen 0)))

private lemma oddBaseCandRing_homogeneous (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    DirectSum.of (fun m ↦ (groupCohomology
        (Rep.trivial (ZMod ℓ) (oddBaseSubgroup F ℓ hndvd) (ZMod ℓ)) m : Type))
      (2 * r - 1) (oddBaseCandRing F ℓ hodd hndvd (2 * r - 1)) =
      oddBaseCandRing F ℓ hodd hndvd := by
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  let n := oddTorusOrder F ℓ hndvd
  have h1 : cyclicCohomologyRingEquivPolyExt ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
      (weylPowerHom (ZMod ℓ) 1 r (PolyExtAlg.yGen 0)) =
      (cyclicRingX ℓ n) ^ (r - 1) * cyclicRingY ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd) := by
    rw [weylPowerHom_yGen, map_mul, map_pow, ← PolyExtAlg.xGen_eq_polyIncl, map_pow,
      cyclicCohomologyRingEquivPolyExt_xGen, cyclicCohomologyRingEquivPolyExt_yGen]
  have hpowX : ∀ k : ℕ, ∃ z : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (2 * k),
      (cyclicRingX ℓ n) ^ k = DirectSum.of _ (2 * k) z := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨(1 : groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp n)) 0, ?_⟩
      ext m
      cases m with
      | zero => simp
      | succ m =>
        rw [pow_zero, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m)]
        exact DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero m)
    | succ k ih =>
      rcases ih with ⟨z, hz⟩
      rw [pow_succ, hz, cyclicRingX_eq, DirectSum.of_mul_of]
      have hdeg : 2 * k + 2 = 2 * (k + 1) := by ring
      have hcast : ∀ (u : ℕ) (hu : 2 * k + 2 = u)
          (w : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (2 * k + 2)),
          DirectSum.of (fun m ↦ (groupCohomology
            (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) m : Type)) (2 * k + 2) w =
            DirectSum.of _ u (hu ▸ w) := by
        rintro _ rfl _; rfl
      exact ⟨_, hcast _ hdeg _⟩
  rcases hpowX (r - 1) with ⟨zX, hzX⟩
  have hhomC : ∃ z : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (2 * r - 1),
      (cyclicRingX ℓ n) ^ (r - 1) * cyclicRingY ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd) =
        DirectSum.of _ (2 * r - 1) z := by
    rw [hzX, cyclicRingY_eq, DirectSum.of_mul_of]
    have hdeg : 2 * (r - 1) + 1 = 2 * r - 1 := by omega
    have hcast : ∀ (u : ℕ) (hu : 2 * (r - 1) + 1 = u)
        (w : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (2 * (r - 1) + 1)),
        DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) m : Type)) (2 * (r - 1) + 1) w =
          DirectSum.of _ u (hu ▸ w) := by
      rintro _ rfl _; rfl
    exact ⟨_, hcast _ hdeg _⟩
  rcases hhomC with ⟨z, hz⟩
  dsimp only [oddBaseCandRing]
  rw [h1, hz, groupCohomology.cohomologyRingMap_of, DirectSum.of_eq_same]

private lemma oddBaseCand_isStable (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    groupCohomology.IsStableElement (oddBaseSubgroup F ℓ hndvd)
      (Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin r) F) (ZMod ℓ)) (2 * r - 1)
      (oddBaseCandRing F ℓ hodd hndvd (2 * r - 1)) := by
  let q := Fintype.card F
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  let n := oddTorusOrder F ℓ hndvd
  let P := oddBaseSubgroup F ℓ hndvd
  let eB := oddBaseMulEquiv F ℓ hndvd
  let ξ := oddBaseCandRing F ℓ hodd hndvd (2 * r - 1)
  refine (groupCohomology.isStableElement_iff (H := P)
    (A := Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin r) F) (ZMod ℓ))
    (n := 2 * r - 1) (ξ := ξ)).mpr fun g ↦ ?_
  let H : Subgroup P := (TauCeti.mackeySubgroup g P P).subgroupOf P
  rw [groupCohomology.mackeyConjRes_def]
  have hcongr1 : groupCohomology.map (TauCeti.mackeyToH g P P)
      (Rep.mackeyConjIso P P g (Rep.trivial (ZMod ℓ) _ (ZMod ℓ))).hom (2 * r - 1) =
      groupCohomology.map (TauCeti.mackeyToH g P P)
        (𝟙 (Rep.trivial (ZMod ℓ) H (ZMod ℓ))) (2 * r - 1) :=
    groupCohomology.map_congr rfl (by rw [Rep.mackeyConjIso_hom_hom_toLinearMap]; rfl) (2 * r - 1)
  have hcongr2 : groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype (Rep.res P.subtype (Rep.trivial (ZMod ℓ) _ (ZMod ℓ))))) (2 * r - 1) =
      groupCohomology.map H.subtype (𝟙 (Rep.trivial (ZMod ℓ) H (ZMod ℓ))) (2 * r - 1) :=
    groupCohomology.map_congr rfl rfl (2 * r - 1)
  suffices hring : groupCohomology.cohomologyRingMap (k := ZMod ℓ) H.subtype
      (oddBaseCandRing F ℓ hodd hndvd) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (TauCeti.mackeyToH g P P)
        (oddBaseCandRing F ℓ hodd hndvd) by
    have hcomp := congrArg (fun z : groupCohomology.CohomologyRing (ZMod ℓ) H ↦ z (2 * r - 1)) hring
    rw [← oddBaseCandRing_homogeneous F ℓ hodd hndvd, groupCohomology.cohomologyRingMap_of,
      groupCohomology.cohomologyRingMap_of, DirectSum.of_eq_same, DirectSum.of_eq_same] at hcomp
    exact (ConcreteCategory.congr_hom hcongr2 ξ).trans
      (hcomp.trans (ConcreteCategory.congr_hom hcongr1 ξ).symm)
  by_cases htriv : ∀ h : H, h = 1
  · have heq_hom : H.subtype = TauCeti.mackeyToH g P P := by
      ext h; rw [htriv h, map_one, map_one]
    rw [heq_hom]
  · push Not at htriv
    rcases htriv with ⟨h₀, hh₀_ne⟩
    -- Since `H ≤ P ≅ CyclicGrp (ℓ^a)` is nontrivial, `H` contains the unique element of order `ℓ`,
    -- namely `extBlockHom F r hr (oddZeta F ℓ hndvd)`!
    let x₀ : CyclicGrp n := eB.symm h₀.1
    have hx₀_ne : x₀ ≠ 1 := fun h1 ↦ hh₀_ne (Subtype.ext (by
      have := congrArg eB h1; simpa [x₀] using this))
    have hx₀_pow : x₀ ^ n = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hord_dvd : orderOf x₀ ∣ ℓ ^ oddSylowExp F ℓ hndvd := by
      rw [← oddTorusOrder_eq F ℓ hndvd]
      exact orderOf_dvd_of_pow_eq_one hx₀_pow
    have hord_ne1 : orderOf x₀ ≠ 1 := fun h1 ↦ hx₀_ne (orderOf_eq_one_iff.mp h1)
    have hℓ_dvd : ℓ ∣ orderOf x₀ := by
      rcases (Nat.dvd_prime_pow hℓ.out).mp hord_dvd with ⟨k, _, hk⟩
      cases k with
      | zero => exact absurd (by simpa using hk) hord_ne1
      | succ k => rw [hk]; exact dvd_pow_self ℓ (Nat.succ_ne_zero k)
    let y₀ : CyclicGrp n := x₀ ^ (orderOf x₀ / ℓ)
    have hy₀_ord : orderOf y₀ = ℓ := by
      have hpos : 0 < orderOf x₀ :=
        orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, hx₀_pow⟩)
      rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hℓ_dvd),
        Nat.div_div_self hℓ_dvd hpos.ne']
    -- Every element of order `ℓ` in `CyclicGrp (ℓ^a)` generates the same order-`ℓ` subgroup as
    -- `zC := oddZetaIncl (cyclicGrpGen ℓ)`!
    let zC : CyclicGrp n := oddZetaIncl F ℓ hndvd (cyclicGrpGen ℓ)
    have hzC_in_zpow : zC ∈ Subgroup.zpowers y₀ := by
      have ha := one_le_oddSylowExp F ℓ hndvd
      have hy₀_pow : y₀ ^ ℓ = 1 := by rw [← hy₀_ord, pow_orderOf_eq_one]
      have hval_dvd : ℓ ^ (oddSylowExp F ℓ hndvd - 1) ∣ ZMod.val (Multiplicative.toAdd y₀) := by
        have h0 : ((ℓ * ZMod.val (Multiplicative.toAdd y₀) : ℕ) : ZMod n) = 0 := by
          have := congrArg Multiplicative.toAdd hy₀_pow
          simpa [toAdd_pow, toAdd_one, nsmul_eq_mul] using this
        have hdvd := (ZMod.natCast_eq_zero_iff _ n).mp h0
        have hn_eq : n = ℓ * ℓ ^ (oddSylowExp F ℓ hndvd - 1) := by
          dsimp only [n]
          rw [oddTorusOrder_eq, ← pow_succ', Nat.sub_add_cancel ha]
        exact (Nat.mul_dvd_mul_iff_left hℓ.out.pos).mp (hn_eq ▸ hdvd)
      rcases hval_dvd with ⟨c, hc⟩
      have hy₀_eq : y₀ = zC ^ c := by
        apply Multiplicative.toAdd.injective
        have hzC_add : Multiplicative.toAdd zC =
            ((ℓ ^ (oddSylowExp F ℓ hndvd - 1) : ℕ) : ZMod n) := by
          dsimp only [zC]
          rw [oddZetaIncl_gen, toAdd_pow, nsmul_eq_mul]
          change ((ℓ ^ (oddSylowExp F ℓ hndvd - 1) : ℕ) : ZMod n) * (1 : ZMod n) = _
          rw [mul_one]
        conv_rhs => rw [toAdd_pow, hzC_add, nsmul_eq_mul, ← Nat.cast_mul, mul_comm c, ← hc,
          ZMod.natCast_zmod_val]
      have hc_ndvd : ¬ ℓ ∣ c := fun hcd ↦ by
        rcases hcd with ⟨t, rfl⟩
        have h1 : y₀ = 1 := by
          rw [hy₀_eq, pow_mul]
          have hzℓ : zC ^ ℓ = 1 := by
            rw [← map_pow]
            have : cyclicGrpGen ℓ ^ ℓ = 1 := by
              apply Multiplicative.toAdd.injective
              rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
            rw [this, map_one]
          rw [hzℓ, one_pow]
        rw [h1, orderOf_one] at hy₀_ord
        exact hℓ.out.ne_one hy₀_ord.symm
      have hcop : Nat.Coprime c ℓ := (hℓ.out.coprime_iff_not_dvd.mpr hc_ndvd).symm
      obtain ⟨u, hu⟩ : ∃ u : ℕ, (c * u) % ℓ = 1 := by
        have hinv : IsUnit (c : ZMod ℓ) := (ZMod.isUnit_iff_coprime c ℓ).mpr hcop
        rcases hinv with ⟨u, hu⟩
        refine ⟨ZMod.val (u⁻¹ : (ZMod ℓ)ˣ).1, ?_⟩
        have hmul : ((c * ZMod.val (u⁻¹ : (ZMod ℓ)ˣ).1 : ℕ) : ZMod ℓ) = 1 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, Units.mul_inv]
        have : Fact (1 < ℓ) := ⟨hℓ.out.one_lt⟩
        have hv := congrArg ZMod.val hmul
        rwa [ZMod.val_natCast, ZMod.val_one] at hv
      refine ⟨(u : ℤ), ?_⟩
      change y₀ ^ (u : ℤ) = zC
      rw [zpow_natCast, hy₀_eq, ← pow_mul]
      have hzℓ : zC ^ ℓ = 1 := by
        rw [← map_pow]
        have : cyclicGrpGen ℓ ^ ℓ = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [this, map_one]
      have hdiv := Nat.div_add_mod (c * u) ℓ
      rw [hu] at hdiv
      rw [← hdiv, pow_add, pow_mul, hzℓ, one_pow, one_mul, pow_one]
    have hz_mem_H : eB zC ∈ H := by
      rcases hzC_in_zpow with ⟨k, hk⟩
      have hy_mem : eB y₀ ∈ H := by
        have : eB y₀ = h₀.1 ^ (orderOf x₀ / ℓ) := by
          dsimp only [y₀]; rw [map_pow, eB.apply_symm_apply]
        rw [this]; exact pow_mem h₀.2 _
      rw [← hk, map_zpow]; exact zpow_mem hy_mem k
    -- Hence `g⁻¹ * (extBlockHom (oddZeta)) * g ∈ P ⊆ range (extBlockHom)`!
    have hz_mat : (eB zC).1 = extBlockHom F r hr (oddZeta F ℓ hndvd) := by
      have : Fact (1 < ℓ) := ⟨hℓ.out.one_lt⟩
      change extBlockHom F r hr (oddCyclicHom F ℓ hndvd zC) = _
      rw [oddCyclicHom_oddZetaIncl]
      have hv : (Multiplicative.toAdd (cyclicGrpGen ℓ)).val = 1 := ZMod.val_one ℓ
      rw [hv, pow_one]
    have hconj_ζ : ∃ u : (FiniteExtField F r)ˣ,
        g⁻¹ * extBlockHom F r hr (oddZeta F ℓ hndvd) * g = extBlockHom F r hr u := by
      have hmemP : g⁻¹ * (eB zC).1 * g ∈ P := by
        have h1 : (eB zC).1 ∈ TauCeti.mackeySubgroup g P P := hz_mem_H
        exact (TauCeti.mem_mackeySubgroup_iff.mp h1).2
      rw [hz_mat] at hmemP
      rcases hmemP with ⟨c, hc⟩
      exact ⟨oddCyclicHom F ℓ hndvd c, hc.symm⟩
    rcases hconj_ζ with ⟨uζ, huζ⟩
    -- Build `F`-algebra endomorphism `φ : FiniteExtField F r →ₐ[F] FiniteExtField F r` such that
    -- `g⁻¹.1 * extMulMat x * g.1 = extMulMat (φ x)`!
    let conjAlg : FiniteExtField F r →ₐ[F] Matrix (Fin r) (Fin r) F :=
      { toFun := fun x ↦ g⁻¹.1 * extMulMat F r hr x * g.1
        map_one' := by
          rw [map_one, Matrix.mul_one]
          exact congrArg Units.val (inv_mul_cancel g)
        map_mul' := fun a b ↦ by
          rw [map_mul]
          calc g⁻¹.1 * (extMulMat F r hr a * extMulMat F r hr b) * g.1
              = g⁻¹.1 * (extMulMat F r hr a * ((g.1 * g⁻¹.1) * extMulMat F r hr b)) * g.1 := by
                  rw [show g.1 * g⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel g),
                    Matrix.one_mul]
            _ = (g⁻¹.1 * extMulMat F r hr a * g.1) * (g⁻¹.1 * extMulMat F r hr b * g.1) := by
                  simp only [Matrix.mul_assoc]
        map_zero' := by simp
        map_add' := fun a b ↦ by rw [map_add, Matrix.mul_add, Matrix.add_mul]
        commutes' := fun c ↦ by
          rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, show g⁻¹.1 * g.1 = 1 from congrArg Units.val (inv_mul_cancel g)] }
    -- Show `∀ x : K, conjAlg x ∈ (extMulMat F r hr).range` because `F[oddZeta] = K`!
    have hζ_gen : Algebra.adjoin F ({(oddZeta F ℓ hndvd : FiniteExtField F r)} :
        Set (FiniteExtField F r)) = ⊤ := by
      classical
      let _ := fintypeFiniteExtField F r hr
      let S := Algebra.adjoin F ({(oddZeta F ℓ hndvd : FiniteExtField F r)} :
        Set (FiniteExtField F r))
      have : Fintype S := Fintype.ofFinite S
      let _ : Field S := Finite.isField_of_domain S |>.toField
      set d := Module.finrank F S
      have hd_pos : 1 ≤ d := by have : 0 < Module.finrank F S := Module.finrank_pos; omega
      have hcardS : Fintype.card S = q ^ d := by
        have h := Module.card_eq_pow_finrank (K := F) (V := S)
        simpa [Nat.card_eq_fintype_card, q] using h
      let ζS : Sˣ := Units.mk0 ⟨(oddZeta F ℓ hndvd).1, Algebra.subset_adjoin (Set.mem_singleton _)⟩
        (fun h0 ↦ (oddZeta F ℓ hndvd).ne_zero (congrArg Subtype.val h0))
      have hordS : orderOf ζS = ℓ := by
        have hinj : Function.Injective (Units.map S.val.toMonoidHom) := fun _ _ h ↦
          Units.ext (Subtype.ext (congrArg Units.val h))
        have hmap_ζ : Units.map S.val.toMonoidHom ζS = oddZeta F ℓ hndvd := Units.ext rfl
        exact (orderOf_injective _ hinj ζS).symm.trans
          (by rw [hmap_ζ]; exact orderOf_oddZeta F ℓ hndvd)
      have hdvd_card : ℓ ∣ q ^ d - 1 := by
        rw [← hordS, ← hcardS, ← Fintype.card_units]; exact orderOf_dvd_card
      have hr_dvd_d : r ∣ d := by
        have hq2 : 2 ≤ q := Fintype.one_lt_card
        have hnat : AdamsOrder.adamsOrder q d = q ^ d - 1 := by
          have := (AdamsOrder.one_le_adamsOrder hq2 hd_pos).2.2; omega
        exact (LangFrobeniusCohomology.adamsOrder_zmod_eq_zero_iff hq2 hd_pos hndvd).mp (by
          rw [hnat]; exact (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd_card)
      have hd_le_r : d ≤ r := by
        rw [← finrank_finiteExtField F r hr]; exact Submodule.finrank_le S.toSubmodule
      have hd_eq : Module.finrank F S.toSubmodule = Module.finrank F (FiniteExtField F r) := by
        rw [finrank_finiteExtField F r hr]
        change d = r
        have := Nat.le_of_dvd hd_pos hr_dvd_d; omega
      exact Subalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq hd_eq)
    have hmem_range : ∀ x : FiniteExtField F r, conjAlg x ∈ (extMulMat F r hr).range := fun x ↦ by
      have hx : x ∈ Algebra.adjoin F ({(oddZeta F ℓ hndvd : FiniteExtField F r)} :
          Set (FiniteExtField F r)) := by rw [hζ_gen]; trivial
      refine Algebra.adjoin_induction
        (p := fun y _ ↦ conjAlg y ∈ (extMulMat F r hr).range) ?_ ?_ ?_ ?_ hx
      · intro y hy; rw [Set.mem_singleton_iff.mp hy]
        refine ⟨uζ.1, ?_⟩
        change extMulMat F r hr uζ.1 = conjAlg (oddZeta F ℓ hndvd).1
        rw [← extBlockHom_val F r hr uζ, ← huζ]
        change (g⁻¹ * extBlockHom F r hr (oddZeta F ℓ hndvd) * g).1 = _
        rw [Units.val_mul, Units.val_mul, extBlockHom_val]
        rfl
      · intro c
        refine ⟨algebraMap F _ c, ?_⟩
        change extMulMat F r hr (algebraMap F _ c) = conjAlg (algebraMap F _ c)
        rw [AlgHom.commutes, AlgHom.commutes]
      · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro a b _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
    have hext_inj : Function.Injective (extMulMat F r hr) := extMulMat_injective F r hr
    choose φFun hφFun0 using hmem_range
    have hφFun : ∀ x : FiniteExtField F r, extMulMat F r hr (φFun x) = conjAlg x := hφFun0
    let φ : FiniteExtField F r →ₐ[F] FiniteExtField F r :=
      { toFun := φFun
        map_one' := hext_inj (by rw [hφFun 1, map_one, map_one])
        map_mul' := fun a b ↦ hext_inj (by rw [hφFun (a * b), map_mul, map_mul, hφFun a, hφFun b])
        map_zero' := hext_inj (by rw [hφFun 0, map_zero, map_zero])
        map_add' := fun a b ↦ hext_inj (by rw [hφFun (a + b), map_add, map_add, hφFun a, hφFun b])
        commutes' := fun c ↦ hext_inj (by rw [hφFun, AlgHom.commutes, AlgHom.commutes]) }
    obtain ⟨t, ht⟩ := exists_frob_pow_of_algHom F r hr φ
    -- Hence `eB.symm (mackeyToH g P P h) = cyclicPowerHom n n (q ^ t) (eB.symm h.1)` for all `h`!
    have hmack_pow : eB.symm.toMonoidHom.comp (TauCeti.mackeyToH g P P) =
        (cyclicPowerHom n n (q ^ t.val) ⟨q ^ t.val, mul_comm _ _⟩).comp
          (eB.symm.toMonoidHom.comp H.subtype) := by
      ext h : 1
      apply oddBaseHom_injective F ℓ hndvd
      have hL : oddBaseHom F ℓ hndvd (eB.symm (TauCeti.mackeyToH g P P h)) =
          (TauCeti.mackeyToH g P P h).1 := by
        change (eB (eB.symm (TauCeti.mackeyToH g P P h))).1 = _
        rw [eB.apply_symm_apply]
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hL,
        MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
        TauCeti.coe_mackeyToH_apply]
      have hpow_cyc : oddCyclicHom F ℓ hndvd
          (cyclicPowerHom n n (q ^ t.val) ⟨q ^ t.val, mul_comm _ _⟩ (eB.symm h.1)) =
          oddCyclicHom F ℓ hndvd (eB.symm h.1) ^ (q ^ t.val) := by
        have hx : eB.symm h.1 = cyclicGrpGen n ^ (Multiplicative.toAdd (eB.symm h.1)).val := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, nsmul_eq_mul]
          change Multiplicative.toAdd (eB.symm h.1) =
            (Multiplicative.toAdd (eB.symm h.1)).val * (1 : ZMod n)
          rw [mul_one, ZMod.natCast_zmod_val]
        conv_lhs =>
          rw [hx, map_pow, cyclicPowerHom_gen, map_pow, map_pow, oddCyclicHom_gen, ← pow_mul]
        conv_rhs =>
          rw [hx, map_pow, oddCyclicHom_gen, ← pow_mul, mul_comm]
      change g⁻¹ * h.1.1 * g = extBlockHom F r hr _
      rw [hpow_cyc]
      have hh_eq : h.1.1 = extBlockHom F r hr (oddCyclicHom F ℓ hndvd (eB.symm h.1)) := by
        change h.1.1 = (eB (eB.symm h.1)).1; rw [eB.apply_symm_apply]
      apply Units.ext
      rw [hh_eq, Units.val_mul, Units.val_mul, extBlockHom_val, extBlockHom_val]
      change conjAlg (oddCyclicHom F ℓ hndvd (eB.symm h.1)).1 =
        extMulMat F r hr ((oddCyclicHom F ℓ hndvd (eB.symm h.1) ^ (q ^ t.val)).1)
      rw [← hφFun, show φFun _ = φ _ from rfl, ht, Units.val_pow_eq_pow_val]
    -- Pull back `oddBaseCandRing` along `mackeyToH` using `hmack_pow` and `q^r ≡ 1 (mod ℓ)`!
    dsimp only [oddBaseCandRing]
    conv_lhs =>
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
    conv_rhs =>
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hmack_pow,
        groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
    refine congrArg (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (eB.symm.toMonoidHom.comp H.subtype)) ?_
    -- Show `(cyclicPowerHom n n (q ^ t.val))^* (x^{r-1} * y) = x^{r-1} * y`!
    rw [weylPowerHom_yGen, map_mul, map_pow, ← PolyExtAlg.xGen_eq_polyIncl, map_pow,
      cyclicCohomologyRingEquivPolyExt_xGen, cyclicCohomologyRingEquivPolyExt_yGen,
      map_mul, map_pow,
      cohomologyRingMap_cyclicPowerHom_X (s := q ^ t.val) rfl,
      cohomologyRingMap_cyclicPowerHom_Y (h := ⟨q ^ t.val, mul_comm _ _⟩)
        (prime_dvd_oddTorusOrder F ℓ hndvd) (prime_dvd_oddTorusOrder F ℓ hndvd),
      smul_pow, smul_mul_smul_comm, ← pow_succ]
    have hqt : ((q ^ t.val : ℕ) : ZMod ℓ) ^ r = 1 := by
      rw [Nat.cast_pow, ← pow_mul, mul_comm t.val r, pow_mul]
      have hqr : (q : ZMod ℓ) ^ r = 1 := by
        have h0 := (LangFrobeniusCohomology.adamsOrder_zmod_eq_zero_iff
          (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))) hr hndvd).mpr (dvd_refl r)
        have hnat := (AdamsOrder.one_le_adamsOrder
          (Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))) hr).2.2
        have hcast := congrArg (Nat.cast (R := ZMod ℓ)) hnat
        rw [Nat.cast_add, h0, zero_add, Nat.cast_one, Nat.cast_pow] at hcast
        exact hcast.symm
      rw [hqr, one_pow]
    have hexp : r - 1 + 1 = r := by omega
    rw [hexp, hqt, one_smul]

/-- **Rank-`r` Base Exterior Class** `oddBaseE ∈ H^{2r-1}(GL_r(F); ZMod ℓ)` descended from
`x^{r-1} y` on `P_r ≅ CyclicGrp (ℓ^a)` via Cartan–Eilenberg / Mackey stability. -/
def oddBaseE (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    groupCohomology
      (Rep.trivial (ZMod ℓ)
        (Matrix.GeneralLinearGroup
          (Fin (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) F)
        (ZMod ℓ))
      (2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd - 1) :=
  let P := oddBaseSubgroup F ℓ hndvd
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  have hu : IsUnit (P.index : ZMod ℓ) :=
    (ZMod.isUnit_iff_coprime P.index ℓ).mpr (oddBaseSubgroup_coprime_index F ℓ hodd hndvd)
  (groupCohomology.equivStableOfIsUnitIndex P hu (Rep.trivial (ZMod ℓ) _ (ZMod ℓ))
    (2 * r - 1)).symm
    ⟨oddBaseCandRing F ℓ hodd hndvd (2 * r - 1),
      (groupCohomology.mem_stableSubmodule_iff (H := P) (A := Rep.trivial (ZMod ℓ) _ (ZMod ℓ))
        (n := 2 * r - 1)).mpr (oddBaseCand_isStable F ℓ hodd hndvd)⟩

theorem oddBaseE_res_cyclic (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
    let n := oddTorusOrder F ℓ hndvd
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (oddBaseHom F ℓ hndvd)
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod ℓ) _ (ZMod ℓ)) m : Type))
          (2 * r - 1) (oddBaseE F ℓ hodd hndvd)) =
      cyclicCohomologyRingEquivPolyExt ℓ n (prime_dvd_oddTorusOrder F ℓ hndvd) (Or.inl hodd)
        (weylPowerHom (ZMod ℓ) 1 r (PolyExtAlg.yGen 0)) := by
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let _n := oddTorusOrder F ℓ hndvd
  let P := oddBaseSubgroup F ℓ hndvd
  let eB := oddBaseMulEquiv F ℓ hndvd
  have hfac : oddBaseHom F ℓ hndvd = P.subtype.comp eB.toMonoidHom := by ext x; rfl
  have hu : IsUnit (P.index : ZMod ℓ) :=
    (ZMod.isUnit_iff_coprime P.index ℓ).mpr (oddBaseSubgroup_coprime_index F ℓ hodd hndvd)
  have hresP : groupCohomology.map (A := Rep.trivial (ZMod ℓ) _ (ZMod ℓ)) P.subtype
      (𝟙 (Rep.trivial (ZMod ℓ) P (ZMod ℓ))) (2 * r - 1) (oddBaseE F ℓ hodd hndvd) =
      oddBaseCandRing F ℓ hodd hndvd (2 * r - 1) := by
    unfold oddBaseE
    have h := congrArg Subtype.val
      ((groupCohomology.equivStableOfIsUnitIndex P hu (Rep.trivial (ZMod ℓ) _ (ZMod ℓ))
        (2 * r - 1)).apply_symm_apply
        ⟨oddBaseCandRing F ℓ hodd hndvd (2 * r - 1),
          (groupCohomology.mem_stableSubmodule_iff (H := P) (A := Rep.trivial (ZMod ℓ) _ (ZMod ℓ))
            (n := 2 * r - 1)).mpr (oddBaseCand_isStable F ℓ hodd hndvd)⟩)
    have hcongr : groupCohomology.map (A := Rep.trivial (ZMod ℓ) _ (ZMod ℓ)) P.subtype
        (𝟙 (Rep.trivial (ZMod ℓ) P (ZMod ℓ))) (2 * r - 1) =
        groupCohomology.map (A := Rep.trivial (ZMod ℓ) _ (ZMod ℓ)) P.subtype
          (𝟙 (Rep.res P.subtype (Rep.trivial (ZMod ℓ) _ (ZMod ℓ)))) (2 * r - 1) :=
      groupCohomology.map_congr rfl rfl (2 * r - 1)
    exact (ConcreteCategory.congr_hom hcongr _).trans
      ((groupCohomology.coe_equivStableOfIsUnitIndex_apply P hu _ _ _).symm.trans h)
  dsimp only
  rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
    groupCohomology.cohomologyRingMap_of, hresP, oddBaseCandRing_homogeneous F ℓ hodd hndvd]
  dsimp only [oddBaseCandRing]
  rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
  have hid : eB.symm.toMonoidHom.comp eB.toMonoidHom = MonoidHom.id _ := by
    ext x; exact eB.symm_apply_apply x
  rw [hid, groupCohomology.cohomologyRingMap_id, AlgHom.id_apply]

end OddBaseExterior

end PaperLib.Algebra.KTheory.QuillenFiniteField
