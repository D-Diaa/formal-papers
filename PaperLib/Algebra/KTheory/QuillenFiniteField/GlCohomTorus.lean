/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomAlternant
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomCompare
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomCyclic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlPolyExt
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Cyclic, Maximal Torus, and Elementary Abelian 2-Group Cohomology Algebras

Building on the periodic cyclic cup-product table in `GlCohomCyclic` and the field-coefficient
Künneth theorem in `GlCohomCompare`, this module establishes:

1. **Cyclic Cohomology Rings & Functoriality**: `cyclicCohomologyRingEquivPolyExt`
   (`PolyExtAlg (ZMod ℓ) 1 ≃ₐ[ZMod ℓ] CohomologyRing (ZMod ℓ) (CyclicGrp n)` for `ℓ ∣ n` and
   `ℓ ≠ 2 ∨ 4 ∣ n`), `cyclicTwoCohomologyRingEquivPoly`, power-map scaling, and the restriction
   `C_2 ↪ C_{2^a}` (`a ≥ 2`: `y ↦ 0, x ↦ w^2`).
2. **Maximal Torus & Elementary Abelian `2`-Group Algebras**: `torusCohomologyRingEquiv`
   (`PolyExtAlg (ZMod ℓ) m ≃ₐ[ZMod ℓ] CohomologyRing (ZMod ℓ) (CyclicTorus n m)`) intertwining
   coordinate permutations with `permAct` and power maps with `scaleAct`, and
   `elemAbelianTwoCohomologyRingEquiv` (`MvPolynomial (Fin N) (ZMod 2) ≃ₐ[ZMod 2]
   CohomologyRing (ZMod 2) (ElemAbelianTwo N)`) with permutation renaming and `E_N ↪ T_N` pullback.

## References

* K. S. Brown, *Cohomology of Groups*, GTM **87**, Springer, 1982, Ch. V §1.
* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–7.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped BigOperators TensorProduct DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 2. Concrete Cyclic Cohomology Rings and Functoriality -/

section CyclicRings

private lemma cyclicEvenClass_ne_zero {ℓ n : ℕ} [Fact ℓ.Prime] [NeZero n] (hdvd : ℓ ∣ n) (a : ℕ) :
    cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) a ≠ 0 := by
  cases a with
  | zero =>
    intro h0
    have h1 : (1 : ZMod ℓ) = 0 := by
      have := congrArg (groupCohomology.H0IsoOfIsTrivial
        (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ))).hom h0
      rw [cyclicEvenClass_zero, map_zero, ← ConcreteCategory.comp_apply, Iso.inv_hom_id,
        ModuleCat.id_apply] at this
      exact this
    exact one_ne_zero h1
  | succ a =>
    intro h0
    rw [cyclicEvenClass_succ, Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff] at h0
    obtain ⟨r, hr⟩ := h0
    have hnorm :
        (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)).norm.asHom.hom.toLinearMap r = 0 := by
      change (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)).ρ.norm r = 0
      rw [Representation.norm_trivial_apply, natCard_cyclicGrp_zmod_eq_zero hdvd, zero_smul]
    rw [hnorm] at hr
    exact zero_ne_one hr

private lemma cyclicOddClass_ne_zero {ℓ n : ℕ} [Fact ℓ.Prime] [NeZero n] (hdvd : ℓ ∣ n) (a : ℕ) :
    cyclicOddClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n)
      (natCard_cyclicGrp_zmod_eq_zero hdvd) a ≠ 0 := by
  intro h0
  rw [cyclicOddClass_eq] at h0
  have hodd : Odd (2 * a + 1) := ⟨a, rfl⟩
  change Rep.FiniteCyclicGroup.groupCohomologyπOdd (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ))
      (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) (2 * a + 1) hodd _ = 0 at h0
  rw [Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff] at h0
  obtain ⟨r, hr⟩ := h0
  change r - r = 1 at hr
  rw [sub_self] at hr
  exact zero_ne_one hr

private lemma cyclic_even_span {ℓ n : ℕ} [NeZero n] (a : ℕ)
    (α : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (2 * a)) :
    ∃ c : ZMod ℓ,
      α = c • cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) a := by
  cases a with
  | zero =>
    refine ⟨(groupCohomology.H0IsoOfIsTrivial _).hom α, ?_⟩
    rw [cyclicEvenClass_zero, ← map_smul, smul_eq_mul, mul_one, Iso.hom_inv_id_apply]
  | succ a =>
    obtain ⟨⟨c, _⟩, rfl⟩ := Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective
      (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (cyclicGrpGen n)
      (forall_mem_zpowers_cyclicGrpGen n) (2 * (a + 1)) (even_two_mul (a + 1)) α
    refine ⟨c, ?_⟩
    rw [cyclicEvenClass_succ, ← map_smul]
    congr 1; apply Subtype.ext; simp

private lemma cyclic_odd_span {ℓ n : ℕ} [NeZero n] (hdvd : ℓ ∣ n) (a : ℕ)
    (α : groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (2 * a + 1)) :
    ∃ c : ZMod ℓ,
      α = c • cyclicOddClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n)
        (natCard_cyclicGrp_zmod_eq_zero hdvd) a := by
  obtain ⟨⟨c, _⟩, rfl⟩ := Rep.FiniteCyclicGroup.groupCohomologyπOdd_surjective
    (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) (cyclicGrpGen n)
    (forall_mem_zpowers_cyclicGrpGen n) (2 * a + 1) ⟨a, rfl⟩ α
  refine ⟨c, ?_⟩
  rw [cyclicOddClass_eq, ← map_smul]
  congr 1; apply Subtype.ext; simp

private lemma eqRec_ne_zero {F : ℕ → Type} [∀ m, Zero (F m)] {a b : ℕ} (h : a = b)
    {x : F a} (hx : x ≠ 0) : (h ▸ x) ≠ 0 := by
  subst h; exact hx

private lemma eqRec_arg_eq {F : ℕ → Type} (f : ∀ k, F (2 * k)) {a b n : ℕ}
    (hab : a = b) (ha : 2 * a = n) (hb : 2 * b = n) :
    (ha ▸ f a) = (hb ▸ f b) := by
  subst hab; rfl

private lemma eqRec_arg_odd_eq {F : ℕ → Type} (f : ∀ k, F (2 * k + 1)) {a b n : ℕ}
    (hab : a = b) (ha : 2 * a + 1 = n) (hb : 2 * b + 1 = n) :
    (ha ▸ f a) = (hb ▸ f b) := by
  subst hab; rfl

/-- **Mod-`ℓ` Cohomology Algebra Homomorphism of `C_n`** (`ℓ ∣ n`, `ℓ ≠ 2 ∨ 4 ∣ n`):
`PolyExtAlg (ZMod ℓ) 1 →ₐ[ZMod ℓ] CohomologyRing (ZMod ℓ) (CyclicGrp n)`. -/
def cyclicCohomologyRingHom (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    PolyExtAlg (ZMod ℓ) 1 →ₐ[ZMod ℓ] groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp n) :=
  let hx_comm : ∀ z : groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp n),
      cyclicRingX ℓ n * z = z * cyclicRingX ℓ n := fun z ↦ by
    refine DirectSum.induction_on z (by simp) (fun d β ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, h₁, h₂])
    rw [cyclicRingX_eq, groupCohomology.of_mul_of_gradedComm 2 d,
      show (-1 : ZMod ℓ) ^ (2 * d) = 1 from (even_two_mul d).neg_one_pow, one_smul]
  let φ0 : MvPolynomial (Fin 1) (ZMod ℓ) →ₐ[ZMod ℓ]
      Subalgebra.center (ZMod ℓ) (groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp n)) :=
    MvPolynomial.aeval fun _ ↦
      ⟨cyclicRingX ℓ n, Subalgebra.mem_center_iff.mpr fun z ↦ (hx_comm z).symm⟩
  let φ : MvPolynomial (Fin 1) (ZMod ℓ) →ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp n) :=
    (Subalgebra.val _).comp φ0
  have hφ_comm : ∀ (p : MvPolynomial (Fin 1) (ZMod ℓ)) (_ : Fin 1),
      φ p * cyclicRingY ℓ n hdvd = cyclicRingY ℓ n hdvd * φ p := fun p _ ↦
    (Subalgebra.mem_center_iff.mp (φ0 p).2 (cyclicRingY ℓ n hdvd)).symm
  PolyExtAlg.lift φ (fun _ ↦ cyclicRingY ℓ n hdvd) hφ_comm
    (fun _ ↦ cyclicRingY_sq_eq_zero ℓ n hdvd h4)
    (fun _ _ ↦ by rw [cyclicRingY_sq_eq_zero ℓ n hdvd h4, neg_zero])

@[simp]
theorem cyclicCohomologyRingHom_xGen (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    cyclicCohomologyRingHom ℓ n hdvd h4 (PolyExtAlg.xGen 0) = cyclicRingX ℓ n := by
  rw [PolyExtAlg.xGen_eq_polyIncl]
  exact (PolyExtAlg.lift_polyIncl _ _ _ _ _ _).trans (by simp)

@[simp]
theorem cyclicCohomologyRingHom_yGen (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    cyclicCohomologyRingHom ℓ n hdvd h4 (PolyExtAlg.yGen 0) = cyclicRingY ℓ n hdvd :=
  PolyExtAlg.lift_yGen _ _ _ _ _ 0

/-- **Mod-`ℓ` Cohomology Algebra of `C_n`** (`ℓ ∣ n`, `ℓ ≠ 2 ∨ 4 ∣ n`):
`PolyExtAlg (ZMod ℓ) 1 ≃ₐ[ZMod ℓ] CohomologyRing (ZMod ℓ) (CyclicGrp n)`,
sending `xGen 0 ↦ cyclicRingX ℓ n` and `yGen 0 ↦ cyclicRingY ℓ n hdvd`. -/
def cyclicCohomologyRingEquivPolyExt (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    PolyExtAlg (ZMod ℓ) 1 ≃ₐ[ZMod ℓ] groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp n) := by
  let F := cyclicCohomologyRingHom ℓ n hdvd h4
  let FH : ℕ → Type := fun r ↦
    (groupCohomology (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)) r : Type)
  have hF_x : F (PolyExtAlg.xGen 0) = cyclicRingX ℓ n :=
    cyclicCohomologyRingHom_xGen ℓ n hdvd h4
  have hF_y : F (PolyExtAlg.yGen 0) = cyclicRingY ℓ n hdvd :=
    cyclicCohomologyRingHom_yGen ℓ n hdvd h4
  have hF_poly : ∀ (p : MvPolynomial (Fin 1) (ZMod ℓ)),
      F (PolyExtAlg.polyIncl p) = ∑ d ∈ p.support, p.coeff d • (cyclicRingX ℓ n) ^ (d 0) := by
    intro p
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.C_eq_algebraMap,
      AlgHom.commutes, AlgHom.commutes, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_one, map_pow, map_pow]
    change algebraMap (ZMod ℓ) _ (p.coeff d) * (F (PolyExtAlg.xGen 0)) ^ d 0 = _
    rw [hF_x, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hF_deg : ∀ (f : PolyExtAlg (ZMod ℓ) 1) (m : ℕ),
      (F f) m =
        if hm : m % 2 = 0 then
          (f.coeff ∅).coeff (Finsupp.single 0 (m / 2)) •
            ((by omega : 2 * (m / 2) = m) ▸
              cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) (m / 2))
        else
          (f.coeff {0}).coeff (Finsupp.single 0 (m / 2)) •
            ((by omega : 2 * (m / 2) + 1 = m) ▸
              cyclicOddClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n)
                (natCard_cyclicGrp_zmod_eq_zero hdvd) (m / 2)) := by
    intro f m
    have hF_eq : F f = F (PolyExtAlg.polyIncl (f.coeff ∅)) +
        F (PolyExtAlg.polyIncl (f.coeff {0})) * cyclicRingY ℓ n hdvd := by
      conv_lhs => rw [PolyExtAlg.eq_sum_single f]
      have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
        ext I; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h0 : (0 : Fin 1) ∈ I
        · right; ext i; fin_cases i; simp [h0]
        · left; ext i; fin_cases i; simp [h0]
      rw [huniv, Finset.sum_pair (by decide), map_add, PolyExtAlg.single_eq_polyIncl_mul ∅,
        PolyExtAlg.single_eq_polyIncl_mul {0}, map_mul, map_mul]
      rw [← PolyExtAlg.yMonom_eq_single, PolyExtAlg.yMonom_empty, map_one, mul_one,
        ← PolyExtAlg.yGen_eq_single, hF_y]
    have hcomp_sum : ∀ {ι : Type} (s : Finset ι)
        (g : ι → groupCohomology.CohomologyRing (ZMod ℓ) (CyclicGrp n)),
        (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := fun s g ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    rw [hF_eq, DirectSum.add_apply, hF_poly (f.coeff ∅), hF_poly (f.coeff {0}),
      Finset.sum_mul, hcomp_sum, hcomp_sum]
    rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
    · have hm : (2 * a) % 2 = 0 := by omega
      rw [dite_eq_left hm]
      have hsum2 : ∑ d ∈ (f.coeff {0}).support,
          ((f.coeff {0}).coeff d • (cyclicRingX ℓ n) ^ d 0 * cyclicRingY ℓ n hdvd) (2 * a) = 0 := by
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [smul_mul_assoc, cyclicRingX_pow_mul_Y, DirectSum.smul_apply, DirectSum.of_eq_of_ne]
        · rw [smul_zero]
        · omega
      rw [hsum2, add_zero]
      have hsum1 : ∑ d ∈ (f.coeff ∅).support,
          ((f.coeff ∅).coeff d • (cyclicRingX ℓ n) ^ d 0) (2 * a) =
          (f.coeff ∅).coeff (Finsupp.single 0 a) •
            cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n) a := by
        by_cases hmem : Finsupp.single (0 : Fin 1) a ∈ (f.coeff ∅).support
        · rw [Finset.sum_eq_single (Finsupp.single 0 a)]
          · rw [Finsupp.single_eq_same, cyclicRingX_pow, DirectSum.smul_apply, DirectSum.of_eq_same]
          · intro d _ hne
            have hd0 : d 0 ≠ a := fun h ↦ hne (Finsupp.ext fun i ↦ by fin_cases i; simpa using h)
            rw [cyclicRingX_pow, DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by omega),
              smul_zero]
          · intro h; exact absurd hmem h
        · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_smul]
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          have hd0 : d 0 ≠ a := fun h ↦
            hmem ((Finsupp.ext (f := d) (g := Finsupp.single (0 : Fin 1) a) fun i ↦ by
              fin_cases i; simpa using h) ▸ hd)
          rw [cyclicRingX_pow, DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by omega),
            smul_zero]
      rw [hsum1]
      have hdiv : 2 * a / 2 = a := by omega
      congr 1
      · rw [hdiv]
      · exact (eqRec_arg_eq (F := FH) (cyclicEvenClass (ZMod ℓ) (cyclicGrpGen n)
          (forall_mem_zpowers_cyclicGrpGen n)) hdiv (by omega) rfl).symm
    · have hm : ¬ (2 * a + 1) % 2 = 0 := by omega
      rw [dite_eq_right hm]
      have hsum1 : ∑ d ∈ (f.coeff ∅).support,
          ((f.coeff ∅).coeff d • (cyclicRingX ℓ n) ^ d 0) (2 * a + 1) = 0 := by
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [cyclicRingX_pow, DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (by omega),
          smul_zero]
      rw [hsum1, zero_add]
      have hsum2 : ∑ d ∈ (f.coeff {0}).support,
          ((f.coeff {0}).coeff d • (cyclicRingX ℓ n) ^ d 0 * cyclicRingY ℓ n hdvd) (2 * a + 1) =
          (f.coeff {0}).coeff (Finsupp.single 0 a) •
            cyclicOddClass (ZMod ℓ) (cyclicGrpGen n) (forall_mem_zpowers_cyclicGrpGen n)
              (natCard_cyclicGrp_zmod_eq_zero hdvd) a := by
        by_cases hmem : Finsupp.single (0 : Fin 1) a ∈ (f.coeff {0}).support
        · rw [Finset.sum_eq_single (Finsupp.single 0 a)]
          · rw [Finsupp.single_eq_same, smul_mul_assoc, cyclicRingX_pow_mul_Y,
              DirectSum.smul_apply, DirectSum.of_eq_same]
          · intro d _ hne
            have hd0 : d 0 ≠ a := fun h ↦ hne (Finsupp.ext fun i ↦ by fin_cases i; simpa using h)
            rw [smul_mul_assoc, cyclicRingX_pow_mul_Y, DirectSum.smul_apply,
              DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]
          · intro h; exact absurd hmem h
        · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_smul]
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          have hd0 : d 0 ≠ a := fun h ↦
            hmem ((Finsupp.ext (f := d) (g := Finsupp.single (0 : Fin 1) a) fun i ↦ by
              fin_cases i; simpa using h) ▸ hd)
          rw [smul_mul_assoc, cyclicRingX_pow_mul_Y, DirectSum.smul_apply,
            DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero]
      rw [hsum2]
      have hdiv : (2 * a + 1) / 2 = a := by omega
      congr 1
      · rw [hdiv]
      · exact (eqRec_arg_odd_eq (F := FH) (cyclicOddClass (ZMod ℓ) (cyclicGrpGen n)
          (forall_mem_zpowers_cyclicGrpGen n) (natCard_cyclicGrp_zmod_eq_zero hdvd))
          hdiv (by omega) rfl).symm
  refine AlgEquiv.ofBijective F ⟨?_, ?_⟩
  · intro f₁ f₂ hfeq
    have hsub : F (f₁ - f₂) = 0 := by rw [map_sub, hfeq, sub_self]
    suffices h0 : f₁ - f₂ = 0 from sub_eq_zero.mp h0
    ext I d
    have hd_eq : d = Finsupp.single 0 (d 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [hd_eq, PolyExtAlg.zero_coeff, AddMonoidAlgebra.coeff_zero]
    by_cases h0 : (0 : Fin 1) ∈ I
    · have hI : I = {0} := by ext i; fin_cases i; simp [h0]
      subst hI
      have hdeg := hF_deg (f₁ - f₂) (2 * d 0 + 1)
      rw [hsub, DirectSum.zero_apply, dite_eq_right (by omega)] at hdeg
      have hne := eqRec_ne_zero (F := FH)
        (by omega : 2 * ((2 * d 0 + 1) / 2) + 1 = 2 * d 0 + 1)
        (cyclicOddClass_ne_zero hdvd ((2 * d 0 + 1) / 2))
      have hcoeff0 := (smul_eq_zero.mp hdeg.symm).resolve_right hne
      simpa [show (2 * d 0 + 1) / 2 = d 0 by omega] using hcoeff0
    · have hI : I = ∅ := by ext i; fin_cases i; simp [h0]
      subst hI
      have hdeg := hF_deg (f₁ - f₂) (2 * d 0)
      rw [hsub, DirectSum.zero_apply, dite_eq_left (by omega)] at hdeg
      have hne := eqRec_ne_zero (F := FH)
        (by omega : 2 * (2 * d 0 / 2) = 2 * d 0)
        (cyclicEvenClass_ne_zero hdvd (2 * d 0 / 2))
      have hcoeff0 := (smul_eq_zero.mp hdeg.symm).resolve_right hne
      simpa [show 2 * d 0 / 2 = d 0 by omega] using hcoeff0
  · intro z
    refine DirectSum.induction_on z ⟨0, map_zero F⟩ (fun m α ↦ ?_)
      (fun _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂]⟩)
    rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
    · obtain ⟨c, rfl⟩ := cyclic_even_span a α
      refine ⟨c • (PolyExtAlg.xGen 0) ^ a, ?_⟩
      rw [map_smul, map_pow, hF_x, cyclicRingX_pow, DirectSum.of_smul]
    · obtain ⟨c, rfl⟩ := cyclic_odd_span hdvd a α
      refine ⟨c • ((PolyExtAlg.xGen 0) ^ a * PolyExtAlg.yGen 0), ?_⟩
      rw [map_smul, map_mul, map_pow, hF_x, hF_y, cyclicRingX_pow_mul_Y, DirectSum.of_smul]

@[simp]
theorem cyclicCohomologyRingEquivPolyExt_xGen (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    cyclicCohomologyRingEquivPolyExt ℓ n hdvd h4 (PolyExtAlg.xGen 0) = cyclicRingX ℓ n := by
  exact cyclicCohomologyRingHom_xGen ℓ n hdvd h4

@[simp]
theorem cyclicCohomologyRingEquivPolyExt_yGen (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    cyclicCohomologyRingEquivPolyExt ℓ n hdvd h4 (PolyExtAlg.yGen 0) = cyclicRingY ℓ n hdvd := by
  exact cyclicCohomologyRingHom_yGen ℓ n hdvd h4

/-- Commutative-ring helper on `CohomologyRing (ZMod 2) G` (since `-1 = 1` in `ZMod 2`). -/
theorem cohomologyRingModTwoMulComm (G : Type) [Group G]
    (x y : groupCohomology.CohomologyRing (ZMod 2) G) : x * y = y * x := by
  refine DirectSum.induction_on x (by simp) (fun p α ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, h₁, h₂])
  refine DirectSum.induction_on y (by simp) (fun q β ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, h₁, h₂])
  rw [groupCohomology.of_mul_of_gradedComm p q]
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rw [h1, one_pow, one_smul]

/-- **Mod-2 Cohomology Ring of `C_2`**:
`Polynomial (ZMod 2) ≃ₐ[ZMod 2] CohomologyRing (ZMod 2) (CyclicGrp 2)`, sending `X ↦ y`. -/
def cyclicTwoCohomologyRingEquivPoly :
    Polynomial (ZMod 2) ≃ₐ[ZMod 2] groupCohomology.CohomologyRing (ZMod 2) (CyclicGrp 2) := by
  let w := cyclicRingY 2 2 (dvd_refl 2)
  let F2H := fun r ↦ (groupCohomology (Rep.trivial (ZMod 2) (CyclicGrp 2) (ZMod 2)) r : Type)
  have hw_pow : ∀ m : ℕ, w ^ m =
      if hm : m % 2 = 0 then
        DirectSum.of F2H m ((by omega : 2 * (m / 2) = m) ▸
          cyclicEvenClass (ZMod 2) (cyclicGrpGen 2) (forall_mem_zpowers_cyclicGrpGen 2) (m / 2))
      else
        DirectSum.of F2H m ((by omega : 2 * (m / 2) + 1 = m) ▸
          cyclicOddClass (ZMod 2) (cyclicGrpGen 2) (forall_mem_zpowers_cyclicGrpGen 2)
            (natCard_cyclicGrp_zmod_eq_zero (dvd_refl 2)) (m / 2)) := fun m ↦ by
    have hw2 : w ^ 2 = cyclicRingX 2 2 := by rw [sq]; exact cyclicRingY_sq_modTwo_cyclicTwo
    rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
    · rw [dite_eq_left (by omega), pow_mul, hw2, cyclicRingX_pow]
      congr 1
      exact eqRec_arg_eq (F := F2H) (cyclicEvenClass (ZMod 2) (cyclicGrpGen 2)
        (forall_mem_zpowers_cyclicGrpGen 2)) (by omega : a = 2 * a / 2) rfl (by omega)
    · rw [dite_eq_right (by omega), pow_succ, pow_mul, hw2, cyclicRingX_pow_mul_Y]
      congr 1
      exact eqRec_arg_odd_eq (F := F2H) (cyclicOddClass (ZMod 2) (cyclicGrpGen 2)
        (forall_mem_zpowers_cyclicGrpGen 2) (natCard_cyclicGrp_zmod_eq_zero (dvd_refl 2)))
        (by omega : a = (2 * a + 1) / 2) rfl (by omega)
  let F : Polynomial (ZMod 2) →ₐ[ZMod 2] groupCohomology.CohomologyRing (ZMod 2) (CyclicGrp 2) :=
    Polynomial.aeval (R := ZMod 2) (A := groupCohomology.CohomologyRing (ZMod 2) (CyclicGrp 2)) w
  have hF_apply : ∀ (p : Polynomial (ZMod 2)) (m : ℕ),
      (F p) m =
        if hm : m % 2 = 0 then
          p.coeff m • ((by omega : 2 * (m / 2) = m) ▸
            cyclicEvenClass (ZMod 2) (cyclicGrpGen 2) (forall_mem_zpowers_cyclicGrpGen 2) (m / 2))
        else
          p.coeff m • ((by omega : 2 * (m / 2) + 1 = m) ▸
            cyclicOddClass (ZMod 2) (cyclicGrpGen 2) (forall_mem_zpowers_cyclicGrpGen 2)
              (natCard_cyclicGrp_zmod_eq_zero (dvd_refl 2)) (m / 2)) := fun p m ↦ by
    have hsum : F p = ∑ i ∈ p.support, p.coeff i • w ^ i := by
      conv_lhs => rw [p.as_sum_support]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hcomp_sum : ∀ {ι : Type} (s : Finset ι)
        (g : ι → groupCohomology.CohomologyRing (ZMod 2) (CyclicGrp 2)),
        (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := fun s g ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    rw [hsum, hcomp_sum]
    by_cases hmem : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · rw [DirectSum.smul_apply, hw_pow m]
        split_ifs <;> simp [DirectSum.of_eq_same]
      · intro i _ hne
        rw [DirectSum.smul_apply, hw_pow i]
        split_ifs <;> simp [DirectSum.of_eq_of_ne _ _ _ hne.symm]
      · intro h; exact absurd hmem h
    · rw [Polynomial.notMem_support_iff.mp hmem]
      simp only [zero_smul]
      have hzero : ∑ i ∈ p.support, (p.coeff i • w ^ i) m = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : i ≠ m := fun h ↦ hmem (h ▸ hi)
        rw [DirectSum.smul_apply, hw_pow i]
        split_ifs <;> simp [DirectSum.of_eq_of_ne _ _ _ hne.symm]
      rw [hzero]
      split_ifs <;> rfl
  refine AlgEquiv.ofBijective F ⟨?_, ?_⟩
  · intro p₁ p₂ hpeq
    have hsub : F (p₁ - p₂) = 0 := by rw [map_sub, hpeq, sub_self]
    suffices h0 : p₁ - p₂ = 0 from sub_eq_zero.mp h0
    ext m
    have hm := hF_apply (p₁ - p₂) m
    rw [hsub, DirectSum.zero_apply] at hm
    rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
    · rw [dite_eq_left (by omega)] at hm
      have hne := eqRec_ne_zero (F := F2H) (by omega : 2 * (2 * a / 2) = 2 * a)
        (cyclicEvenClass_ne_zero (dvd_refl 2) (2 * a / 2))
      exact (smul_eq_zero.mp hm.symm).resolve_right hne
    · rw [dite_eq_right (by omega)] at hm
      have hne := eqRec_ne_zero (F := F2H) (by omega : 2 * ((2 * a + 1) / 2) + 1 = 2 * a + 1)
        (cyclicOddClass_ne_zero (dvd_refl 2) ((2 * a + 1) / 2))
      exact (smul_eq_zero.mp hm.symm).resolve_right hne
  · intro z
    refine DirectSum.induction_on z ⟨0, map_zero F⟩ (fun m α ↦ ?_)
      (fun _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩)
    rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
    · obtain ⟨c, rfl⟩ := cyclic_even_span a α
      refine ⟨Polynomial.C c * Polynomial.X ^ (2 * a), ?_⟩
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hw_pow (2 * a),
        dite_eq_left (by omega), DirectSum.of_smul]
      congr 2
      exact eqRec_arg_eq (F := F2H) (cyclicEvenClass (ZMod 2) (cyclicGrpGen 2)
        (forall_mem_zpowers_cyclicGrpGen 2)) (by omega : 2 * a / 2 = a) (by omega) rfl
    · obtain ⟨c, rfl⟩ := cyclic_odd_span (dvd_refl 2) a α
      refine ⟨Polynomial.C c * Polynomial.X ^ (2 * a + 1), ?_⟩
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hw_pow (2 * a + 1),
        dite_eq_right (by omega), DirectSum.of_smul]
      congr 2
      exact eqRec_arg_odd_eq (F := F2H) (cyclicOddClass (ZMod 2) (cyclicGrpGen 2)
        (forall_mem_zpowers_cyclicGrpGen 2) (natCard_cyclicGrp_zmod_eq_zero (dvd_refl 2)))
        (by omega : (2 * a + 1) / 2 = a) (by omega) rfl

@[simp]
theorem cyclicTwoCohomologyRingEquivPoly_X :
    cyclicTwoCohomologyRingEquivPoly Polynomial.X = cyclicRingY 2 2 (dvd_refl 2) := by
  exact Polynomial.aeval_X (cyclicRingY 2 2 (dvd_refl 2))

/-- Group homomorphism `C_n →* C_m` sending generator `1 ↦ d` (assuming `m ∣ d * n`). -/
def cyclicPowerHom (n m d : ℕ) [NeZero n] (h : m ∣ d * n) :
    CyclicGrp n →* CyclicGrp m where
  toFun x := Multiplicative.ofAdd (((d * (Multiplicative.toAdd x).val : ℕ) : ZMod m))
  map_one' := by simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    have hval : (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
        ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n := by
      rw [ZMod.val_add]
    rw [hval, ← Nat.cast_add]
    have hmod : (d * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) : ℕ) ≡
        d * ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) [MOD m] := by
      have hdiv : ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) =
          n * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / n) +
          ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n :=
        (Nat.div_add_mod _ n).symm
      rcases h with ⟨q, hq⟩
      rw [Nat.modEq_iff_dvd]
      refine ⟨((q * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / n) : ℕ) : ℤ),
        ?_⟩
      have hnat : d * ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) =
          m * (q * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / n)) +
          d * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) := by
        calc d * ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val)
            = d * (n * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / n) +
                ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) := by
                rw [← hdiv]
          _ = (d * n) * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / n) +
                d * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) := by ring
          _ = m * (q * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / n)) +
                d * (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) := by
                rw [hq]; ring
      zify at hnat ⊢; linarith
    rw [← ZMod.natCast_eq_natCast_iff] at hmod
    rw [hmod, mul_add, Nat.cast_add]

theorem cyclicPowerHom_gen (n m d : ℕ) [NeZero n] (h : m ∣ d * n) :
    cyclicPowerHom n m d h (cyclicGrpGen n) = (cyclicGrpGen m) ^ d := by
  apply Multiplicative.toAdd.injective
  simp only [cyclicPowerHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_cyclicGrpGen, toAdd_ofAdd,
    toAdd_pow, nsmul_eq_mul, mul_one]
  by_cases hn1 : n = 1
  · subst hn1
    have hm1 : m ∣ d := by simpa using h
    simp only [ZMod.val_one_eq_one_mod, Nat.mod_one, mul_zero, Nat.cast_zero]
    symm
    exact (ZMod.natCast_eq_zero_iff d m).mpr hm1
  · have hlt : 1 < n := by have := NeZero.ne n; omega
    have : Fact (1 < n) := ⟨hlt⟩
    rw [ZMod.val_one, mul_one]

/-- Pullback of `cyclicRingY` along `cyclicPowerHom n m d`: multiplies by `(d : ZMod ℓ)`. -/
theorem cohomologyRingMap_cyclicPowerHom_Y {ℓ n m d : ℕ} [NeZero n] [NeZero m]
    (h : m ∣ d * n) (hℓn : ℓ ∣ n) (hℓm : ℓ ∣ m) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (cyclicPowerHom n m d h)
        (cyclicRingY ℓ m hℓm) =
      (d : ZMod ℓ) • cyclicRingY ℓ n hℓn := by
  rw [cyclicRingY_eq, groupCohomology.cohomologyRingMap_of, cyclicRingY_eq, ← DirectSum.of_smul]
  congr 1
  have hmap := Rep.FiniteCyclicGroup.map_groupCohomologyπOdd_one
    (A := Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ))
    (B := Rep.trivial (ZMod ℓ) (CyclicGrp m) (ZMod ℓ))
    (g := cyclicGrpGen n) (hg := forall_mem_zpowers_cyclicGrpGen n)
    (g' := cyclicGrpGen m) (hg' := forall_mem_zpowers_cyclicGrpGen m)
    (f := cyclicPowerHom n m d h) d (cyclicPowerHom_gen n m d h)
    (𝟙 (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)))
    ⟨1, by
      change (Rep.trivial (ZMod ℓ) (CyclicGrp m) (ZMod ℓ)).ρ.norm (1 : ZMod ℓ) = 0
      rw [Representation.norm_trivial_apply, natCard_cyclicGrp_zmod_eq_zero hℓm, zero_smul]⟩
    ⟨(d : ZMod ℓ), by
      change (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ)).ρ.norm (d : ZMod ℓ) = 0
      rw [Representation.norm_trivial_apply, natCard_cyclicGrp_zmod_eq_zero hℓn, zero_smul]⟩
    (by
      change (d : ZMod ℓ) = ∑ _x ∈ Finset.range d, (1 : ZMod ℓ)
      simp)
  refine hmap.trans ?_
  rw [cyclicOddClass_eq, ← map_smul]
  congr 1; apply Subtype.ext; simp

/-- Pullback of `cyclicRingX` along `cyclicPowerHom n m d` with `d * n = s * m`:
multiplies by `(s : ZMod ℓ)`. -/
theorem cohomologyRingMap_cyclicPowerHom_X {ℓ n m d s : ℕ} [NeZero n] [NeZero m]
    (h : d * n = s * m) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (cyclicPowerHom n m d ⟨s, by rw [h, mul_comm]⟩) (cyclicRingX ℓ m) =
      (s : ZMod ℓ) • cyclicRingX ℓ n := by
  rw [cyclicRingX_eq, groupCohomology.cohomologyRingMap_of, cyclicRingX_eq, ← DirectSum.of_smul]
  congr 1
  have hcard : d * Nat.card (CyclicGrp n) = s * Nat.card (CyclicGrp m) := by
    rw [natCard_cyclicGrp, natCard_cyclicGrp, h]
  have hmap := Rep.FiniteCyclicGroup.map_groupCohomologyπEven_two
    (A := Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ))
    (B := Rep.trivial (ZMod ℓ) (CyclicGrp m) (ZMod ℓ))
    (g := cyclicGrpGen n) (hg := forall_mem_zpowers_cyclicGrpGen n)
    (g' := cyclicGrpGen m) (hg' := forall_mem_zpowers_cyclicGrpGen m)
    (f := cyclicPowerHom n m d ⟨s, by rw [h, mul_comm]⟩) d
    (cyclicPowerHom_gen n m d ⟨s, by rw [h, mul_comm]⟩)
    (𝟙 (Rep.trivial (ZMod ℓ) (CyclicGrp n) (ZMod ℓ))) s hcard
    ⟨1, by simp [Rep.sub_hom, Rep.applyAsHom]⟩
    ⟨(s : ZMod ℓ), by simp [Rep.sub_hom, Rep.applyAsHom]⟩
    (by change (s : ZMod ℓ) = s • (1 : ZMod ℓ); simp)
  refine hmap.trans ?_
  rw [cyclicEvenClass_succ, ← map_smul]
  congr 1; apply Subtype.ext; simp

/-- Canonical subgroup inclusion `C_2 ↪ C_{2^a}` (`1 ≤ a`, sending `1 ↦ 2^{a-1}`). -/
def cyclicTwoIncl (a : ℕ) (ha : 1 ≤ a) : CyclicGrp 2 →* CyclicGrp (2 ^ a) :=
  cyclicPowerHom 2 (2 ^ a) (2 ^ (a - 1)) ⟨1, by
    rw [mul_one, ← pow_succ, Nat.sub_add_cancel ha]⟩

theorem cohomologyRingMap_cyclicTwoIncl_Y (a : ℕ) (ha : 2 ≤ a) :
    groupCohomology.cohomologyRingMap (k := ZMod 2) (cyclicTwoIncl a (by omega))
        (cyclicRingY 2 (2 ^ a) (dvd_pow_self 2 (by omega))) = 0 := by
  rw [cyclicTwoIncl, cohomologyRingMap_cyclicPowerHom_Y _ (dvd_refl 2) (dvd_pow_self 2 (by omega))]
  have h0 : ((2 ^ (a - 1) : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact dvd_pow_self 2 (by omega)
  rw [h0, zero_smul]

theorem cohomologyRingMap_cyclicTwoIncl_X (a : ℕ) (ha : 1 ≤ a) :
    groupCohomology.cohomologyRingMap (k := ZMod 2) (cyclicTwoIncl a ha)
        (cyclicRingX 2 (2 ^ a)) =
      cyclicRingY 2 2 (dvd_refl 2) * cyclicRingY 2 2 (dvd_refl 2) := by
  rw [cyclicTwoIncl, cohomologyRingMap_cyclicPowerHom_X (s := 1)
    (by rw [one_mul, ← pow_succ, Nat.sub_add_cancel ha]), Nat.cast_one, one_smul,
    cyclicRingY_sq_modTwo_cyclicTwo]

end CyclicRings

/-! ### 3. Maximal Torus `T_m = (C_n)^m` and Elementary Abelian `E_N = (C_2)^N` Algebras -/

section TorusAndElemAbelian

/-- Finite rank-`m` torus `T_m(n) = Fin m → CyclicGrp n`. -/
abbrev CyclicTorus (n m : ℕ) : Type := Fin m → CyclicGrp n

/-- Coordinate permutation automorphism on `CyclicTorus n m`: `(σ • t)_i = t_{σ i}`. -/
def cyclicTorusPermHom (n m : ℕ) (σ : Equiv.Perm (Fin m)) :
    CyclicTorus n m →* CyclicTorus n m where
  toFun t i := t (σ i)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem cyclicTorusPermHom_apply (n m : ℕ) (σ : Equiv.Perm (Fin m))
    (t : CyclicTorus n m) (i : Fin m) :
    cyclicTorusPermHom n m σ t i = t (σ i) := by rfl

/-- Coordinate power endomorphism on `CyclicTorus n m`: `t_i ↦ t_i ^ (d i)`. -/
def cyclicTorusPowerHom (n m : ℕ) [NeZero n] (d : Fin m → ℕ) :
    CyclicTorus n m →* CyclicTorus n m :=
  MonoidHom.pi fun i ↦
    (cyclicPowerHom n n (d i) ⟨d i, mul_comm _ _⟩).comp (Pi.evalMonoidHom (fun _ ↦ CyclicGrp n) i)

@[simp]
theorem cyclicTorusPowerHom_apply (n m : ℕ) [NeZero n] (d : Fin m → ℕ)
    (t : CyclicTorus n m) (i : Fin m) :
    cyclicTorusPowerHom n m d t i =
      cyclicPowerHom n n (d i) ⟨d i, mul_comm _ _⟩ (t i) := by rfl

private def polyExtSplitEquiv (R : Type*) [CommRing R] (m : ℕ) :
    (PolyExtAlg R 1 ⊗[R] PolyExtAlg R m) ≃ₗ[R] PolyExtAlg R (m + 1) := by
  let emb1 : PolyExtAlg R 1 →ₐ[R] PolyExtAlg R (m + 1) :=
    PolyExtAlg.lift (PolyExtAlg.polyIncl.comp
        (MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin (m + 1)))))
      (fun _ ↦ PolyExtAlg.yGen 0)
      (fun p _ ↦ by
        rw [AlgHom.comp_apply, PolyExtAlg.mul_polyIncl])
      (fun _ ↦ PolyExtAlg.yGen_mul_self 0)
      (fun _ _ ↦ by rw [PolyExtAlg.yGen_mul_self, neg_zero])
  let embM : PolyExtAlg R m →ₐ[R] PolyExtAlg R (m + 1) :=
    PolyExtAlg.lift (PolyExtAlg.polyIncl.comp (MvPolynomial.rename Fin.succ))
      (fun j ↦ PolyExtAlg.yGen j.succ)
      (fun p j ↦ by rw [AlgHom.comp_apply, PolyExtAlg.mul_polyIncl])
      (fun j ↦ PolyExtAlg.yGen_mul_self j.succ)
      (fun i j ↦ PolyExtAlg.yGen_mul_comm i.succ j.succ)
  let fwd : (PolyExtAlg R 1 ⊗[R] PolyExtAlg R m) →ₗ[R] PolyExtAlg R (m + 1) :=
    TensorProduct.lift (LinearMap.mk₂ R (fun u v ↦ emb1 u * embM v)
      (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm]))
  let splitPolyAlg : MvPolynomial (Fin (m + 1)) R →ₐ[R]
      (MvPolynomial (Fin 1) R ⊗[R] MvPolynomial (Fin m) R) :=
    MvPolynomial.aeval (Fin.cases (MvPolynomial.X (0 : Fin 1) ⊗ₜ[R] (1 : MvPolynomial (Fin m) R))
      fun j ↦ (1 : MvPolynomial (Fin 1) R) ⊗ₜ[R] MvPolynomial.X j)
  let mulPolyAlg : (MvPolynomial (Fin 1) R ⊗[R] MvPolynomial (Fin m) R) →ₐ[R]
      MvPolynomial (Fin (m + 1)) R :=
    Algebra.TensorProduct.lift (MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin (m + 1))))
      (MvPolynomial.rename Fin.succ) (fun _ _ ↦ Commute.all _ _)
  have hsplit_mul : ∀ (p : MvPolynomial (Fin 1) R) (q : MvPolynomial (Fin m) R),
      splitPolyAlg (MvPolynomial.rename (fun _ ↦ (0 : Fin (m + 1))) p *
        MvPolynomial.rename Fin.succ q) = p ⊗ₜ[R] q := by
    have hcomp : splitPolyAlg.comp mulPolyAlg = AlgHom.id R _ := by
      apply Algebra.TensorProduct.ext
      · refine MvPolynomial.algHom_ext fun i ↦ ?_
        fin_cases i; simp [splitPolyAlg, mulPolyAlg]
      · refine MvPolynomial.algHom_ext fun j ↦ ?_
        simp [splitPolyAlg, mulPolyAlg]
    intro p q
    have h := AlgHom.congr_fun hcomp (p ⊗ₜ[R] q)
    simpa [mulPolyAlg] using h
  have hmul_split : mulPolyAlg.comp splitPolyAlg = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun x ↦ ?_
    cases x using Fin.cases <;> simp [splitPolyAlg, mulPolyAlg]
  let bwd : PolyExtAlg R (m + 1) →ₗ[R] (PolyExtAlg R 1 ⊗[R] PolyExtAlg R m) :=
    { toFun := fun f ↦
        ∑ I : Finset (Fin (m + 1)),
          let I1 : Finset (Fin 1) := if (0 : Fin (m + 1)) ∈ I then {0} else ∅
          let Im : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.succ ∈ I
          TensorProduct.map
            (LinearMap.mk₂ R (fun p (u : PolyExtAlg R 1) ↦ PolyExtAlg.polyIncl p * u)
              (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
              (fun _ _ _ ↦ by rw [mul_add]) (fun _ _ _ ↦ by rw [mul_smul_comm])
              |>.flip (PolyExtAlg.yMonom I1))
            (LinearMap.mk₂ R (fun q (v : PolyExtAlg R m) ↦ PolyExtAlg.polyIncl q * v)
              (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
              (fun _ _ _ ↦ by rw [mul_add]) (fun _ _ _ ↦ by rw [mul_smul_comm])
              |>.flip (PolyExtAlg.yMonom Im))
            (splitPolyAlg (f.coeff I))
      map_add' := fun f g ↦ by
        simp only [PolyExtAlg.add_coeff, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp only [PolyExtAlg.smul_coeff, map_smul, RingHom.id_apply, Finset.smul_sum] }
  have hEmb1_single : ∀ (I1 : Finset (Fin 1)) (p : MvPolynomial (Fin 1) R),
      emb1 (PolyExtAlg.single I1 p) =
        PolyExtAlg.single (I1.map ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩)
          (MvPolynomial.rename (fun _ ↦ (0 : Fin (m + 1))) p) := by
    intro I1 p
    rw [PolyExtAlg.single_eq_polyIncl_mul I1, map_mul, PolyExtAlg.lift_polyIncl,
      PolyExtAlg.single_eq_polyIncl_mul (I1.map _)]
    congr 1
    by_cases h0 : (0 : Fin 1) ∈ I1
    · have hI1 : I1 = {0} := by ext i; fin_cases i; simp [h0]
      subst hI1
      rw [← PolyExtAlg.yGen_eq_single, PolyExtAlg.lift_yGen, Finset.map_singleton,
        PolyExtAlg.yGen_eq_single]
      rfl
    · have hI1 : I1 = ∅ := by ext i; fin_cases i; simp [h0]
      subst hI1
      rw [← PolyExtAlg.yMonom_eq_single, PolyExtAlg.yMonom_empty, map_one, Finset.map_empty,
        ← PolyExtAlg.yMonom_eq_single, PolyExtAlg.yMonom_empty]
  have hEmbM_single : ∀ (Im : Finset (Fin m)) (q : MvPolynomial (Fin m) R),
      embM (PolyExtAlg.single Im q) =
        PolyExtAlg.single (Im.map ⟨Fin.succ, Fin.succ_injective m⟩)
          (MvPolynomial.rename Fin.succ q) := by
    intro Im q
    rw [PolyExtAlg.single_eq_polyIncl_mul Im, map_mul, PolyExtAlg.lift_polyIncl,
      PolyExtAlg.single_eq_polyIncl_mul (Im.map _)]
    congr 1
    rw [← PolyExtAlg.yMonom_eq_single, ← PolyExtAlg.yMonom_eq_single,
      PolyExtAlg.yMonom_eq_list_prod, map_list_prod, List.map_map,
      PolyExtAlg.yMonom_eq_list_prod]
    have hsort : (Im.map ⟨Fin.succ, Fin.succ_injective m⟩).sort (· ≤ ·) =
        (Im.sort (· ≤ ·)).map Fin.succ := by
      have hperm : ((Im.map ⟨Fin.succ, Fin.succ_injective m⟩).sort (· ≤ ·)).Perm
          ((Im.sort (· ≤ ·)).map Fin.succ) := by
        rw [← Multiset.coe_eq_coe, Finset.sort_eq, Finset.map_val, ← Multiset.map_coe,
          Finset.sort_eq]
        rfl
      exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
        (Finset.pairwise_sort _ _)
        ((Finset.pairwise_sort Im (· ≤ ·)).map Fin.succ (fun _ _ h ↦ Fin.succ_le_succ_iff.mpr h))
    rw [hsort, List.map_map]
    congr 1
    exact List.map_congr_left fun j _ ↦ PolyExtAlg.lift_yGen _ _ _ _ _ j
  have hmul_single : ∀ (I1 : Finset (Fin 1)) (Im : Finset (Fin m))
      (p : MvPolynomial (Fin 1) R) (q : MvPolynomial (Fin m) R),
      fwd (PolyExtAlg.single I1 p ⊗ₜ[R] PolyExtAlg.single Im q) =
        PolyExtAlg.single
          (I1.map ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩ ∪
            Im.map ⟨Fin.succ, Fin.succ_injective m⟩)
          (MvPolynomial.rename (fun _ ↦ (0 : Fin (m + 1))) p * MvPolynomial.rename Fin.succ q) := by
    intro I1 Im p q
    change emb1 (PolyExtAlg.single I1 p) * embM (PolyExtAlg.single Im q) = _
    rw [hEmb1_single, hEmbM_single, PolyExtAlg.single_mul_single]
    have hdisj : Disjoint (I1.map ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩)
        (Im.map ⟨Fin.succ, Fin.succ_injective m⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨j, _, hj⟩
      exact Fin.succ_ne_zero j hj
    have hinv0 : finExtInv (I1.map ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩)
        (Im.map ⟨Fin.succ, Fin.succ_injective m⟩) = 0 := by
      rw [finExtInv_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hxy hlt
      simp only [Finset.mem_product, Finset.mem_map, Function.Embedding.coeFn_mk] at hxy
      rcases hxy.1 with ⟨_, _, rfl⟩
      exact Fin.not_lt_zero y hlt
    rw [ite_eq_left hdisj, finExtSign_eq_negOnePow, hinv0]
    simp
  have hleft : Function.LeftInverse bwd fwd := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [PolyExtAlg.eq_sum_single u, PolyExtAlg.eq_sum_single v, TensorProduct.sum_tmul,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun I1 _ ↦ ?_
      rw [TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun Im _ ↦ ?_
      rw [hmul_single]
      set I := I1.map ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩ ∪
        Im.map ⟨Fin.succ, Fin.succ_injective m⟩
      dsimp only [bwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single I]
      · have hI1_eq : (if (0 : Fin (m + 1)) ∈ I then ({0} : Finset (Fin 1)) else ∅) = I1 := by
          ext i; fin_cases i
          simp only [I, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
            Fin.succ_ne_zero, and_false, exists_false, or_false]
          split_ifs with h
          · simp only [Finset.mem_singleton]
            rcases h with ⟨j, hj, _⟩
            have hj0 : j = 0 := Subsingleton.elim j 0
            subst hj0; exact iff_of_true rfl hj
          · simp only [Finset.notMem_empty, false_iff]
            exact fun h0 ↦ h ⟨0, h0, rfl⟩
        have hIm_eq : (Finset.univ.filter fun j : Fin m ↦ j.succ ∈ I) = Im := by
          ext j
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
          constructor
          · rintro (⟨_, _, h0⟩ | hj)
            · exact absurd h0.symm (Fin.succ_ne_zero j)
            · exact hj
          · exact Or.inr
        rw [PolyExtAlg.single_coeff, ite_eq_left rfl, hI1_eq, hIm_eq, hsplit_mul,
          TensorProduct.map_tmul]
        simp only [LinearMap.flip_apply, LinearMap.mk₂_apply, PolyExtAlg.yMonom_eq_single,
          ← PolyExtAlg.single_eq_polyIncl_mul]
      · intro K _ hK; rw [PolyExtAlg.single_coeff, ite_eq_right hK, map_zero, map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hright : Function.RightInverse bwd fwd := fun f ↦ by
    rw [PolyExtAlg.eq_sum_single f, map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    dsimp only [bwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single I]
    · rw [PolyExtAlg.single_coeff, ite_eq_left rfl]
      set I1 : Finset (Fin 1) := if (0 : Fin (m + 1)) ∈ I then {0} else ∅
      set Im : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.succ ∈ I
      have hI_eq : I1.map ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩ ∪
          Im.map ⟨Fin.succ, Fin.succ_injective m⟩ = I := by
        ext x
        cases x using Fin.cases with
        | zero =>
          simp only [I1, Im, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
            Fin.succ_ne_zero, and_false, exists_false, or_false]
          split_ifs with h
          · exact ⟨fun _ ↦ h, fun _ ↦ ⟨0, Finset.mem_singleton_self 0, rfl⟩⟩
          · exact ⟨fun ⟨_, ha, _⟩ ↦ absurd ha (Finset.notMem_empty _), fun h0 ↦ absurd h0 h⟩
        | succ j =>
          simp only [I1, Im, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
            Fin.succ_inj, exists_eq_right, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, _, h0⟩ | hj)
            · exact absurd h0.symm (Fin.succ_ne_zero j)
            · exact hj
          · exact Or.inr
      have hlin : ∀ z : MvPolynomial (Fin 1) R ⊗[R] MvPolynomial (Fin m) R,
          fwd (TensorProduct.map
            ((LinearMap.mk₂ R (fun p (u : PolyExtAlg R 1) ↦ PolyExtAlg.polyIncl p * u)
              (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
              (fun _ _ _ ↦ by rw [mul_add]) (fun _ _ _ ↦ by rw [mul_smul_comm])).flip
                (PolyExtAlg.yMonom I1))
            ((LinearMap.mk₂ R (fun q (v : PolyExtAlg R m) ↦ PolyExtAlg.polyIncl q * v)
              (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, smul_mul_assoc])
              (fun _ _ _ ↦ by rw [mul_add]) (fun _ _ _ ↦ by rw [mul_smul_comm])).flip
                (PolyExtAlg.yMonom Im)) z) =
          PolyExtAlg.single I (mulPolyAlg z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul p q =>
          rw [TensorProduct.map_tmul]
          simp only [LinearMap.flip_apply, LinearMap.mk₂_apply, PolyExtAlg.yMonom_eq_single,
            ← PolyExtAlg.single_eq_polyIncl_mul]
          rw [hmul_single, hI_eq]
          simp [mulPolyAlg]
        | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, PolyExtAlg.single_add, h₁, h₂]
      rw [hlin, ← AlgHom.comp_apply, hmul_split, AlgHom.id_apply]
    · intro K _ hK; rw [PolyExtAlg.single_coeff, ite_eq_right hK, map_zero, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)

/-- **Maximal Torus Mod-`ℓ` Cohomology Algebra Homomorphism** (`ℓ ∣ n`, `ℓ ≠ 2 ∨ 4 ∣ n`):
`PolyExtAlg (ZMod ℓ) m →ₐ[ZMod ℓ] CohomologyRing (ZMod ℓ) (CyclicTorus n m)`. -/
def torusCohomologyRingHom (ℓ n m : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    PolyExtAlg (ZMod ℓ) m →ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n m) :=
  let pr (i : Fin m) := Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i
  let xClass (i : Fin m) : groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n m) :=
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (pr i) (cyclicRingX ℓ n)
  let yClass (i : Fin m) : groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n m) :=
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (pr i) (cyclicRingY ℓ n hdvd)
  have hx_center : ∀ i : Fin m, xClass i ∈ Subalgebra.center (ZMod ℓ)
      (groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n m)) := fun i ↦
    Subalgebra.mem_center_iff.mpr fun z ↦ by
      refine DirectSum.induction_on z (by simp) (fun d β ↦ ?_)
        (fun _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, h₁, h₂])
      dsimp only [xClass]
      rw [cyclicRingX_eq, groupCohomology.cohomologyRingMap_of,
        groupCohomology.of_mul_of_gradedComm d 2,
        show (-1 : ZMod ℓ) ^ (d * 2) = 1 from (even_two_mul d |> fun h ↦ by
          rw [mul_comm]; exact h.neg_one_pow), one_smul]
  let φ0 : MvPolynomial (Fin m) (ZMod ℓ) →ₐ[ZMod ℓ]
      Subalgebra.center (ZMod ℓ) (groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n m)) :=
    MvPolynomial.aeval fun i ↦ ⟨xClass i, hx_center i⟩
  let φ : MvPolynomial (Fin m) (ZMod ℓ) →ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n m) :=
    (Subalgebra.val _).comp φ0
  have hφ_comm : ∀ (p : MvPolynomial (Fin m) (ZMod ℓ)) (a : Fin m),
      φ p * yClass a = yClass a * φ p := fun p a ↦
    (Subalgebra.mem_center_iff.mp (φ0 p).2 (yClass a)).symm
  PolyExtAlg.lift φ yClass hφ_comm
    (fun a ↦ by
      dsimp only [yClass]
      rw [← map_mul, cyclicRingY_sq_eq_zero ℓ n hdvd h4, map_zero])
    (fun a b ↦ by
      dsimp only [yClass]
      rw [cyclicRingY_eq, groupCohomology.cohomologyRingMap_of,
        groupCohomology.cohomologyRingMap_of, groupCohomology.of_mul_of_gradedComm 1 1]
      simp)

@[simp]
theorem torusCohomologyRingHom_xGen (ℓ n m : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) (i : Fin m) :
    torusCohomologyRingHom ℓ n m hdvd h4 (PolyExtAlg.xGen i) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i) (cyclicRingX ℓ n) := by
  rw [PolyExtAlg.xGen_eq_polyIncl]
  exact (PolyExtAlg.lift_polyIncl _ _ _ _ _ _).trans (by simp)

@[simp]
theorem torusCohomologyRingHom_yGen (ℓ n m : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) (i : Fin m) :
    torusCohomologyRingHom ℓ n m hdvd h4 (PolyExtAlg.yGen i) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i) (cyclicRingY ℓ n hdvd) :=
  PolyExtAlg.lift_yGen _ _ _ _ _ i

private lemma groupCohomology_succ_eq_zero_of_subsingleton {k G : Type} [CommRing k] [Group G]
    [Subsingleton G] (d : ℕ) (α : groupCohomology (Rep.trivial k G k) (d + 1)) : α = 0 := by
  let _ : CommGroup G := { mul_comm := fun _ _ ↦ Subsingleton.elim _ _ }
  let _ : Fintype G := Fintype.ofSubsingleton (1 : G)
  have hgen : ∀ x : G, x ∈ Subgroup.zpowers (1 : G) := fun x ↦ by
    rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _
  have hnorm_id : ∀ r : k,
      ((Rep.trivial k G k).norm.asHom).hom.toLinearMap r = r := fun r ↦ by
    change (Rep.trivial k G k).ρ.norm r = r
    rw [Representation.norm_trivial_apply, Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩,
      Nat.cast_one, one_smul]
  rcases Nat.even_or_odd' (d + 1) with ⟨a, ha | ha⟩
  · cases a with
    | zero => omega
    | succ a =>
      obtain ⟨⟨c, hc⟩, rfl⟩ := Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective
        (Rep.trivial k G k) (1 : G) hgen (d + 1) (ha ▸ even_two_mul (a + 1)) α
      rw [Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff]
      exact ⟨c, hnorm_id c⟩
  · obtain ⟨⟨c, hc⟩, rfl⟩ := Rep.FiniteCyclicGroup.groupCohomologyπOdd_surjective
      (Rep.trivial k G k) (1 : G) hgen (d + 1) ⟨a, ha⟩ α
    have hc0 : c = 0 := by
      have h0 : ((Rep.trivial k G k).norm.asHom).hom.toLinearMap c = 0 := hc
      rwa [hnorm_id] at h0
    have hsub0 : (⟨c, hc⟩ : LinearMap.ker ((Rep.trivial k G k).norm.asHom).hom.toLinearMap) = 0 :=
      Subtype.ext hc0
    rw [hsub0, map_zero]

private lemma cohomologyRing_subsingleton_surj {k G : Type} [CommRing k] [Group G]
    [Subsingleton G] (z : groupCohomology.CohomologyRing k G) :
    ∃ c : k, z = algebraMap k _ c := by
  refine DirectSum.induction_on z ⟨0, by simp⟩ (fun d α ↦ ?_)
    (fun _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂]⟩)
  cases d with
  | zero =>
    refine ⟨(groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).hom α, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    change DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) 0 α =
      _ • DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) 0
        ((groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).inv 1)
    rw [← DirectSum.of_smul, ← map_smul, smul_eq_mul, mul_one, Iso.hom_inv_id_apply]
  | succ d =>
    exact ⟨0, by rw [groupCohomology_succ_eq_zero_of_subsingleton d α, map_zero, map_zero]⟩

private lemma cohomologyRing_algebraMap_injective {k G : Type} [CommRing k] [Group G] :
    Function.Injective (algebraMap k (groupCohomology.CohomologyRing k G)) := by
  intro a b hab
  have h0eq := congrArg (fun u : groupCohomology.CohomologyRing k G ↦
    (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).hom (u 0)) hab
  have heval : ∀ r : k, (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).hom
      ((algebraMap k (groupCohomology.CohomologyRing k G) r) 0) = r := fun r ↦ by
    rw [Algebra.algebraMap_eq_smul_one, DirectSum.smul_apply, map_smul]
    change r • (groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).hom
      ((DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type)) 0
        ((groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G k)).inv 1)) 0) = r
    rw [DirectSum.of_eq_same, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply,
      smul_eq_mul, mul_one]
  rwa [heval a, heval b] at h0eq

private def cyclicTorusConsMulEquiv (n m : ℕ) :
    CyclicTorus n (m + 1) ≃* CyclicGrp n × CyclicTorus n m where
  toFun t := (t 0, fun j ↦ t j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv t := funext fun i ↦ by cases i using Fin.cases <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
  map_mul' _ _ := rfl

private def cyclicTorusConsAlgEquiv (k : Type) [CommRing k] (n m : ℕ) :
    groupCohomology.CohomologyRing k (CyclicGrp n × CyclicTorus n m) ≃ₐ[k]
      groupCohomology.CohomologyRing k (CyclicTorus n (m + 1)) :=
  AlgEquiv.ofAlgHom
    (groupCohomology.cohomologyRingMap (k := k) (cyclicTorusConsMulEquiv n m).toMonoidHom)
    (groupCohomology.cohomologyRingMap (k := k) (cyclicTorusConsMulEquiv n m).symm.toMonoidHom)
    (by
      rw [← groupCohomology.cohomologyRingMap_comp]
      have : (cyclicTorusConsMulEquiv n m).symm.toMonoidHom.comp
          (cyclicTorusConsMulEquiv n m).toMonoidHom = MonoidHom.id _ :=
        MonoidHom.ext fun x ↦ (cyclicTorusConsMulEquiv n m).symm_apply_apply x
      rw [this, groupCohomology.cohomologyRingMap_id])
    (by
      rw [← groupCohomology.cohomologyRingMap_comp]
      have : (cyclicTorusConsMulEquiv n m).toMonoidHom.comp
          (cyclicTorusConsMulEquiv n m).symm.toMonoidHom = MonoidHom.id _ :=
        MonoidHom.ext fun x ↦ (cyclicTorusConsMulEquiv n m).apply_symm_apply x
      rw [this, groupCohomology.cohomologyRingMap_id])

theorem torusCohomologyRingHom_bijective (ℓ n : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    ∀ m : ℕ, Function.Bijective (torusCohomologyRingHom ℓ n m hdvd h4)
  | 0 => by
    constructor
    · intro f₁ f₂ hfeq
      have h1 : ∀ f : PolyExtAlg (ZMod ℓ) 0,
          f = algebraMap (ZMod ℓ) _ ((f.coeff ∅).coeff 0) := fun f ↦ by
        ext I d
        have hI : I = ∅ := Subsingleton.elim I ∅
        have hd : d = 0 := Subsingleton.elim d 0
        subst hI; subst hd
        have hone : (1 : PolyExtAlg (ZMod ℓ) 0).coeff ∅ = 1 := by
          rw [← PolyExtAlg.yMonom_empty, PolyExtAlg.yMonom_eq_single, PolyExtAlg.single_coeff,
            ite_eq_left rfl]
        rw [Algebra.algebraMap_eq_smul_one, PolyExtAlg.smul_coeff, hone, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_one, ite_eq_left rfl, smul_eq_mul, mul_one]
      rw [h1 f₁, h1 f₂] at hfeq ⊢
      rw [AlgHom.commutes, AlgHom.commutes] at hfeq
      exact congrArg _ (cohomologyRing_algebraMap_injective hfeq)
    · intro z
      obtain ⟨c, rfl⟩ := cohomologyRing_subsingleton_surj z
      exact ⟨algebraMap (ZMod ℓ) _ c, AlgHom.commutes _ c⟩
  | m + 1 => by
    let eGrp := cyclicTorusConsMulEquiv n m
    let eAlg := cyclicTorusConsAlgEquiv (ZMod ℓ) n m
    let e1 := cyclicCohomologyRingEquivPolyExt ℓ n hdvd h4
    let eM := AlgEquiv.ofBijective (torusCohomologyRingHom ℓ n m hdvd h4)
      (torusCohomologyRingHom_bijective ℓ n hdvd h4 m)
    let kun := groupCohomologyKunnethEquiv (ZMod ℓ) (CyclicGrp n) (CyclicTorus n m)
    let split := polyExtSplitEquiv (ZMod ℓ) m
    let comp : PolyExtAlg (ZMod ℓ) (m + 1) ≃ₗ[ZMod ℓ]
        groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n (m + 1)) :=
      split.symm.trans ((TensorProduct.congr e1.toLinearEquiv eM.toLinearEquiv).trans
        (kun.trans eAlg.toLinearEquiv))
    have hcomp_eq : (torusCohomologyRingHom ℓ n (m + 1) hdvd h4).toLinearMap =
        comp.toLinearMap := by
      suffices h : (torusCohomologyRingHom ℓ n (m + 1) hdvd h4).toLinearMap.comp
          split.toLinearMap = comp.toLinearMap.comp split.toLinearMap by
        refine LinearMap.ext fun x ↦ ?_
        have hx := LinearMap.congr_fun h (split.symm x)
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
          hx
      refine TensorProduct.ext' fun u v ↦ ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, comp,
        LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
        AlgEquiv.toLinearEquiv_apply, kun, groupCohomologyKunnethEquiv_apply,
        groupCohomologyKunnethMap_tmul, map_mul]
      change torusCohomologyRingHom ℓ n (m + 1) hdvd h4 (_ * _) = _
      rw [map_mul]
      congr 1
      · have hhom : (torusCohomologyRingHom ℓ n (m + 1) hdvd h4).comp
            (PolyExtAlg.lift (PolyExtAlg.polyIncl.comp
              (MvPolynomial.rename (fun _ : Fin 1 ↦ (0 : Fin (m + 1)))))
              (fun _ ↦ PolyExtAlg.yGen 0)
              (fun p _ ↦ by rw [AlgHom.comp_apply, PolyExtAlg.mul_polyIncl])
              (fun _ ↦ PolyExtAlg.yGen_mul_self 0)
              (fun _ _ ↦ by rw [PolyExtAlg.yGen_mul_self, neg_zero])) =
            (eAlg.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
              (MonoidHom.fst _ _))).comp e1.toAlgHom := by
          apply PolyExtAlg.algHom_ext
          · intro i; fin_cases i
            change torusCohomologyRingHom ℓ n (m + 1) hdvd h4
              (PolyExtAlg.lift _ _ _ _ _ (PolyExtAlg.xGen 0)) =
              eAlg (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.fst _ _)
                (e1 (PolyExtAlg.xGen 0)))
            dsimp only [e1]
            rw [cyclicCohomologyRingEquivPolyExt_xGen, PolyExtAlg.xGen_eq_polyIncl,
              PolyExtAlg.lift_polyIncl, AlgHom.comp_apply, MvPolynomial.rename_X,
              ← PolyExtAlg.xGen_eq_polyIncl, torusCohomologyRingHom_xGen]
            change _ = groupCohomology.cohomologyRingMap (k := ZMod ℓ) eGrp.toMonoidHom
              (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
                (MonoidHom.fst _ _) (cyclicRingX ℓ n))
            rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]; rfl
          · intro i; fin_cases i
            change torusCohomologyRingHom ℓ n (m + 1) hdvd h4
              (PolyExtAlg.lift _ _ _ _ _ (PolyExtAlg.yGen 0)) =
              eAlg (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.fst _ _)
                (e1 (PolyExtAlg.yGen 0)))
            dsimp only [e1]
            rw [cyclicCohomologyRingEquivPolyExt_yGen, PolyExtAlg.lift_yGen,
              torusCohomologyRingHom_yGen]
            change _ = groupCohomology.cohomologyRingMap (k := ZMod ℓ) eGrp.toMonoidHom
              (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.fst _ _)
                (cyclicRingY ℓ n hdvd))
            rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]; rfl
        exact AlgHom.congr_fun hhom u
      · have hhom : (torusCohomologyRingHom ℓ n (m + 1) hdvd h4).comp
            (PolyExtAlg.lift (PolyExtAlg.polyIncl.comp (MvPolynomial.rename Fin.succ))
              (fun j ↦ PolyExtAlg.yGen j.succ)
              (fun p j ↦ by rw [AlgHom.comp_apply, PolyExtAlg.mul_polyIncl])
              (fun j ↦ PolyExtAlg.yGen_mul_self j.succ)
              (fun i j ↦ PolyExtAlg.yGen_mul_comm i.succ j.succ)) =
            (eAlg.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod ℓ)
              (MonoidHom.snd _ _))).comp eM.toAlgHom := by
          apply PolyExtAlg.algHom_ext
          · intro j
            rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
              PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.lift_polyIncl,
              AlgHom.comp_apply, MvPolynomial.rename_X, ← PolyExtAlg.xGen_eq_polyIncl,
              torusCohomologyRingHom_xGen]
            change _ = groupCohomology.cohomologyRingMap (k := ZMod ℓ) eGrp.toMonoidHom
              (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.snd _ _)
                (torusCohomologyRingHom ℓ n m hdvd h4 (PolyExtAlg.xGen j)))
            rw [torusCohomologyRingHom_xGen, ← AlgHom.comp_apply,
              ← groupCohomology.cohomologyRingMap_comp, ← AlgHom.comp_apply,
              ← groupCohomology.cohomologyRingMap_comp]; rfl
          · intro j
            rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
              PolyExtAlg.lift_yGen, torusCohomologyRingHom_yGen]
            change _ = groupCohomology.cohomologyRingMap (k := ZMod ℓ) eGrp.toMonoidHom
              (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.snd _ _)
                (torusCohomologyRingHom ℓ n m hdvd h4 (PolyExtAlg.yGen j)))
            rw [torusCohomologyRingHom_yGen, ← AlgHom.comp_apply,
              ← groupCohomology.cohomologyRingMap_comp, ← AlgHom.comp_apply,
              ← groupCohomology.cohomologyRingMap_comp]; rfl
        exact AlgHom.congr_fun hhom v
    have hfun : (torusCohomologyRingHom ℓ n (m + 1) hdvd h4 : _ → _) = comp :=
      funext fun x ↦ LinearMap.congr_fun hcomp_eq x
    rw [hfun]
    exact comp.bijective

/-- **Maximal Torus Mod-`ℓ` Cohomology Algebra Isomorphism** (`ℓ ∣ n`, `ℓ ≠ 2 ∨ 4 ∣ n`):
`PolyExtAlg (ZMod ℓ) m ≃ₐ[ZMod ℓ] CohomologyRing (ZMod ℓ) (CyclicTorus n m)`. -/
def torusCohomologyRingEquiv (ℓ n m : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) :
    PolyExtAlg (ZMod ℓ) m ≃ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (CyclicTorus n m) :=
  AlgEquiv.ofBijective (torusCohomologyRingHom ℓ n m hdvd h4)
    (torusCohomologyRingHom_bijective ℓ n hdvd h4 m)

@[simp]
theorem torusCohomologyRingEquiv_xGen (ℓ n m : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) (i : Fin m) :
    torusCohomologyRingEquiv ℓ n m hdvd h4 (PolyExtAlg.xGen i) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i) (cyclicRingX ℓ n) :=
  torusCohomologyRingHom_xGen ℓ n m hdvd h4 i

@[simp]
theorem torusCohomologyRingEquiv_yGen (ℓ n m : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) (i : Fin m) :
    torusCohomologyRingEquiv ℓ n m hdvd h4 (PolyExtAlg.yGen i) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i) (cyclicRingY ℓ n hdvd) :=
  torusCohomologyRingHom_yGen ℓ n m hdvd h4 i

/-- `torusCohomologyRingEquiv` intertwines `PolyExtAlg.permAct σ` with pullback along
`cyclicTorusPermHom n m σ`. -/
theorem torusCohomologyRingEquiv_permAct (ℓ n m : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) (σ : Equiv.Perm (Fin m)) (f : PolyExtAlg (ZMod ℓ) m) :
    torusCohomologyRingEquiv ℓ n m hdvd h4 (permAct σ f) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (cyclicTorusPermHom n m σ)
        (torusCohomologyRingEquiv ℓ n m hdvd h4 f) := by
  have hhom : (torusCohomologyRingEquiv ℓ n m hdvd h4).toAlgHom.comp (permAct σ) =
      (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (cyclicTorusPermHom n m σ)).comp
        (torusCohomologyRingEquiv ℓ n m hdvd h4).toAlgHom := by
    apply PolyExtAlg.algHom_ext
    · intro i
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      conv_lhs => rw [PolyExtAlg.xGen_eq_polyIncl]
      rw [permAct_polyIncl, MvPolynomial.rename_X, ← PolyExtAlg.xGen_eq_polyIncl,
        torusCohomologyRingEquiv_xGen, torusCohomologyRingEquiv_xGen]
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]; rfl
    · intro i
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        permAct_yGen, torusCohomologyRingEquiv_yGen, torusCohomologyRingEquiv_yGen]
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]; rfl
  exact AlgHom.congr_fun hhom f

/-- `torusCohomologyRingEquiv` intertwines `scaleAct (fun i ↦ (d i : ZMod ℓ))` with pullback along
`cyclicTorusPowerHom n m d`. -/
theorem torusCohomologyRingEquiv_scaleAct (ℓ n m : ℕ) [Fact ℓ.Prime] [NeZero n]
    (hdvd : ℓ ∣ n) (h4 : ℓ ≠ 2 ∨ 4 ∣ n) (d : Fin m → ℕ) (f : PolyExtAlg (ZMod ℓ) m) :
    torusCohomologyRingEquiv ℓ n m hdvd h4 (scaleAct (fun i ↦ (d i : ZMod ℓ)) f) =
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (cyclicTorusPowerHom n m d)
        (torusCohomologyRingEquiv ℓ n m hdvd h4 f) := by
  have hhom : (torusCohomologyRingEquiv ℓ n m hdvd h4).toAlgHom.comp
        (scaleAct (fun i ↦ (d i : ZMod ℓ))) =
      (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (cyclicTorusPowerHom n m d)).comp
        (torusCohomologyRingEquiv ℓ n m hdvd h4).toAlgHom := by
    apply PolyExtAlg.algHom_ext
    · intro i
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      conv_lhs => rw [PolyExtAlg.xGen_eq_polyIncl]
      rw [scaleAct_polyIncl, MvPolynomial.aeval_X,
        ← MvPolynomial.smul_eq_C_mul, map_smul, map_smul, ← PolyExtAlg.xGen_eq_polyIncl,
        torusCohomologyRingEquiv_xGen]
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      have hfac : (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i).comp
          (cyclicTorusPowerHom n m d) =
          (cyclicPowerHom n n (d i) ⟨d i, mul_comm _ _⟩).comp
            (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i) := by
        ext t; rfl
      rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
        cohomologyRingMap_cyclicPowerHom_X (s := d i) rfl, map_smul]
    · intro i
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        scaleAct_yGen, map_smul, torusCohomologyRingEquiv_yGen]
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      have hfac : (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i).comp
          (cyclicTorusPowerHom n m d) =
          (cyclicPowerHom n n (d i) ⟨d i, mul_comm _ _⟩).comp
            (Pi.evalMonoidHom (fun _ : Fin m ↦ CyclicGrp n) i) := by
        ext t; rfl
      rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
        cohomologyRingMap_cyclicPowerHom_Y _ hdvd hdvd, map_smul]
  exact AlgHom.congr_fun hhom f

/-- Elementary abelian `2`-group `E_N = Fin N → CyclicGrp 2`. -/
abbrev ElemAbelianTwo (N : ℕ) : Type := CyclicTorus 2 N

/-- Mod-`2` cohomology algebra homomorphism
`MvPolynomial (Fin N) (ZMod 2) →ₐ[ZMod 2] CohomologyRing (ZMod 2) (ElemAbelianTwo N)`. -/
def elemAbelianTwoCohomologyRingHom (N : ℕ) :
    MvPolynomial (Fin N) (ZMod 2) →ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo N) :=
  let pr (i : Fin N) := Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i
  let wClass (i : Fin N) : groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo N) :=
    groupCohomology.cohomologyRingMap (k := ZMod 2) (pr i) (cyclicRingY 2 2 (dvd_refl 2))
  (Subalgebra.val _).comp (MvPolynomial.aeval (R := ZMod 2)
    (S₁ := Subalgebra.center (ZMod 2) (groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo N)))
    fun i ↦ ⟨wClass i, Subalgebra.mem_center_iff.mpr fun z ↦
      cohomologyRingModTwoMulComm (ElemAbelianTwo N) z (wClass i)⟩)

@[simp]
theorem elemAbelianTwoCohomologyRingHom_X (N : ℕ) (i : Fin N) :
    elemAbelianTwoCohomologyRingHom N (MvPolynomial.X i) =
      groupCohomology.cohomologyRingMap (k := ZMod 2)
        (Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i) (cyclicRingY 2 2 (dvd_refl 2)) := by
  simp [elemAbelianTwoCohomologyRingHom]

private def mvPolySplitEquiv (R : Type*) [CommRing R] (N : ℕ) :
    (Polynomial R ⊗[R] MvPolynomial (Fin N) R) ≃ₗ[R] MvPolynomial (Fin (N + 1)) R :=
  let fwdAlg : (Polynomial R ⊗[R] MvPolynomial (Fin N) R) →ₐ[R] MvPolynomial (Fin (N + 1)) R :=
    Algebra.TensorProduct.lift (Polynomial.aeval (MvPolynomial.X (0 : Fin (N + 1))))
      (MvPolynomial.rename Fin.succ) (fun _ _ ↦ Commute.all _ _)
  let bwdAlg : MvPolynomial (Fin (N + 1)) R →ₐ[R] (Polynomial R ⊗[R] MvPolynomial (Fin N) R) :=
    MvPolynomial.aeval (Fin.cases (Polynomial.X ⊗ₜ[R] (1 : MvPolynomial (Fin N) R))
      fun j ↦ (1 : Polynomial R) ⊗ₜ[R] MvPolynomial.X j)
  (AlgEquiv.ofAlgHom fwdAlg bwdAlg
    (MvPolynomial.algHom_ext fun x ↦ by cases x using Fin.cases <;> simp [fwdAlg, bwdAlg])
    (Algebra.TensorProduct.ext (Polynomial.algHom_ext (by simp [fwdAlg, bwdAlg]))
      (MvPolynomial.algHom_ext fun j ↦ by simp [fwdAlg, bwdAlg]))).toLinearEquiv

private lemma mvPolySplitEquiv_tmul (R : Type*) [CommRing R] (N : ℕ)
    (p : Polynomial R) (q : MvPolynomial (Fin N) R) :
    mvPolySplitEquiv R N (p ⊗ₜ[R] q) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin (N + 1))) p * MvPolynomial.rename Fin.succ q :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) p q

theorem elemAbelianTwoCohomologyRingHom_bijective :
    ∀ N : ℕ, Function.Bijective (elemAbelianTwoCohomologyRingHom N)
  | 0 => by
    constructor
    · intro p₁ p₂ hpeq
      have h1 : ∀ p : MvPolynomial (Fin 0) (ZMod 2), p = MvPolynomial.C (p.coeff 0) := fun p ↦ by
        ext d; rw [Subsingleton.elim d 0, MvPolynomial.coeff_C, ite_eq_left rfl]
      rw [h1 p₁, h1 p₂] at hpeq ⊢
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes] at hpeq
      exact congrArg MvPolynomial.C (cohomologyRing_algebraMap_injective hpeq)
    · intro z
      obtain ⟨c, rfl⟩ := cohomologyRing_subsingleton_surj z
      exact ⟨algebraMap (ZMod 2) _ c, AlgHom.commutes _ c⟩
  | N + 1 => by
    let eGrp := cyclicTorusConsMulEquiv 2 N
    let eAlg := cyclicTorusConsAlgEquiv (ZMod 2) 2 N
    let e1 := cyclicTwoCohomologyRingEquivPoly
    let eN := AlgEquiv.ofBijective (elemAbelianTwoCohomologyRingHom N)
      (elemAbelianTwoCohomologyRingHom_bijective N)
    let kun := groupCohomologyKunnethEquiv (ZMod 2) (CyclicGrp 2) (ElemAbelianTwo N)
    let split := mvPolySplitEquiv (ZMod 2) N
    let comp : MvPolynomial (Fin (N + 1)) (ZMod 2) ≃ₗ[ZMod 2]
        groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo (N + 1)) :=
      split.symm.trans ((TensorProduct.congr e1.toLinearEquiv eN.toLinearEquiv).trans
        (kun.trans eAlg.toLinearEquiv))
    have hcomp_eq : (elemAbelianTwoCohomologyRingHom (N + 1)).toLinearMap = comp.toLinearMap := by
      suffices h : (elemAbelianTwoCohomologyRingHom (N + 1)).toLinearMap.comp
          split.toLinearMap = comp.toLinearMap.comp split.toLinearMap by
        refine LinearMap.ext fun x ↦ ?_
        have hx := LinearMap.congr_fun h (split.symm x)
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
          hx
      refine TensorProduct.ext' fun p q ↦ ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, comp,
        LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
        AlgEquiv.toLinearEquiv_apply, kun, groupCohomologyKunnethEquiv_apply,
        groupCohomologyKunnethMap_tmul, map_mul]
      dsimp only [split]
      rw [mvPolySplitEquiv_tmul, map_mul]
      congr 1
      · have hhom : (elemAbelianTwoCohomologyRingHom (N + 1)).comp
            (Polynomial.aeval (MvPolynomial.X (0 : Fin (N + 1)))) =
            (eAlg.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
              (MonoidHom.fst _ _))).comp e1.toAlgHom := by
          apply Polynomial.algHom_ext
          rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
            Polynomial.aeval_X, elemAbelianTwoCohomologyRingHom_X]
          dsimp only [e1]
          rw [AlgEquiv.coe_toAlgHom, cyclicTwoCohomologyRingEquivPoly_X]
          change _ = groupCohomology.cohomologyRingMap (k := ZMod 2) eGrp.toMonoidHom
            (groupCohomology.cohomologyRingMap (k := ZMod 2) (MonoidHom.fst _ _)
              (cyclicRingY 2 2 (dvd_refl 2)))
          rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]; rfl
        exact AlgHom.congr_fun hhom p
      · have hhom : (elemAbelianTwoCohomologyRingHom (N + 1)).comp (MvPolynomial.rename Fin.succ) =
            (eAlg.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
              (MonoidHom.snd _ _))).comp eN.toAlgHom := by
          apply MvPolynomial.algHom_ext
          intro j
          rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
            MvPolynomial.rename_X, elemAbelianTwoCohomologyRingHom_X]
          change _ = groupCohomology.cohomologyRingMap (k := ZMod 2) eGrp.toMonoidHom
            (groupCohomology.cohomologyRingMap (k := ZMod 2) (MonoidHom.snd _ _)
              (elemAbelianTwoCohomologyRingHom N (MvPolynomial.X j)))
          rw [elemAbelianTwoCohomologyRingHom_X, ← AlgHom.comp_apply,
            ← groupCohomology.cohomologyRingMap_comp, ← AlgHom.comp_apply,
            ← groupCohomology.cohomologyRingMap_comp]; rfl
        exact AlgHom.congr_fun hhom q
    have hfun : (elemAbelianTwoCohomologyRingHom (N + 1) : _ → _) = comp :=
      funext fun x ↦ LinearMap.congr_fun hcomp_eq x
    rw [hfun]
    exact comp.bijective

/-- **Elementary Abelian `2`-Group Mod-2 Cohomology Algebra Isomorphism**:
`MvPolynomial (Fin N) (ZMod 2) ≃ₐ[ZMod 2] CohomologyRing (ZMod 2) (ElemAbelianTwo N)`. -/
def elemAbelianTwoCohomologyRingEquiv (N : ℕ) :
    MvPolynomial (Fin N) (ZMod 2) ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo N) :=
  AlgEquiv.ofBijective (elemAbelianTwoCohomologyRingHom N)
    (elemAbelianTwoCohomologyRingHom_bijective N)

@[simp]
theorem elemAbelianTwoCohomologyRingEquiv_X (N : ℕ) (i : Fin N) :
    elemAbelianTwoCohomologyRingEquiv N (MvPolynomial.X i) =
      groupCohomology.cohomologyRingMap (k := ZMod 2)
        (Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i) (cyclicRingY 2 2 (dvd_refl 2)) :=
  elemAbelianTwoCohomologyRingHom_X N i

/-- `elemAbelianTwoCohomologyRingEquiv` intertwines `MvPolynomial.rename σ` with coordinate
permutation pullback on `ElemAbelianTwo N`. -/
theorem elemAbelianTwoCohomologyRingEquiv_rename (N : ℕ) (σ : Equiv.Perm (Fin N))
    (p : MvPolynomial (Fin N) (ZMod 2)) :
    elemAbelianTwoCohomologyRingEquiv N (MvPolynomial.rename σ p) =
      groupCohomology.cohomologyRingMap (k := ZMod 2) (cyclicTorusPermHom 2 N σ)
        (elemAbelianTwoCohomologyRingEquiv N p) := by
  have hhom : (elemAbelianTwoCohomologyRingEquiv N).toAlgHom.comp (MvPolynomial.rename σ) =
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (cyclicTorusPermHom 2 N σ)).comp
        (elemAbelianTwoCohomologyRingEquiv N).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      MvPolynomial.rename_X, elemAbelianTwoCohomologyRingEquiv_X,
      elemAbelianTwoCohomologyRingEquiv_X]
    rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]; rfl
  exact AlgHom.congr_fun hhom p

/-- Coordinatewise inclusion `E_N = (C_2)^N ↪ T_N(2^a) = (C_{2^a})^N` for `1 ≤ a`. -/
def elemAbelianTwoInclTorus (a N : ℕ) (ha : 1 ≤ a) :
    ElemAbelianTwo N →* CyclicTorus (2 ^ a) N :=
  MonoidHom.pi fun i ↦
    (cyclicTwoIncl a ha).comp (Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i)

/-- **Restriction from `T_N(2^a)` (`a ≥ 2`) to `E_N = (C_2)^N`**: kills every exterior generator
`y_i ↦ 0` and maps every polynomial generator `x_i ↦ w_i^2`. -/
theorem elemAbelianTwoInclTorus_pullback (a N : ℕ) (ha : 2 ≤ a) (f : PolyExtAlg (ZMod 2) N) :
    groupCohomology.cohomologyRingMap (k := ZMod 2) (elemAbelianTwoInclTorus a N (by omega))
        (torusCohomologyRingEquiv 2 (2 ^ a) N (dvd_pow_self 2 (by omega))
          (Or.inr (by
            have : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
            simpa using this)) f) =
      elemAbelianTwoCohomologyRingEquiv N
        (MvPolynomial.aeval (fun i : Fin N ↦ (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)) ^ 2)
          (f.coeff ∅)) := by
  have hdvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have h4 : (2 : ℕ) ≠ 2 ∨ 4 ∣ 2 ^ a := Or.inr (by
    have : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha; simpa using this)
  let rhsHom : PolyExtAlg (ZMod 2) N →ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo N) :=
    PolyExtAlg.lift ((elemAbelianTwoCohomologyRingEquiv N).toAlgHom.comp
      (MvPolynomial.aeval fun i : Fin N ↦ (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)) ^ 2))
      (fun _ ↦ 0) (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ by simp)
  have hrhs_eval : ∀ g : PolyExtAlg (ZMod 2) N,
      rhsHom g = elemAbelianTwoCohomologyRingEquiv N
        (MvPolynomial.aeval (fun i : Fin N ↦ (MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)) ^ 2)
          (g.coeff ∅)) := fun g ↦ by
    rw [PolyExtAlg.eq_sum_single g, map_sum, Finset.sum_eq_single ∅]
    · simp [rhsHom]
    · intro I _ hI
      rw [PolyExtAlg.lift_single]
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      have hord0 : PolyExtAlg.orderedProd (fun _ : Fin N ↦
          (0 : groupCohomology.CohomologyRing (ZMod 2) (ElemAbelianTwo N))) I = 0 := by
        rw [PolyExtAlg.orderedProd_eq]
        have hmem : j ∈ I.sort (· ≤ ·) := (Finset.mem_sort _).mpr hj
        exact List.prod_eq_zero (List.mem_map.mpr ⟨j, hmem, rfl⟩)
      rw [hord0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hrhs_eval]
  have hhom : (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (elemAbelianTwoInclTorus a N (by omega))).comp
        (torusCohomologyRingEquiv 2 (2 ^ a) N hdvd h4).toAlgHom = rhsHom := by
    apply PolyExtAlg.algHom_ext
    · intro i
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, torusCohomologyRingEquiv_xGen,
        PolyExtAlg.xGen_eq_polyIncl]
      dsimp only [rhsHom]
      rw [PolyExtAlg.lift_polyIncl, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        MvPolynomial.aeval_X, sq, map_mul, elemAbelianTwoCohomologyRingEquiv_X]
      rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      have hfac : (Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp (2 ^ a)) i).comp
          (elemAbelianTwoInclTorus a N (by omega)) =
          (cyclicTwoIncl a (by omega)).comp (Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i) := by
        ext t; rfl
      rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
        cohomologyRingMap_cyclicTwoIncl_X a (by omega), map_mul]
    · intro i
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, torusCohomologyRingEquiv_yGen]
      dsimp only [rhsHom]
      rw [PolyExtAlg.lift_yGen, ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
      have hfac : (Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp (2 ^ a)) i).comp
          (elemAbelianTwoInclTorus a N (by omega)) =
          (cyclicTwoIncl a (by omega)).comp (Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp 2) i) := by
        ext t; rfl
      rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
        cohomologyRingMap_cyclicTwoIncl_Y a ha, map_zero]
  exact AlgHom.congr_fun hhom f

end TorusAndElemAbelian

end PaperLib.Algebra.KTheory.QuillenFiniteField
