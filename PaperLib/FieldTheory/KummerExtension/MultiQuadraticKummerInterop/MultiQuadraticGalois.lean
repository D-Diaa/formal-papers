/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Normal.MuTwoPontryaginKummerInterop.KummerCharPairing
public import TauCeti.FieldTheory.SquareClassGroup.Basic

import PaperLib.FieldTheory.KummerExtension.Correspondence
import PaperLib.FieldTheory.KummerExtension.Subgroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.Algebra.Group.PowerClassGroup.Basic
import TauCeti.FieldTheory.Galois.SquareRoot
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.Kummer.Degree

/-!
# Multi-Quadratic Kummer Duality and Biquadratic Subfield Enumeration

This module builds finite multi-quadratic Kummer duality and complete biquadratic intermediate
subfield enumeration by bridging the `n = 2` Pontryagin Kummer pairing
(`PaperLib.FieldTheory.KummerKrullRadical.kummerPairing`), the quadratic Galois-cohomological `μ₂`
Kummer character API (`TauCeti.mu2EquivZMod2`, `TauCeti.kummerCharacter`,
`TauCeti.galoisKummerCharacter`), and the square-class vector space (`TauCeti.SquareClassGroup`,
`TauCeti.squareClass`).

## Main results

* `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.adjoin_range_eq_kummerField_closure`,
  `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.adjoin_range_radicandSubgroup_eq`,
  `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.isFiniteRelIndex_closure_sup_powerSubgroup`:
  identification of a finitely generated multi-quadratic extension `K(α₁, …, αᵣ)` with the Kummer
  field of `Δ = ⟨a₁, …, aᵣ⟩ ⊔ (Kˣ)²`, exact radicand-subgroup recovery, and finite relative index
  of `(Kˣ)²` inside `Δ`.
* `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.multiQuadraticGaloisEquivElemTwoGroup`
  (with `_def`, `_apply`, `_symm_apply_eq_iff`, generator sign characterizations,
  `multiQuadratic_galois_exponent_dvd_two`, `multiQuadratic_galois_sq_eq_one`), and
  `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.multiQuadraticGaloisEquivElemTwoGroupFree`:
  canonical group isomorphism
  `Gal(K(α₁, …, αᵣ)/K) ≃* (Δ ⧸ (Δ ∩ (Kˣ)²) →* Multiplicative (ZMod 2))` over any field with `2`
  invertible, specializing under `ZMod 2`-linear independence of `TauCeti.squareClass (a i)` to
  `Gal(L/K) ≃* (Fin r → Multiplicative (ZMod 2))` of degree and order `2 ^ r`.
* `multiQuadratic_mu2EquivZMod2_kummerCharacter_compat`,
  `multiQuadratic_mu2EquivZMod2_galoisKummerCharacter_compat`:
  exact compatibility of `multiQuadraticGaloisEquivElemTwoGroup` with `TauCeti.mu2EquivZMod2`,
  `TauCeti.kummerCharacter`, and `TauCeti.galoisKummerCharacter`.
* `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.biquadraticGaloisEquivKleinFour`,
  `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.biquadratic_intermediateField_eq_cases`,
  `PaperLib.FieldTheory.MuTwoPontryaginKummerInterop.biquadratic_threeIntermediateQuadratics`:
  Klein four-group Galois isomorphism and complete 5-subfield lattice enumeration for any
  non-degenerate biquadratic extension `K(√a, √b) / K` and specifically `ℚ(√2, √3) / ℚ`, paired
  with concrete positive existential and negative collapse sharpness witnesses over `ℚ`.

All results are proved under standard Lean axioms.

## References

* A. S. Besicovitch, *On the Linear Independence of Fractional Powers of Integers*, Journal of the
  London Mathematical Society s1-15(1), 1940, 3--6, doi:10.1112/jlms/s1-15.1.3.
* [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Graduate Texts in Mathematics 211, Springer,
  New York, 2002, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* D. A. Cox, *Galois Theory*, 2nd ed., John Wiley & Sons, 2012, doi:10.1002/9781118218457.
* S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*, London
  Mathematical Society Lecture Note Series, Cambridge University Press, 1977,
  doi:10.1017/cbo9780511600722, ISBN 978-0-521-21543-5.
-/

public section

namespace PaperLib.FieldTheory.MuTwoPontryaginKummerInterop

open _root_.IntermediateField
open PaperLib.FieldTheory.KummerKrullRadical

universe u v

/-! ### 1. Multi-Quadratic Radical Extensions as Kummer Fields -/

section MultiQuadraticKummerField

variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]

private theorem exists_sq_mem_adjoin_range {r : ℕ} {a : Fin r → Kˣ} {α : Fin r → E}
    (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    ∀ c ∈ Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2,
      ∃ x ∈ IntermediateField.adjoin K (Set.range α), x ^ 2 = algebraMap K E (c : K) := by
  intro c hc
  have hle : Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 ≤
      PaperLib.IntermediateField.radicandSubgroup 2 (IntermediateField.adjoin K (Set.range α)) := by
    refine sup_le ?_ (PaperLib.IntermediateField.powerSubgroup_le_radicandSubgroup 2 _)
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, PaperLib.IntermediateField.mem_radicandSubgroup_iff]
    exact ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩, hα i⟩
  exact PaperLib.IntermediateField.mem_radicandSubgroup_iff.mp (hle hc)

/-- Every unit in `⟨a₁, …, aᵣ⟩ ⊔ (Kˣ)²` admits a square root inside `K(α₁, …, αᵣ)`. -/
theorem multiQuadratic_exists_sq_in_adjoin {r : ℕ} {a : Fin r → Kˣ} {α : Fin r → E}
    (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    ∀ c ∈ Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2,
      ∃ x : IntermediateField.adjoin K (Set.range α),
        x ^ 2 = algebraMap K (IntermediateField.adjoin K (Set.range α)) (c : K) := by
  intro c hc
  obtain ⟨x, hx, hsq⟩ := exists_sq_mem_adjoin_range hα c hc
  exact ⟨⟨x, hx⟩, Subtype.ext hsq⟩

/-- **Multi-quadratic radical field identification**: adjoining square roots `α₁, …, αᵣ ∈ E` of
units `a₁, …, aᵣ ∈ Kˣ` produces the Kummer field of `⟨a₁, …, aᵣ⟩ ⊔ (Kˣ)²`. -/
theorem adjoin_range_eq_kummerField_closure {r : ℕ} {a : Fin r → Kˣ} {α : Fin r → E}
    (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    IntermediateField.adjoin K (Set.range α) =
      TauCeti.kummerField E 2 (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact TauCeti.mem_kummerField_of_pow_eq
      (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)) (hα i)
  · rw [TauCeti.kummerField_le_iff]
    intro c hc x hx
    obtain ⟨y, hy, hy2⟩ := exists_sq_mem_adjoin_range hα c hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy2.symm) with rfl | rfl
    · exact hy
    · exact neg_mem hy

/-- **Radicand subgroup recovery**: when `2` is invertible in `K`, the quadratic radicand subgroup
of `K(α₁, …, αᵣ)` equals `⟨a₁, …, aᵣ⟩ ⊔ (Kˣ)²`. -/
theorem adjoin_range_radicandSubgroup_eq [Invertible (2 : K)] {r : ℕ} {a : Fin r → Kˣ}
    {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    PaperLib.IntermediateField.radicandSubgroup 2 (IntermediateField.adjoin K (Set.range α)) =
      Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 := by
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  rw [adjoin_range_eq_kummerField_closure hα]
  exact PaperLib.IntermediateField.radicandSubgroup_kummerField_eq_self le_sup_right
    fun c hc ↦ by
      obtain ⟨x, _, hx⟩ := exists_sq_mem_adjoin_range hα c hc
      exact ⟨x, hx⟩

private theorem zmod2_val_add_pow {M : Type*} [Monoid M] {q : M} (hq2 : q ^ 2 = 1)
    (z₁ z₂ : ZMod 2) : q ^ (z₁ + z₂).val = q ^ z₁.val * q ^ z₂.val := by
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 + 1 : ZMod 2).val = 0 := by decide
  fin_cases z₁ <;> fin_cases z₂
  · change q ^ (0 + 0 : ZMod 2).val = q ^ (0 : ZMod 2).val * q ^ (0 : ZMod 2).val
    rw [zero_add, h0, pow_zero, one_mul]
  · change q ^ (0 + 1 : ZMod 2).val = q ^ (0 : ZMod 2).val * q ^ (1 : ZMod 2).val
    rw [zero_add, h0, h1, pow_zero, one_mul]
  · change q ^ (1 + 0 : ZMod 2).val = q ^ (1 : ZMod 2).val * q ^ (0 : ZMod 2).val
    rw [add_zero, h0, h1, pow_zero, mul_one]
  · change q ^ (1 + 1 : ZMod 2).val = q ^ (1 : ZMod 2).val * q ^ (1 : ZMod 2).val
    rw [h11, h1, pow_zero, pow_one, ← sq, hq2]

private noncomputable def elemTwoFinToQuotient {r : ℕ} (a : Fin r → Kˣ) :
    (Fin r → Multiplicative (ZMod 2)) →*
      ((Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ) ⧸
        ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf
          (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2))) where
  toFun v :=
    ∏ i : Fin r,
      (QuotientGroup.mk
        (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ :
          (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) ^
        (Multiplicative.toAdd (v i)).val
  map_one' := by
    simp
  map_mul' v w := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    set q : (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ) ⧸
        ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf
          (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2)) :=
      QuotientGroup.mk ⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩
    have hq2 : q ^ 2 = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact ⟨a i, by simp [powMonoidHom_apply]⟩
    simpa [Pi.mul_apply, toAdd_mul] using
      zmod2_val_add_pow hq2 (Multiplicative.toAdd (v i)) (Multiplicative.toAdd (w i))

private theorem elemTwoFinToQuotient_mulSingle {r : ℕ} (a : Fin r → Kˣ) (i : Fin r) :
    elemTwoFinToQuotient a (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) =
      QuotientGroup.mk
        (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ :
          (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ)) := by
  classical
  change ∏ j : Fin r, _ = _
  rw [Finset.prod_eq_single i]
  · simp only [Pi.mulSingle_eq_same, toAdd_ofAdd]
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem elemTwoFinToQuotient_surjective {r : ℕ} (a : Fin r → Kˣ) :
    Function.Surjective (elemTwoFinToQuotient a) := by
  classical
  let Δ : Subgroup Kˣ := Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2
  intro d
  induction d using QuotientGroup.induction_on with | H x => ?_
  have hx : x.1 ∈ Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 := x.2
  rw [Subgroup.mem_sup] at hx
  obtain ⟨u, hu, p, hp, hup⟩ := hx
  have hmem : ∀ y (hy : y ∈ Subgroup.closure (Set.range a)),
      ∃ v : Fin r → Multiplicative (ZMod 2),
        elemTwoFinToQuotient a v = QuotientGroup.mk (⟨y, Subgroup.mem_sup_left hy⟩ : Δ) := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩
      exact ⟨Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)),
        elemTwoFinToQuotient_mulSingle a i⟩
    | one =>
      exact ⟨1, map_one _⟩
    | mul z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
      obtain ⟨v₁, hv₁⟩ := ih₁
      obtain ⟨v₂, hv₂⟩ := ih₂
      refine ⟨v₁ * v₂, ?_⟩
      rw [map_mul, hv₁, hv₂, ← QuotientGroup.mk_mul]
      rfl
    | inv z hz ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨v⁻¹, ?_⟩
      rw [map_inv, hv, ← QuotientGroup.mk_inv]
      rfl
  obtain ⟨v, hv⟩ := hmem u hu
  refine ⟨v, hv.trans ?_⟩
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have hdiff : (((⟨u, Subgroup.mem_sup_left hu⟩ : Δ)⁻¹ * x : Δ) : Kˣ) = p := by
    change u⁻¹ * x.1 = p
    rw [← hup, inv_mul_cancel_left]
  rw [hdiff, ← TauCeti.powerSubgroup_eq_range_powMonoidHom Kˣ 2]
  exact hp

/-- **Finite relative index of squares inside `⟨a₁, …, aᵣ⟩ ⊔ (Kˣ)²`**: for any finite family
`a : Fin r → Kˣ`, the subgroup of squares `(Kˣ)²` has finite relative index in
`Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2`. -/
theorem isFiniteRelIndex_closure_sup_powerSubgroup {r : ℕ} (a : Fin r → Kˣ) :
    (powMonoidHom 2 : Kˣ →* Kˣ).range.IsFiniteRelIndex
      (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient]
  exact Finite.of_surjective (elemTwoFinToQuotient a) (elemTwoFinToQuotient_surjective a)

private theorem elemTwoFinToQuotient_injective {r : ℕ} {a : Fin r → Kˣ}
    (hli : LinearIndependent (ZMod 2) (fun i ↦ TauCeti.squareClass (a i))) :
    Function.Injective (elemTwoFinToQuotient a) := by
  let Δ : Subgroup Kˣ := Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2
  let π : Δ →* Δ ⧸ ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ) :=
    QuotientGroup.mk' ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ)
  rw [injective_iff_map_eq_one]
  intro v hv
  have hprod_mk :
      elemTwoFinToQuotient a v =
        QuotientGroup.mk
          (⟨∏ i : Fin r, a i ^ (Multiplicative.toAdd (v i)).val,
            Subgroup.mem_sup_left (Subgroup.prod_mem (Subgroup.closure (Set.range a)) fun i _ ↦
              Subgroup.pow_mem (Subgroup.closure (Set.range a))
                (Subgroup.subset_closure ⟨i, rfl⟩) _)⟩ : Δ) := by
    change (∏ i : Fin r,
      π ⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ ^
        (Multiplicative.toAdd (v i)).val) = _
    have hpow : ∀ i : Fin r,
        π ⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ ^
          (Multiplicative.toAdd (v i)).val =
        π (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ ^
          (Multiplicative.toAdd (v i)).val) := fun i ↦ (map_pow π _ _).symm
    simp_rw [hpow]
    rw [← map_prod π]
    change QuotientGroup.mk _ = QuotientGroup.mk _
    congr 1
    apply Subtype.ext
    simp
  rw [hprod_mk, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hv
  obtain ⟨c, hc⟩ := hv
  have hsq : IsSquare (∏ i : Fin r, a i ^ (Multiplicative.toAdd (v i)).val) :=
    ⟨c, by simpa [powMonoidHom_apply, sq] using hc.symm⟩
  have hzero : TauCeti.squareClass (∏ i : Fin r, a i ^ (Multiplicative.toAdd (v i)).val) = 0 :=
    (TauCeti.squareClass_eq_zero_iff _).mpr hsq
  rw [TauCeti.squareClass_prod] at hzero
  have hsum : ∑ i : Fin r, Multiplicative.toAdd (v i) • TauCeti.squareClass (a i) = 0 := by
    rw [← hzero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.squareClass_pow]
    have hsmul : ∀ z : ZMod 2,
        z • TauCeti.squareClass (a i) = z.val • TauCeti.squareClass (a i) := by
      intro z
      fin_cases z
      · change (0 : ZMod 2) • _ = (0 : ZMod 2).val • _
        rw [show (0 : ZMod 2).val = 0 from rfl, zero_smul, zero_nsmul]
      · change (1 : ZMod 2) • _ = (1 : ZMod 2).val • _
        rw [show (1 : ZMod 2).val = 1 from rfl, one_smul, one_nsmul]
    exact hsmul (Multiplicative.toAdd (v i))
  have hv0 := Fintype.linearIndependent_iff.mp hli (fun i ↦ Multiplicative.toAdd (v i)) hsum
  ext i
  exact Multiplicative.toAdd.injective (hv0 i)

private noncomputable def elemTwoFinEquivQuotient {r : ℕ} {a : Fin r → Kˣ}
    (hli : LinearIndependent (ZMod 2) (fun i ↦ TauCeti.squareClass (a i))) :
    (Fin r → Multiplicative (ZMod 2)) ≃*
      ((Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ) ⧸
        ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf
          (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2))) :=
  MulEquiv.ofBijective (elemTwoFinToQuotient a)
    ⟨elemTwoFinToQuotient_injective hli, elemTwoFinToQuotient_surjective a⟩

end MultiQuadraticKummerField

/-! ### 2. Multi-Quadratic Galois Duality and Elementary Abelian `2`-Group Structure -/

section MultiQuadraticGaloisDuality

variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]

/-- Any finitely generated multi-quadratic extension `K(α₁, …, αᵣ) / K` is finite-dimensional when
`2` is invertible in `K`. -/
theorem multiQuadratic_finiteDimensional [Invertible (2 : K)] {r : ℕ} {a : Fin r → Kˣ}
    {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range α)) := by
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  have _ : (powMonoidHom 2 : Kˣ →* Kˣ).range.IsFiniteRelIndex
      (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2) :=
    isFiniteRelIndex_closure_sup_powerSubgroup a
  rw [adjoin_range_eq_kummerField_closure hα]
  exact inferInstance

/-- Any finitely generated multi-quadratic extension `K(α₁, …, αᵣ) / K` is abelian Galois when `2`
is invertible in `K`. -/
theorem multiQuadratic_isAbelianGalois [Invertible (2 : K)] {r : ℕ} {a : Fin r → Kˣ}
    {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    IsAbelianGalois K (IntermediateField.adjoin K (Set.range α)) := by
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  rw [adjoin_range_eq_kummerField_closure hα]
  exact inferInstance

/-- Every `K`-automorphism of `K(α₁, …, αᵣ)` squares to `1`. -/
theorem multiQuadratic_galois_sq_eq_one {r : ℕ} {a : Fin r → Kˣ} {α : Fin r → E}
    (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (σ : Gal(IntermediateField.adjoin K (Set.range α)/K)) :
    σ ^ 2 = 1 := by
  let L := IntermediateField.adjoin K (Set.range α)
  have hgen : IntermediateField.adjoin K
      (Set.range fun i : Fin r ↦
        (⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩ : L)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : L ≤ (IntermediateField.adjoin K
        (Set.range fun i : Fin r ↦
          (⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩ : L))).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩,
        IntermediateField.subset_adjoin K _ ⟨i, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  apply AlgEquiv.ext
  intro x
  have heq : ((σ ^ 2 : Gal(L/K)) : L →ₐ[K] L).comp (⊤ : IntermediateField K L).val =
      ((1 : Gal(L/K)) : L →ₐ[K] L).comp (⊤ : IntermediateField K L).val := by
    refine IntermediateField.algHom_ext_of_eq_adjoin K hgen.symm ?_
    rintro _ ⟨i, rfl⟩
    set β : L := ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩
    have hβ : β ^ 2 = algebraMap K L (a i : K) := Subtype.ext (hα i)
    change (σ ^ 2) β = β
    rw [sq, AlgEquiv.mul_apply]
    rcases σ.apply_eq_or_eq_neg_of_sq_eq hβ with hpos | hneg
    · rw [hpos, hpos]
    · rw [hneg, map_neg, hneg, neg_neg]
  exact AlgHom.congr_fun heq ⟨x, IntermediateField.mem_top⟩

/-- The Galois group of any finitely generated multi-quadratic extension has exponent dividing
`2`. -/
theorem multiQuadratic_galois_exponent_dvd_two {r : ℕ} {a : Fin r → Kˣ} {α : Fin r → E}
    (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    Monoid.exponent Gal(IntermediateField.adjoin K (Set.range α)/K) ∣ 2 :=
  Monoid.exponent_dvd_of_forall_pow_eq_one (multiQuadratic_galois_sq_eq_one hα)

/-- Degree formula for a finitely generated multi-quadratic extension:
`[K(α₁, …, αᵣ) : K] = [(⟨a₁, …, aᵣ⟩ ⊔ (Kˣ)²) : (Kˣ)²]`. -/
theorem multiQuadratic_finrank_eq_relIndex [Invertible (2 : K)] {r : ℕ} {a : Fin r → Kˣ}
    {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    Module.finrank K (IntermediateField.adjoin K (Set.range α)) =
      (powMonoidHom 2 : Kˣ →* Kˣ).range.relIndex
        (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2) := by
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  have _ : (powMonoidHom 2 : Kˣ →* Kˣ).range.IsFiniteRelIndex
      (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2) :=
    isFiniteRelIndex_closure_sup_powerSubgroup a
  rw [adjoin_range_eq_kummerField_closure hα]
  exact TauCeti.finrank_kummerField fun c hc ↦ by
    obtain ⟨x, _, hx⟩ := exists_sq_mem_adjoin_range hα c hc
    exact ⟨x, hx⟩

private theorem multiQuadratic_adjoin_pow_eq_top {r : ℕ} {a : Fin r → Kˣ} {α : Fin r → E}
    (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    IntermediateField.adjoin K
        {x : IntermediateField.adjoin K (Set.range α) |
          ∃ c ∈ Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2,
            x ^ 2 = algebraMap K (IntermediateField.adjoin K (Set.range α)) (c : K)} = ⊤ := by
  let L := IntermediateField.adjoin K (Set.range α)
  rw [eq_top_iff]
  intro x _
  have hle : L ≤ (IntermediateField.adjoin K
      {y : L | ∃ c ∈ Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2,
        y ^ 2 = algebraMap K L (c : K)}).map L.val := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩,
      IntermediateField.subset_adjoin K _ ?_, rfl⟩
    exact ⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩), Subtype.ext (hα i)⟩
  obtain ⟨y, hy, hyx⟩ := hle x.2
  exact (Subtype.ext hyx : y = x) ▸ hy

private noncomputable def multiQuadratic_galoisHom [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    let Δ : Subgroup Kˣ := Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2
    let L := IntermediateField.adjoin K (Set.range α)
    Gal(L/K) →*
      (Δ ⧸ ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ) →* Multiplicative (ZMod 2)) :=
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  { toFun := fun σ ↦
      (rootsOfUnityTwoEquivZMod2 K).toMonoidHom.comp
        (kummerPairing (multiQuadratic_exists_sq_in_adjoin hα) σ)
    map_one' := MonoidHom.ext fun d ↦ by simp
    map_mul' := fun σ τ ↦ MonoidHom.ext fun d ↦ by simp }

/-- **Multi-quadratic Kummer duality isomorphism**: for any field `K` with `2` invertible and any
finite family `α₁, …, αᵣ ∈ E` with `αᵢ² = aᵢ ∈ Kˣ`, setting
`Δ = ⟨a₁, …, aᵣ⟩ ⊔ (Kˣ)²` and `L = K(α₁, …, αᵣ)`, the `n = 2` Kummer pairing composed with
`TauCeti.mu2EquivZMod2` yields a canonical group isomorphism
`Gal(L/K) ≃* (Δ ⧸ (Δ ∩ (Kˣ)²) →* Multiplicative (ZMod 2))`. -/
noncomputable def multiQuadraticGaloisEquivElemTwoGroup [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i)) :
    let Δ : Subgroup Kˣ := Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2
    let L := IntermediateField.adjoin K (Set.range α)
    Gal(L/K) ≃*
      (Δ ⧸ ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ) →* Multiplicative (ZMod 2)) := by
  intro Δ L
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  have _ : FiniteDimensional K L := multiQuadratic_finiteDimensional hα
  have _ : IsAbelianGalois K L := multiQuadratic_isAbelianGalois hα
  have hfinIdx : (powMonoidHom 2 : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ :=
    isFiniteRelIndex_closure_sup_powerSubgroup a
  have _ : ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ).FiniteIndex :=
    ⟨Subgroup.relIndex_ne_zero⟩
  have hpair_inj : Function.Injective (kummerPairing (multiQuadratic_exists_sq_in_adjoin hα)) :=
    (kummerPairing_nondegenerate (multiQuadratic_exists_sq_in_adjoin hα)
      (multiQuadratic_adjoin_pow_eq_top hα)).1
  have hinj : Function.Injective (multiQuadratic_galoisHom hα) := by
    intro σ τ hEq
    apply hpair_inj
    exact MonoidHom.ext fun d ↦
      (rootsOfUnityTwoEquivZMod2 K).injective (DFunLike.congr_fun hEq d)
  let _ : CommGroup (Δ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ) :=
    QuotientGroup.Quotient.commGroup _
  have hexpQ : Monoid.exponent (Δ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ) ∣ 2 := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun d ↦ ?_
    induction d using QuotientGroup.induction_on with | H c => ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨(c : Kˣ), by simp [powMonoidHom_apply]⟩
  let eHom : (Δ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ →* rootsOfUnity 2 K) ≃
      (Δ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ →* Multiplicative (ZMod 2)) :=
    { toFun := fun χ ↦ (rootsOfUnityTwoEquivZMod2 K).toMonoidHom.comp χ
      invFun := fun ψ ↦ (rootsOfUnityTwoEquivZMod2 K).symm.toMonoidHom.comp ψ
      left_inv := fun χ ↦ MonoidHom.ext fun d ↦ (rootsOfUnityTwoEquivZMod2 K).symm_apply_apply _
      right_inv := fun ψ ↦ MonoidHom.ext fun d ↦ (rootsOfUnityTwoEquivZMod2 K).apply_symm_apply _ }
  have hcard : Nat.card Gal(L/K) =
      Nat.card (Δ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ →* Multiplicative (ZMod 2)) := by
    rw [← Nat.card_congr eHom,
      PaperLib.CommGroup.card_monoidHom_rootsOfUnity_eq_card
        (G := Δ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ) (M := K) hexpQ,
      IsGalois.card_aut_eq_finrank, multiQuadratic_finrank_eq_relIndex hα,
      Subgroup.relIndex, Subgroup.index]
  have _ : Finite (Δ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ →*
      Multiplicative (ZMod 2)) :=
    Finite.of_injective _ DFunLike.coe_injective
  exact MulEquiv.ofBijective (multiQuadratic_galoisHom hα)
    ((Nat.bijective_iff_injective_and_card (multiQuadratic_galoisHom hα)).mpr ⟨hinj, hcard⟩)

/-- Definitional characterization of `multiQuadraticGaloisEquivElemTwoGroup`. -/
theorem multiQuadraticGaloisEquivElemTwoGroup_def [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (σ : Gal(IntermediateField.adjoin K (Set.range α)/K))
    (d : (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ) ⧸
      ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf
        (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2))) :
    multiQuadraticGaloisEquivElemTwoGroup hα σ d =
      Multiplicative.ofAdd
        (TauCeti.mu2EquivZMod2 K
          (Additive.ofMul
            (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
              (hasEnoughRootsOfUnity_two K)
              (@kummerPairing K (IntermediateField.adjoin K (Set.range α)) _ _ _ 2 _
                (hasEnoughRootsOfUnity_two K)
                (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2)
                (multiQuadratic_exists_sq_in_adjoin hα) σ d)))) :=
  rootsOfUnityTwoEquivZMod2_apply _

/-- Evaluation formula for `multiQuadraticGaloisEquivElemTwoGroup`. -/
@[simp, grind =]
theorem multiQuadraticGaloisEquivElemTwoGroup_apply [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (σ : Gal(IntermediateField.adjoin K (Set.range α)/K))
    (d : (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ) ⧸
      ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf
        (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2))) :
    multiQuadraticGaloisEquivElemTwoGroup hα σ d =
      Multiplicative.ofAdd
        (TauCeti.mu2EquivZMod2 K
          (Additive.ofMul
            (@PaperLib.Algebra.rootsOfUnityMapEquiv K (SeparableClosure K) _ _ _ _ _ _ 2 _
              (hasEnoughRootsOfUnity_two K)
              (@kummerPairing K (IntermediateField.adjoin K (Set.range α)) _ _ _ 2 _
                (hasEnoughRootsOfUnity_two K)
                (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2)
                (multiQuadratic_exists_sq_in_adjoin hα) σ d)))) :=
  rootsOfUnityTwoEquivZMod2_apply _

/-- Inverse characterization for `multiQuadraticGaloisEquivElemTwoGroup`. -/
theorem multiQuadraticGaloisEquivElemTwoGroup_symm_apply_eq_iff [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (χ : (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ) ⧸
        ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf
          (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2)) →*
        Multiplicative (ZMod 2))
    (σ : Gal(IntermediateField.adjoin K (Set.range α)/K)) :
    (multiQuadraticGaloisEquivElemTwoGroup hα).symm χ = σ ↔
      multiQuadraticGaloisEquivElemTwoGroup hα σ = χ := by
  rw [(multiQuadraticGaloisEquivElemTwoGroup hα).symm_apply_eq, eq_comm]

/-- A Galois automorphism `σ` fixes the square root `α i` if and only if the dual character
`multiQuadraticGaloisEquivElemTwoGroup hα σ` evaluates to `1` on the coset of `a i`. -/
theorem multiQuadraticGaloisEquivElemTwoGroup_mk_eq_one_iff [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (σ : Gal(IntermediateField.adjoin K (Set.range α)/K)) (i : Fin r) :
    multiQuadraticGaloisEquivElemTwoGroup hα σ
        (QuotientGroup.mk
          (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ :
            (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) = 1 ↔
      σ ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩ =
        ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩ := by
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  set β : IntermediateField.adjoin K (Set.range α) :=
    ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩
  let aᵢ : (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ) :=
    ⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩
  have hβ : β ^ 2 = algebraMap K (IntermediateField.adjoin K (Set.range α)) (aᵢ : Kˣ) :=
    Subtype.ext (hα i)
  change rootsOfUnityTwoEquivZMod2 K
      (kummerPairing (multiQuadratic_exists_sq_in_adjoin hα) σ (QuotientGroup.mk aᵢ)) = 1 ↔
    σ β = β
  rw [rootsOfUnityTwoEquivZMod2_eq_one_iff,
    kummerPairing_eq_one_iff (multiQuadratic_exists_sq_in_adjoin hα) σ hβ]

/-- A Galois automorphism `σ` negates the square root `α i` if and only if the dual character
`multiQuadraticGaloisEquivElemTwoGroup hα σ` evaluates to `Multiplicative.ofAdd 1` on `a i`. -/
theorem multiQuadraticGaloisEquivElemTwoGroup_mk_eq_ofAdd_one_iff [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (σ : Gal(IntermediateField.adjoin K (Set.range α)/K)) (i : Fin r) :
    multiQuadraticGaloisEquivElemTwoGroup hα σ
        (QuotientGroup.mk
          (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ :
            (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) =
        Multiplicative.ofAdd (1 : ZMod 2) ↔
      σ ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩ =
        -⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩ := by
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  set β : IntermediateField.adjoin K (Set.range α) :=
    ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩
  let aᵢ : (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ) :=
    ⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩
  have hβ : β ^ 2 = algebraMap K (IntermediateField.adjoin K (Set.range α)) (aᵢ : Kˣ) :=
    Subtype.ext (hα i)
  have hβ0 : β ≠ 0 := TauCeti.ne_zero_of_pow_eq_algebraMap hβ
  change rootsOfUnityTwoEquivZMod2 K
      (kummerPairing (multiQuadratic_exists_sq_in_adjoin hα) σ (QuotientGroup.mk aᵢ)) =
      Multiplicative.ofAdd (1 : ZMod 2) ↔ σ β = -β
  rw [rootsOfUnityTwoEquivZMod2_eq_ofAdd_one_iff]
  constructor
  · intro hneg
    have hsmul := kummerPairing_smul_of_pow_eq (multiQuadratic_exists_sq_in_adjoin hα) σ hβ
    rw [hneg] at hsmul
    simpa using hsmul
  · intro hσ
    apply Units.ext
    apply (algebraMap K (IntermediateField.adjoin K (Set.range α))).injective
    rw [kummerPairing_apply_of_pow_eq (multiQuadratic_exists_sq_in_adjoin hα) σ hβ, hσ, neg_div,
      div_self hβ0, Units.val_neg, Units.val_one, map_neg, map_one]

/-- **Free multi-quadratic Galois isomorphism**: when the square classes
`TauCeti.squareClass (a i)` are `ZMod 2`-linearly independent, evaluating
`multiQuadraticGaloisEquivElemTwoGroup` on the generators `a i` gives a group isomorphism
`Gal(K(α₁, …, αᵣ)/K) ≃* (Fin r → Multiplicative (ZMod 2))`. -/
noncomputable def multiQuadraticGaloisEquivElemTwoGroupFree [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (hli : LinearIndependent (ZMod 2) (fun i ↦ TauCeti.squareClass (a i))) :
    Gal(IntermediateField.adjoin K (Set.range α)/K) ≃* (Fin r → Multiplicative (ZMod 2)) := by
  let Δ : Subgroup Kˣ := Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2
  let eQ := elemTwoFinEquivQuotient hli
  let evalHom : (Δ ⧸ ((powMonoidHom 2 : Kˣ →* Kˣ).range.subgroupOf Δ) →*
      Multiplicative (ZMod 2)) ≃* (Fin r → Multiplicative (ZMod 2)) :=
    { toFun := fun χ i ↦
        χ (QuotientGroup.mk ⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩)
      invFun := fun w ↦
        MonoidHom.comp
          { toFun := fun v ↦ ∏ i : Fin r, w i ^ (Multiplicative.toAdd (v i)).val
            map_one' := by simp
            map_mul' := fun v₁ v₂ ↦ by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              have hw2 : w i ^ 2 = 1 := by
                apply Multiplicative.toAdd.injective
                have hz : ∀ z : ZMod 2, z + z = 0 := by decide
                simpa [sq, toAdd_mul] using hz (Multiplicative.toAdd (w i))
              simpa [Pi.mul_apply, toAdd_mul] using
                zmod2_val_add_pow hw2 (Multiplicative.toAdd (v₁ i)) (Multiplicative.toAdd (v₂ i)) }
          eQ.symm.toMonoidHom
      left_inv := fun χ ↦ MonoidHom.ext fun d ↦ by
        obtain ⟨v, rfl⟩ := eQ.surjective d
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
          MonoidHom.coe_mk, OneHom.coe_mk]
        change ∏ i : Fin r, _ = χ (∏ i : Fin r, _)
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_pow]
      right_inv := fun w ↦ funext fun i ↦ by
        classical
        have hmk : eQ.symm
            (QuotientGroup.mk
              (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ : Δ)) =
            Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)) := by
          apply eQ.injective
          rw [eQ.apply_symm_apply]
          exact (elemTwoFinToQuotient_mulSingle a i).symm
        change (∏ j : Fin r, w j ^
            (Multiplicative.toAdd
              (eQ.symm (QuotientGroup.mk
                (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ : Δ)) j)).val) =
          w i
        rw [hmk, Finset.prod_eq_single i]
        · simp only [Pi.mulSingle_eq_same, toAdd_ofAdd]
          rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
        · intro j _ hji
          simp [Pi.mulSingle_eq_of_ne hji]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      map_mul' := fun _ _ ↦ rfl }
  exact (multiQuadraticGaloisEquivElemTwoGroup hα).trans evalHom

/-- Definitional characterization of `multiQuadraticGaloisEquivElemTwoGroupFree`. -/
theorem multiQuadraticGaloisEquivElemTwoGroupFree_def [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (hli : LinearIndependent (ZMod 2) (fun i ↦ TauCeti.squareClass (a i)))
    (σ : Gal(IntermediateField.adjoin K (Set.range α)/K)) (i : Fin r) :
    multiQuadraticGaloisEquivElemTwoGroupFree hα hli σ i =
      multiQuadraticGaloisEquivElemTwoGroup hα σ
        (QuotientGroup.mk
          (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ :
            (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) := by
  rfl

/-- Coordinatewise evaluation formula for `multiQuadraticGaloisEquivElemTwoGroupFree`. -/
@[simp, grind =]
theorem multiQuadraticGaloisEquivElemTwoGroupFree_apply [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (hli : LinearIndependent (ZMod 2) (fun i ↦ TauCeti.squareClass (a i)))
    (σ : Gal(IntermediateField.adjoin K (Set.range α)/K)) (i : Fin r) :
    multiQuadraticGaloisEquivElemTwoGroupFree hα hli σ i =
      multiQuadraticGaloisEquivElemTwoGroup hα σ
        (QuotientGroup.mk
          (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ :
            (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) := by
  rfl

/-- Inverse characterization for `multiQuadraticGaloisEquivElemTwoGroupFree`. -/
theorem multiQuadraticGaloisEquivElemTwoGroupFree_symm_apply_eq_iff [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (hli : LinearIndependent (ZMod 2) (fun i ↦ TauCeti.squareClass (a i)))
    (w : Fin r → Multiplicative (ZMod 2))
    (σ : Gal(IntermediateField.adjoin K (Set.range α)/K)) :
    (multiQuadraticGaloisEquivElemTwoGroupFree hα hli).symm w = σ ↔
      ∀ i : Fin r,
        multiQuadraticGaloisEquivElemTwoGroup hα σ
          (QuotientGroup.mk
            (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ :
              (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) =
          w i := by
  rw [(multiQuadraticGaloisEquivElemTwoGroupFree hα hli).symm_apply_eq, eq_comm, funext_iff]
  rfl

/-- Order of the Galois group of a free multi-quadratic extension:
`|Gal(K(α₁, …, αᵣ)/K)| = 2 ^ r`. -/
theorem multiQuadratic_card_galois_eq_two_pow [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (hli : LinearIndependent (ZMod 2) (fun i ↦ TauCeti.squareClass (a i))) :
    Nat.card Gal(IntermediateField.adjoin K (Set.range α)/K) = 2 ^ r := by
  have hcardM : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [← Fintype.card_congr Multiplicative.ofAdd, ZMod.card]
  rw [Nat.card_congr (multiQuadraticGaloisEquivElemTwoGroupFree hα hli).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hcardM]

/-- Degree of a free multi-quadratic extension: `[K(α₁, …, αᵣ) : K] = 2 ^ r`. -/
theorem multiQuadratic_finrank_eq_two_pow [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (hli : LinearIndependent (ZMod 2) (fun i ↦ TauCeti.squareClass (a i))) :
    Module.finrank K (IntermediateField.adjoin K (Set.range α)) = 2 ^ r := by
  have _ : FiniteDimensional K (IntermediateField.adjoin K (Set.range α)) :=
    multiQuadratic_finiteDimensional hα
  have _ : IsAbelianGalois K (IntermediateField.adjoin K (Set.range α)) :=
    multiQuadratic_isAbelianGalois hα
  rw [← IsGalois.card_aut_eq_finrank]
  exact multiQuadratic_card_galois_eq_two_pow hα hli

end MultiQuadraticGaloisDuality

/-! ### 3. Compatibility with `TauCeti.mu2EquivZMod2` and `TauCeti.galoisKummerCharacter` -/

section KummerCharacterCompat

variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]

/-- **Compatibility with `TauCeti.kummerCharacter` and `TauCeti.mu2EquivZMod2`**: for any
embedding `ι : K(α₁, …, αᵣ) →ₐ[K] SeparableClosure K` and `g : AbsoluteGaloisGroup K`, evaluating
`multiQuadraticGaloisEquivElemTwoGroup` on `ι.restrictNormalHom g` at the coset of `a i` agrees
identically with `TauCeti.kummerCharacter (a i) (ι αᵢ) _ g`. -/
theorem multiQuadratic_mu2EquivZMod2_kummerCharacter_compat [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (ι : IntermediateField.adjoin K (Set.range α) →ₐ[K] SeparableClosure K)
    (i : Fin r) (g : TauCeti.AbsoluteGaloisGroup K) :
    let _ : Normal K (IntermediateField.adjoin K (Set.range α)) :=
      (multiQuadratic_isAbelianGalois hα).to_normal
    multiQuadraticGaloisEquivElemTwoGroup hα (ι.restrictNormalHom g)
        (QuotientGroup.mk
          (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ :
            (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) =
      TauCeti.kummerCharacter (a i)
        (ι ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩)
        (by
          rw [← map_pow, show (⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩ :
              IntermediateField.adjoin K (Set.range α)) ^ 2 =
              algebraMap K (IntermediateField.adjoin K (Set.range α)) (a i : K) from
                Subtype.ext (hα i),
            ι.commutes]) g := by
  intro _
  symm
  exact kummerCharacter_eq_kummerPairingTwo_of_normal ι
    (multiQuadratic_exists_sq_in_adjoin hα)
    ⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩
    (Subtype.ext (hα i)) g

/-- **Compatibility with `TauCeti.galoisKummerCharacter`**: for a finite extension `K / K₀`
embedded via `σ₀ : K →ₐ[K₀] SeparableClosure K₀`, a multi-quadratic extension `L = K(α₁, …, αᵣ)`
embedded via `ι : L →ₐ[K] SeparableClosure K`, and `γ ∈ galoisSubgroup K₀ K σ₀`, evaluating
`multiQuadraticGaloisEquivElemTwoGroup` on
`ι.restrictNormalHom ((galoisSubgroupEquiv K₀ K σ₀).symm γ)` agrees with
`TauCeti.galoisKummerCharacter σ₀ (a i)`. -/
theorem multiQuadratic_mu2EquivZMod2_galoisKummerCharacter_compat {K₀ : Type u} [Field K₀]
    [Algebra K₀ K] [FiniteDimensional K₀ K] [Invertible (2 : K)] {r : ℕ}
    {a : Fin r → Kˣ} {α : Fin r → E} (hα : ∀ i, α i ^ 2 = algebraMap K E (a i))
    (σ₀ : K →ₐ[K₀] SeparableClosure K₀)
    (ι : IntermediateField.adjoin K (Set.range α) →ₐ[K] SeparableClosure K)
    (i : Fin r) (γ : (TauCeti.galoisSubgroup K₀ K σ₀).toSubgroup) :
    let _ : Normal K (IntermediateField.adjoin K (Set.range α)) :=
      (multiQuadratic_isAbelianGalois hα).to_normal
    multiQuadraticGaloisEquivElemTwoGroup hα
        (ι.restrictNormalHom ((TauCeti.galoisSubgroupEquiv K₀ K σ₀).symm γ))
        (QuotientGroup.mk
          (⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩ :
            (Subgroup.closure (Set.range a) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) =
      TauCeti.galoisKummerCharacter σ₀ (a i)
        (TauCeti.separableClosureRingEquiv K₀ K σ₀
          (ι ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩))
        (by
          rw [← map_pow (TauCeti.separableClosureRingEquiv K₀ K σ₀), ← map_pow ι,
            show (⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩ :
              IntermediateField.adjoin K (Set.range α)) ^ 2 =
              algebraMap K (IntermediateField.adjoin K (Set.range α)) (a i : K) from
                Subtype.ext (hα i),
            ι.commutes, TauCeti.separableClosureRingEquiv_algebraMap]) γ := by
  intro _
  symm
  exact galoisKummerCharacter_eq_kummerPairingTwo_of_normal σ₀ ι
    (multiQuadratic_exists_sq_in_adjoin hα)
    ⟨a i, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩)⟩
    (Subtype.ext (hα i)) γ

end KummerCharacterCompat

/-! ### 4. General Biquadratic Klein Four-Group and 5-Subfield Enumeration -/

section BiquadraticEnumeration

variable {K : Type u} {E : Type v} [Field K] [Field E] [Algebra K E]

private theorem range_vecTwo {α : Type*} (x y : α) : Set.range ![x, y] = {x, y} := by
  ext z
  simp [eq_comm]
  tauto

private theorem range_vecOne {α : Type*} (x : α) : Set.range ![x] = {x} := by
  ext z
  simp [eq_comm]

private theorem not_isSquare_val {u : Kˣ} (hu : ¬ IsSquare u) : ¬ IsSquare (u : K) := by
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact u.ne_zero hc
  exact hu ⟨Units.mk0 c hc0, Units.ext hc⟩

private theorem linearIndependent_squareClass_pair {a b : Kˣ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) :
    LinearIndependent (ZMod 2) (fun i : Fin 2 ↦ TauCeti.squareClass (![a, b] i)) := by
  rw [TauCeti.linearIndependent_squareClass_iff]
  intro S hS
  have h01 : S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    by_cases h0 : (0 : Fin 2) ∈ S
    · by_cases h1 : (1 : Fin 2) ∈ S
      · right; right
        ext i; fin_cases i <;> simp [h0, h1]
      · left
        ext i; fin_cases i <;> simp [h0, h1]
    · by_cases h1 : (1 : Fin 2) ∈ S
      · right; left
        ext i; fin_cases i <;> simp [h0, h1]
      · exfalso
        obtain ⟨i, hi⟩ := hS
        fin_cases i
        · exact h0 hi
        · exact h1 hi
  rcases h01 with rfl | rfl | rfl
  · simpa using ha
  · simpa using hb
  · simpa using hab

private def finTwoFunMulEquivProd (G : Type*) [Mul G] : (Fin 2 → G) ≃* G × G where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' _ _ := rfl

/-- **Klein four-group Galois isomorphism for a general biquadratic extension**: if `a, b ∈ Kˣ`
satisfy `¬ IsSquare a`, `¬ IsSquare b`, `¬ IsSquare (a * b)` (with `2` invertible in `K`), and
`r₁² = a`, `r₂² = b` in `E`, then
`Gal(K(r₁, r₂)/K) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
noncomputable def biquadraticGaloisEquivKleinFour [Invertible (2 : K)] {a b : Kˣ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {r₁ r₂ : E} (hr₁ : r₁ ^ 2 = algebraMap K E a) (hr₂ : r₂ ^ 2 = algebraMap K E b) :
    Gal(IntermediateField.adjoin K ({r₁, r₂} : Set E)/K) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := by
  have hvec : ∀ i : Fin 2, (![r₁, r₂] i) ^ 2 = algebraMap K E (![a, b] i) := fun i ↦ by
    fin_cases i
    · exact hr₁
    · exact hr₂
  have hli := linearIndependent_squareClass_pair ha hb hab
  let eField : IntermediateField.adjoin K ({r₁, r₂} : Set E) ≃ₐ[K]
      IntermediateField.adjoin K (Set.range ![r₁, r₂]) :=
    IntermediateField.equivOfEq (by rw [range_vecTwo])
  exact (AlgEquiv.autCongr eField).trans
    ((multiQuadraticGaloisEquivElemTwoGroupFree hvec hli).trans
      (finTwoFunMulEquivProd (Multiplicative (ZMod 2))))

/-- First coordinate characterization of `biquadraticGaloisEquivKleinFour`: `σ` fixes `r₁` if and
only if the first component equals `1`. -/
theorem biquadraticGaloisEquivKleinFour_fst_eq_one_iff [Invertible (2 : K)] {a b : Kˣ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {r₁ r₂ : E} (hr₁ : r₁ ^ 2 = algebraMap K E a) (hr₂ : r₂ ^ 2 = algebraMap K E b)
    (σ : Gal(IntermediateField.adjoin K ({r₁, r₂} : Set E)/K)) :
    (biquadraticGaloisEquivKleinFour ha hb hab hr₁ hr₂ σ).1 = 1 ↔
      σ ⟨r₁, IntermediateField.subset_adjoin K {r₁, r₂} (by simp)⟩ =
        ⟨r₁, IntermediateField.subset_adjoin K {r₁, r₂} (by simp)⟩ := by
  have hvec : ∀ i : Fin 2, (![r₁, r₂] i) ^ 2 = algebraMap K E (![a, b] i) := fun i ↦ by
    fin_cases i
    · exact hr₁
    · exact hr₂
  let eField : IntermediateField.adjoin K ({r₁, r₂} : Set E) ≃ₐ[K]
      IntermediateField.adjoin K (Set.range ![r₁, r₂]) :=
    IntermediateField.equivOfEq (by rw [range_vecTwo])
  change multiQuadraticGaloisEquivElemTwoGroup hvec (AlgEquiv.autCongr eField σ)
      (QuotientGroup.mk
        (⟨![a, b] 0, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨0, rfl⟩)⟩ :
          (Subgroup.closure (Set.range ![a, b]) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) =
      1 ↔ _
  rw [multiQuadraticGaloisEquivElemTwoGroup_mk_eq_one_iff hvec (AlgEquiv.autCongr eField σ) 0]
  constructor
  · intro h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    simpa [AlgEquiv.autCongr_apply, eField] using hval
  · intro h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    simpa [AlgEquiv.autCongr_apply, eField] using hval

/-- Second coordinate characterization of `biquadraticGaloisEquivKleinFour`: `σ` fixes `r₂` if
and only if the second component equals `1`. -/
theorem biquadraticGaloisEquivKleinFour_snd_eq_one_iff [Invertible (2 : K)] {a b : Kˣ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {r₁ r₂ : E} (hr₁ : r₁ ^ 2 = algebraMap K E a) (hr₂ : r₂ ^ 2 = algebraMap K E b)
    (σ : Gal(IntermediateField.adjoin K ({r₁, r₂} : Set E)/K)) :
    (biquadraticGaloisEquivKleinFour ha hb hab hr₁ hr₂ σ).2 = 1 ↔
      σ ⟨r₂, IntermediateField.subset_adjoin K {r₁, r₂} (by simp)⟩ =
        ⟨r₂, IntermediateField.subset_adjoin K {r₁, r₂} (by simp)⟩ := by
  have hvec : ∀ i : Fin 2, (![r₁, r₂] i) ^ 2 = algebraMap K E (![a, b] i) := fun i ↦ by
    fin_cases i
    · exact hr₁
    · exact hr₂
  let eField : IntermediateField.adjoin K ({r₁, r₂} : Set E) ≃ₐ[K]
      IntermediateField.adjoin K (Set.range ![r₁, r₂]) :=
    IntermediateField.equivOfEq (by rw [range_vecTwo])
  change multiQuadraticGaloisEquivElemTwoGroup hvec (AlgEquiv.autCongr eField σ)
      (QuotientGroup.mk
        (⟨![a, b] 1, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨1, rfl⟩)⟩ :
          (Subgroup.closure (Set.range ![a, b]) ⊔ TauCeti.powerSubgroup Kˣ 2 : Subgroup Kˣ))) =
      1 ↔ _
  rw [multiQuadraticGaloisEquivElemTwoGroup_mk_eq_one_iff hvec (AlgEquiv.autCongr eField σ) 1]
  constructor
  · intro h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    simpa [AlgEquiv.autCongr_apply, eField] using hval
  · intro h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    simpa [AlgEquiv.autCongr_apply, eField] using hval

/-- Degree formula for a non-degenerate biquadratic extension: `[K(r₁, r₂) : K] = 4`. -/
theorem biquadratic_finrank_eq_four [Invertible (2 : K)] {a b : Kˣ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {r₁ r₂ : E} (hr₁ : r₁ ^ 2 = algebraMap K E a) (hr₂ : r₂ ^ 2 = algebraMap K E b) :
    Module.finrank K (IntermediateField.adjoin K ({r₁, r₂} : Set E)) = 4 := by
  have hvec : ∀ i : Fin 2, (![r₁, r₂] i) ^ 2 = algebraMap K E (![a, b] i) := fun i ↦ by
    fin_cases i
    · exact hr₁
    · exact hr₂
  have hdeg := multiQuadratic_finrank_eq_two_pow hvec (linearIndependent_squareClass_pair ha hb hab)
  rw [range_vecTwo] at hdeg
  exact hdeg

private theorem mem_closure_pair_sup_powerSubgroup_cases {a b : Kˣ} {x : Kˣ}
    (hx : x ∈ Subgroup.closure (Set.range ![a, b]) ⊔ TauCeti.powerSubgroup Kˣ 2) :
    ∃ p ∈ TauCeti.powerSubgroup Kˣ 2,
      x = p ∨ x = a * p ∨ x = b * p ∨ x = (a * b) * p := by
  let C : Subgroup Kˣ := Subgroup.closure (Set.range ![a, b])
  let Δ : Subgroup Kˣ := C ⊔ TauCeti.powerSubgroup Kˣ 2
  obtain ⟨v, hv⟩ := elemTwoFinToQuotient_surjective ![a, b] (QuotientGroup.mk (⟨x, hx⟩ : Δ))
  set z0 : ZMod 2 := Multiplicative.toAdd (v 0)
  set z1 : ZMod 2 := Multiplicative.toAdd (v 1)
  have haC : a ∈ C := Subgroup.subset_closure ⟨0, rfl⟩
  have hbC : b ∈ C := Subgroup.subset_closure ⟨1, rfl⟩
  have hv_val :
      elemTwoFinToQuotient ![a, b] v =
        QuotientGroup.mk
          (⟨a ^ z0.val * b ^ z1.val,
            Subgroup.mem_sup_left (C.mul_mem (C.pow_mem haC _) (C.pow_mem hbC _))⟩ : Δ) := by
    dsimp only [elemTwoFinToQuotient, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Fin.prod_univ_two, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul]
    rfl
  rw [hv_val, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hv
  set p : Kˣ := (a ^ z0.val * b ^ z1.val)⁻¹ * x
  have hmemP : p ∈ TauCeti.powerSubgroup Kˣ 2 := by
    rw [TauCeti.powerSubgroup_eq_range_powMonoidHom]
    exact hv
  refine ⟨p, hmemP, ?_⟩
  have hx_eq : x = (a ^ z0.val * b ^ z1.val) * p := by
    dsimp [p]
    group
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have hz0 : z0 = 0 ∨ z0 = 1 := by
    have : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    exact this z0
  have hz1 : z1 = 0 ∨ z1 = 1 := by
    have : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    exact this z1
  rcases hz0 with hz0 | hz0 <;> rcases hz1 with hz1 | hz1
  · left
    simpa [hz0, hz1, h0] using hx_eq
  · right; right; left
    simpa [hz0, hz1, h0, h1] using hx_eq
  · right; left
    simpa [hz0, hz1, h0, h1] using hx_eq
  · right; right; right
    simpa [hz0, hz1, h1] using hx_eq

private theorem adjoin_singleton_eq_kummerField {a : Kˣ} {r : E} (hr : r ^ 2 = algebraMap K E a) :
    K⟮r⟯ =
      TauCeti.kummerField E 2 (Subgroup.closure ({a} : Set Kˣ) ⊔ TauCeti.powerSubgroup Kˣ 2) := by
  have hvec : ∀ i : Fin 1, (![r] i) ^ 2 = algebraMap K E (![a] i) := fun i ↦ by
    fin_cases i
    exact hr
  have h := adjoin_range_eq_kummerField_closure hvec
  rwa [range_vecOne, range_vecOne] at h

private theorem biquadratic_quadratics_distinct [Invertible (2 : K)] {a b : Kˣ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {r₁ r₂ : E} (hr₁ : r₁ ^ 2 = algebraMap K E a) (hr₂ : r₂ ^ 2 = algebraMap K E b) :
    K⟮r₁⟯ ≠ K⟮r₂⟯ ∧ K⟮r₁⟯ ≠ K⟮r₁ * r₂⟯ ∧ K⟮r₂⟯ ≠ K⟮r₁ * r₂⟯ := by
  have _ : NeZero (2 : K) := ⟨(isUnit_of_invertible (2 : K)).ne_zero⟩
  have hr₁₂ : (r₁ * r₂) ^ 2 = algebraMap K E ((a * b : Kˣ) : K) := by
    rw [mul_pow, hr₁, hr₂, Units.val_mul, map_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hsq := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hr₁ hr₂ h
    exact not_isSquare_val hab (by simpa [Units.val_mul] using hsq)
  · intro h
    obtain ⟨c, hc⟩ := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hr₁ hr₁₂ h
    have hc' : (a : K) * ((a : K) * (b : K)) = c * c := by simpa [Units.val_mul] using hc
    apply not_isSquare_val hb
    refine ⟨c * (a : K)⁻¹, ?_⟩
    have ha0 : (a : K) ≠ 0 := a.ne_zero
    calc (b : K) = (a : K) * ((a : K) * (b : K)) * ((a : K)⁻¹ * (a : K)⁻¹) := by
          field_simp [ha0]
      _ = (c * c) * ((a : K)⁻¹ * (a : K)⁻¹) := by rw [hc']
      _ = c * (a : K)⁻¹ * (c * (a : K)⁻¹) := by ring
  · intro h
    obtain ⟨c, hc⟩ := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hr₂ hr₁₂ h
    have hc' : (b : K) * ((a : K) * (b : K)) = c * c := by simpa [Units.val_mul] using hc
    apply not_isSquare_val ha
    refine ⟨c * (b : K)⁻¹, ?_⟩
    have hb0 : (b : K) ≠ 0 := b.ne_zero
    calc (a : K) = (b : K) * ((a : K) * (b : K)) * ((b : K)⁻¹ * (b : K)⁻¹) := by
          field_simp [hb0]
      _ = (c * c) * ((b : K)⁻¹ * (b : K)⁻¹) := by rw [hc']
      _ = c * (b : K)⁻¹ * (c * (b : K)⁻¹) := by ring

private theorem biquadratic_subfields_cases [Invertible (2 : K)] {a b : Kˣ}
    {r₁ r₂ : E} (hr₁ : r₁ ^ 2 = algebraMap K E a) (hr₂ : r₂ ^ 2 = algebraMap K E b)
    (M : IntermediateField K E) (hML : M ≤ IntermediateField.adjoin K {r₁, r₂}) :
    M = ⊥ ∨ M = K⟮r₁⟯ ∨ M = K⟮r₂⟯ ∨ M = K⟮r₁ * r₂⟯ ∨ M = IntermediateField.adjoin K {r₁, r₂} := by
  let _ : HasEnoughRootsOfUnity K 2 := hasEnoughRootsOfUnity_two K
  have hr₁₂ : (r₁ * r₂) ^ 2 = algebraMap K E ((a * b : Kˣ) : K) := by
    rw [mul_pow, hr₁, hr₂, Units.val_mul, map_mul]
  have hvec : ∀ i : Fin 2, (![r₁, r₂] i) ^ 2 = algebraMap K E (![a, b] i) := fun i ↦ by
    fin_cases i
    · exact hr₁
    · exact hr₂
  let Δ : Subgroup Kˣ := Subgroup.closure (Set.range ![a, b]) ⊔ TauCeti.powerSubgroup Kˣ 2
  have hL_eq : IntermediateField.adjoin K ({r₁, r₂} : Set E) = TauCeti.kummerField E 2 Δ := by
    have h := adjoin_range_eq_kummerField_closure hvec
    rwa [range_vecTwo] at h
  have _ : (powMonoidHom 2 : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ :=
    isFiniteRelIndex_closure_sup_powerSubgroup ![a, b]
  have hroots : ∀ c ∈ Δ, ∃ x : E, x ^ 2 = algebraMap K E c := fun c hc ↦ by
    obtain ⟨x, _, hx⟩ := exists_sq_mem_adjoin_range hvec c hc
    exact ⟨x, hx⟩
  let iso := PaperLib.IntermediateField.kummerSubgroupOrderIso (K := K) (E := E) (n := 2) hroots
  have hM_le_k : M ≤ TauCeti.kummerField E 2 Δ := hL_eq ▸ hML
  set Λ : Subgroup Kˣ := (iso.symm ⟨M, hM_le_k⟩).1
  have hΛ_bounds := (iso.symm ⟨M, hM_le_k⟩).2
  have hP_le_Λ : TauCeti.powerSubgroup Kˣ 2 ≤ Λ := by
    have hinf : Δ ⊓ TauCeti.powerSubgroup Kˣ 2 = TauCeti.powerSubgroup Kˣ 2 :=
      inf_eq_right.mpr le_sup_right
    exact hinf ▸ hΛ_bounds.1
  have hΛ_le_Δ : Λ ≤ Δ := hΛ_bounds.2
  have hM_eq : M = TauCeti.kummerField E 2 Λ := by
    have h := congrArg Subtype.val (iso.apply_symm_apply ⟨M, hM_le_k⟩)
    rw [PaperLib.IntermediateField.coe_kummerSubgroupOrderIso_apply] at h
    exact h.symm
  have hmem_mul_P : ∀ u p : Kˣ, p ∈ TauCeti.powerSubgroup Kˣ 2 → (u * p ∈ Λ ↔ u ∈ Λ) :=
    fun u p hp ↦ ⟨fun hup ↦ by simpa using Λ.mul_mem hup (Λ.inv_mem (hP_le_Λ hp)),
      fun hu ↦ Λ.mul_mem hu (hP_le_Λ hp)⟩
  by_cases haΛ : a ∈ Λ
  · by_cases hbΛ : b ∈ Λ
    · right; right; right; right
      have hΛ_eq : Λ = Δ := by
        apply le_antisymm hΛ_le_Δ
        refine sup_le ?_ hP_le_Λ
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact haΛ
        · exact hbΛ
      rw [hM_eq, hΛ_eq, hL_eq]
    · right; left
      have habΛ : a * b ∉ Λ := fun h ↦ hbΛ (by simpa using Λ.mul_mem (Λ.inv_mem haΛ) h)
      have hΛ_eq : Λ = Subgroup.closure ({a} : Set Kˣ) ⊔ TauCeti.powerSubgroup Kˣ 2 := by
        apply le_antisymm
        · intro x hx
          obtain ⟨p, hp, rfl | rfl | rfl | rfl⟩ :=
            mem_closure_pair_sup_powerSubgroup_cases (hΛ_le_Δ hx)
          · exact Subgroup.mem_sup_right hp
          · exact Subgroup.mul_mem _
              (Subgroup.mem_sup_left (Subgroup.subset_closure rfl))
              (Subgroup.mem_sup_right hp)
          · exact (hbΛ ((hmem_mul_P b p hp).mp hx)).elim
          · exact (habΛ ((hmem_mul_P (a * b) p hp).mp hx)).elim
        · refine sup_le ?_ hP_le_Λ
          rw [Subgroup.closure_le, Set.singleton_subset_iff]
          exact haΛ
      rw [hM_eq, hΛ_eq, ← adjoin_singleton_eq_kummerField hr₁]
  · by_cases hbΛ : b ∈ Λ
    · right; right; left
      have habΛ : a * b ∉ Λ := fun h ↦ haΛ (by simpa using Λ.mul_mem h (Λ.inv_mem hbΛ))
      have hΛ_eq : Λ = Subgroup.closure ({b} : Set Kˣ) ⊔ TauCeti.powerSubgroup Kˣ 2 := by
        apply le_antisymm
        · intro x hx
          obtain ⟨p, hp, rfl | rfl | rfl | rfl⟩ :=
            mem_closure_pair_sup_powerSubgroup_cases (hΛ_le_Δ hx)
          · exact Subgroup.mem_sup_right hp
          · exact (haΛ ((hmem_mul_P a p hp).mp hx)).elim
          · exact Subgroup.mul_mem _
              (Subgroup.mem_sup_left (Subgroup.subset_closure rfl))
              (Subgroup.mem_sup_right hp)
          · exact (habΛ ((hmem_mul_P (a * b) p hp).mp hx)).elim
        · refine sup_le ?_ hP_le_Λ
          rw [Subgroup.closure_le, Set.singleton_subset_iff]
          exact hbΛ
      rw [hM_eq, hΛ_eq, ← adjoin_singleton_eq_kummerField hr₂]
    · by_cases habΛ : a * b ∈ Λ
      · right; right; right; left
        have hΛ_eq : Λ = Subgroup.closure ({a * b} : Set Kˣ) ⊔ TauCeti.powerSubgroup Kˣ 2 := by
          apply le_antisymm
          · intro x hx
            obtain ⟨p, hp, rfl | rfl | rfl | rfl⟩ :=
              mem_closure_pair_sup_powerSubgroup_cases (hΛ_le_Δ hx)
            · exact Subgroup.mem_sup_right hp
            · exact (haΛ ((hmem_mul_P a p hp).mp hx)).elim
            · exact (hbΛ ((hmem_mul_P b p hp).mp hx)).elim
            · exact Subgroup.mul_mem _
                (Subgroup.mem_sup_left (Subgroup.subset_closure rfl))
                (Subgroup.mem_sup_right hp)
          · refine sup_le ?_ hP_le_Λ
            rw [Subgroup.closure_le, Set.singleton_subset_iff]
            exact habΛ
        rw [hM_eq, hΛ_eq, ← adjoin_singleton_eq_kummerField hr₁₂]
      · left
        have hΛ_eq : Λ = TauCeti.powerSubgroup Kˣ 2 := by
          apply le_antisymm _ hP_le_Λ
          intro x hx
          obtain ⟨p, hp, rfl | rfl | rfl | rfl⟩ :=
            mem_closure_pair_sup_powerSubgroup_cases (hΛ_le_Δ hx)
          · exact hp
          · exact (haΛ ((hmem_mul_P a p hp).mp hx)).elim
          · exact (hbΛ ((hmem_mul_P b p hp).mp hx)).elim
          · exact (habΛ ((hmem_mul_P (a * b) p hp).mp hx)).elim
        rw [hM_eq, hΛ_eq, PaperLib.IntermediateField.kummerField_powerSubgroup]

/-- **Complete biquadratic 5-subfield enumeration (general base field)**: for any field `K` with `2`
invertible and units `a, b ∈ Kˣ` such that `a`, `b`, and `a * b` are non-squares, letting
`r₁² = a`, `r₂² = b` in `E` and `L = K(r₁, r₂)`:
1. `Module.finrank K L = 4` and
   `Nonempty (Gal(L/K) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))`;
2. `K⟮r₁⟯`, `K⟮r₂⟯`, and `K⟮r₁ * r₂⟯` are pairwise distinct intermediate fields of degree `2`;
3. Every intermediate field `M ≤ L` satisfies
   `M = ⊥ ∨ M = K⟮r₁⟯ ∨ M = K⟮r₂⟯ ∨ M = K⟮r₁ * r₂⟯ ∨ M = L`;
4. `{M : IntermediateField K E | M ≤ L ∧ Module.finrank K M = 2} = {K⟮r₁⟯, K⟮r₂⟯, K⟮r₁ * r₂⟯}`. -/
theorem biquadratic_intermediateField_eq_cases [Invertible (2 : K)] {a b : Kˣ}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b))
    {r₁ r₂ : E} (hr₁ : r₁ ^ 2 = algebraMap K E a) (hr₂ : r₂ ^ 2 = algebraMap K E b) :
    let L : IntermediateField K E := IntermediateField.adjoin K {r₁, r₂}
    (Module.finrank K L = 4 ∧
      Nonempty (Gal(L/K) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    (K⟮r₁⟯ ≠ K⟮r₂⟯ ∧ K⟮r₁⟯ ≠ K⟮r₁ * r₂⟯ ∧ K⟮r₂⟯ ≠ K⟮r₁ * r₂⟯) ∧
    (Module.finrank K K⟮r₁⟯ = 2 ∧ Module.finrank K K⟮r₂⟯ = 2 ∧
      Module.finrank K K⟮r₁ * r₂⟯ = 2) ∧
    (∀ M : IntermediateField K E, M ≤ L →
      M = ⊥ ∨ M = K⟮r₁⟯ ∨ M = K⟮r₂⟯ ∨ M = K⟮r₁ * r₂⟯ ∨ M = L) ∧
    {M : IntermediateField K E | M ≤ L ∧ Module.finrank K M = 2} =
      {K⟮r₁⟯, K⟮r₂⟯, K⟮r₁ * r₂⟯} := by
  intro L
  have hr₁₂ : (r₁ * r₂) ^ 2 = algebraMap K E ((a * b : Kˣ) : K) := by
    rw [mul_pow, hr₁, hr₂, Units.val_mul, map_mul]
  have hdegL : Module.finrank K L = 4 := biquadratic_finrank_eq_four ha hb hab hr₁ hr₂
  have hklein : Nonempty (Gal(L/K) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    ⟨biquadraticGaloisEquivKleinFour ha hb hab hr₁ hr₂⟩
  have hdeg1 : Module.finrank K K⟮r₁⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr₁
      (not_isSquare_val ha)
  have hdeg2 : Module.finrank K K⟮r₂⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr₂
      (not_isSquare_val hb)
  have hdeg12 : Module.finrank K K⟮r₁ * r₂⟯ = 2 :=
    TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr₁₂
      (not_isSquare_val hab)
  have hne := biquadratic_quadratics_distinct ha hb hab hr₁ hr₂
  have hcases : ∀ M : IntermediateField K E, M ≤ L →
      M = ⊥ ∨ M = K⟮r₁⟯ ∨ M = K⟮r₂⟯ ∨ M = K⟮r₁ * r₂⟯ ∨ M = L :=
    fun M hML ↦ biquadratic_subfields_cases hr₁ hr₂ M hML
  have hr1L : r₁ ∈ L := IntermediateField.subset_adjoin K {r₁, r₂} (by simp)
  have hr2L : r₂ ∈ L := IntermediateField.subset_adjoin K {r₁, r₂} (by simp)
  have hset : {M : IntermediateField K E | M ≤ L ∧ Module.finrank K M = 2} =
      {K⟮r₁⟯, K⟮r₂⟯, K⟮r₁ * r₂⟯} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hML, hdegM⟩
      rcases hcases M hML with rfl | rfl | rfl | rfl | rfl
      · have h1 : Module.finrank K (⊥ : IntermediateField K E) = 1 :=
          IntermediateField.finrank_bot
        omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨(IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hr1L)), hdeg1⟩
      · exact ⟨(IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hr2L)), hdeg2⟩
      · exact ⟨(IntermediateField.adjoin_le_iff.mpr
          (Set.singleton_subset_iff.mpr (L.mul_mem hr1L hr2L))), hdeg12⟩
  exact ⟨⟨hdegL, hklein⟩, hne, ⟨hdeg1, hdeg2, hdeg12⟩, hcases, hset⟩

end BiquadraticEnumeration

/-! ### 5. Biquadratic `ℚ(√2, √3)` Enumeration and Sharpness Witnesses over `ℚ` -/

section RationalBiquadraticWitness

private theorem not_isSquare_units_rat {q : ℚ} (hq0 : q ≠ 0) (hq : ¬ IsSquare q) :
    ¬ IsSquare (Units.mk0 q hq0) := by
  rintro ⟨c, hc⟩
  exact hq ⟨(c : ℚ), by simpa using congrArg Units.val hc⟩

/-- **Complete biquadratic 5-subfield enumeration of `ℚ(√2, √3)`**: for any
`r2, r3 ∈ AlgebraicClosure ℚ` with `r2² = 2` and `r3² = 3`, letting `L = ℚ(r2, r3)`:
* `[L : ℚ] = 4` and `Gal(L/ℚ) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`;
* `ℚ⟮r2⟯`, `ℚ⟮r3⟯`, and `ℚ⟮r2 * r3⟯` are pairwise distinct quadratic subfields of `L`;
* the intermediate fields of degree `2` inside `L` are precisely `{ℚ⟮r2⟯, ℚ⟮r3⟯, ℚ⟮r2 * r3⟯}`;
* every intermediate field `M ≤ L` is one of `⊥`, `ℚ⟮r2⟯`, `ℚ⟮r3⟯`, `ℚ⟮r2 * r3⟯`, `L`. -/
theorem biquadratic_threeIntermediateQuadratics
    {r2 r3 : AlgebraicClosure ℚ}
    (hr2 : r2 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2)
    (hr3 : r3 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 3) :
    let L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {r2, r3}
    (Module.finrank ℚ L = 4 ∧
      Nonempty (Gal(L/ℚ) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    (ℚ⟮r2⟯ ≠ ℚ⟮r3⟯ ∧ ℚ⟮r2⟯ ≠ ℚ⟮r2 * r3⟯ ∧ ℚ⟮r3⟯ ≠ ℚ⟮r2 * r3⟯) ∧
    (Module.finrank ℚ ℚ⟮r2⟯ = 2 ∧ Module.finrank ℚ ℚ⟮r3⟯ = 2 ∧
      Module.finrank ℚ ℚ⟮r2 * r3⟯ = 2) ∧
    {M : IntermediateField ℚ (AlgebraicClosure ℚ) | M ≤ L ∧ Module.finrank ℚ M = 2} =
      {ℚ⟮r2⟯, ℚ⟮r3⟯, ℚ⟮r2 * r3⟯} ∧
    (∀ M : IntermediateField ℚ (AlgebraicClosure ℚ), M ≤ L →
      M = ⊥ ∨ M = ℚ⟮r2⟯ ∨ M = ℚ⟮r3⟯ ∨ M = ℚ⟮r2 * r3⟯ ∨ M = L) := by
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let u3 : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  have h2 : ¬ IsSquare u2 := not_isSquare_units_rat (by norm_num) (by norm_num)
  have h3 : ¬ IsSquare u3 := not_isSquare_units_rat (by norm_num) (by norm_num)
  have h6 : ¬ IsSquare (u2 * u3) := by
    have hmul : u2 * u3 = Units.mk0 (6 : ℚ) (by norm_num) := Units.ext (by norm_num [u2, u3])
    rw [hmul]
    exact not_isSquare_units_rat (by norm_num) (by norm_num)
  obtain ⟨hdeg, hne, hquad, hcases, hset⟩ :=
    biquadratic_intermediateField_eq_cases h2 h3 h6 (a := u2) (b := u3) hr2 hr3
  exact ⟨hdeg, hne, hquad, hset, hcases⟩

/-- **Concrete existential witness over `ℚ`**: there exist `r2, r3 ∈ AlgebraicClosure ℚ` with
`r2² = 2` and `r3² = 3` satisfying all properties of `biquadratic_threeIntermediateQuadratics`. -/
theorem biquadratic_exists_witness_rat :
    ∃ (r2 r3 : AlgebraicClosure ℚ),
      r2 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2 ∧
      r3 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 3 ∧
      let L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {r2, r3}
      Module.finrank ℚ L = 4 ∧
      Nonempty (Gal(L/ℚ) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      {M : IntermediateField ℚ (AlgebraicClosure ℚ) | M ≤ L ∧ Module.finrank ℚ M = 2} =
        {ℚ⟮r2⟯, ℚ⟮r3⟯, ℚ⟮r2 * r3⟯} := by
  obtain ⟨r2, hr2⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  obtain ⟨r3, hr3⟩ := IsAlgClosed.exists_pow_nat_eq (3 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  have hr2' : r2 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2 := by simpa using hr2
  have hr3' : r3 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 3 := by simpa using hr3
  obtain ⟨⟨hdeg, hklein⟩, _, _, hset, _⟩ := biquadratic_threeIntermediateQuadratics hr2' hr3'
  exact ⟨r2, r3, hr2', hr3', hdeg, hklein, hset⟩

/-- **Negative sharpness witness over `ℚ`**: when `a = 2` and `b = 8` are individually non-squares
in `ℚˣ` but `a * b = 16 = 4²` is a square, the extension `ℚ(√2, √8)` collapses to `ℚ(√2)` of
degree `2` rather than `4`. -/
theorem biquadratic_collapse_sharpness_witness_rat :
    ∃ (r2 r8 : AlgebraicClosure ℚ),
      r2 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2 ∧
      r8 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 8 ∧
      ¬ IsSquare (2 : ℚ) ∧ ¬ IsSquare (8 : ℚ) ∧ IsSquare ((2 : ℚ) * 8) ∧
      IntermediateField.adjoin ℚ ({r2, r8} : Set (AlgebraicClosure ℚ)) = ℚ⟮r2⟯ ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({r2, r8} : Set (AlgebraicClosure ℚ))) = 2 := by
  obtain ⟨r2, hr2⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  obtain ⟨r8, hr8⟩ := IsAlgClosed.exists_pow_nat_eq (8 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  have hr2' : r2 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 2 := by simpa using hr2
  have hr8' : r8 ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) 8 := by simpa using hr8
  have hnot2 : ¬ IsSquare (2 : ℚ) := by norm_num
  have hnot8 : ¬ IsSquare (8 : ℚ) := by norm_num
  have hsq16 : IsSquare ((2 : ℚ) * 8) := ⟨4, by norm_num⟩
  have hr8_mem : r8 ∈ ℚ⟮r2⟯ :=
    TauCeti.IntermediateField.mem_adjoin_simple_of_isSquare_mul hr2' hr8' (by norm_num) hsq16
  have heq : IntermediateField.adjoin ℚ ({r2, r8} : Set (AlgebraicClosure ℚ)) = ℚ⟮r2⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.pair_subset_iff]
      exact ⟨IntermediateField.mem_adjoin_simple_self ℚ r2, hr8_mem⟩
    · exact IntermediateField.adjoin.mono ℚ _ _ (by simp)
  have hdeg : Module.finrank ℚ
      (IntermediateField.adjoin ℚ ({r2, r8} : Set (AlgebraicClosure ℚ))) = 2 := by
    rw [heq]
    exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr2' hnot2
  exact ⟨r2, r8, hr2', hr8', hnot2, hnot8, hsq16, heq, hdeg⟩

end RationalBiquadraticWitness

end PaperLib.FieldTheory.MuTwoPontryaginKummerInterop
