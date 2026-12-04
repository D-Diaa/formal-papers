/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residue-Algebraic Valuation Extensions and Algebraically Closed Residue Fields

This module proves the general valuation-extension results needed to extend a valuation subring of
a subfield `E₀ ≤ K` to all of `K` without introducing new transcendental elements in the residue
field, under standard Lean axioms:

1. **Algebraically closed residue fields**: every valuation subring `V` of an algebraically closed
   field `K` has an algebraically closed residue field
   (`isAlgClosed_residueField_of_isAlgClosed`).
2. **Dominating restrictions and algebraic extensions**: restrictions of field homomorphisms to
   preimages of valuation subrings are local homomorphisms (`isLocalHom_comap_map`,
   `isLocalHom_restrict_of_comap_eq`, `comap_eq_of_dominating`), and along any algebraic field
   extension the induced residue-field extension is algebraic
   (`isAlgebraic_residueField_of_isAlgebraic`).
3. **Composite valuation on `RatFunc E`**: for any valuation subring `V : ValuationSubring E`,
   `compositeValSubringRatFunc V` is a valuation subring of `RatFunc E` restricting to `V` on `E`
   (`comap_compositeValSubringRatFunc`) with bijective residue-field map
   (`bijective_residueField_compositeValSubringRatFunc`).
4. **Residue-algebraic valuation extension theorem**: by Zorn's lemma, every valuation subring `V₀`
   of a subfield `E₀ ≤ K` extends to a valuation subring `V : ValuationSubring K` with
   `V.comap E₀.subtype = V₀` such that `ResidueField V` is algebraic over `ResidueField V₀`
   (`exists_valuationSubring_dominating_isAlgebraic_residueField`).

## References

* N. Bourbaki, *Commutative Algebra*, Ch. VI (Valuations), Springer (1989).
* M. Deuring, *Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers*,
  Math. Z. **47** (1942), 643–654.
* P. Roquette, *Zur Theorie der Konstantenreduktion algebraischer Mannigfaltigkeiten*,
  J. Reine Angew. Math. **200** (1958), 1–44.
-/

public section

open IsLocalRing Polynomial
open scoped BigOperators IntermediateField

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

universe u

section ResidueAlgebraicExtension

/-- Restriction of a field homomorphism `f : E →+* E'` to a ring homomorphism `V →+* V'` between
valuation subrings. -/
@[expose] def valSubringRestrict {E E' : Type*} [Field E] [Field E'] (f : E →+* E')
    (V : ValuationSubring E) (V' : ValuationSubring E') (h : ∀ x ∈ V, f x ∈ V') :
    V →+* V' where
  toFun x := ⟨f x.1, h x.1 x.2⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' _ _ := Subtype.ext (map_mul f _ _)
  map_zero' := Subtype.ext (map_zero f)
  map_add' _ _ := Subtype.ext (map_add f _ _)

/-- Membership transfer from `V'.comap f = V`. -/
theorem mem_of_comap_eq {E E' : Type*} [Field E] [Field E'] {f : E →+* E'}
    {V : ValuationSubring E} {V' : ValuationSubring E'} (h : V'.comap f = V) {x : E}
    (hx : x ∈ V) : f x ∈ V' :=
  (ValuationSubring.ext_iff.mp h x).mpr hx

/-- Every valuation subring of an algebraically closed field has an algebraically closed residue
field. -/
theorem isAlgClosed_residueField_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) : IsAlgClosed (ResidueField V) := by
  refine IsAlgClosed.of_exists_root _ fun p hp_monic hp_irred ↦ ?_
  have hdeg_pos : 0 < p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    have hp1 : p = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      have hlc : p.coeff 0 = 1 := by
        simpa [Polynomial.leadingCoeff, hd0] using hp_monic.leadingCoeff
      rw [hlc, map_one]
    exact hp_irred.not_isUnit (hp1 ▸ isUnit_one)
  let liftCoeff : ℕ → V := fun i ↦
    if i = p.natDegree then 1
    else if i < p.natDegree then (IsLocalRing.residue_surjective (p.coeff i)).choose
    else 0
  let P : V[X] := ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial i (liftCoeff i)
  have hP_coeff : ∀ i, P.coeff i = liftCoeff i := fun i ↦ by
    change (Polynomial.lcoeff V i) P = liftCoeff i
    rw [map_sum]
    change ∑ b ∈ Finset.range (p.natDegree + 1), (Polynomial.monomial b (liftCoeff b)).coeff i = _
    simp only [Polynomial.coeff_monomial]
    by_cases hi : i ∈ Finset.range (p.natDegree + 1)
    · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi]) (fun h ↦ absurd hi h),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ i from fun h ↦ hi (h ▸ hb)]]
      simp only [Finset.mem_range, not_lt] at hi
      dsimp only [liftCoeff]
      have h1 : i ≠ p.natDegree := by omega
      have h2 : ¬ i < p.natDegree := by omega
      simp [h1, h2]
  have hP_deg_le : P.natDegree ≤ p.natDegree :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [hP_coeff]; dsimp only [liftCoeff]
      have h1 : i ≠ p.natDegree := by omega
      have h2 : ¬ i < p.natDegree := by omega
      simp [h1, h2]
  have hP_lead : P.coeff p.natDegree = 1 := by
    rw [hP_coeff]; simp [liftCoeff]
  have hP_deg : P.natDegree = p.natDegree :=
    le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero (hP_lead.symm ▸ one_ne_zero))
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_lead]
  have hP_map : P.map (IsLocalRing.residue V) = p := by
    ext i
    rw [Polynomial.coeff_map, hP_coeff]
    dsimp only [liftCoeff]
    split_ifs with h1 h2
    · rw [h1, map_one, ← Polynomial.leadingCoeff, hp_monic.leadingCoeff]
    · exact (IsLocalRing.residue_surjective (p.coeff i)).choose_spec
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hPK_monic : (P.map V.subtype).Monic := hP_monic.map V.subtype
  have hPK_deg : (P.map V.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hPK_monic.ne_zero, hP_monic.natDegree_map V.subtype, hP_deg]
    exact Nat.cast_ne_zero.mpr hdeg_pos.ne'
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (P.map V.subtype) hPK_deg
  have hα_int : IsIntegral V α := ⟨P, hP_monic, by
    rw [Polynomial.eval₂_eq_eval_map]; exact hα_root⟩
  have hα_mem : α ∈ V := LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hα_int
  refine ⟨IsLocalRing.residue V ⟨α, hα_mem⟩, ?_⟩
  have hP_eval : P.eval ⟨α, hα_mem⟩ = 0 := by
    apply V.subtype_injective
    rw [map_zero, Polynomial.eval_eq_sum_range, map_sum]
    have hα_root' : (P.map V.subtype).eval α = 0 := hα_root
    rw [Polynomial.eval_eq_sum_range] at hα_root'
    have hdeg_map : (P.map V.subtype).natDegree = P.natDegree := hP_monic.natDegree_map V.subtype
    rw [hdeg_map] at hα_root'
    rw [← hα_root']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.coeff_map]; rfl
  have hhom := congrArg (IsLocalRing.residue V) hP_eval
  rw [map_zero, Polynomial.eval_eq_sum_range, map_sum] at hhom
  rw [← hP_map, Polynomial.eval_eq_sum_range, hP_map, ← hP_deg, ← hhom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, ← hP_map, Polynomial.coeff_map]

/-- Restriction of a field homomorphism `f : E →+* E'` to `V'.comap f →+* V'` is a local
homomorphism. -/
theorem isLocalHom_comap_map {E E' : Type*} [Field E] [Field E'] (f : E →+* E')
    (V' : ValuationSubring E') :
    IsLocalHom (valSubringRestrict f (V'.comap f) V' fun _ hx ↦ hx) where
  map_nonunit x hx := by
    rw [isUnit_iff_exists_inv] at hx ⊢
    obtain ⟨⟨y, hy⟩, hxy⟩ := hx
    have hxy' : f (x : E) * y = 1 := congrArg Subtype.val hxy
    have hx0 : (x : E) ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_mul] at hxy'; exact zero_ne_one hxy'
    have hfx0 : f (x : E) ≠ 0 := (map_ne_zero_iff f f.injective).mpr hx0
    have hy_eq : y = f (x : E)⁻¹ := by
      apply mul_left_cancel₀ hfx0
      rw [hxy', ← map_mul, mul_inv_cancel₀ hx0, map_one]
    have hinv_mem : (x : E)⁻¹ ∈ V'.comap f := by
      change f (x : E)⁻¹ ∈ V'
      rwa [← hy_eq]
    exact ⟨⟨(x : E)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

/-- Restriction of `f : E →+* E'` to `V →+* V'` is a local homomorphism whenever
`V'.comap f = V`. -/
theorem isLocalHom_restrict_of_comap_eq {E E' : Type*} [Field E] [Field E'] (f : E →+* E')
    (V : ValuationSubring E) (V' : ValuationSubring E') (hcomap : V'.comap f = V) :
    IsLocalHom (valSubringRestrict f V V' fun _ hx ↦ mem_of_comap_eq hcomap hx) where
  map_nonunit x hx := by
    have hx' : (valSubringRestrict f (V'.comap f) V' fun _ h ↦ h)
        ⟨x.1, mem_of_comap_eq hcomap x.2⟩ =
        valSubringRestrict f V V' (fun _ h ↦ mem_of_comap_eq hcomap h) x := rfl
    have h := (isLocalHom_comap_map f V').map_nonunit ⟨x.1, mem_of_comap_eq hcomap x.2⟩
      (hx'.symm ▸ hx)
    obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.mp h
    have hxy' : x.1 * y = 1 := congrArg Subtype.val hxy
    exact isUnit_iff_exists_inv.mpr ⟨⟨y, (ValuationSubring.ext_iff.mp hcomap y).mp hy⟩,
      Subtype.ext hxy'⟩

/-- If a valuation subring `V' : ValuationSubring E'` dominates a valuation subring
`V : ValuationSubring E` along `f : E →+* E'`, then `V'.comap f = V`. -/
theorem comap_eq_of_dominating {E E' : Type*} [Field E] [Field E'] (f : E →+* E')
    (V : ValuationSubring E) (V' : ValuationSubring E')
    (hmaps : ∀ x ∈ V, f x ∈ V')
    (hloc : IsLocalHom (valSubringRestrict f V V' hmaps)) :
    V'.comap f = V := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hmaps x hx⟩
  rcases V.mem_or_inv_mem x with hmem | hinv
  · exact hmem
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact V.zero_mem
    · have hunit' : IsUnit (valSubringRestrict f V V' hmaps ⟨x⁻¹, hinv⟩) :=
        isUnit_iff_exists_inv.mpr ⟨⟨f x, hx⟩, Subtype.ext (by
          change f x⁻¹ * f x = 1
          rw [← map_mul, inv_mul_cancel₀ hx0, map_one])⟩
      have hunit : IsUnit (⟨x⁻¹, hinv⟩ : V) := hloc.map_nonunit _ hunit'
      obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.mp hunit
      have hyx : y = x := by
        have h1 : x⁻¹ * y = 1 := congrArg Subtype.val hxy
        calc y = x * (x⁻¹ * y) := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
          _ = x := by rw [h1, mul_one]
      exact hyx ▸ hy

/-- **Algebraic Residue-Field Extension Under Algebraic Field Extension**: if `E' / E` is algebraic
and `V' : ValuationSubring E'` restricts to `V = V'.comap f`, then `ResidueField V'` is algebraic
over `ResidueField V`. -/
theorem isAlgebraic_residueField_of_isAlgebraic {E E' : Type*} [Field E] [Field E']
    (f : E →+* E') (halg : let _ : Algebra E E' := f.toAlgebra; Algebra.IsAlgebraic E E')
    (V' : ValuationSubring E') :
    let V := V'.comap f
    have _ : IsLocalHom (valSubringRestrict f V V' fun _ hx ↦ hx) :=
      isLocalHom_comap_map f V'
    let _ : Algebra (ResidueField V) (ResidueField V') :=
      (ResidueField.map (valSubringRestrict f V V' fun _ hx ↦ hx)).toAlgebra
    Algebra.IsAlgebraic (ResidueField V) (ResidueField V') := by
  let _ : Algebra E E' := f.toAlgebra
  let V := V'.comap f
  let fV : V →+* V' := valSubringRestrict f V V' fun _ hx ↦ hx
  have _ : IsLocalHom fV := isLocalHom_comap_map f V'
  let _ : Algebra (ResidueField V) (ResidueField V') := (ResidueField.map fV).toAlgebra
  constructor
  intro b
  obtain ⟨⟨y, hy⟩, rfl⟩ := IsLocalRing.residue_surjective b
  obtain ⟨P, hP0, hPy⟩ := halg.isAlgebraic y
  have hsupp_ne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
  obtain ⟨j, hj_mem, hj_max⟩ :=
    Finset.exists_max_image P.support (fun i ↦ V.valuation (P.coeff i)) hsupp_ne
  let c : E := P.coeff j
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.mp hj_mem
  have hdiv_mem : ∀ i : ℕ, P.coeff i / c ∈ V := fun i ↦ by
    by_cases hi : i ∈ P.support
    · rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀]
      · exact hj_max i hi
      · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)
    · rw [Polynomial.notMem_support_iff.mp hi, zero_div]
      exact V.zero_mem
  let Q : V[X] := ∑ i ∈ P.support, Polynomial.monomial i ⟨P.coeff i / c, hdiv_mem i⟩
  have hQ_coeff : ∀ i, Q.coeff i = ⟨P.coeff i / c, hdiv_mem i⟩ := fun i ↦ by
    change (Polynomial.lcoeff V i) Q = _
    rw [map_sum]
    change ∑ b ∈ P.support, (Polynomial.monomial b (⟨P.coeff b / c, hdiv_mem b⟩ : V)).coeff i = _
    simp only [Polynomial.coeff_monomial]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi]) (fun h ↦ absurd hi h),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ i from fun h ↦ hi (h ▸ hb)]]
      apply Subtype.ext
      simp [Polynomial.notMem_support_iff.mp hi]
  let Qbar : (ResidueField V)[X] := Q.map (IsLocalRing.residue V)
  have hQbar_ne : Qbar ≠ 0 := by
    intro h0
    have hcj := congrArg (fun r : (ResidueField V)[X] ↦ r.coeff j) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map, hQ_coeff] at hcj
    have h1 : (⟨P.coeff j / c, hdiv_mem j⟩ : V) = 1 := Subtype.ext (div_self hc0)
    rw [h1, map_one] at hcj
    exact one_ne_zero hcj
  refine ⟨Qbar, hQbar_ne, ?_⟩
  have hQ_eval : (Q.map fV).eval ⟨y, hy⟩ = 0 := by
    apply V'.subtype_injective
    rw [map_zero, Polynomial.eval_eq_sum_range, map_sum]
    have hPy' : (P.map f).eval y = 0 := by
      rw [← Polynomial.eval₂_eq_eval_map]; exact hPy
    have hmul0 : (f c)⁻¹ * (P.map f).eval y = 0 := by rw [hPy', mul_zero]
    rw [← hmul0, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    have hdeg_le : (Q.map fV).natDegree ≤ P.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
      rw [Polynomial.coeff_map, hQ_coeff]
      apply Subtype.ext
      change f (P.coeff i / c) = 0
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_div, map_zero]
    have hdeg_map : (P.map f).natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective
      f.injective P
    rw [hdeg_map]
    rw [Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hdeg_le 1)) fun i _ hi ↦ by
      have hgt : (Q.map fV).natDegree < i := by
        simp only [Finset.mem_range, not_lt] at hi; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, map_zero]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_map, hQ_coeff, Polynomial.coeff_map, map_mul, map_pow]
    change f (P.coeff i / c) * y ^ i = (f c)⁻¹ * (f (P.coeff i) * y ^ i)
    rw [map_div₀, div_eq_inv_mul, mul_assoc]
  have hres := congrArg (IsLocalRing.residue V') hQ_eval
  rw [map_zero, Polynomial.eval_eq_sum_range, map_sum] at hres
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  have hdeg_bar : Qbar.natDegree ≤ (Q.map fV).natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    have h0 : (Q.map fV).coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
    rw [Polynomial.coeff_map] at h0
    have hfV_inj : Function.Injective fV := fun a b hab ↦
      Subtype.ext (f.injective (congrArg Subtype.val hab))
    have hQ0 : Q.coeff i = 0 := hfV_inj (h0.trans (map_zero fV).symm)
    rw [Polynomial.coeff_map, hQ0, map_zero]
  rw [← hres]
  refine (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hdeg_bar 1)) fun i _ hi ↦ by
    have hgt : Qbar.natDegree < i := by simp only [Finset.mem_range, not_lt] at hi; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.coeff_map, Polynomial.coeff_map]
  change (ResidueField.map fV) (IsLocalRing.residue V (Q.coeff i)) *
      IsLocalRing.residue V' ⟨y, hy⟩ ^ i =
    IsLocalRing.residue V' (fV (Q.coeff i)) * IsLocalRing.residue V' ⟨y, hy⟩ ^ i
  rw [ResidueField.map_residue]

/-- Helper predicate for the composite valuation subring on `RatFunc E` extending
`V : ValuationSubring E`: `p / q` has `ord₀(p) > ord₀(q)` or (`ord₀(p) = ord₀(q)` and
`trailingCoeff p / trailingCoeff q ∈ V`). -/
private def memCompositeRatFunc {E : Type*} [Field E] (V : ValuationSubring E)
    (z : RatFunc E) : Prop :=
  z = 0 ∨ ∃ p q : E[X], p ≠ 0 ∧ q ≠ 0 ∧
    z = algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) q ∧
    (q.natTrailingDegree < p.natTrailingDegree ∨
      (p.natTrailingDegree = q.natTrailingDegree ∧ p.trailingCoeff / q.trailingCoeff ∈ V))

private theorem min_natTrailingDegree_le_add {E : Type*} [Field E] {p q : E[X]}
    (hpq : p + q ≠ 0) :
    min p.natTrailingDegree q.natTrailingDegree ≤ (p + q).natTrailingDegree := by
  by_contra hlt
  push Not at hlt
  have h1 : p.coeff (p + q).natTrailingDegree = 0 :=
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 : q.coeff (p + q).natTrailingDegree = 0 :=
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hlt (min_le_right _ _))
  have htc : (p + q).trailingCoeff = 0 := by
    rw [Polynomial.trailingCoeff, Polynomial.coeff_add, h1, h2, add_zero]
  exact Polynomial.trailingCoeff_ne_zero.mpr hpq htc

private theorem memCompositeRatFunc_of_eq {E : Type*} [Field E]
    {p₁ q₁ p₂ q₂ : E[X]} (hp₁ : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hq₂ : q₂ ≠ 0)
    (heq : algebraMap E[X] (RatFunc E) p₁ / algebraMap E[X] (RatFunc E) q₁ =
      algebraMap E[X] (RatFunc E) p₂ / algebraMap E[X] (RatFunc E) q₂) :
    (p₁.natTrailingDegree : ℤ) - q₁.natTrailingDegree =
      (p₂.natTrailingDegree : ℤ) - q₂.natTrailingDegree ∧
    p₁.trailingCoeff / q₁.trailingCoeff = p₂.trailingCoeff / q₂.trailingCoeff := by
  have hq₁' : algebraMap E[X] (RatFunc E) q₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective E[X] (RatFunc E))).mpr hq₁
  have hq₂' : algebraMap E[X] (RatFunc E) q₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective E[X] (RatFunc E))).mpr hq₂
  have hmul : p₁ * q₂ = p₂ * q₁ := by
    apply IsFractionRing.injective E[X] (RatFunc E)
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hq₁' hq₂').mp heq
  have hd : p₁.natTrailingDegree + q₂.natTrailingDegree =
      p₂.natTrailingDegree + q₁.natTrailingDegree := by
    rw [← Polynomial.natTrailingDegree_mul hp₁ hq₂, ← Polynomial.natTrailingDegree_mul hp₂ hq₁,
      hmul]
  have hc : p₁.trailingCoeff * q₂.trailingCoeff = p₂.trailingCoeff * q₁.trailingCoeff := by
    rw [← Polynomial.trailingCoeff_mul, ← Polynomial.trailingCoeff_mul, hmul]
  have htc1 : q₁.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hq₁
  have htc2 : q₂.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hq₂
  exact ⟨by omega, (div_eq_div_iff htc1 htc2).mpr hc⟩

/-- **Composite Valuation Subring on `RatFunc E`**: given `V : ValuationSubring E`, defines the
rank-one-composite valuation subring `{ z ∈ E[X]_{(X)} | ev₀(z) ∈ V }` on `RatFunc E`. -/
noncomputable def compositeValSubringRatFunc {E : Type*} [Field E] (V : ValuationSubring E) :
    ValuationSubring (RatFunc E) where
  carrier := {z | memCompositeRatFunc V z}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr ⟨1, 1, one_ne_zero, one_ne_zero, by simp, Or.inr ⟨rfl, by simp⟩⟩
  neg_mem' {a} ha := by
    rcases ha with rfl | ⟨p, q, hp, hq, rfl, hcond⟩
    · exact Or.inl neg_zero
    · refine Or.inr ⟨-p, q, neg_ne_zero.mpr hp, hq, by rw [map_neg, neg_div], ?_⟩
      simpa [Polynomial.natTrailingDegree_neg, Polynomial.trailingCoeff_neg, neg_div] using hcond
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨p₁, q₁, hp₁, hq₁, rfl, hc₁⟩
    · exact Or.inl (zero_mul _)
    rcases hb with rfl | ⟨p₂, q₂, hp₂, hq₂, rfl, hc₂⟩
    · exact Or.inl (mul_zero _)
    refine Or.inr ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hp₁ hp₂, mul_ne_zero hq₁ hq₂,
      by rw [map_mul, map_mul, div_mul_div_comm], ?_⟩
    rw [Polynomial.natTrailingDegree_mul hp₁ hp₂, Polynomial.natTrailingDegree_mul hq₁ hq₂,
      Polynomial.trailingCoeff_mul, Polynomial.trailingCoeff_mul, ← div_mul_div_comm]
    rcases hc₁ with h1 | ⟨h1, hm1⟩ <;> rcases hc₂ with h2 | ⟨h2, hm2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, mul_mem hm1 hm2⟩
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨p₁, q₁, hp₁, hq₁, rfl, hc₁⟩
    · rwa [zero_add]
    rcases hb with rfl | ⟨p₂, q₂, hp₂, hq₂, rfl, hc₂⟩
    · rw [add_zero]; exact Or.inr ⟨p₁, q₁, hp₁, hq₁, rfl, hc₁⟩
    let r := p₁ * q₂ + p₂ * q₁
    let s := q₁ * q₂
    have hs : s ≠ 0 := mul_ne_zero hq₁ hq₂
    have hq₁' : algebraMap E[X] (RatFunc E) q₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective E[X] (RatFunc E))).mpr hq₁
    have hq₂' : algebraMap E[X] (RatFunc E) q₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective E[X] (RatFunc E))).mpr hq₂
    have hsum : algebraMap E[X] (RatFunc E) p₁ / algebraMap E[X] (RatFunc E) q₁ +
        algebraMap E[X] (RatFunc E) p₂ / algebraMap E[X] (RatFunc E) q₂ =
        algebraMap E[X] (RatFunc E) r / algebraMap E[X] (RatFunc E) s := by
      dsimp only [r, s]
      rw [div_add_div _ _ hq₁' hq₂', mul_comm (algebraMap E[X] (RatFunc E) q₁), ← map_mul,
        ← map_mul, ← map_add, ← map_mul]
    rcases eq_or_ne r 0 with hr0 | hr0
    · left; rw [hsum, hr0, map_zero, zero_div]
    · right
      refine ⟨r, s, hr0, hs, hsum, ?_⟩
      have hd1 : q₁.natTrailingDegree ≤ p₁.natTrailingDegree := by
        rcases hc₁ with h | ⟨h, _⟩ <;> omega
      have hd2 : q₂.natTrailingDegree ≤ p₂.natTrailingDegree := by
        rcases hc₂ with h | ⟨h, _⟩ <;> omega
      have hds1 : s.natTrailingDegree ≤ (p₁ * q₂).natTrailingDegree := by
        rw [Polynomial.natTrailingDegree_mul hq₁ hq₂, Polynomial.natTrailingDegree_mul hp₁ hq₂]
        omega
      have hds2 : s.natTrailingDegree ≤ (p₂ * q₁).natTrailingDegree := by
        rw [Polynomial.natTrailingDegree_mul hq₁ hq₂, Polynomial.natTrailingDegree_mul hp₂ hq₁]
        omega
      have hdr : s.natTrailingDegree ≤ r.natTrailingDegree :=
        (le_min hds1 hds2).trans (min_natTrailingDegree_le_add hr0)
      rcases lt_or_eq_of_le hdr with hlt | heq
      · exact Or.inl hlt
      · right
        refine ⟨heq.symm, ?_⟩
        rw [Polynomial.trailingCoeff, ← heq, Polynomial.coeff_add]
        have h1 : (p₁ * q₂).coeff s.natTrailingDegree / s.trailingCoeff ∈ V := by
          rcases hc₁ with hlt1 | ⟨heq1, hm1⟩
          · have hlt' : s.natTrailingDegree < (p₁ * q₂).natTrailingDegree := by
              rw [Polynomial.natTrailingDegree_mul hq₁ hq₂,
                Polynomial.natTrailingDegree_mul hp₁ hq₂]; omega
            rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt', zero_div]
            exact V.zero_mem
          · have heq' : s.natTrailingDegree = (p₁ * q₂).natTrailingDegree := by
              rw [Polynomial.natTrailingDegree_mul hq₁ hq₂,
                Polynomial.natTrailingDegree_mul hp₁ hq₂]; omega
            rw [heq', ← Polynomial.trailingCoeff, Polynomial.trailingCoeff_mul,
              Polynomial.trailingCoeff_mul]
            have hq2c : q₂.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hq₂
            rwa [mul_div_mul_right _ _ hq2c]
        have h2 : (p₂ * q₁).coeff s.natTrailingDegree / s.trailingCoeff ∈ V := by
          rcases hc₂ with hlt2 | ⟨heq2, hm2⟩
          · have hlt' : s.natTrailingDegree < (p₂ * q₁).natTrailingDegree := by
              rw [Polynomial.natTrailingDegree_mul hq₁ hq₂,
                Polynomial.natTrailingDegree_mul hp₂ hq₁]; omega
            rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt', zero_div]
            exact V.zero_mem
          · have heq' : s.natTrailingDegree = (p₂ * q₁).natTrailingDegree := by
              rw [Polynomial.natTrailingDegree_mul hq₁ hq₂,
                Polynomial.natTrailingDegree_mul hp₂ hq₁]; omega
            rw [heq', ← Polynomial.trailingCoeff, Polynomial.trailingCoeff_mul,
              Polynomial.trailingCoeff_mul, mul_comm q₁.trailingCoeff q₂.trailingCoeff]
            have hq1c : q₁.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hq₁
            rwa [mul_div_mul_right _ _ hq1c]
        rw [add_div]
        exact add_mem h1 h2
  mem_or_inv_mem' z := by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl (Or.inl rfl)
    obtain ⟨⟨p, q, hq⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors E[X]) z
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hz_eq : z = algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) q :=
      hz.symm.trans (IsFractionRing.mk'_eq_div (K := RatFunc E) ⟨q, hq⟩)
    have hp0 : p ≠ 0 := fun h ↦ hz0 (by rw [hz_eq, h, map_zero, zero_div])
    rcases lt_trichotomy q.natTrailingDegree p.natTrailingDegree with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨p, q, hp0, hq0, hz_eq, Or.inl hlt⟩)
    · rcases V.mem_or_inv_mem (p.trailingCoeff / q.trailingCoeff) with h | hinv
      · exact Or.inl (Or.inr ⟨p, q, hp0, hq0, hz_eq, Or.inr ⟨heq.symm, h⟩⟩)
      · rw [inv_div] at hinv
        exact Or.inr (Or.inr ⟨q, p, hq0, hp0, by rw [hz_eq, inv_div], Or.inr ⟨heq, hinv⟩⟩)
    · exact Or.inr (Or.inr ⟨q, p, hq0, hp0, by rw [hz_eq, inv_div], Or.inl hgt⟩)

/-- `compositeValSubringRatFunc V` restricts to `V` on `E ⊆ RatFunc E`. -/
theorem comap_compositeValSubringRatFunc {E : Type*} [Field E] (V : ValuationSubring E) :
    (compositeValSubringRatFunc V).comap (algebraMap E (RatFunc E)) = V := by
  ext c
  change memCompositeRatFunc V (algebraMap E (RatFunc E) c) ↔ c ∈ V
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [memCompositeRatFunc]
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · rcases h with h0 | ⟨p, q, hp, hq, heq, hcond⟩
    · exact absurd ((map_eq_zero_iff _ (algebraMap E (RatFunc E)).injective).mp h0) hc0
    have halg : algebraMap E (RatFunc E) c =
        algebraMap E[X] (RatFunc E) (Polynomial.C c) / algebraMap E[X] (RatFunc E) 1 := by
      rw [map_one, div_one, IsScalarTower.algebraMap_apply E E[X] (RatFunc E)]; rfl
    obtain ⟨hd, hc_eq⟩ := memCompositeRatFunc_of_eq (Polynomial.C_ne_zero.mpr hc0) one_ne_zero
      hp hq (halg.symm.trans heq)
    have htrC : (Polynomial.C c).trailingCoeff = c := by simp [Polynomial.trailingCoeff]
    have htr1 : (1 : E[X]).trailingCoeff = 1 := by simp [Polynomial.trailingCoeff]
    rw [Polynomial.natTrailingDegree_C, Polynomial.natTrailingDegree_one, Nat.cast_zero,
      sub_zero] at hd
    rw [htrC, htr1, div_one] at hc_eq
    rcases hcond with hlt | ⟨_, hmem⟩
    · omega
    · rwa [hc_eq]
  · refine Or.inr ⟨Polynomial.C c, 1, Polynomial.C_ne_zero.mpr hc0, one_ne_zero, ?_, Or.inr ?_⟩
    · rw [map_one, div_one, IsScalarTower.algebraMap_apply E E[X] (RatFunc E)]; rfl
    · simp [Polynomial.trailingCoeff, hc]

/-- The residue field map `ResidueField V →+* ResidueField (compositeValSubringRatFunc V)` is
bijective (hence algebraic). -/
theorem bijective_residueField_compositeValSubringRatFunc {E : Type*} [Field E]
    (V : ValuationSubring E) :
    let f := algebraMap E (RatFunc E)
    let fV : V →+* compositeValSubringRatFunc V :=
      valSubringRestrict f V (compositeValSubringRatFunc V)
        fun _ hx ↦ mem_of_comap_eq (comap_compositeValSubringRatFunc V) hx
    have _ : IsLocalHom fV :=
      isLocalHom_restrict_of_comap_eq f V _ (comap_compositeValSubringRatFunc V)
    Function.Bijective (ResidueField.map fV) := by
  let f := algebraMap E (RatFunc E)
  let fV : V →+* compositeValSubringRatFunc V :=
    valSubringRestrict f V (compositeValSubringRatFunc V)
      fun _ hx ↦ mem_of_comap_eq (comap_compositeValSubringRatFunc V) hx
  have _ : IsLocalHom fV :=
    isLocalHom_restrict_of_comap_eq f V _ (comap_compositeValSubringRatFunc V)
  refine ⟨(ResidueField.map fV).injective, fun b ↦ ?_⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := IsLocalRing.residue_surjective b
  rcases hz with rfl | ⟨p, q, hp, hq, hz_eq, hcond⟩
  · exact ⟨0, by rw [map_zero]; rfl⟩
  · rcases hcond with hlt | ⟨heq, hmem⟩
    · refine ⟨0, ?_⟩
      rw [map_zero]; symm
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨⟨w, hw⟩, hzw⟩ := isUnit_iff_exists_inv.mp hu
      have hw_eq : w = algebraMap E[X] (RatFunc E) q / algebraMap E[X] (RatFunc E) p := by
        have hzw' : z * w = 1 := congrArg Subtype.val hzw
        calc w = z⁻¹ := (inv_eq_of_mul_eq_one_right hzw').symm
          _ = _ := by rw [hz_eq, inv_div]
      rcases hw with hw0 | ⟨p', q', hp', hq', hw_eq', hcond'⟩
      · have hzw' : z * w = 1 := congrArg Subtype.val hzw
        rw [hw0, mul_zero] at hzw'; exact zero_ne_one hzw'
      · obtain ⟨hd, _⟩ := memCompositeRatFunc_of_eq hq hp hp' hq' (hw_eq.symm.trans hw_eq')
        rcases hcond' with hlt' | ⟨heq', _⟩ <;> omega
    · let c : E := p.trailingCoeff / q.trailingCoeff
      have hc0 : c ≠ 0 :=
        div_ne_zero (Polynomial.trailingCoeff_ne_zero.mpr hp)
          (Polynomial.trailingCoeff_ne_zero.mpr hq)
      refine ⟨IsLocalRing.residue V ⟨c, hmem⟩, ?_⟩
      rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨⟨w, hw⟩, hzw⟩ := isUnit_iff_exists_inv.mp hu
      have hdiff_eq : (fV ⟨c, hmem⟩ - ⟨z, Or.inr ⟨p, q, hp, hq, hz_eq, Or.inr ⟨heq, hmem⟩⟩⟩ :
          compositeValSubringRatFunc V).1 =
          algebraMap E[X] (RatFunc E) (Polynomial.C c * q - p) /
            algebraMap E[X] (RatFunc E) q := by
        change algebraMap E (RatFunc E) c - z = _
        have hq' : algebraMap E[X] (RatFunc E) q ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective E[X] (RatFunc E))).mpr hq
        rw [hz_eq, map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ hq']
        rw [IsScalarTower.algebraMap_apply E E[X] (RatFunc E)]; rfl
      let r := Polynomial.C c * q - p
      rcases eq_or_ne r 0 with hr0 | hr0
      · have hzw' : (fV ⟨c, hmem⟩ - ⟨z, _⟩ : compositeValSubringRatFunc V).1 * w = 1 :=
          congrArg Subtype.val hzw
        have hr0' : Polynomial.C c * q - p = 0 := hr0
        rw [hdiff_eq, hr0', map_zero, zero_div, zero_mul] at hzw'
        exact zero_ne_one hzw'
      · have hq_lt_r : q.natTrailingDegree < r.natTrailingDegree := by
          have hge : q.natTrailingDegree ≤ r.natTrailingDegree := by
            have hle1 : q.natTrailingDegree ≤ (Polynomial.C c * q).natTrailingDegree := by
              rw [Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr hc0) hq,
                Polynomial.natTrailingDegree_C, zero_add]
            have hle2 : q.natTrailingDegree ≤ (-p).natTrailingDegree := by
              rw [Polynomial.natTrailingDegree_neg]; omega
            rw [show r = Polynomial.C c * q + (-p) from sub_eq_add_neg _ _]
            exact (le_min hle1 hle2).trans (min_natTrailingDegree_le_add (by
              rwa [← sub_eq_add_neg]))
          refine lt_of_le_of_ne hge fun hEq ↦ ?_
          have hrc : r.coeff q.natTrailingDegree = 0 := by
            dsimp only [r, c]
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← Polynomial.trailingCoeff,
              ← heq, ← Polynomial.trailingCoeff, div_mul_cancel₀ _
                (Polynomial.trailingCoeff_ne_zero.mpr hq), sub_self]
          exact Polynomial.trailingCoeff_ne_zero.mpr hr0 (by
            rw [Polynomial.trailingCoeff, ← hEq, hrc])
        have hw_eq : w = algebraMap E[X] (RatFunc E) q / algebraMap E[X] (RatFunc E) r := by
          have hzw' : (fV ⟨c, hmem⟩ - ⟨z, _⟩ : compositeValSubringRatFunc V).1 * w = 1 :=
            congrArg Subtype.val hzw
          rw [hdiff_eq] at hzw'
          calc w = (algebraMap E[X] (RatFunc E) r / algebraMap E[X] (RatFunc E) q)⁻¹ :=
                (inv_eq_of_mul_eq_one_right hzw').symm
            _ = _ := inv_div _ _
        rcases hw with hw0 | ⟨p', q', hp', hq', hw_eq', hcond'⟩
        · have hzw' : (fV ⟨c, hmem⟩ - ⟨z, _⟩ : compositeValSubringRatFunc V).1 * w = 1 :=
            congrArg Subtype.val hzw
          rw [hw0, mul_zero] at hzw'; exact zero_ne_one hzw'
        · obtain ⟨hd, _⟩ := memCompositeRatFunc_of_eq hq hr0 hp' hq' (hw_eq.symm.trans hw_eq')
          rcases hcond' with hlt' | ⟨heq', _⟩ <;> omega

/-- State bundle for Zorn's lemma in `exists_valuationSubring_dominating_isAlgebraic_residueField`:
intermediate subfields `E` (`E₀ ≤ E ≤ K`) with a valuation subring `V_E` extending `V₀` whose
residue field is algebraic over `ResidueField V₀`. -/
private structure AlgResExt {K : Type u} [Field K] (E₀ : Subfield K)
    (V₀ : ValuationSubring E₀) where
  sub : Subfield K
  le_sub : E₀ ≤ sub
  val : ValuationSubring sub
  comap_eq : val.comap (Subfield.inclusion le_sub) = V₀
  alg_res :
    have _ : IsLocalHom (valSubringRestrict (Subfield.inclusion le_sub) V₀ val
        fun _ hx ↦ mem_of_comap_eq comap_eq hx) :=
      isLocalHom_restrict_of_comap_eq (Subfield.inclusion le_sub) V₀ val comap_eq
    let _ : Algebra (ResidueField V₀) (ResidueField val) :=
      (ResidueField.map (valSubringRestrict (Subfield.inclusion le_sub) V₀ val
        fun _ hx ↦ mem_of_comap_eq comap_eq hx)).toAlgebra
    Algebra.IsAlgebraic (ResidueField V₀) (ResidueField val)

/-- **Residue-Algebraic Valuation Extension Theorem**: given any subfield `E₀ ≤ K` and any
valuation subring `V₀ : ValuationSubring E₀`, there exists `V : ValuationSubring K` extending `V₀`
(`V.comap E₀.subtype = V₀`) such that `ResidueField V` is algebraic over `ResidueField V₀`. -/
theorem exists_valuationSubring_dominating_isAlgebraic_residueField {K : Type u} [Field K]
    (E₀ : Subfield K) (V₀ : ValuationSubring E₀) :
    ∃ V : ValuationSubring K,
      V.comap E₀.subtype = V₀ ∧
      ∀ (hcomap : V.comap E₀.subtype = V₀),
        let fV : V₀ →+* V :=
          valSubringRestrict E₀.subtype V₀ V fun _ hx ↦ mem_of_comap_eq hcomap hx
        have _ : IsLocalHom fV := isLocalHom_restrict_of_comap_eq E₀.subtype V₀ V hcomap
        let _ : Algebra (ResidueField V₀) (ResidueField V) := (ResidueField.map fV).toAlgebra
        Algebra.IsAlgebraic (ResidueField V₀) (ResidueField V) := by
  classical
  let leRel : AlgResExt E₀ V₀ → AlgResExt E₀ V₀ → Prop := fun A B ↦
    ∃ h : A.sub ≤ B.sub, B.val.comap (Subfield.inclusion h) = A.val
  have hrefl : ∀ A, leRel A A := fun A ↦ ⟨le_rfl, by ext x; rfl⟩
  have htrans : ∀ {A B C}, leRel A B → leRel B C → leRel A C := fun {A B C} ⟨h1, hc1⟩ ⟨h2, hc2⟩ ↦
    ⟨h1.trans h2, by
      ext x
      change (⟨(x : K), (h1.trans h2) x.2⟩ : C.sub) ∈ C.val ↔ x ∈ A.val
      rw [← ValuationSubring.ext_iff.mp hc1 x]
      exact ValuationSubring.ext_iff.mp hc2 ⟨(x : K), h1 x.2⟩⟩
  let base : AlgResExt E₀ V₀ :=
    { sub := E₀
      le_sub := le_rfl
      val := V₀
      comap_eq := by ext x; rfl
      alg_res := by
        dsimp only
        let fV : V₀ →+* V₀ := valSubringRestrict (Subfield.inclusion (le_rfl : E₀ ≤ E₀))
          V₀ V₀ fun _ hx ↦ mem_of_comap_eq (by ext x; rfl) hx
        have _ : IsLocalHom fV := isLocalHom_restrict_of_comap_eq _ V₀ V₀ (by ext x; rfl)
        have hfV : fV = RingHom.id V₀ := RingHom.ext fun _ ↦ rfl
        have hmap : ResidueField.map fV = RingHom.id (ResidueField V₀) := by
          refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
          change ResidueField.map fV (IsLocalRing.residue V₀ x) = IsLocalRing.residue V₀ x
          rw [ResidueField.map_residue, hfV, RingHom.id_apply]
        refine @Algebra.IsAlgebraic.mk _ _ _ _ (ResidueField.map fV).toAlgebra fun b ↦
          ⟨Polynomial.X - Polynomial.C b, Polynomial.X_sub_C_ne_zero b, ?_⟩
        change Polynomial.eval₂ (ResidueField.map fV) b (Polynomial.X - Polynomial.C b) = 0
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, hmap, RingHom.id_apply,
          sub_self] }
  have hchain : ∀ c : Set (AlgResExt E₀ V₀), IsChain leRel c →
      ∃ ub : AlgResExt E₀ V₀, ∀ a ∈ c, leRel a ub := fun c hc ↦ by
    rcases c.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact ⟨base, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
    have hdir : ∀ a ∈ c, ∀ b ∈ c, ∃ d ∈ c, leRel a d ∧ leRel b d := fun a ha b hb ↦ by
      rcases eq_or_ne a b with rfl | hne
      · exact ⟨a, ha, hrefl a, hrefl a⟩
      · rcases hc ha hb hne with hab | hba
        · exact ⟨b, hb, hab, hrefl b⟩
        · exact ⟨a, ha, hrefl a, hba⟩
    let E_u : Subfield K :=
      { carrier := ⋃ a ∈ c, (a.sub : Set K)
        zero_mem' := Set.mem_biUnion ha₀ a₀.sub.zero_mem
        one_mem' := Set.mem_biUnion ha₀ a₀.sub.one_mem
        add_mem' := fun {x y} hx hy ↦ by
          obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
          obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
          obtain ⟨d, hd, ⟨had, _⟩, ⟨hbd, _⟩⟩ := hdir a ha b hb
          exact Set.mem_biUnion hd (d.sub.add_mem (had hxa) (hbd hyb))
        neg_mem' := fun {x} hx ↦ by
          obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
          exact Set.mem_biUnion ha (a.sub.neg_mem hxa)
        mul_mem' := fun {x y} hx hy ↦ by
          obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
          obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
          obtain ⟨d, hd, ⟨had, _⟩, ⟨hbd, _⟩⟩ := hdir a ha b hb
          exact Set.mem_biUnion hd (d.sub.mul_mem (had hxa) (hbd hyb))
        inv_mem' := fun {x} hx ↦ by
          obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
          exact Set.mem_biUnion ha (a.sub.inv_mem hxa) }
    have hE₀_u : E₀ ≤ E_u := fun x hx ↦ Set.mem_biUnion ha₀ (a₀.le_sub hx)
    have hsub_u : ∀ a ∈ c, a.sub ≤ E_u := fun a ha x hx ↦ Set.mem_biUnion ha hx
    let V_u : ValuationSubring E_u :=
      { carrier := {x : E_u | ∃ a ∈ c, ∃ hx : (x : K) ∈ a.sub, (⟨(x : K), hx⟩ : a.sub) ∈ a.val}
        zero_mem' := ⟨a₀, ha₀, a₀.sub.zero_mem, a₀.val.zero_mem⟩
        one_mem' := ⟨a₀, ha₀, a₀.sub.one_mem, a₀.val.one_mem⟩
        add_mem' := fun {x y} ⟨a, ha, hxa, hvx⟩ ⟨b, hb, hyb, hvy⟩ ↦ by
          obtain ⟨d, hd, ⟨had, hcad⟩, ⟨hbd, hcbd⟩⟩ := hdir a ha b hb
          refine ⟨d, hd, d.sub.add_mem (had hxa) (hbd hyb), ?_⟩
          exact add_mem (mem_of_comap_eq hcad hvx) (mem_of_comap_eq hcbd hvy)
        neg_mem' := fun {x} ⟨a, ha, hxa, hvx⟩ ↦ ⟨a, ha, a.sub.neg_mem hxa, neg_mem hvx⟩
        mul_mem' := fun {x y} ⟨a, ha, hxa, hvx⟩ ⟨b, hb, hyb, hvy⟩ ↦ by
          obtain ⟨d, hd, ⟨had, hcad⟩, ⟨hbd, hcbd⟩⟩ := hdir a ha b hb
          refine ⟨d, hd, d.sub.mul_mem (had hxa) (hbd hyb), ?_⟩
          exact mul_mem (mem_of_comap_eq hcad hvx) (mem_of_comap_eq hcbd hvy)
        mem_or_inv_mem' := fun x ↦ by
          obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp x.2
          rcases a.val.mem_or_inv_mem ⟨(x : K), hxa⟩ with h | hinv
          · exact Or.inl ⟨a, ha, hxa, h⟩
          · exact Or.inr ⟨a, ha, a.sub.inv_mem hxa, hinv⟩ }
    have hcomap_a : ∀ a (ha : a ∈ c), V_u.comap (Subfield.inclusion (hsub_u a ha)) = a.val :=
      fun a ha ↦ by
        ext x
        refine ⟨fun ⟨b, hb, hxb, hvb⟩ ↦ ?_, fun hx ↦ ⟨a, ha, x.2, hx⟩⟩
        obtain ⟨d, _hd, ⟨had, hcad⟩, ⟨hbd, hcbd⟩⟩ := hdir a ha b hb
        have hvd : (⟨(x : K), hbd hxb⟩ : d.sub) ∈ d.val := mem_of_comap_eq hcbd hvb
        exact (ValuationSubring.ext_iff.mp hcad x).mp hvd
    have hcomap_0 : V_u.comap (Subfield.inclusion hE₀_u) = V₀ := by
      ext x
      rw [← ValuationSubring.ext_iff.mp a₀.comap_eq x]
      exact ValuationSubring.ext_iff.mp (hcomap_a a₀ ha₀) (Subfield.inclusion a₀.le_sub x)
    have halg_u :
        have _ : IsLocalHom (valSubringRestrict (Subfield.inclusion hE₀_u) V₀ V_u
            fun _ hx ↦ mem_of_comap_eq hcomap_0 hx) :=
          isLocalHom_restrict_of_comap_eq (Subfield.inclusion hE₀_u) V₀ V_u hcomap_0
        let _ : Algebra (ResidueField V₀) (ResidueField V_u) :=
          (ResidueField.map (valSubringRestrict (Subfield.inclusion hE₀_u) V₀ V_u
            fun _ hx ↦ mem_of_comap_eq hcomap_0 hx)).toAlgebra
        Algebra.IsAlgebraic (ResidueField V₀) (ResidueField V_u) := by
      let f0u : V₀ →+* V_u := valSubringRestrict (Subfield.inclusion hE₀_u) V₀ V_u
        fun _ hx ↦ mem_of_comap_eq hcomap_0 hx
      have _ : IsLocalHom f0u :=
        isLocalHom_restrict_of_comap_eq (Subfield.inclusion hE₀_u) V₀ V_u hcomap_0
      let _ : Algebra (ResidueField V₀) (ResidueField V_u) := (ResidueField.map f0u).toAlgebra
      constructor; intro b
      obtain ⟨⟨x, a, ha, hxa, hva⟩, rfl⟩ := IsLocalRing.residue_surjective b
      let f0a : V₀ →+* a.val := valSubringRestrict (Subfield.inclusion a.le_sub) V₀ a.val
        fun _ hx ↦ mem_of_comap_eq a.comap_eq hx
      have _ : IsLocalHom f0a :=
        isLocalHom_restrict_of_comap_eq (Subfield.inclusion a.le_sub) V₀ a.val a.comap_eq
      let fau : a.val →+* V_u := valSubringRestrict (Subfield.inclusion (hsub_u a ha)) a.val V_u
        fun _ hx ↦ mem_of_comap_eq (hcomap_a a ha) hx
      have _ : IsLocalHom fau :=
        isLocalHom_restrict_of_comap_eq (Subfield.inclusion (hsub_u a ha)) a.val V_u (hcomap_a a ha)
      let _ : Algebra (ResidueField V₀) (ResidueField a.val) := (ResidueField.map f0a).toAlgebra
      obtain ⟨P, hP0, hPa⟩ :=
        a.alg_res.isAlgebraic (IsLocalRing.residue a.val ⟨⟨(x : K), hxa⟩, hva⟩)
      refine ⟨P, hP0, ?_⟩
      have hcomp : ResidueField.map f0u = (ResidueField.map fau).comp (ResidueField.map f0a) := by
        rw [← ResidueField.map_comp]; congr 1
      have hev := congrArg (ResidueField.map fau) hPa
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, RingHom.algebraMap_toAlgebra,
        ← hcomp] at hev
      rw [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
      convert hev using 2
      rw [ResidueField.map_residue]; rfl
    exact ⟨⟨E_u, hE₀_u, V_u, hcomap_0, halg_u⟩, fun a ha ↦ ⟨hsub_u a ha, hcomap_a a ha⟩⟩
  obtain ⟨M, hM_max⟩ := exists_maximal_of_chains_bounded hchain htrans
  have hM_top : M.sub = ⊤ := by
    ext t
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_contra ht
    let _ : Algebra M.sub K := M.sub.subtype.toAlgebra
    by_cases halg_t : IsAlgebraic M.sub t
    · let E' : Subfield K := (IntermediateField.adjoin M.sub {t}).toSubfield
      have hM_le : M.sub ≤ E' := fun x hx ↦
        (IntermediateField.adjoin M.sub {t}).algebraMap_mem ⟨x, hx⟩
      have ht_mem : t ∈ E' := IntermediateField.mem_adjoin_simple_self M.sub t
      let incl : M.sub →+* E' := Subfield.inclusion hM_le
      let Lsub : LocalSubring E' := LocalSubring.range (incl.comp M.val.subtype)
      obtain ⟨V', hV'_dom⟩ := Lsub.exists_le_valuationSubring
      have hmaps : ∀ x ∈ M.val, incl x ∈ V' := fun x hx ↦ hV'_dom.1 ⟨⟨x, hx⟩, rfl⟩
      have hloc_MV : IsLocalHom (valSubringRestrict incl M.val V' hmaps) := ⟨fun x hx ↦ by
        have hdom_unit : IsUnit (⟨incl x.1, hV'_dom.1 ⟨x, rfl⟩⟩ : V') := hx
        have hL_unit : IsUnit (⟨incl x.1, ⟨x, rfl⟩⟩ : Lsub.toSubring) :=
          hV'_dom.2.map_nonunit ⟨incl x.1, ⟨x, rfl⟩⟩ hdom_unit
        obtain ⟨⟨z, ⟨y, hy⟩⟩, hxy⟩ := isUnit_iff_exists_inv.mp hL_unit
        have hxy' : x.1 * y.1 = 1 := incl.injective (by
          rw [map_mul, map_one]
          have hhy : incl y.1 = z := hy
          rw [hhy]
          exact congrArg Subtype.val hxy)
        exact isUnit_iff_exists_inv.mpr ⟨y, Subtype.ext hxy'⟩⟩
      have hcomap_M : V'.comap incl = M.val := comap_eq_of_dominating incl M.val V' hmaps hloc_MV
      have hE₀_le : E₀ ≤ E' := M.le_sub.trans hM_le
      have hcomap_0 : V'.comap (Subfield.inclusion hE₀_le) = V₀ := by
        ext x
        rw [← ValuationSubring.ext_iff.mp M.comap_eq x]
        exact ValuationSubring.ext_iff.mp hcomap_M (Subfield.inclusion M.le_sub x)
      have hE'_alg : let _ : Algebra M.sub E' := incl.toAlgebra; Algebra.IsAlgebraic M.sub E' := by
        let _ : Algebra M.sub E' := incl.toAlgebra
        exact IntermediateField.isAlgebraic_adjoin (by rintro _ rfl; exact halg_t.isIntegral)
      have halg_MV :
          let _ : Algebra (ResidueField M.val) (ResidueField V') :=
            (ResidueField.map (valSubringRestrict incl M.val V' hmaps)).toAlgebra
          Algebra.IsAlgebraic (ResidueField M.val) (ResidueField V') := by
        have h1 := isAlgebraic_residueField_of_isAlgebraic incl hE'_alg V'
        let e : V'.comap incl ≃+* M.val := RingEquiv.ofBijective
          (valSubringRestrict (RingHom.id _) (V'.comap incl) M.val
            fun _ hx ↦ (ValuationSubring.ext_iff.mp hcomap_M _).mp hx)
          ⟨fun a b h ↦ Subtype.ext (congrArg (fun z : M.val ↦ z.1) h),
           fun ⟨y, hy⟩ ↦ ⟨⟨y, mem_of_comap_eq hcomap_M hy⟩, rfl⟩⟩
        have _ : IsLocalHom (valSubringRestrict incl (V'.comap incl) V' fun _ hx ↦ hx) :=
          isLocalHom_comap_map incl V'
        let _ : Algebra (ResidueField (V'.comap incl)) (ResidueField V') :=
          (ResidueField.map (valSubringRestrict incl (V'.comap incl) V' fun _ hx ↦ hx)).toAlgebra
        let _ : Algebra (ResidueField M.val) (ResidueField V') :=
          (ResidueField.map (valSubringRestrict incl M.val V' hmaps)).toAlgebra
        constructor; intro b
        obtain ⟨P, hP0, hPb⟩ := h1.isAlgebraic b
        refine ⟨P.map (ResidueField.mapEquiv e).toRingHom,
          (Polynomial.map_ne_zero_iff (ResidueField.mapEquiv e).injective).mpr hP0, ?_⟩
        rw [Polynomial.aeval_def] at hPb ⊢
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap (ResidueField M.val) (ResidueField V')).comp
            (ResidueField.mapEquiv e).toRingHom =
            algebraMap (ResidueField (V'.comap incl)) (ResidueField V') := by
          refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
          change ResidueField.map _ (ResidueField.mapEquiv e (IsLocalRing.residue _ x)) =
            ResidueField.map _ (IsLocalRing.residue _ x)
          rw [ResidueField.mapEquiv_apply, ResidueField.map_residue, ResidueField.map_residue,
            ResidueField.map_residue]
          rfl
        rw [hcomp]
        exact hPb
      have halg_0V :
          have _ : IsLocalHom (valSubringRestrict (Subfield.inclusion hE₀_le) V₀ V'
              fun _ hx ↦ mem_of_comap_eq hcomap_0 hx) :=
            isLocalHom_restrict_of_comap_eq (Subfield.inclusion hE₀_le) V₀ V' hcomap_0
          let _ : Algebra (ResidueField V₀) (ResidueField V') :=
            (ResidueField.map (valSubringRestrict (Subfield.inclusion hE₀_le) V₀ V'
              fun _ hx ↦ mem_of_comap_eq hcomap_0 hx)).toAlgebra
          Algebra.IsAlgebraic (ResidueField V₀) (ResidueField V') := by
        let f0M : V₀ →+* M.val := valSubringRestrict (Subfield.inclusion M.le_sub) V₀ M.val
          fun _ hx ↦ mem_of_comap_eq M.comap_eq hx
        have _ : IsLocalHom f0M :=
          isLocalHom_restrict_of_comap_eq (Subfield.inclusion M.le_sub) V₀ M.val M.comap_eq
        let fMV : M.val →+* V' := valSubringRestrict incl M.val V' hmaps
        have _ : IsLocalHom fMV := hloc_MV
        let f0V : V₀ →+* V' := valSubringRestrict (Subfield.inclusion hE₀_le) V₀ V'
          fun _ hx ↦ mem_of_comap_eq hcomap_0 hx
        have _ : IsLocalHom f0V :=
          isLocalHom_restrict_of_comap_eq (Subfield.inclusion hE₀_le) V₀ V' hcomap_0
        let _ : Algebra (ResidueField V₀) (ResidueField M.val) := (ResidueField.map f0M).toAlgebra
        let _ : Algebra (ResidueField M.val) (ResidueField V') := (ResidueField.map fMV).toAlgebra
        let _ : Algebra (ResidueField V₀) (ResidueField V') := (ResidueField.map f0V).toAlgebra
        have _ : IsScalarTower (ResidueField V₀) (ResidueField M.val) (ResidueField V') :=
          IsScalarTower.of_algebraMap_eq fun x ↦ by
            change ResidueField.map f0V x = ResidueField.map fMV (ResidueField.map f0M x)
            rw [ResidueField.map_map]; congr 1
        have _ : Algebra.IsAlgebraic (ResidueField V₀) (ResidueField M.val) := M.alg_res
        have _ : Algebra.IsAlgebraic (ResidueField M.val) (ResidueField V') := halg_MV
        exact Algebra.IsAlgebraic.trans (ResidueField V₀) (ResidueField M.val) (ResidueField V')
      obtain ⟨hM'M, _⟩ := hM_max ⟨E', hE₀_le, V', hcomap_0, halg_0V⟩ ⟨hM_le, hcomap_M⟩
      exact ht (hM'M ht_mem)
    · let E'_if : IntermediateField M.sub K := IntermediateField.adjoin M.sub {t}
      let E' : Subfield K := E'_if.toSubfield
      have hM_le : M.sub ≤ E' := fun x hx ↦ E'_if.algebraMap_mem ⟨x, hx⟩
      have ht_mem : t ∈ E' := IntermediateField.mem_adjoin_simple_self M.sub t
      let incl : M.sub →+* E' := Subfield.inclusion hM_le
      let _ : Algebra M.sub E' := incl.toAlgebra
      have htr : Transcendental M.sub (⟨t, ht_mem⟩ : E') := fun ⟨P, hP0, hPt⟩ ↦
        halg_t ⟨P, hP0, by
          have h1 := congrArg E'.subtype hPt
          rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum] at h1
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          convert h1 using 2 with i
          simp only [SubmonoidClass.mk_pow, Subfield.subtype_apply, Subfield.coe_mul]
          rfl⟩
      let evPoly : (M.sub)[X] →ₐ[M.sub] E' := Polynomial.aeval (⟨t, ht_mem⟩ : E')
      have hevPoly_inj : Function.Injective evPoly :=
        (injective_iff_map_eq_zero evPoly).mpr fun P hP ↦ by
          by_contra hP0; exact htr ⟨P, hP0, hP⟩
      let eRatHom : RatFunc M.sub →ₐ[M.sub] E' :=
        IsFractionRing.liftAlgHom (g := evPoly) hevPoly_inj
      let eRatToK : RatFunc M.sub →ₐ[M.sub] K :=
        { toRingHom := E'.subtype.comp eRatHom.toRingHom
          commutes' := fun x ↦ congrArg Subtype.val (eRatHom.commutes x) }
      have heRat_surj : Function.Surjective eRatHom := by
        have ht_in : t ∈ eRatToK.fieldRange := ⟨RatFunc.X, by
          change ((eRatHom (algebraMap _ (RatFunc M.sub) Polynomial.X)) : K) = t
          rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
          exact congrArg Subtype.val (Polynomial.aeval_X (⟨t, ht_mem⟩ : E'))⟩
        have hE'_le : E'_if ≤ eRatToK.fieldRange :=
          IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact ht_in)
        intro y
        obtain ⟨w, hw⟩ := hE'_le y.2
        exact ⟨w, Subtype.ext hw⟩
      let eRat : RatFunc M.sub ≃ₐ[M.sub] E' :=
        AlgEquiv.ofBijective eRatHom ⟨eRatHom.injective, heRat_surj⟩
      let V' : ValuationSubring E' := (compositeValSubringRatFunc M.val).comap eRat.symm.toRingHom
      have hcomap_M : V'.comap incl = M.val := by
        ext x
        change eRat.symm (incl x) ∈ compositeValSubringRatFunc M.val ↔ x ∈ M.val
        have hsym : eRat.symm (incl x) = algebraMap M.sub (RatFunc M.sub) x := by
          apply eRat.injective; rw [AlgEquiv.apply_symm_apply]; exact (eRat.commutes x).symm
        rw [hsym]
        exact ValuationSubring.ext_iff.mp (comap_compositeValSubringRatFunc M.val) x
      have hE₀_le : E₀ ≤ E' := M.le_sub.trans hM_le
      have hcomap_0 : V'.comap (Subfield.inclusion hE₀_le) = V₀ := by
        ext x
        rw [← ValuationSubring.ext_iff.mp M.comap_eq x]
        exact ValuationSubring.ext_iff.mp hcomap_M (Subfield.inclusion M.le_sub x)
      have halg_0V :
          have _ : IsLocalHom (valSubringRestrict (Subfield.inclusion hE₀_le) V₀ V'
              fun _ hx ↦ mem_of_comap_eq hcomap_0 hx) :=
            isLocalHom_restrict_of_comap_eq (Subfield.inclusion hE₀_le) V₀ V' hcomap_0
          let _ : Algebra (ResidueField V₀) (ResidueField V') :=
            (ResidueField.map (valSubringRestrict (Subfield.inclusion hE₀_le) V₀ V'
              fun _ hx ↦ mem_of_comap_eq hcomap_0 hx)).toAlgebra
          Algebra.IsAlgebraic (ResidueField V₀) (ResidueField V') := by
        let f0M : V₀ →+* M.val := valSubringRestrict (Subfield.inclusion M.le_sub) V₀ M.val
          fun _ hx ↦ mem_of_comap_eq M.comap_eq hx
        have _ : IsLocalHom f0M :=
          isLocalHom_restrict_of_comap_eq (Subfield.inclusion M.le_sub) V₀ M.val M.comap_eq
        let fMV : M.val →+* V' := valSubringRestrict incl M.val V'
          fun _ hx ↦ mem_of_comap_eq hcomap_M hx
        have _ : IsLocalHom fMV := isLocalHom_restrict_of_comap_eq incl M.val V' hcomap_M
        let f0V : V₀ →+* V' := valSubringRestrict (Subfield.inclusion hE₀_le) V₀ V'
          fun _ hx ↦ mem_of_comap_eq hcomap_0 hx
        have _ : IsLocalHom f0V :=
          isLocalHom_restrict_of_comap_eq (Subfield.inclusion hE₀_le) V₀ V' hcomap_0
        let _ : Algebra (ResidueField V₀) (ResidueField M.val) := (ResidueField.map f0M).toAlgebra
        let _ : Algebra (ResidueField M.val) (ResidueField V') := (ResidueField.map fMV).toAlgebra
        let _ : Algebra (ResidueField V₀) (ResidueField V') := (ResidueField.map f0V).toAlgebra
        have _ : IsScalarTower (ResidueField V₀) (ResidueField M.val) (ResidueField V') :=
          IsScalarTower.of_algebraMap_eq fun x ↦ by
            change ResidueField.map f0V x = ResidueField.map fMV (ResidueField.map f0M x)
            rw [ResidueField.map_map]; congr 1
        have hsurj_MV : Function.Surjective (ResidueField.map fMV) := by
          intro b
          obtain ⟨⟨y, hy⟩, rfl⟩ := IsLocalRing.residue_surjective b
          have hbij := bijective_residueField_compositeValSubringRatFunc M.val
          obtain ⟨u, hu⟩ := hbij.2 (IsLocalRing.residue (compositeValSubringRatFunc M.val)
            ⟨eRat.symm y, hy⟩)
          obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective u
          refine ⟨IsLocalRing.residue M.val x, ?_⟩
          let eV : compositeValSubringRatFunc M.val ≃+* V' :=
            RingEquiv.ofBijective (valSubringRestrict eRat.toRingHom
              (compositeValSubringRatFunc M.val) V' fun z hz ↦ by
                change eRat.symm (eRat z) ∈ compositeValSubringRatFunc M.val
                rwa [AlgEquiv.symm_apply_apply])
              ⟨fun a b h ↦ Subtype.ext (eRat.injective (congrArg Subtype.val h)),
               fun ⟨w, hw⟩ ↦ ⟨⟨eRat.symm w, hw⟩, Subtype.ext (AlgEquiv.apply_symm_apply eRat w)⟩⟩
          have h1 := congrArg (ResidueField.mapEquiv eV) hu
          simp only [ResidueField.mapEquiv_apply, ResidueField.map_residue] at h1
          rw [ResidueField.map_residue]
          convert h1 using 2
          · apply Subtype.ext; exact (eRat.commutes x.1).symm
          · apply Subtype.ext; exact (AlgEquiv.apply_symm_apply eRat y).symm
        have _ : Algebra.IsAlgebraic (ResidueField M.val) (ResidueField V') := by
          constructor; intro b
          obtain ⟨a, rfl⟩ := hsurj_MV b
          refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, ?_⟩
          simp [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
        have _ : Algebra.IsAlgebraic (ResidueField V₀) (ResidueField M.val) := M.alg_res
        exact Algebra.IsAlgebraic.trans (ResidueField V₀) (ResidueField M.val) (ResidueField V')
      obtain ⟨hM'M, _⟩ := hM_max ⟨E', hE₀_le, V', hcomap_0, halg_0V⟩ ⟨hM_le, hcomap_M⟩
      exact ht (hM'M ht_mem)
  let eTop : M.sub ≃+* K := RingEquiv.ofBijective M.sub.subtype
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, hM_top.symm ▸ trivial⟩, rfl⟩⟩
  let V : ValuationSubring K := M.val.comap eTop.symm.toRingHom
  have hcomap : V.comap E₀.subtype = V₀ := by
    ext x
    change eTop.symm (x : K) ∈ M.val ↔ x ∈ V₀
    rw [← ValuationSubring.ext_iff.mp M.comap_eq x]
    have heq : eTop.symm (x : K) = Subfield.inclusion M.le_sub x := by
      apply eTop.injective; rw [RingEquiv.apply_symm_apply]; rfl
    rw [heq]; rfl
  refine ⟨V, hcomap, fun hcomap' ↦ ?_⟩
  let eV : M.val ≃+* V := RingEquiv.ofBijective
    (valSubringRestrict eTop.toRingHom M.val V fun z hz ↦ by
      change eTop.symm (eTop z) ∈ M.val; rwa [RingEquiv.symm_apply_apply])
    ⟨fun a b h ↦ Subtype.ext (eTop.injective (congrArg (fun z : V ↦ z.1) h)),
     fun ⟨w, hw⟩ ↦ ⟨⟨eTop.symm w, hw⟩, Subtype.ext (RingEquiv.apply_symm_apply eTop w)⟩⟩
  let f0M : V₀ →+* M.val := valSubringRestrict (Subfield.inclusion M.le_sub) V₀ M.val
    fun _ hx ↦ mem_of_comap_eq M.comap_eq hx
  have _ : IsLocalHom f0M :=
    isLocalHom_restrict_of_comap_eq (Subfield.inclusion M.le_sub) V₀ M.val M.comap_eq
  let f0V : V₀ →+* V := valSubringRestrict E₀.subtype V₀ V
    fun _ hx ↦ mem_of_comap_eq hcomap' hx
  have _ : IsLocalHom f0V := isLocalHom_restrict_of_comap_eq E₀.subtype V₀ V hcomap'
  let _ : Algebra (ResidueField V₀) (ResidueField M.val) := (ResidueField.map f0M).toAlgebra
  let _ : Algebra (ResidueField V₀) (ResidueField V) := (ResidueField.map f0V).toAlgebra
  constructor; intro b
  obtain ⟨a, rfl⟩ := (ResidueField.mapEquiv eV).surjective b
  obtain ⟨P, hP0, hPa⟩ := M.alg_res.isAlgebraic a
  refine ⟨P, hP0, ?_⟩
  have hcomp : ResidueField.map f0V =
      (ResidueField.mapEquiv eV).toRingHom.comp (ResidueField.map f0M) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ ?_)
    change ResidueField.map f0V (IsLocalRing.residue V₀ x) =
      ResidueField.mapEquiv eV (ResidueField.map f0M (IsLocalRing.residue V₀ x))
    rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.mapEquiv_apply,
      ResidueField.map_residue]
    rfl
  have hev := congrArg (ResidueField.mapEquiv eV).toRingHom hPa
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, RingHom.algebraMap_toAlgebra,
    ← hcomp] at hev
  exact hev

end ResidueAlgebraicExtension

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
