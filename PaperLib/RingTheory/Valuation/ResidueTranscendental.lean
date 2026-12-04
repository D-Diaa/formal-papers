module

public import PaperLib.RingTheory.Valuation.GaussValuation
public import PaperLib.RingTheory.Valuation.ResidueSubfield
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Residue-Transcendental Valuations in Transcendence Degree One

This module develops residue-transcendental valuation extensions of fields of transcendence degree
one:

- `ValuationSubring.IsResidueTranscendental` and `AddValuation.IsResidueTranscendental`: a
  valuation on a field extension `L / K` satisfying `Algebra.trdeg K L = 1` and
  `Algebra.trdeg κ(B ∩ K) κ(B) = 1`.
- Residue-to-field algebraic independence lifting
  (`ValuationSubring.algebraicIndependent_of_residue_algebraicIndependent`), the residue
  transcendence-degree inequality (`ValuationSubring.trdeg_residueField_le`,
  `AddValuation.trdeg_residueField_le`), and invariance under `K`-algebra isomorphisms, algebraic
  base extensions, and algebraic top extensions.
- Value-group torsion in dimension one
  (`ValuationSubring.exists_pow_valuation_mem_range_of_isResidueTranscendental`,
  `AddValuation.exists_nsmul_eq_algebraMap_of_isResidueTranscendental`), uniqueness of additive
  prolongations with a given valuation subring, and the canonical prolongation bijection
  `AddValuation.residueTranscendentalExtensionsEquiv` for `ℕ`-divisible ordered value groups.
- Characterization of residue-transcendental shifted Gauß valuations
  (`AddValuation.isResidueTranscendental_shiftedGauss_iff`: `∃ e > 0, e • γ ∈ v₀.valueGroup`) and
  a concrete witness separating Gauß and non-Gauß residue-transcendental extensions over
  `RatFunc ℚ`.

## Main declarations

- `ValuationSubring.IsResidueTranscendental`, `AddValuation.IsResidueTranscendental`:
  residue-transcendental extension predicates and `_def` / `_iff` characterizations.
- `ValuationSubring.algebraicIndependent_of_residue_algebraicIndependent`,
  `ValuationSubring.trdeg_residueField_le`, `AddValuation.trdeg_residueField_le`,
  `ValuationSubring.isResidueTranscendental_iff_of_algEquiv`,
  `ValuationSubring.isResidueTranscendental_iff_of_isAlgebraic_base`,
  `ValuationSubring.isResidueTranscendental_comap_iff_of_isAlgebraic_top`: transcendence bound and
  algebraic invariance.
- `ValuationSubring.exists_pow_valuation_mem_range_of_isResidueTranscendental`,
  `AddValuation.exists_nsmul_eq_algebraMap_of_isResidueTranscendental`,
  `AddValuation.eq_of_valuationSubring_eq_of_isResidueTranscendental`,
  `AddValuation.ofResidueTranscendentalExtensionToDivisibleHull`,
  `AddValuation.ofResidueTranscendentalExtension`,
  `AddValuation.residueTranscendentalExtensionsEquiv`: dimension-one value-group torsion and
  canonical prolongation correspondence.
- `AddValuation.isResidueTranscendental_shiftedGauss_iff`,
  `AddValuation.exists_isResidueTranscendental_gauss_and_nonGauss_ratFunc`: shifted Gauß
  residue-transcendence criterion and concrete witness over `ℚ`.
-/

@[expose] public section

open IsLocalRing Polynomial
open scoped Cardinal IntermediateField nonZeroDivisors

/-! ### 1. Residue-Transcendental Predicate and Invariance -/

namespace ValuationSubring

section ResidueTranscendentalDefs

/-- A valuation subring `B` of `L` is *residue-transcendental* over `K` (`[Algebra K L]`) if
`Algebra.trdeg K L = 1` and `Algebra.trdeg κ(B ∩ K) κ(B) = 1`. -/
def IsResidueTranscendental (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) : Prop :=
  Algebra.trdeg K L = 1 ∧
    Algebra.trdeg (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
      (IsLocalRing.ResidueField B) = 1

theorem isResidueTranscendental_def (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) :
    B.IsResidueTranscendental K =
      (Algebra.trdeg K L = 1 ∧
        Algebra.trdeg (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
          (IsLocalRing.ResidueField B) = 1) := by
  rfl

@[simp, grind =]
theorem isResidueTranscendental_iff (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) :
    B.IsResidueTranscendental K ↔
      Algebra.trdeg K L = 1 ∧
        Algebra.trdeg (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
          (IsLocalRing.ResidueField B) = 1 :=
  Iff.rfl

end ResidueTranscendentalDefs

section TranscendenceBoundAndTorsion

private def ringEquivOfValuationSubringEq {R : Type*} [Field R] {V₁ V₂ : ValuationSubring R}
    (h : V₁ = V₂) : V₁ ≃+* V₂ where
  toFun x := ⟨x.1, by rw [← h]; exact x.2⟩
  invFun y := ⟨y.1, by rw [h]; exact y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private lemma trdeg_eq_of_ringEquiv_base {R₁ : Type*} {R₂ : Type*} {L : Type*}
    [Field R₁] [Field R₂] [Field L] [Algebra R₁ L] [Algebra R₂ L] (e : R₁ ≃+* R₂)
    (he : (algebraMap R₂ L).comp e.toRingHom = algebraMap R₁ L) :
    Algebra.trdeg R₁ L = Algebra.trdeg R₂ L := by
  have hiff : ∀ {s : Set L},
      AlgebraicIndependent R₁ ((↑) : s → L) ↔ AlgebraicIndependent R₂ ((↑) : s → L) := fun {s} ↦ by
    simp only [algebraicIndependent_iff]
    constructor
    · intro h p hp
      let p' : MvPolynomial s R₁ := MvPolynomial.map e.symm.toRingHom p
      have hcomp : (algebraMap R₁ L).comp e.symm.toRingHom = algebraMap R₂ L := by
        ext a
        exact ((congrArg (algebraMap R₂ L) (e.apply_symm_apply a)).symm.trans
          (DFunLike.congr_fun he (e.symm a))).symm
      have hp' : MvPolynomial.aeval ((↑) : s → L) p' = 0 := by
        dsimp only [p']
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp, ← MvPolynomial.aeval_def]
        exact hp
      have h0 := h p' hp'
      exact (MvPolynomial.map_injective _ e.symm.injective) (by simpa [p'] using h0)
    · intro h p hp
      let p' : MvPolynomial s R₂ := MvPolynomial.map e.toRingHom p
      have hp' : MvPolynomial.aeval ((↑) : s → L) p' = 0 := by
        dsimp only [p']
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, he, ← MvPolynomial.aeval_def]
        exact hp
      have h0 := h p' hp'
      exact (MvPolynomial.map_injective _ e.injective) (by simpa [p'] using h0)
  obtain ⟨s₁, hs₁⟩ := _root_.exists_isTranscendenceBasis R₁ L
  obtain ⟨s₂, hs₂⟩ := _root_.exists_isTranscendenceBasis R₂ L
  have halg₁ : AlgebraicIndependent R₂ ((↑) : s₁ → L) := hiff.mp hs₁.1
  have halg₂ : AlgebraicIndependent R₁ ((↑) : s₂ → L) := hiff.mpr hs₂.1
  exact le_antisymm (hs₁.cardinalMk_eq_trdeg ▸ halg₁.cardinalMk_le_trdeg)
    (hs₂.cardinalMk_eq_trdeg ▸ halg₂.cardinalMk_le_trdeg)

theorem trdeg_residueField_eq_residueSubfield {K L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) :
    Algebra.trdeg (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
        (IsLocalRing.ResidueField B) =
      Algebra.trdeg ↥(B.residueSubfield (algebraMap K L)) (IsLocalRing.ResidueField B) := by
  refine trdeg_eq_of_ringEquiv_base (B.residueFieldEquivResidueSubfield (algebraMap K L)) ?_
  ext r
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  change (B.residueEmbed (algebraMap K L) (IsLocalRing.residue (B.comap (algebraMap K L)) a) :
      IsLocalRing.ResidueField B) = _
  rw [residueEmbed_residue, IsLocalRing.ResidueField.algebraMap_residue]
  rfl

/-- **Residue-to-field algebraic independence lifting**: if `u : ι → B` has algebraically
independent residues over `κ(B ∩ K)`, then `(fun i ↦ (u i : L))` is algebraically independent
over `K`. -/
theorem algebraicIndependent_of_residue_algebraicIndependent {K L ι : Type*} [Field K] [Field L]
    [Algebra K L] (B : ValuationSubring L) {u : ι → B}
    (hu : AlgebraicIndependent (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
      (fun i ↦ IsLocalRing.residue B (u i))) :
    AlgebraicIndependent K (fun i ↦ (u i : L)) := by
  classical
  let A := B.comap (algebraMap K L)
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := Finset.exists_max_image p.support
    (fun m ↦ B.valuation (algebraMap K L (p.coeff m))) hsupp
  have hc₀ : p.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_mem
  let q : MvPolynomial ι K := MvPolynomial.C (p.coeff m₀)⁻¹ * p
  have hqA : ∀ m : ι →₀ ℕ, q.coeff m ∈ A := by
    intro m
    rw [mem_comap, ← B.valuation_le_one_iff]
    by_cases hm : m ∈ p.support
    · have hle := hm₀_max m hm
      have hc₀_val : B.valuation (algebraMap K L (p.coeff m₀)) ≠ 0 :=
        B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc₀)
      rw [MvPolynomial.coeff_C_mul, _root_.map_mul, _root_.map_mul, map_inv₀]
      calc (B.valuation (algebraMap K L (p.coeff m₀)))⁻¹ *
            B.valuation (algebraMap K L (p.coeff m))
          ≤ (B.valuation (algebraMap K L (p.coeff m₀)))⁻¹ *
              B.valuation (algebraMap K L (p.coeff m₀)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr zero_le)
        _ = 1 := inv_mul_cancel₀ hc₀_val
    · have hm0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [q, hm0]
  let qA : MvPolynomial ι A := ∑ m ∈ q.support, MvPolynomial.monomial m ⟨q.coeff m, hqA m⟩
  let qbar : MvPolynomial ι (IsLocalRing.ResidueField A) :=
    MvPolynomial.map (IsLocalRing.residue A) qA
  have hm₀q : m₀ ∈ q.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc₀]
    exact one_ne_zero
  have hqbar_coeff : qbar.coeff m₀ = 1 := by
    rw [MvPolynomial.coeff_map]
    have hcoeff_qA : qA.coeff m₀ = ⟨q.coeff m₀, hqA m₀⟩ := by
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m _ hne; simp [MvPolynomial.coeff_monomial, hne]
      · intro hnot; exact absurd hm₀q hnot
    rw [hcoeff_qA]
    have h1 : (⟨q.coeff m₀, hqA m₀⟩ : A) = 1 :=
      Subtype.ext (by simp [q, inv_mul_cancel₀ hc₀])
    rw [h1, map_one]
  have hqbar_ne : qbar ≠ 0 := by
    intro h0
    have := congrArg (fun r : MvPolynomial ι (IsLocalRing.ResidueField A) ↦ r.coeff m₀) h0
    rw [hqbar_coeff, AddMonoidAlgebra.coeff_zero] at this
    exact one_ne_zero this
  have hq_eval : MvPolynomial.eval₂ (algebraMap A B) u qA = 0 := by
    apply Subtype.ext
    change B.subtype (MvPolynomial.eval₂ (algebraMap A B) u qA) = 0
    have hsub : B.subtype (MvPolynomial.eval₂ (algebraMap A B) u qA) =
        MvPolynomial.aeval (fun i ↦ (u i : L)) q := by
      have hcomp := MvPolynomial.hom_eval₂ qA (algebraMap A B) B.subtype u
      rw [hcomp]
      have hl : (B.subtype.comp (algebraMap A B)) = (algebraMap K L).comp A.subtype := by
        ext a; rfl
      change MvPolynomial.eval₂ (B.subtype.comp (algebraMap A B)) (fun i ↦ (u i : L)) qA =
        MvPolynomial.eval₂ (algebraMap K L) (fun i ↦ (u i : L)) q
      rw [hl, ← MvPolynomial.eval₂_map]
      congr 1
      ext m
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
      by_cases hm : m ∈ q.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hne; simp [MvPolynomial.coeff_monomial, hne]
        · intro hnot; exact absurd hm hnot
      · rw [Finset.sum_eq_zero]
        · exact (MvPolynomial.notMem_support_iff.mp hm).symm
        · intro k hk
          have hne : k ≠ m := fun hke ↦ hm (hke ▸ hk)
          simp [MvPolynomial.coeff_monomial, hne]
    rw [hsub]
    simp [q, hp]
  have hqbar_eval : MvPolynomial.aeval (fun i ↦ IsLocalRing.residue B (u i)) qbar = 0 := by
    change MvPolynomial.eval₂ (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B))
        (fun i ↦ IsLocalRing.residue B (u i)) (MvPolynomial.map (IsLocalRing.residue A) qA) = 0
    rw [MvPolynomial.eval₂_map]
    have hl : (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)).comp
        (IsLocalRing.residue A) = (IsLocalRing.residue B).comp (algebraMap A B) := by
      ext a; exact IsLocalRing.ResidueField.algebraMap_residue a
    rw [hl, ← MvPolynomial.hom_eval₂ qA (algebraMap A B) (IsLocalRing.residue B) u, hq_eval,
      map_zero]
  exact hqbar_ne (algebraicIndependent_iff.mp hu qbar hqbar_eval)

/-- **Residue transcendence-degree inequality**: `trdeg_{κ(B ∩ K)}(κ(B)) ≤ trdeg_K(L)`. -/
theorem trdeg_residueField_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) :
    Algebra.trdeg (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
        (IsLocalRing.ResidueField B) ≤
      Algebra.trdeg K L := by
  classical
  let A := B.comap (algebraMap K L)
  obtain ⟨s, hs⟩ := _root_.exists_isTranscendenceBasis (IsLocalRing.ResidueField A)
    (IsLocalRing.ResidueField B)
  choose u hu using fun r : s ↦ IsLocalRing.residue_surjective (R := B) r.1
  have halg_res : AlgebraicIndependent (IsLocalRing.ResidueField A)
      (fun r : s ↦ IsLocalRing.residue B (u r)) := by
    have hfun : (fun r : s ↦ IsLocalRing.residue B (u r)) =
        ((↑) : s → IsLocalRing.ResidueField B) :=
      funext hu
    rw [hfun]
    exact hs.1
  have halg_L : AlgebraicIndependent K (fun r : s ↦ ((u r : B) : L)) :=
    B.algebraicIndependent_of_residue_algebraicIndependent halg_res
  rw [← hs.cardinalMk_eq_trdeg]
  exact halg_L.cardinalMk_le_trdeg

private lemma exists_normalized_residue_eval {K L : Type*} [Field K] [Field L] [Algebra K L]
    (B : ValuationSubring L) (u : B) {P : K[X]} (hP : P ≠ 0) :
    ∃ (c : K) (_ : c ≠ 0) (Q : K[X])
      (Qbar : (IsLocalRing.ResidueField (B.comap (algebraMap K L)))[X]) (qval : B),
      Q = Polynomial.C c⁻¹ * P ∧ Qbar ≠ 0 ∧ B.subtype qval = Polynomial.aeval (u : L) Q ∧
      IsLocalRing.residue B qval = Polynomial.aeval (IsLocalRing.residue B u) Qbar ∧
      (IsLocalRing.residue B qval ≠ 0 →
        B.valuation (Polynomial.aeval (u : L) P) = B.valuation (algebraMap K L c)) := by
  classical
  let A := B.comap (algebraMap K L)
  have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := Finset.exists_max_image P.support
    (fun m ↦ B.valuation (algebraMap K L (P.coeff m))) hsupp
  have hc₀ : P.coeff m₀ ≠ 0 := Polynomial.mem_support_iff.mp hm₀_mem
  let Q := Polynomial.C (P.coeff m₀)⁻¹ * P
  have hQ_mem : ∀ m : ℕ, Q.coeff m ∈ A := by
    intro m
    rw [mem_comap, ← B.valuation_le_one_iff]
    by_cases hm : m ∈ P.support
    · have hle := hm₀_max m hm
      have hc₀_val : B.valuation (algebraMap K L (P.coeff m₀)) ≠ 0 :=
        B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc₀)
      rw [Polynomial.coeff_C_mul, _root_.map_mul, _root_.map_mul, map_inv₀]
      calc (B.valuation (algebraMap K L (P.coeff m₀)))⁻¹ *
            B.valuation (algebraMap K L (P.coeff m))
          ≤ (B.valuation (algebraMap K L (P.coeff m₀)))⁻¹ *
              B.valuation (algebraMap K L (P.coeff m₀)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr zero_le)
        _ = 1 := inv_mul_cancel₀ hc₀_val
    · simp [Q, Polynomial.notMem_support_iff.mp hm]
  let QA : A[X] := ∑ m ∈ Q.support, Polynomial.monomial m ⟨Q.coeff m, hQ_mem m⟩
  let Qbar : (IsLocalRing.ResidueField A)[X] := QA.map (IsLocalRing.residue A)
  have hm₀Q : m₀ ∈ Q.support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul, inv_mul_cancel₀ hc₀]
    exact one_ne_zero
  have hQbar_coeff : Qbar.coeff m₀ = 1 := by
    rw [Polynomial.coeff_map]
    change IsLocalRing.residue A (Polynomial.lcoeff A m₀ QA) = 1
    dsimp only [QA]
    rw [_root_.map_sum]
    have hsum : ∑ m ∈ Q.support,
        (Polynomial.monomial m (⟨Q.coeff m, hQ_mem m⟩ : A)).coeff m₀ =
        ⟨Q.coeff m₀, hQ_mem m₀⟩ := by
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hnot; exact absurd hm₀Q hnot
    change IsLocalRing.residue A (∑ m ∈ Q.support,
      (Polynomial.monomial m (⟨Q.coeff m, hQ_mem m⟩ : A)).coeff m₀) = 1
    rw [hsum]
    have h1 : (⟨Q.coeff m₀, hQ_mem m₀⟩ : A) = 1 :=
      Subtype.ext (by simp [Q, inv_mul_cancel₀ hc₀])
    rw [h1, map_one]
  have hQbar_ne : Qbar ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have := congrArg (fun p : (IsLocalRing.ResidueField A)[X] ↦ p.coeff m₀) h0
    rwa [hQbar_coeff, Polynomial.coeff_zero] at this
  have hmap : QA.map A.subtype = Q := by
    ext m
    rw [Polynomial.coeff_map]
    change A.subtype (Polynomial.lcoeff A m QA) = Q.coeff m
    dsimp only [QA]
    rw [_root_.map_sum]
    change A.subtype (∑ i ∈ Q.support, (Polynomial.monomial i ⟨Q.coeff i, hQ_mem i⟩).coeff m) =
      Q.coeff m
    by_cases hm : m ∈ Q.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero, map_zero]
      · exact (Polynomial.notMem_support_iff.mp hm).symm
      · intro j hj
        have hne : j ≠ m := fun hje ↦ hm (hje ▸ hj)
        simp [Polynomial.coeff_monomial, hne]
  have heval_B : B.subtype (QA.eval₂ (algebraMap A B) u) = Polynomial.aeval (u : L) Q := by
    have hhom := Polynomial.hom_eval₂ QA (algebraMap A B) B.subtype u
    change B.subtype (QA.eval₂ (algebraMap A B) u) =
      QA.eval₂ (B.subtype.comp (algebraMap A B)) (B.subtype u) at hhom
    rw [hhom]
    have hl : B.subtype.comp (algebraMap A B) = (algebraMap K L).comp A.subtype := by ext a; rfl
    change QA.eval₂ (B.subtype.comp (algebraMap A B)) (u : L) = _
    rw [hl, ← Polynomial.eval₂_map, hmap]
    rfl
  have heval_res : IsLocalRing.residue B (QA.eval₂ (algebraMap A B) u) =
      Polynomial.aeval (IsLocalRing.residue B u) Qbar := by
    change _ = Qbar.eval₂ (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B))
      (IsLocalRing.residue B u)
    rw [Polynomial.eval₂_map]
    have hl : (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)).comp
        (IsLocalRing.residue A) = (IsLocalRing.residue B).comp (algebraMap A B) := by
      ext a; exact IsLocalRing.ResidueField.algebraMap_residue a
    rw [hl, ← Polynomial.hom_eval₂ QA (algebraMap A B) (IsLocalRing.residue B) u]
  refine ⟨P.coeff m₀, hc₀, Q, Qbar, QA.eval₂ (algebraMap A B) u, rfl, hQbar_ne,
    heval_B, heval_res, fun hres_ne ↦ ?_⟩
  have hunit : IsUnit (QA.eval₂ (algebraMap A B) u) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres_ne
  have hval1 : B.valuation (B.subtype (QA.eval₂ (algebraMap A B) u)) = 1 :=
    (B.valuation_eq_one_iff _).mp hunit
  rw [heval_B, show Q = Polynomial.C (P.coeff m₀)⁻¹ * P from rfl,
    Polynomial.aeval_mul, Polynomial.aeval_C, _root_.map_mul, map_inv₀] at hval1
  have hcval : B.valuation (algebraMap K L (P.coeff m₀)) ≠ 0 :=
    B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc₀)
  exact ((inv_mul_eq_one₀ hcval).mp hval1).symm

private lemma residueField_isAlgebraic_of_isAlgebraic {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (B : ValuationSubring L) :
    Algebra.IsAlgebraic (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
      (IsLocalRing.ResidueField B) := by
  classical
  rw [Algebra.isAlgebraic_def]
  intro r
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective r
  by_cases hu : (u : L) = 0
  · have hu0 : u = 0 := Subtype.ext hu
    rw [hu0, map_zero]
    exact isAlgebraic_zero
  · let P := minpoly K (u : L)
    have hP0 : P ≠ 0 := minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic (u : L)).isIntegral
    obtain ⟨_, _, Q, Qbar, qval, hQ, hQbar_ne, heval_B, heval_res, _⟩ :=
      B.exists_normalized_residue_eval u hP0
    refine ⟨Qbar, hQbar_ne, ?_⟩
    have hq0 : B.subtype qval = 0 := by
      rw [heval_B, hQ, Polynomial.aeval_mul, minpoly.aeval, mul_zero]
    have hval0 : qval = 0 := Subtype.ext hq0
    rw [← heval_res, hval0, map_zero]

private lemma trdeg_eq_one_iff_of_lift_eq.{u, v} {a : Cardinal.{u}} {b : Cardinal.{v}}
    (hl : Cardinal.lift.{v, u} a = Cardinal.lift.{u, v} b) : a = 1 ↔ b = 1 := by
  constructor <;> intro h
  · rw [h, Cardinal.lift_one] at hl
    exact Cardinal.lift_inj.mp (hl.symm.trans Cardinal.lift_one.symm)
  · rw [h, Cardinal.lift_one] at hl
    exact Cardinal.lift_inj.mp (hl.trans Cardinal.lift_one.symm)

theorem isResidueTranscendental_iff_of_algEquiv {K : Type*} {L L' : Type*} [Field K] [Field L]
    [Field L'] [Algebra K L] [Algebra K L'] (e : L ≃ₐ[K] L') {B : ValuationSubring L}
    {B' : ValuationSubring L'} (hB : B'.comap e.toRingHom = B) :
    B.IsResidueTranscendental K ↔ B'.IsResidueTranscendental K := by
  have htr_top : Algebra.trdeg K L = 1 ↔ Algebra.trdeg K L' = 1 :=
    trdeg_eq_one_iff_of_lift_eq e.lift_trdeg_eq
  have hB0 : B.comap (algebraMap K L) = B'.comap (algebraMap K L') := by
    ext x
    rw [mem_comap, mem_comap, ← hB, mem_comap]
    simp
  let eB : B ≃+* B' :=
    { toFun := fun x ↦ ⟨e x.1, (mem_comap (f := e.toRingHom)).mp (by rw [hB]; exact x.2)⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        rw [← hB, mem_comap]
        change e (e.symm y.1) ∈ B'
        rw [e.apply_symm_apply]; exact y.2⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
  let eres : IsLocalRing.ResidueField B ≃+* IsLocalRing.ResidueField B' :=
    IsLocalRing.ResidueField.mapEquiv eB
  let e0 : IsLocalRing.ResidueField (B.comap (algebraMap K L)) ≃+*
      IsLocalRing.ResidueField (B'.comap (algebraMap K L')) :=
    IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hB0)
  have hcomm : (algebraMap (IsLocalRing.ResidueField (B'.comap (algebraMap K L')))
      (IsLocalRing.ResidueField B')).comp e0.toRingHom =
      eres.toRingHom.comp (algebraMap (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
        (IsLocalRing.ResidueField B)) := by
    ext r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    dsimp only [e0, eres]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      IsLocalRing.ResidueField.algebraMap_residue]
    apply congrArg (IsLocalRing.residue B')
    apply Subtype.ext
    change algebraMap K L' a.1 = e (algebraMap K L a.1)
    exact (e.commutes a.1).symm
  let _ : Algebra (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
      (IsLocalRing.ResidueField B') :=
    ((algebraMap (IsLocalRing.ResidueField (B'.comap (algebraMap K L')))
      (IsLocalRing.ResidueField B')).comp e0.toRingHom).toAlgebra
  have htr_res₁ : Algebra.trdeg (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
      (IsLocalRing.ResidueField B) = 1 ↔
      Algebra.trdeg (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
        (IsLocalRing.ResidueField B') = 1 := by
    let φ : IsLocalRing.ResidueField B ≃ₐ[IsLocalRing.ResidueField (B.comap (algebraMap K L))]
        IsLocalRing.ResidueField B' :=
      AlgEquiv.ofRingEquiv (f := eres) fun r ↦ (DFunLike.congr_fun hcomm r).symm
    exact trdeg_eq_one_iff_of_lift_eq φ.lift_trdeg_eq
  have htr_res₂ : Algebra.trdeg (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
      (IsLocalRing.ResidueField B') =
      Algebra.trdeg (IsLocalRing.ResidueField (B'.comap (algebraMap K L')))
        (IsLocalRing.ResidueField B') :=
    trdeg_eq_of_ringEquiv_base e0 rfl
  simp only [isResidueTranscendental_iff, htr_top, htr_res₁, htr_res₂]

theorem isResidueTranscendental_iff_of_isAlgebraic_base {K k₁ L : Type*} [Field K] [Field k₁]
    [Field L] [Algebra K k₁] [Algebra k₁ L] [Algebra K L] [IsScalarTower K k₁ L]
    [Algebra.IsAlgebraic K k₁] (B : ValuationSubring L) :
    B.IsResidueTranscendental k₁ ↔ B.IsResidueTranscendental K := by
  have htr_top : Algebra.trdeg k₁ L = Algebra.trdeg K L :=
    TauCeti.trdeg_eq_of_isAlgebraic_base (R := K) (S := k₁) (A := L)
  let B₁ := B.comap (algebraMap k₁ L)
  let A := B.comap (algebraMap K L)
  have hAB₁ : B₁.comap (algebraMap K k₁) = A := by
    ext x; simp [B₁, A, IsScalarTower.algebraMap_apply K k₁ L]
  let eA : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField (B₁.comap (algebraMap K k₁)) :=
    IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hAB₁.symm)
  let _ : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B₁) :=
    ((algebraMap (IsLocalRing.ResidueField (B₁.comap (algebraMap K k₁)))
      (IsLocalRing.ResidueField B₁)).comp eA.toRingHom).toAlgebra
  have halg_res : Algebra.IsAlgebraic (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField B₁) := by
    have h := residueField_isAlgebraic_of_isAlgebraic (K := K) (L := k₁) B₁
    have hcomp : (algebraMap (IsLocalRing.ResidueField (B₁.comap (algebraMap K k₁)))
        (IsLocalRing.ResidueField B₁)).comp eA.toRingHom =
        algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B₁) := rfl
    rw [Algebra.isAlgebraic_def]
    intro y
    obtain ⟨p, hp0, hpy⟩ := (Algebra.isAlgebraic_def.mp h) y
    refine ⟨p.map eA.symm.toRingHom, ?_, ?_⟩
    · intro h0
      apply hp0
      have := congrArg (Polynomial.map eA.toRingHom) h0
      simpa [Polynomial.map_map, RingHom.comp_id] using this
    · change (p.map eA.symm.toRingHom).eval₂
        (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B₁)) y = 0
      rw [Polynomial.eval₂_map, hcomp.symm, RingHom.comp_assoc]
      have hid : eA.toRingHom.comp eA.symm.toRingHom = RingHom.id _ := by ext; simp
      rw [hid, RingHom.comp_id]
      exact hpy
  have htr_res : Algebra.trdeg (IsLocalRing.ResidueField B₁) (IsLocalRing.ResidueField B) =
      Algebra.trdeg (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) := by
    have hB_tower : IsScalarTower (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B₁)
        (IsLocalRing.ResidueField B) := by
      refine .of_algebraMap_eq fun r ↦ ?_
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      change IsLocalRing.residue B ⟨algebraMap K L a.1, _⟩ =
        IsLocalRing.residue B ⟨algebraMap k₁ L (algebraMap K k₁ a.1), _⟩
      simp [IsScalarTower.algebraMap_apply K k₁ L]
    exact TauCeti.trdeg_eq_of_isAlgebraic_base (R := IsLocalRing.ResidueField A)
      (S := IsLocalRing.ResidueField B₁) (A := IsLocalRing.ResidueField B)
  dsimp only [B₁, A] at htr_res
  simp only [isResidueTranscendental_iff, htr_top, htr_res]

theorem isResidueTranscendental_comap_iff_of_isAlgebraic_top {K F L : Type*} [Field K] [Field F]
    [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [Algebra.IsAlgebraic F L] (B : ValuationSubring L) :
    (B.comap (algebraMap F L)).IsResidueTranscendental K ↔ B.IsResidueTranscendental K := by
  let B₀ := B.comap (algebraMap F L)
  have htr_top : Algebra.trdeg K F = 1 ↔ Algebra.trdeg K L = 1 := by
    have h := _root_.lift_trdeg_add_eq K F L
    have hFL : Algebra.trdeg F L = 0 := _root_.trdeg_eq_zero_iff.mpr ‹_›
    rw [hFL, Cardinal.lift_zero, add_zero] at h
    exact trdeg_eq_one_iff_of_lift_eq h
  have hAB₀ : B₀.comap (algebraMap K F) = B.comap (algebraMap K L) := by
    ext x; simp [B₀, IsScalarTower.algebraMap_apply K F L]
  let e0 : IsLocalRing.ResidueField (B₀.comap (algebraMap K F)) ≃+*
      IsLocalRing.ResidueField (B.comap (algebraMap K L)) :=
    IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hAB₀)
  have halg_top : Algebra.IsAlgebraic (IsLocalRing.ResidueField B₀)
      (IsLocalRing.ResidueField B) :=
    residueField_isAlgebraic_of_isAlgebraic (K := F) (L := L) B
  let _ : Algebra (IsLocalRing.ResidueField (B₀.comap (algebraMap K F)))
      (IsLocalRing.ResidueField B) :=
    ((algebraMap (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
      (IsLocalRing.ResidueField B)).comp e0.toRingHom).toAlgebra
  have hB_tower : IsScalarTower (IsLocalRing.ResidueField (B₀.comap (algebraMap K F)))
      (IsLocalRing.ResidueField B₀) (IsLocalRing.ResidueField B) := by
    refine .of_algebraMap_eq fun r ↦ ?_
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    change IsLocalRing.residue B ⟨algebraMap K L a.1, _⟩ =
      IsLocalRing.residue B ⟨algebraMap F L (algebraMap K F a.1), _⟩
    simp [IsScalarTower.algebraMap_apply K F L]
  have htr_res₁ : Algebra.trdeg (IsLocalRing.ResidueField (B₀.comap (algebraMap K F)))
      (IsLocalRing.ResidueField B₀) = 1 ↔
      Algebra.trdeg (IsLocalRing.ResidueField (B₀.comap (algebraMap K F)))
        (IsLocalRing.ResidueField B) = 1 := by
    have h := _root_.lift_trdeg_add_eq (IsLocalRing.ResidueField (B₀.comap (algebraMap K F)))
      (IsLocalRing.ResidueField B₀) (IsLocalRing.ResidueField B)
    have htop0 : Algebra.trdeg (IsLocalRing.ResidueField B₀) (IsLocalRing.ResidueField B) = 0 :=
      _root_.trdeg_eq_zero_iff.mpr halg_top
    rw [htop0, Cardinal.lift_zero, add_zero] at h
    exact trdeg_eq_one_iff_of_lift_eq h
  have htr_res₂ : Algebra.trdeg (IsLocalRing.ResidueField (B₀.comap (algebraMap K F)))
      (IsLocalRing.ResidueField B) =
      Algebra.trdeg (IsLocalRing.ResidueField (B.comap (algebraMap K L)))
        (IsLocalRing.ResidueField B) :=
    trdeg_eq_of_ringEquiv_base e0 rfl
  dsimp only [B₀] at htr_res₁ htr_res₂
  simp only [isResidueTranscendental_iff, htr_top, htr_res₁, htr_res₂]

/-- **Value-group torsion in dimension one**: if `(L / K, B)` is residue-transcendental, then for
every `x : Lˣ`, some positive power `(B.valuation (x : L)) ^ n` belongs to the image of
`B.valuation ∘ algebraMap K L` on `Kˣ`. -/
theorem exists_pow_valuation_mem_range_of_isResidueTranscendental {K L : Type*} [Field K]
    [Field L] [Algebra K L] {B : ValuationSubring L} (hres : B.IsResidueTranscendental K)
    (x : Lˣ) :
    ∃ (n : ℕ) (a : Kˣ), 0 < n ∧
      (B.valuation (x : L)) ^ n = B.valuation (algebraMap K L (a : K)) := by
  classical
  let A := B.comap (algebraMap K L)
  obtain ⟨htr_L, htr_res⟩ := hres
  obtain ⟨s, hs⟩ := _root_.exists_isTranscendenceBasis (IsLocalRing.ResidueField A)
    (IsLocalRing.ResidueField B)
  have hcard : #s = 1 := hs.cardinalMk_eq_trdeg.trans htr_res
  obtain ⟨⟨r, hr⟩⟩ := Cardinal.mk_ne_zero_iff.mp (hcard.symm ▸ one_ne_zero)
  have hr_trans : Transcendental (IsLocalRing.ResidueField A) r :=
    hs.1.transcendental ⟨r, hr⟩
  obtain ⟨u, hu_res⟩ := IsLocalRing.residue_surjective (R := B) r
  have halg_res : AlgebraicIndependent (IsLocalRing.ResidueField A)
      (fun _ : Unit ↦ IsLocalRing.residue B u) := by
    rw [algebraicIndependent_unique_type_iff, hu_res]
    exact hr_trans
  have hu_trans : Transcendental K (u : L) :=
    algebraicIndependent_unique_type_iff.mp
      (B.algebraicIndependent_of_residue_algebraicIndependent halg_res)
  have htr_Ku : Algebra.trdeg K K⟮(u : L)⟯ = 1 := hu_trans.trdeg_adjoin_eq_one
  have halg_over : Algebra.IsAlgebraic K⟮(u : L)⟯ L := by
    have htower := _root_.trdeg_add_eq K K⟮(u : L)⟯ (A := L)
    rw [htr_Ku, htr_L] at htower
    have hzero : Algebra.trdeg K⟮(u : L)⟯ L = 0 := by
      rcases Cardinal.add_eq_left_iff.mp htower with h | h
      · exact False.elim (Cardinal.one_lt_aleph0.2 ((le_max_left _ _).trans h))
      · exact h
    exact _root_.trdeg_eq_zero_iff.mp hzero
  let _ := halg_over
  obtain ⟨g, hg0, hgx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K⟮(u : L)⟯) (x : L))
  let eU : RatFunc K ≃ₐ[K] K⟮(u : L)⟯ := RatFunc.algEquivOfTranscendental (u : L) hu_trans
  let g' : (RatFunc K)[X] := g.map eU.symm.toRingHom
  have hg'0 : g' ≠ 0 := by
    intro h0
    apply hg0
    have := congrArg (Polynomial.map eU.toRingHom) h0
    simpa [g', Polynomial.map_map, RingHom.comp_id] using this
  let P : ℕ → K[X] := fun j ↦
    (∏ i ∈ g'.support.erase j, (g'.coeff i).denom) * (g'.coeff j).num
  have hP_eval : ∑ j ∈ g'.support, Polynomial.aeval (u : L) (P j) * (x : L) ^ j = 0 := by
    let D : K[X] := ∏ i ∈ g'.support, (g'.coeff i).denom
    have hD_eval : ∀ j ∈ g'.support,
        eU (algebraMap K[X] (RatFunc K) D) * g.coeff j =
          eU (algebraMap K[X] (RatFunc K) (P j)) := fun j hj ↦ by
      have hg_coeff : g.coeff j = eU (g'.coeff j) := by
        dsimp only [g']
        rw [Polynomial.coeff_map]
        exact (eU.apply_symm_apply _).symm
      rw [hg_coeff, ← map_mul]
      apply congrArg eU
      have hD_eq : D = (∏ i ∈ g'.support.erase j, (g'.coeff i).denom) * (g'.coeff j).denom := by
        rw [mul_comm]
        exact (Finset.mul_prod_erase g'.support (fun i ↦ (g'.coeff i).denom) hj).symm
      have hden0 : algebraMap K[X] (RatFunc K) (g'.coeff j).denom ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (RatFunc.denom_ne_zero _))
      have hnd : algebraMap K[X] (RatFunc K) (g'.coeff j).denom * g'.coeff j =
          algebraMap K[X] (RatFunc K) (g'.coeff j).num := by
        conv_lhs =>
          rhs
          rw [← RatFunc.num_div_denom (g'.coeff j)]
        exact mul_div_cancel₀ _ hden0
      rw [hD_eq, map_mul, mul_assoc, hnd, ← map_mul]
    have hsum0 : ∑ j ∈ g'.support, (eU (algebraMap K[X] (RatFunc K) D) : L) *
        (g.coeff j : L) * (x : L) ^ j = 0 := by
      have hgx' : ∑ j ∈ g.support, (g.coeff j : L) * (x : L) ^ j = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hgx
      have hsupp_eq : g'.support = g.support := by
        ext j; simp [g', Polynomial.coeff_map]
      rw [hsupp_eq]
      calc ∑ j ∈ g.support, (eU (algebraMap K[X] (RatFunc K) D) : L) *
              (g.coeff j : L) * (x : L) ^ j
          = (eU (algebraMap K[X] (RatFunc K) D) : L) *
              ∑ j ∈ g.support, (g.coeff j : L) * (x : L) ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hgx', mul_zero]
    rw [← hsum0]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 := congrArg (fun z : K⟮(u : L)⟯ ↦ (z : L)) (hD_eval j hj)
    have heu : (eU (algebraMap K[X] (RatFunc K) (P j)) : L) = Polynomial.aeval (u : L) (P j) := by
      have h2 : eU (algebraMap K[X] (RatFunc K) (P j)) =
          Polynomial.aeval (IntermediateField.AdjoinSimple.gen K (u : L)) (P j) := by
        simp [eU]
      rw [h2]
      exact (Polynomial.aeval_algHom_apply K⟮(u : L)⟯.val
        (IntermediateField.AdjoinSimple.gen K (u : L)) (P j)).symm
    rw [← heu, ← h1]
    simp [mul_assoc]
  by_contra hnot
  push Not at hnot
  have hP_val : ∀ j ∈ g'.support, ∃ c : K, c ≠ 0 ∧
      B.valuation (Polynomial.aeval (u : L) (P j)) = B.valuation (algebraMap K L c) := by
    intro j hj
    have hcoeff0 : g'.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hPj0 : P j ≠ 0 := mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero _)
      (RatFunc.num_ne_zero hcoeff0)
    obtain ⟨c, hc, _, Qbar, qval, _, hQbar_ne, _, heval_res, hunit_val⟩ :=
      B.exists_normalized_residue_eval u hPj0
    refine ⟨c, hc, hunit_val ?_⟩
    rw [heval_res, hu_res]
    exact fun h0 ↦ hr_trans ⟨Qbar, hQbar_ne, h0⟩
  choose c hc0 hcval using fun j : {j // j ∈ g'.support} ↦ hP_val j.1 j.2
  have hinj : ∀ j₁ ∈ g'.support, ∀ j₂ ∈ g'.support, j₁ ≠ j₂ →
      B.valuation (Polynomial.aeval (u : L) (P j₁) * (x : L) ^ j₁) ≠
        B.valuation (Polynomial.aeval (u : L) (P j₂) * (x : L) ^ j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne heq
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      hcval ⟨j₁, hj₁⟩, hcval ⟨j₂, hj₂⟩] at heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hpow : (B.valuation (x : L)) ^ (j₂ - j₁) =
          B.valuation (algebraMap K L ((c ⟨j₁, hj₁⟩) * (c ⟨j₂, hj₂⟩)⁻¹)) := by
        have hx1 : (B.valuation (x : L)) ^ j₁ ≠ 0 :=
          pow_ne_zero _ (B.valuation.ne_zero_iff.mpr x.ne_zero)
        have hc2 : B.valuation (algebraMap K L (c ⟨j₂, hj₂⟩)) ≠ 0 :=
          B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr
            (hc0 ⟨j₂, hj₂⟩))
        simp only [_root_.map_mul, map_inv₀]
        have hpow_add : (B.valuation (x : L)) ^ j₁ * (B.valuation (x : L)) ^ (j₂ - j₁) =
            (B.valuation (x : L)) ^ j₂ := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        have hmul_c : (B.valuation (x : L)) ^ (j₂ - j₁) *
            B.valuation (algebraMap K L (c ⟨j₂, hj₂⟩)) =
            B.valuation (algebraMap K L (c ⟨j₁, hj₁⟩)) := by
          apply mul_left_cancel₀ hx1
          calc (B.valuation (x : L)) ^ j₁ * ((B.valuation (x : L)) ^ (j₂ - j₁) *
                  B.valuation (algebraMap K L (c ⟨j₂, hj₂⟩)))
              = B.valuation (algebraMap K L (c ⟨j₂, hj₂⟩)) *
                  ((B.valuation (x : L)) ^ j₁ * (B.valuation (x : L)) ^ (j₂ - j₁)) := by ac_rfl
            _ = B.valuation (algebraMap K L (c ⟨j₁, hj₁⟩)) * (B.valuation (x : L)) ^ j₁ := by
                rw [hpow_add]; exact heq.symm
            _ = (B.valuation (x : L)) ^ j₁ * B.valuation (algebraMap K L (c ⟨j₁, hj₁⟩)) := by
                ac_rfl
        rw [← hmul_c, mul_assoc, mul_inv_cancel₀ hc2, mul_one]
      exact hnot (j₂ - j₁) (Units.mk0 _ (mul_ne_zero (hc0 ⟨j₁, hj₁⟩)
        (inv_ne_zero (hc0 ⟨j₂, hj₂⟩)))) (Nat.sub_pos_of_lt hlt) hpow
    · exact hne rfl
    · have hpow : (B.valuation (x : L)) ^ (j₁ - j₂) =
          B.valuation (algebraMap K L ((c ⟨j₂, hj₂⟩) * (c ⟨j₁, hj₁⟩)⁻¹)) := by
        have hx2 : (B.valuation (x : L)) ^ j₂ ≠ 0 :=
          pow_ne_zero _ (B.valuation.ne_zero_iff.mpr x.ne_zero)
        have hc1 : B.valuation (algebraMap K L (c ⟨j₁, hj₁⟩)) ≠ 0 :=
          B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr
            (hc0 ⟨j₁, hj₁⟩))
        simp only [_root_.map_mul, map_inv₀]
        have hpow_add : (B.valuation (x : L)) ^ j₂ * (B.valuation (x : L)) ^ (j₁ - j₂) =
            (B.valuation (x : L)) ^ j₁ := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        have hmul_c : (B.valuation (x : L)) ^ (j₁ - j₂) *
            B.valuation (algebraMap K L (c ⟨j₁, hj₁⟩)) =
            B.valuation (algebraMap K L (c ⟨j₂, hj₂⟩)) := by
          apply mul_left_cancel₀ hx2
          calc (B.valuation (x : L)) ^ j₂ * ((B.valuation (x : L)) ^ (j₁ - j₂) *
                  B.valuation (algebraMap K L (c ⟨j₁, hj₁⟩)))
              = B.valuation (algebraMap K L (c ⟨j₁, hj₁⟩)) *
                  ((B.valuation (x : L)) ^ j₂ * (B.valuation (x : L)) ^ (j₁ - j₂)) := by ac_rfl
            _ = B.valuation (algebraMap K L (c ⟨j₂, hj₂⟩)) * (B.valuation (x : L)) ^ j₂ := by
                rw [hpow_add]; exact heq
            _ = (B.valuation (x : L)) ^ j₂ * B.valuation (algebraMap K L (c ⟨j₂, hj₂⟩)) := by
                ac_rfl
        rw [← hmul_c, mul_assoc, mul_inv_cancel₀ hc1, mul_one]
      exact hnot (j₁ - j₂) (Units.mk0 _ (mul_ne_zero (hc0 ⟨j₂, hj₂⟩)
        (inv_ne_zero (hc0 ⟨j₁, hj₁⟩)))) (Nat.sub_pos_of_lt hgt) hpow
  have hsupp_g' : g'.support.Nonempty := Polynomial.support_nonempty.mpr hg'0
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image g'.support
    (fun j ↦ B.valuation (Polynomial.aeval (u : L) (P j) * (x : L) ^ j)) hsupp_g'
  have hvB_lt : ∀ j ∈ g'.support \ {j₀},
      B.valuation (Polynomial.aeval (u : L) (P j) * (x : L) ^ j) <
        B.valuation (Polynomial.aeval (u : L) (P j₀) * (x : L) ^ j₀) := fun j hj ↦
    lt_of_le_of_ne (hj₀_max j (Finset.mem_sdiff.mp hj).1)
      ((hinj j₀ hj₀_mem j (Finset.mem_sdiff.mp hj).1
        (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2).symm).symm)
  have hsum_vB := B.valuation.map_sum_eq_of_lt hj₀_mem hvB_lt
  rw [hP_eval, map_zero] at hsum_vB
  have hj₀_ne : Polynomial.aeval (u : L) (P j₀) * (x : L) ^ j₀ ≠ 0 := by
    apply mul_ne_zero
    · intro h0
      have heq := hcval ⟨j₀, hj₀_mem⟩
      rw [h0, map_zero] at heq
      exact B.valuation.ne_zero_iff.mpr
        ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (hc0 ⟨j₀, hj₀_mem⟩)) heq.symm
    · exact pow_ne_zero _ x.ne_zero
  exact B.valuation.ne_zero_iff.mpr hj₀_ne hsum_vB.symm

end TranscendenceBoundAndTorsion

end ValuationSubring

/-! ### 2. Additive Valuations, Divisible-Hull Prolongation, and Shifted Gauß Criterion -/

namespace AddValuation

section TorsionAndProlongations

/-- An additive valuation `v : AddValuation L (WithTop Γ)` is *residue-transcendental* over `K`
if its valuation subring is residue-transcendental over `K`. -/
def IsResidueTranscendental (K : Type*) {L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation L (WithTop Γ)) : Prop :=
  v.valuationSubring.IsResidueTranscendental K

theorem isResidueTranscendental_def (K : Type*) {L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation L (WithTop Γ)) :
    v.IsResidueTranscendental K = v.valuationSubring.IsResidueTranscendental K := by rfl

@[simp, grind =]
theorem isResidueTranscendental_iff (K : Type*) {L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation L (WithTop Γ)) :
    v.IsResidueTranscendental K ↔
      Algebra.trdeg K L = 1 ∧
        Algebra.trdeg
          (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap K L)))
          v.ResidueField = 1 :=
  Iff.rfl

variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem isResidueTranscendental_iff_of_algEquiv {L' : Type*} [Field L'] [Algebra K L']
    (e : L ≃ₐ[K] L') {v : AddValuation L (WithTop Γ)} {v' : AddValuation L' (WithTop Γ)}
    (hv : v'.comap e.toRingHom = v) :
    v.IsResidueTranscendental K ↔ v'.IsResidueTranscendental K :=
  ValuationSubring.isResidueTranscendental_iff_of_algEquiv e (by
    rw [← valuationSubring_comap, hv])

theorem isResidueTranscendental_iff_of_isAlgebraic_base {k₁ : Type*} [Field k₁] [Algebra K k₁]
    [Algebra k₁ L] [IsScalarTower K k₁ L] [Algebra.IsAlgebraic K k₁]
    (v : AddValuation L (WithTop Γ)) :
    v.IsResidueTranscendental k₁ ↔ v.IsResidueTranscendental K :=
  ValuationSubring.isResidueTranscendental_iff_of_isAlgebraic_base v.valuationSubring

theorem isResidueTranscendental_comap_iff_of_isAlgebraic_top {F : Type*} [Field F] [Algebra K F]
    [Algebra F L] [IsScalarTower K F L] [Algebra.IsAlgebraic F L]
    (v : AddValuation L (WithTop Γ)) :
    (v.comap (algebraMap F L)).IsResidueTranscendental K ↔ v.IsResidueTranscendental K := by
  rw [isResidueTranscendental_def, valuationSubring_comap]
  exact ValuationSubring.isResidueTranscendental_comap_iff_of_isAlgebraic_top
    (K := K) (F := F) (L := L) v.valuationSubring

theorem trdeg_residueField_le (v : AddValuation L (WithTop Γ)) :
    Algebra.trdeg (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap K L)))
        v.ResidueField ≤
      Algebra.trdeg K L :=
  v.valuationSubring.trdeg_residueField_le

/-- **Additive value-group torsion in dimension one**: for a residue-transcendental additive
valuation `v : AddValuation L (WithTop Γ)` over `K` and any `x : Lˣ`, some positive multiple
`n • v x` equals `v (algebraMap K L a)`. -/
theorem exists_nsmul_eq_algebraMap_of_isResidueTranscendental
    {v : AddValuation L (WithTop Γ)} (hres : v.IsResidueTranscendental K) (x : Lˣ) :
    ∃ (n : ℕ) (a : Kˣ), 0 < n ∧ n • v (x : L) = v (algebraMap K L (a : K)) := by
  obtain ⟨n, a, hn, hpow⟩ :=
    ValuationSubring.exists_pow_valuation_mem_range_of_isResidueTranscendental hres x
  have heq_sub : v.toValuation.valuationSubring = v.valuationSubring :=
    v.valuationSubring_toValuation
  have hequiv : v.toValuation.IsEquiv v.valuationSubring.valuation :=
    heq_sub ▸ Valuation.isEquiv_valuation_valuationSubring v.toValuation
  have h1 : v.valuationSubring.valuation ((x : L) ^ n) =
      v.valuationSubring.valuation (algebraMap K L (a : K)) := by
    simpa [Valuation.map_pow] using hpow
  have h2 : v.toValuation ((x : L) ^ n) = v.toValuation (algebraMap K L (a : K)) :=
    hequiv.eq_iff.mpr h1
  have hv_pow : v ((x : L) ^ n) = v (algebraMap K L (a : K)) :=
    OrderDual.toDual.injective (Multiplicative.ofAdd.injective h2)
  exact ⟨n, a, hn, by simpa [v.map_pow] using hv_pow⟩

theorem eq_of_valuationSubring_eq_of_isResidueTranscendental
    {w₁ w₂ : AddValuation L (WithTop Γ)} (hres : w₁.IsResidueTranscendental K)
    (hcomap : w₁.comap (algebraMap K L) = w₂.comap (algebraMap K L))
    (hsub : w₁.valuationSubring = w₂.valuationSubring) : w₁ = w₂ := by
  have hequiv : w₁.IsEquiv w₂ := (isEquiv_iff_valuationSubring w₁ w₂).mpr hsub
  ext x; by_cases hx : x = 0; · simp [hx]
  obtain ⟨n, a, hn, hmul⟩ :=
    exists_nsmul_eq_algebraMap_of_isResidueTranscendental hres (Units.mk0 x hx)
  have hpow₁ : w₁ (x ^ n) = w₁ (algebraMap K L (a : K)) := by simpa [w₁.map_pow] using hmul
  have hpow₂ : w₂ (x ^ n) = w₂ (algebraMap K L (a : K)) := hequiv.val_eq.mp hpow₁
  have hnsmul : n • w₁ x = n • w₂ x := by
    rw [← w₁.map_pow, ← w₂.map_pow, hpow₁, hpow₂]
    exact DFunLike.congr_fun hcomap (a : K)
  obtain ⟨γ₁, hγ₁⟩ := WithTop.ne_top_iff_exists.mp (w₁.ne_top_iff.mpr hx)
  obtain ⟨γ₂, hγ₂⟩ := WithTop.ne_top_iff_exists.mp (w₂.ne_top_iff.mpr hx)
  rw [← hγ₁, ← hγ₂] at hnsmul ⊢
  exact congrArg WithTop.some <| nsmul_right_injective hn.ne' <|
    WithTop.coe_inj.mp (by simpa only [← WithTop.coe_nsmul] using hnsmul)

section DivisibleProlongation

private theorem comap_val_le_iff {v₀ : AddValuation K (WithTop Γ)} {B : ValuationSubring L}
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) {a b : K} :
    B.valuation (algebraMap K L a) ≤ B.valuation (algebraMap K L b) ↔ v₀ b ≤ v₀ a := by
  by_cases hb : b = 0; · subst hb; simp [map_eq_zero_iff _ (algebraMap K L).injective]
  have hbv : B.valuation (algebraMap K L b) ≠ 0 :=
    B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hb)
  have h1 : B.valuation (algebraMap K L a) ≤ B.valuation (algebraMap K L b) ↔
      a / b ∈ v₀.valuationSubring := by
    rw [← hB, ValuationSubring.mem_comap, ← B.valuation_le_one_iff, _root_.map_div₀,
      _root_.map_div₀, div_le_one₀ (zero_lt_iff.mpr hbv)]
  rw [h1, mem_valuationSubring_iff, v₀.map_div]
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp (v₀.ne_top_iff.mpr hb)
  cases ha : v₀ a using WithTop.recTopCoe with
  | top => rw [← hβ]; simp [le_top]
  | coe α =>
    rw [← hβ, ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero,
      WithTop.coe_le_coe, WithTop.coe_le_coe, sub_nonneg]

private theorem comap_val_eq_iff {v₀ : AddValuation K (WithTop Γ)} {B : ValuationSubring L}
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) {a b : K} :
    B.valuation (algebraMap K L a) = B.valuation (algebraMap K L b) ↔ v₀ a = v₀ b := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_val_le_iff hB, comap_val_le_iff hB, and_comm]

private noncomputable def untopUnit (v₀ : AddValuation K (WithTop Γ)) (a : Kˣ) : Γ :=
  (v₀ (a : K)).untop (v₀.ne_top_iff.mpr a.ne_zero)

private theorem coe_untopUnit (v₀ : AddValuation K (WithTop Γ)) (a : Kˣ) :
    ((untopUnit v₀ a : Γ) : WithTop Γ) = v₀ (a : K) := WithTop.coe_untop _ _

private theorem untopUnit_pow (v₀ : AddValuation K (WithTop Γ)) (a : Kˣ) (n : ℕ) :
    untopUnit v₀ (a ^ n) = n • untopUnit v₀ a := WithTop.coe_injective <| by
  rw [coe_untopUnit, Units.val_pow_eq_pow_val, v₀.map_pow, WithTop.coe_nsmul, coe_untopUnit]

private theorem untopUnit_mul (v₀ : AddValuation K (WithTop Γ)) (a b : Kˣ) :
    untopUnit v₀ (a * b) = untopUnit v₀ a + untopUnit v₀ b := WithTop.coe_injective <| by
  rw [coe_untopUnit, Units.val_mul, v₀.map_mul, WithTop.coe_add, coe_untopUnit, coe_untopUnit]

private theorem untopUnit_one (v₀ : AddValuation K (WithTop Γ)) : untopUnit v₀ 1 = 0 :=
  WithTop.coe_injective <| by rw [coe_untopUnit, Units.val_one, v₀.map_one, WithTop.coe_zero]

private noncomputable def resHullFun (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K) (x : L) : WithTop (DivisibleHull Γ) := by
  classical
  exact if hx : x = 0 then ⊤ else
    let h := B.exists_pow_valuation_mem_range_of_isResidueTranscendental hres (Units.mk0 x hx)
    (DivisibleHull.mk (untopUnit v₀ h.choose_spec.choose)
      (⟨h.choose, h.choose_spec.choose_spec.1⟩ : ℕ+) : WithTop (DivisibleHull Γ))

private theorem resHullFun_zero (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K) : resHullFun v₀ B hres 0 = ⊤ := by
  simp [resHullFun]

private theorem resHullFun_eq_mk {v₀ : AddValuation K (WithTop Γ)} {B : ValuationSubring L}
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring)
    {x : L} (hx : x ≠ 0) {n : ℕ+} {a : Kˣ}
    (hpow : (B.valuation x) ^ n.val = B.valuation (algebraMap K L (a : K))) :
    resHullFun v₀ B hres x =
      (DivisibleHull.mk (untopUnit v₀ a) n : WithTop (DivisibleHull Γ)) := by
  classical
  let hex := B.exists_pow_valuation_mem_range_of_isResidueTranscendental hres (Units.mk0 x hx)
  let n₀ : ℕ := hex.choose
  let p₀ : ℕ+ := ⟨n₀, hex.choose_spec.choose_spec.1⟩
  let a₀ : Kˣ := hex.choose_spec.choose
  have hdef : resHullFun v₀ B hres x = (DivisibleHull.mk (untopUnit v₀ a₀) p₀ :
      WithTop (DivisibleHull Γ)) := by simp [resHullFun, hx, a₀, p₀, n₀]
  rw [hdef, WithTop.coe_inj, DivisibleHull.mk_eq_mk_iff_smul_eq_smul]
  have hpow₀ : (B.valuation x) ^ n₀ = B.valuation (algebraMap K L (a₀ : K)) :=
    hex.choose_spec.choose_spec.2
  have hmul : B.valuation (algebraMap K L ((a₀ ^ n.val : Kˣ) : K)) =
      B.valuation (algebraMap K L ((a ^ n₀ : Kˣ) : K)) := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, _root_.map_pow, _root_.map_pow,
      _root_.map_pow, _root_.map_pow, ← hpow₀, ← hpow, ← pow_mul, ← pow_mul, mul_comm]
  have hv₀ := (comap_val_eq_iff hB).mp hmul
  rw [← coe_untopUnit, ← coe_untopUnit, WithTop.coe_inj, untopUnit_pow, untopUnit_pow] at hv₀
  exact hv₀

private theorem resHullFun_le_iff {v₀ : AddValuation K (WithTop Γ)} {B : ValuationSubring L}
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) (x y : L) :
    resHullFun v₀ B hres x ≤ resHullFun v₀ B hres y ↔ B.valuation y ≤ B.valuation x := by
  by_cases hy : y = 0
  · subst hy; simp [resHullFun_zero, B.valuation.map_zero]
  · by_cases hx : x = 0
    · subst hx
      obtain ⟨n, a, hn, hpow⟩ :=
        B.exists_pow_valuation_mem_range_of_isResidueTranscendental hres (Units.mk0 y hy)
      rw [Units.val_mk0] at hpow; let p : ℕ+ := ⟨n, hn⟩
      rw [resHullFun_zero, resHullFun_eq_mk hres hB hy (n := p) hpow]; simp [hy]
    · obtain ⟨n₁, a₁, hn₁, hpow₁⟩ :=
        B.exists_pow_valuation_mem_range_of_isResidueTranscendental hres (Units.mk0 x hx)
      obtain ⟨n₂, a₂, hn₂, hpow₂⟩ :=
        B.exists_pow_valuation_mem_range_of_isResidueTranscendental hres (Units.mk0 y hy)
      rw [Units.val_mk0] at hpow₁ hpow₂; let p₁ : ℕ+ := ⟨n₁, hn₁⟩; let p₂ : ℕ+ := ⟨n₂, hn₂⟩
      rw [resHullFun_eq_mk hres hB hx (n := p₁) hpow₁,
        resHullFun_eq_mk hres hB hy (n := p₂) hpow₂,
        WithTop.coe_le_coe, DivisibleHull.mk_le_mk,
        ← pow_le_pow_iff_left₀ (zero_le : 0 ≤ B.valuation y) (zero_le : 0 ≤ B.valuation x)
          (mul_ne_zero hn₁.ne' hn₂.ne')]
      have hL : (B.valuation y) ^ (n₁ * n₂) =
          B.valuation (algebraMap K L ((a₂ ^ n₁ : Kˣ) : K)) := by
        rw [mul_comm, pow_mul, hpow₂, Units.val_pow_eq_pow_val, _root_.map_pow, _root_.map_pow]
      have hR : (B.valuation x) ^ (n₁ * n₂) =
          B.valuation (algebraMap K L ((a₁ ^ n₂ : Kˣ) : K)) := by
        rw [pow_mul, hpow₁, Units.val_pow_eq_pow_val, _root_.map_pow, _root_.map_pow]
      rw [hL, hR, comap_val_le_iff hB, ← coe_untopUnit, ← coe_untopUnit,
        WithTop.coe_le_coe, untopUnit_pow, untopUnit_pow]; rfl

/-- Prolongation of `v₀ : AddValuation K (WithTop Γ)` along a residue-transcendental
valuation subring `B` of `L` into `WithTop (DivisibleHull Γ)`. -/
@[no_expose]
noncomputable def ofResidueTranscendentalExtensionToDivisibleHull
    (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) :
    AddValuation L (WithTop (DivisibleHull Γ)) :=
  AddValuation.of (resHullFun v₀ B hres) (resHullFun_zero v₀ B hres)
    (by
      have h1 : (B.valuation (1 : L)) ^ (1 : ℕ+).val =
          B.valuation (algebraMap K L ((1 : Kˣ) : K)) := by simp
      rw [resHullFun_eq_mk hres hB one_ne_zero h1, untopUnit_one, DivisibleHull.mk_zero,
        WithTop.coe_zero])
    (fun x y ↦ by
      rw [min_le_iff, resHullFun_le_iff hres hB, resHullFun_le_iff hres hB, ← le_max_iff]
      exact B.valuation.map_add x y)
    (fun x y ↦ by
      by_cases hx : x = 0; · subst hx; simp [resHullFun_zero]
      by_cases hy : y = 0; · subst hy; simp [resHullFun_zero]
      obtain ⟨n₁, a₁, hn₁, hpow₁⟩ :=
        B.exists_pow_valuation_mem_range_of_isResidueTranscendental hres (Units.mk0 x hx)
      obtain ⟨n₂, a₂, hn₂, hpow₂⟩ :=
        B.exists_pow_valuation_mem_range_of_isResidueTranscendental hres (Units.mk0 y hy)
      rw [Units.val_mk0] at hpow₁ hpow₂; let p₁ : ℕ+ := ⟨n₁, hn₁⟩; let p₂ : ℕ+ := ⟨n₂, hn₂⟩
      have hpow : (B.valuation (x * y)) ^ (p₁ * p₂).val =
          B.valuation (algebraMap K L ((a₁ ^ n₂ * a₂ ^ n₁ : Kˣ) : K)) := by
        change (B.valuation (x * y)) ^ (n₁ * n₂) = _
        rw [B.valuation.map_mul, mul_pow, pow_mul, hpow₁, mul_comm n₁ n₂, pow_mul, hpow₂]
        simp [_root_.map_mul, _root_.map_pow]
      rw [resHullFun_eq_mk hres hB (mul_ne_zero hx hy) hpow,
        resHullFun_eq_mk hres hB hx (n := p₁) hpow₁,
        resHullFun_eq_mk hres hB hy (n := p₂) hpow₂, ← WithTop.coe_add, DivisibleHull.mk_add_mk,
        untopUnit_mul, untopUnit_pow, untopUnit_pow]; rfl)

@[simp]
theorem ofResidueTranscendentalExtensionToDivisibleHull_algebraMap
    (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) (c : K) :
    v₀.ofResidueTranscendentalExtensionToDivisibleHull B hres hB (algebraMap K L c) =
      WithTop.map ((↑) : Γ → DivisibleHull Γ) (v₀ c) := by
  by_cases hc : c = 0; · subst hc; simp
  have hc' : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
  have hpow : (B.valuation (algebraMap K L c)) ^ (1 : ℕ+).val =
      B.valuation (algebraMap K L ((Units.mk0 c hc : Kˣ) : K)) := by simp
  have hc_val : ((untopUnit v₀ (Units.mk0 c hc) : Γ) : WithTop Γ) = v₀ c := by
    simpa using coe_untopUnit v₀ (Units.mk0 c hc)
  change resHullFun v₀ B hres (algebraMap K L c) = _
  rw [resHullFun_eq_mk hres hB hc' hpow, ← hc_val, WithTop.map_coe]

@[simp, grind =]
theorem valuationSubring_ofResidueTranscendentalExtensionToDivisibleHull
    (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) :
    (v₀.ofResidueTranscendentalExtensionToDivisibleHull B hres hB).valuationSubring = B := by
  ext x
  rw [mem_valuationSubring_iff,
    ← (v₀.ofResidueTranscendentalExtensionToDivisibleHull B hres hB).map_one]
  change resHullFun v₀ B hres 1 ≤ resHullFun v₀ B hres x ↔ x ∈ B
  rw [resHullFun_le_iff hres hB, B.valuation.map_one, B.valuation_le_one_iff]

private noncomputable def divisibleRetractRes [DivisibleBy Γ ℕ] : DivisibleHull Γ →+o Γ :=
  DivisibleHull.liftOrderAddMonoidHom
    { toAddMonoidHom := AddMonoidHom.id Γ, monotone' := fun _ _ h ↦ h }

private theorem withTopMap_divisibleRetractRes_map [DivisibleBy Γ ℕ] (x : WithTop Γ) :
    (divisibleRetractRes (Γ := Γ)).withTopMap (WithTop.map ((↑) : Γ → DivisibleHull Γ) x) =
      x := by
  rw [OrderAddMonoidHom.withTopMap_apply, WithTop.map_map]
  cases x with
  | top => rfl
  | coe γ => exact congrArg WithTop.some (DivisibleHull.liftOrderAddMonoidHom_coe _ γ)

variable [DivisibleBy Γ ℕ]

/-- Canonical prolongation of `v₀ : AddValuation K (WithTop Γ)` along a residue-transcendental
valuation subring `B` of `L` into an `ℕ`-divisible value group `WithTop Γ`. -/
@[no_expose]
noncomputable def ofResidueTranscendentalExtension
    (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) :
    AddValuation L (WithTop Γ) :=
  (v₀.ofResidueTranscendentalExtensionToDivisibleHull B hres hB).map
    (divisibleRetractRes (Γ := Γ)).withTopMap (OrderAddMonoidHom.withTopMap_top _)

theorem ofResidueTranscendentalExtension_def
    (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) :
    v₀.ofResidueTranscendentalExtension B hres hB =
      (v₀.ofResidueTranscendentalExtensionToDivisibleHull B hres hB).map
        (DivisibleHull.liftOrderAddMonoidHom
          { toAddMonoidHom := AddMonoidHom.id Γ, monotone' := fun _ _ h ↦ h }).withTopMap
        (OrderAddMonoidHom.withTopMap_top _) := by rfl

@[simp]
theorem ofResidueTranscendentalExtension_algebraMap
    (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) (c : K) :
    v₀.ofResidueTranscendentalExtension B hres hB (algebraMap K L c) = v₀ c := by
  rw [ofResidueTranscendentalExtension, map_apply,
    ofResidueTranscendentalExtensionToDivisibleHull_algebraMap,
    withTopMap_divisibleRetractRes_map]

@[simp, grind =]
theorem comap_ofResidueTranscendentalExtension
    (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) :
    (v₀.ofResidueTranscendentalExtension B hres hB).comap (algebraMap K L) = v₀ :=
  ext (v₀.ofResidueTranscendentalExtension_algebraMap B hres hB)

@[simp, grind =]
theorem valuationSubring_ofResidueTranscendentalExtension
    (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) :
    (v₀.ofResidueTranscendentalExtension B hres hB).valuationSubring = B := by
  have hstrict : StrictMono (divisibleRetractRes (Γ := Γ)) :=
    (divisibleRetractRes (Γ := Γ)).monotone'.strictMono_of_injective
      (DivisibleHull.liftOrderAddMonoidHom_injective Function.injective_id)
  ext x
  have hBmem : x ∈ B ↔
      0 ≤ v₀.ofResidueTranscendentalExtensionToDivisibleHull B hres hB x := by
    rw [← mem_valuationSubring_iff,
      valuationSubring_ofResidueTranscendentalExtensionToDivisibleHull v₀ B hres hB]
  rw [mem_valuationSubring_iff, hBmem, ofResidueTranscendentalExtension, map_apply,
    OrderAddMonoidHom.withTopMap_apply]
  cases hval : v₀.ofResidueTranscendentalExtensionToDivisibleHull B hres hB x with
  | top => simp
  | coe g =>
    simp only [WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_le_coe]
    rw [← _root_.map_zero (divisibleRetractRes (Γ := Γ))]; exact hstrict.le_iff_le

theorem isResidueTranscendental_ofResidueTranscendentalExtension
    (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)
    (hres : B.IsResidueTranscendental K)
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) :
    (v₀.ofResidueTranscendentalExtension B hres hB).IsResidueTranscendental K := by
  rwa [isResidueTranscendental_def, valuationSubring_ofResidueTranscendentalExtension]

variable (L) in
/-- **Canonical prolongation correspondence**: for `v₀ : AddValuation K (WithTop Γ)` into an
`ℕ`-divisible ordered group `Γ`, residue-transcendental valuation subrings of `L` lying over
`v₀.valuationSubring` correspond bijectively to residue-transcendental additive valuations on `L`
extending `v₀`. -/
@[no_expose]
noncomputable def residueTranscendentalExtensionsEquiv (v₀ : AddValuation K (WithTop Γ)) :
    {B : ValuationSubring L //
        B.IsResidueTranscendental K ∧ B.comap (algebraMap K L) = v₀.valuationSubring} ≃
      {w : AddValuation L (WithTop Γ) //
        w.IsResidueTranscendental K ∧ w.comap (algebraMap K L) = v₀} where
  toFun B :=
    ⟨v₀.ofResidueTranscendentalExtension B.1 B.2.1 B.2.2,
      v₀.isResidueTranscendental_ofResidueTranscendentalExtension B.1 B.2.1 B.2.2,
      v₀.comap_ofResidueTranscendentalExtension B.1 B.2.1 B.2.2⟩
  invFun w := ⟨w.1.valuationSubring, w.2.1, by rw [← valuationSubring_comap, w.2.2]⟩
  left_inv B := Subtype.ext (v₀.valuationSubring_ofResidueTranscendentalExtension B.1 B.2.1 B.2.2)
  right_inv w := Subtype.ext <|
    eq_of_valuationSubring_eq_of_isResidueTranscendental
      (v₀.isResidueTranscendental_ofResidueTranscendentalExtension w.1.valuationSubring w.2.1 _)
      ((v₀.comap_ofResidueTranscendentalExtension w.1.valuationSubring w.2.1 _).trans w.2.2.symm)
      (v₀.valuationSubring_ofResidueTranscendentalExtension w.1.valuationSubring w.2.1 _)

@[simp, grind =]
theorem coe_residueTranscendentalExtensionsEquiv_apply (v₀ : AddValuation K (WithTop Γ))
    (B : {B : ValuationSubring L //
      B.IsResidueTranscendental K ∧ B.comap (algebraMap K L) = v₀.valuationSubring}) :
    (v₀.residueTranscendentalExtensionsEquiv L B).1 =
      v₀.ofResidueTranscendentalExtension B.1 B.2.1 B.2.2 := by rfl

@[simp, grind =]
theorem coe_residueTranscendentalExtensionsEquiv_symm_apply (v₀ : AddValuation K (WithTop Γ))
    (w : {w : AddValuation L (WithTop Γ) //
      w.IsResidueTranscendental K ∧ w.comap (algebraMap K L) = v₀}) :
    ((v₀.residueTranscendentalExtensionsEquiv L).symm w).1 = w.1.valuationSubring := by rfl

end DivisibleProlongation

end TorsionAndProlongations

section ShiftedGaussResidueTranscendental

variable {k Γ : Type*} [Field k] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem isResidueTranscendental_shiftedGauss_iff (v₀ : AddValuation k (WithTop Γ))
    (α : k) (γ : Γ) :
    (v₀.shiftedGauss α γ).IsResidueTranscendental k ↔
      ∃ e : ℕ, 0 < e ∧ e • γ ∈ v₀.valueGroup := by
  let w := v₀.shiftedGauss α γ
  have htr_top : Algebra.trdeg k (RatFunc k) = 1 := by
    have halg : Algebra.IsAlgebraic k[X] (RatFunc k) :=
      (inferInstance : IsLocalization (nonZeroDivisors k[X]) (RatFunc k)).isAlgebraic
    have hadd := _root_.trdeg_add_eq k k[X] (A := RatFunc k)
    rw [_root_.trdeg_eq_zero_iff.mpr halg, add_zero, Polynomial.trdeg_of_isDomain] at hadd
    exact hadd.symm
  constructor
  · intro hres
    have hX_ne : (RatFunc.X - RatFunc.C α : RatFunc k) ≠ 0 := by
      intro h0
      have hsub : RatFunc.X = RatFunc.C α := sub_eq_zero.mp h0
      exact RatFunc.transcendental_X (hsub ▸ isAlgebraic_algebraMap α)
    obtain ⟨e, c, he, hmul⟩ :=
      exists_nsmul_eq_algebraMap_of_isResidueTranscendental hres (Units.mk0 _ hX_ne)
    rw [Units.val_mk0, shiftedGauss_X_sub_C] at hmul
    have hc_eq : w (algebraMap k (RatFunc k) (c : k)) = v₀ (c : k) := by
      rw [RatFunc.algebraMap_eq_C]
      exact v₀.shiftedGauss_C α γ (c : k)
    rw [hc_eq] at hmul
    obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (v₀.ne_top_iff.mpr c.ne_zero)
    rw [← hδ, ← WithTop.coe_nsmul, WithTop.coe_inj] at hmul
    refine ⟨e, he, ?_⟩
    rw [hmul]
    exact (v₀.mem_valueGroup_field_iff δ).mpr ⟨c.1, c.ne_zero, hδ.symm⟩
  · rintro ⟨e, he, hmem⟩
    rw [isResidueTranscendental_iff]
    refine ⟨htr_top, ?_⟩
    apply le_antisymm
    · exact htr_top ▸ w.trdeg_residueField_le
    · obtain ⟨c, hc0, hc_val⟩ := (v₀.mem_valueGroup_field_iff (e • γ)).mp hmem
      let d : k := c⁻¹
      have hd0 : d ≠ 0 := inv_ne_zero hc0
      have hd_val : v₀ d = ((-(e • γ) : Γ) : WithTop Γ) := by
        have hsum : v₀ c + v₀ d = 0 := by rw [← v₀.map_mul, mul_inv_cancel₀ hc0, v₀.map_one]
        rw [hc_val] at hsum
        obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (v₀.ne_top_iff.mpr hd0)
        rw [← hδ, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hsum
        rw [← hδ, WithTop.coe_inj]
        exact eq_neg_of_add_eq_zero_right hsum
      let y : RatFunc k := RatFunc.C d * (RatFunc.X - RatFunc.C α) ^ e
      have hy_val : w y = 0 := by
        dsimp only [y]
        rw [w.map_mul, w.map_pow, show w (RatFunc.C d) = v₀ d from v₀.shiftedGauss_C α γ d,
          show w (RatFunc.X - RatFunc.C α) = (γ : WithTop Γ) from
            v₀.shiftedGauss_X_sub_C α γ,
          hd_val, ← WithTop.coe_nsmul, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
      have hy_mem : y ∈ w.valuationSubring := (w.mem_valuationSubring_iff).mpr hy_val.ge
      let Z : w.ResidueField := IsLocalRing.residue w.valuationSubring ⟨y, hy_mem⟩
      let kv_sub := w.valuationSubring.comap (algebraMap k (RatFunc k))
      have hZ_trans : Transcendental (IsLocalRing.ResidueField kv_sub) Z := by
        rintro ⟨P, hP0, hPZ⟩
        classical
        choose lift_coeff hlift using fun j : ℕ ↦
          IsLocalRing.residue_surjective (R := kv_sub) (P.coeff j)
        let a : ℕ → k := fun j ↦ if P.coeff j = 0 then 0 else (lift_coeff j).1
        have ha_mem : ∀ j, a j ∈ kv_sub := fun j ↦ by
          dsimp only [a]; split_ifs
          · exact kv_sub.zero_mem
          · exact (lift_coeff j).2
        have ha_rat_mem : ∀ j, RatFunc.C (a j) ∈ w.valuationSubring := fun j ↦ by
          rw [← RatFunc.algebraMap_eq_C]
          exact (ValuationSubring.mem_comap (f := algebraMap k (RatFunc k))).mp (ha_mem j)
        have ha_unit : ∀ j, P.coeff j ≠ 0 → v₀ (a j) = 0 := fun j hj ↦ by
          have ha_eq : a j = (lift_coeff j).1 := by simp [a, hj]
          have hres_ne : IsLocalRing.residue kv_sub ⟨a j, ha_mem j⟩ ≠ 0 := by
            have heq : (⟨a j, ha_mem j⟩ : kv_sub) = lift_coeff j := Subtype.ext ha_eq
            rwa [heq, hlift j]
          have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres_ne
          have h0_eq : v₀.valuationSubring = kv_sub := by
            dsimp only [kv_sub]
            rw [← valuationSubring_comap, RatFunc.algebraMap_eq_C, valuationSubring_comap]
            conv_lhs => rw [← v₀.comap_C_shiftedGauss α γ]
            rfl
          have hunit' : IsUnit (⟨a j, by rw [h0_eq]; exact ha_mem j⟩ : v₀.valuationSubring) := by
            obtain ⟨u, hu⟩ := hunit
            have hu1 : (u.1 : k) * (u.inv : k) = 1 := congrArg Subtype.val u.val_inv
            have hu2 : (u.inv : k) * (u.1 : k) = 1 := congrArg Subtype.val u.inv_val
            have hu3 : (u.1 : k) = a j := congrArg Subtype.val hu
            exact ⟨⟨⟨u.1.1, by rw [h0_eq]; exact u.1.2⟩,
              ⟨u.inv.1, by rw [h0_eq]; exact u.inv.2⟩,
              Subtype.ext hu1, Subtype.ext hu2⟩, Subtype.ext hu3⟩
          exact (v₀.isUnit_valuationSubring_iff).mp hunit'
        let F : k[X] := ∑ j ∈ P.support,
          Polynomial.C (a j * d ^ j) * (Polynomial.X - Polynomial.C α) ^ (j * e)
        have htaylor_F : Polynomial.taylor α F = ∑ j ∈ P.support,
            Polynomial.C (a j * d ^ j) * Polynomial.X ^ (j * e) := by
          dsimp only [F]
          rw [_root_.map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.taylor_mul, Polynomial.taylor_pow,
            (Polynomial.taylor α).map_sub, Polynomial.taylor_X, Polynomial.taylor_C,
            Polynomial.taylor_C, add_sub_cancel_right]
        have hF_eval : algebraMap k[X] (RatFunc k) F =
            ∑ j ∈ P.support, RatFunc.C (a j) * y ^ j := by
          dsimp only [F]
          rw [_root_.map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [_root_.map_mul, _root_.map_pow, _root_.map_sub, RatFunc.algebraMap_X]
          have hC : ∀ r : k, algebraMap k[X] (RatFunc k) (Polynomial.C r) = RatFunc.C r :=
            fun _ ↦ rfl
          rw [hC, hC, _root_.map_mul, _root_.map_pow, mul_comm j e, pow_mul]
          simp only [y, mul_pow, mul_assoc]
        obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hP0
        have hj₀_ne : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀
        have htF_coeff : (Polynomial.taylor α F).coeff (j₀ * e) = a j₀ * d ^ j₀ := by
          change Polynomial.lcoeff k (j₀ * e) (Polynomial.taylor α F) = a j₀ * d ^ j₀
          rw [htaylor_F, _root_.map_sum, Finset.sum_eq_single j₀]
          · change (Polynomial.C (a j₀ * d ^ j₀) * Polynomial.X ^ (j₀ * e)).coeff (j₀ * e) =
              a j₀ * d ^ j₀
            rw [Polynomial.coeff_C_mul_X_pow]
            exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          · intro j _ hne
            have hmul_ne : j * e ≠ j₀ * e := fun heq ↦ hne (Nat.mul_right_cancel he heq)
            change (Polynomial.C (a j * d ^ j) * Polynomial.X ^ (j * e)).coeff (j₀ * e) = 0
            rw [Polynomial.coeff_C_mul_X_pow]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmul_ne
          · intro hnot; exact absurd hj₀ hnot
        have hwF_le : w (algebraMap k[X] (RatFunc k) F) ≤ 0 := by
          change (v₀.shiftedGauss α γ) (algebraMap k[X] (RatFunc k) F) ≤ 0
          rw [shiftedGauss_algebraMap, shiftedGaussPoly_def]
          have ha_j0 : a j₀ ≠ 0 := by
            intro h0
            have htop := ha_unit j₀ hj₀_ne
            rw [h0, v₀.map_zero] at htop
            exact WithTop.top_ne_zero htop
          have hsupp_j0 : j₀ * e ∈ (Polynomial.taylor α F).support :=
            Polynomial.mem_support_iff.mpr (htF_coeff ▸ mul_ne_zero ha_j0 (pow_ne_zero j₀ hd0))
          have hterm_0 : v₀ ((Polynomial.taylor α F).coeff (j₀ * e)) +
              (j₀ * e) • (γ : WithTop Γ) = 0 := by
            rw [htF_coeff, v₀.map_mul, v₀.map_pow, ha_unit j₀ hj₀_ne, zero_add, hd_val,
              ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, mul_smul j₀ e γ,
              ← smul_add, neg_add_cancel, smul_zero, WithTop.coe_zero]
          exact (Finset.inf_le hsupp_j0).trans_eq hterm_0
        have hwF_pos : 0 < w (algebraMap k[X] (RatFunc k) F) := by
          have hmemF : algebraMap k[X] (RatFunc k) F ∈ w.valuationSubring := by
            rw [hF_eval]
            exact Subring.sum_mem _ fun j _ ↦ Subring.mul_mem _ (ha_rat_mem j) (pow_mem hy_mem j)
          rw [← w.residue_eq_zero_iff ⟨algebraMap k[X] (RatFunc k) F, hmemF⟩]
          have hsum_res : IsLocalRing.residue w.valuationSubring
              ⟨algebraMap k[X] (RatFunc k) F, hmemF⟩ =
              ∑ j ∈ P.support, IsLocalRing.residue w.valuationSubring
                ⟨RatFunc.C (a j), ha_rat_mem j⟩ * Z ^ j := by
            have hsum_el : (⟨algebraMap k[X] (RatFunc k) F, hmemF⟩ : w.valuationSubring) =
                ∑ j ∈ P.support,
                  ⟨RatFunc.C (a j), ha_rat_mem j⟩ * (⟨y, hy_mem⟩ : w.valuationSubring) ^ j := by
              apply Subtype.ext; push_cast; exact hF_eval
            rw [hsum_el, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [_root_.map_mul, _root_.map_pow]
          rw [hsum_res]
          have hres_coeff : ∀ j ∈ P.support,
              IsLocalRing.residue w.valuationSubring ⟨RatFunc.C (a j), ha_rat_mem j⟩ =
                algebraMap (IsLocalRing.ResidueField kv_sub) w.ResidueField (P.coeff j) := by
            intro j hj
            have hj_ne : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
            have ha_eq : (⟨a j, ha_mem j⟩ : kv_sub) = lift_coeff j :=
              Subtype.ext (by simp [a, hj_ne])
            have h1 : algebraMap (IsLocalRing.ResidueField kv_sub) w.ResidueField (P.coeff j) =
                algebraMap (IsLocalRing.ResidueField kv_sub) w.ResidueField
                  (IsLocalRing.residue kv_sub ⟨a j, ha_mem j⟩) := by
              rw [ha_eq, hlift j]
            rw [h1, IsLocalRing.ResidueField.algebraMap_residue]
            apply congrArg (IsLocalRing.residue w.valuationSubring)
            apply Subtype.ext
            change RatFunc.C (a j) = algebraMap k (RatFunc k) (a j)
            exact (DFunLike.congr_fun RatFunc.algebraMap_eq_C (a j)).symm
          rw [Finset.sum_congr rfl fun j hj ↦ congrArg (· * Z ^ j) (hres_coeff j hj)]
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hPZ
        exact absurd hwF_pos (not_lt_of_ge hwF_le)
      have halg : AlgebraicIndependent (IsLocalRing.ResidueField kv_sub) (fun _ : Unit ↦ Z) :=
        algebraicIndependent_unique_type_iff.mpr hZ_trans
      simpa [w, kv_sub] using halg.lift_cardinalMk_le_trdeg

end ShiftedGaussResidueTranscendental

section Witnesses

/-- Non-trivial residue-transcendental witness separating Gauß and non-Gauß shifted valuations
over `(ℚ, v₃)`: `shiftedGauss ratThreeVal 0 (1 / 2)` is residue-transcendental and Gauß on
`ℚ(X)`, whereas `shiftedGauss ratThreeVal 1 (1 / 2)` is residue-transcendental yet not Gauß on
`ℚ(X)` over `ℚ`. -/
theorem exists_isResidueTranscendental_gauss_and_nonGauss_ratFunc :
    ∃ (w₁ w₂ : AddValuation (RatFunc ℚ) (WithTop ℚ)),
      w₁.IsResidueTranscendental ℚ ∧ w₁.IsGaussValuation ℚ (RatFunc.X : RatFunc ℚ) ∧
      w₂.IsResidueTranscendental ℚ ∧ ¬ w₂.IsGaussValuation ℚ (RatFunc.X : RatFunc ℚ) ∧
        w₂ (RatFunc.X : RatFunc ℚ) < w₂ ((RatFunc.X : RatFunc ℚ) - 1) := by
  let w₁ : AddValuation (RatFunc ℚ) (WithTop ℚ) := ratThreeVal.shiftedGauss 0 (1 / 2 : ℚ)
  let w₂ : AddValuation (RatFunc ℚ) (WithTop ℚ) := ratThreeVal.shiftedGauss 1 (1 / 2 : ℚ)
  have h3_ne : (3 : ℚ) ≠ 0 := by norm_num
  have hv3 : ratThreeVal 3 = (1 : WithTop ℚ) := by
    have h3 : padicValRat 3 (3 : ℚ) = 1 := by
      have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
      have h := padicValRat.self (p := 3) (by decide : 1 < 3)
      exact_mod_cast h
    simp [ratThreeVal_apply, h3_ne, h3]
  have hmem : (2 : ℕ) • (1 / 2 : ℚ) ∈ ratThreeVal.valueGroup := by
    rw [show (2 : ℕ) • (1 / 2 : ℚ) = 1 by norm_num]
    exact (ratThreeVal.mem_valueGroup_field_iff 1).mpr ⟨3, h3_ne, hv3⟩
  have hAlg : (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
      RatFunc.instAlgebraOfPolynomial ℚ ℚ := Subsingleton.elim _ _
  have hres₁ : w₁.IsResidueTranscendental ℚ := by
    have h0 := (ratThreeVal.isResidueTranscendental_shiftedGauss_iff 0 (1 / 2)).mpr
      ⟨2, by norm_num, hmem⟩
    exact hAlg.symm ▸ h0
  have hres₂ : w₂.IsResidueTranscendental ℚ := by
    have h0 := (ratThreeVal.isResidueTranscendental_shiftedGauss_iff 1 (1 / 2)).mpr
      ⟨2, by norm_num, hmem⟩
    exact hAlg.symm ▸ h0
  have hg₁ : w₁.IsGaussValuation ℚ (RatFunc.X : RatFunc ℚ) := by
    have hg0 := ratThreeVal.isGaussValuation_shiftedGauss_zero (1 / 2 : ℚ)
    change @IsGaussValuation ℚ (RatFunc ℚ) ℚ _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) _ _ _
      w₁ (RatFunc.X : RatFunc ℚ) at hg0
    exact hAlg.symm ▸ hg0
  have hwX : w₂ (RatFunc.X : RatFunc ℚ) = 0 := by
    have hX : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X :=
      RatFunc.algebraMap_X
    rw [hX]
    change (ratThreeVal.shiftedGauss 1 (1 / 2 : ℚ)) (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X) = 0
    rw [shiftedGauss_algebraMap, shiftedGaussPoly_def]
    have ht : Polynomial.taylor (1 : ℚ) (Polynomial.X : ℚ[X]) = Polynomial.X + 1 := by
      rw [Polynomial.taylor_X, Polynomial.C_1]
    rw [ht]
    have hsupp : (Polynomial.X + 1 : ℚ[X]).support = {0, 1} := by
      ext i
      rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      rcases i with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
    rw [hsupp, Finset.inf_insert, Finset.inf_singleton]
    have h0 : ((Polynomial.X + 1 : ℚ[X]).coeff 0) = 1 := by simp
    have h1 : ((Polynomial.X + 1 : ℚ[X]).coeff 1) = 1 := by simp [Polynomial.coeff_one]
    rw [h0, h1, ratThreeVal.map_one, zero_nsmul, zero_add, one_nsmul, zero_add]
    exact min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))
  have hw_sub : w₂ ((RatFunc.X : RatFunc ℚ) - 1) = ((1 / 2 : ℚ) : WithTop ℚ) := by
    have h1 : (RatFunc.C (1 : ℚ) : RatFunc ℚ) = 1 := RatFunc.C.map_one
    rw [← h1]
    exact ratThreeVal.shiftedGauss_X_sub_C 1 (1 / 2)
  have hnot_gauss : ¬ w₂.IsGaussValuation ℚ (RatFunc.X : RatFunc ℚ) := by
    intro hg
    have hf := hg.2 (Polynomial.X - 1 : ℚ[X])
    have haev : Polynomial.aeval (RatFunc.X : RatFunc ℚ) (Polynomial.X - 1 : ℚ[X]) =
        (RatFunc.X : RatFunc ℚ) - 1 := by simp
    rw [haev, hw_sub] at hf
    have hsupp : (Polynomial.X - 1 : ℚ[X]).support = {0, 1} := by
      ext i
      rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      rcases i with _ | _ | k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]
    rw [hsupp, Finset.inf_insert, Finset.inf_singleton, hwX] at hf
    have halg_rat : ∀ q : ℚ, algebraMap ℚ (RatFunc ℚ) q = RatFunc.C q := fun q ↦ by
      rw [_root_.eq_ratCast, ← _root_.map_ratCast (RatFunc.C (K := ℚ)) q, Rat.cast_id]
    have h0 : ((Polynomial.X - 1 : ℚ[X]).coeff 0) = -1 := by simp
    have h1 : ((Polynomial.X - 1 : ℚ[X]).coeff 1) = 1 := by simp [Polynomial.coeff_one]
    have hc0 : w₂ (algebraMap ℚ (RatFunc ℚ) ((Polynomial.X - 1 : ℚ[X]).coeff 0)) = 0 := by
      rw [h0, halg_rat]
      change (ratThreeVal.shiftedGauss 1 (1 / 2)) (RatFunc.C (-1)) = 0
      rw [shiftedGauss_C, ratThreeVal.map_neg, ratThreeVal.map_one]
    have hc1 : w₂ (algebraMap ℚ (RatFunc ℚ) ((Polynomial.X - 1 : ℚ[X]).coeff 1)) = 0 := by
      rw [h1, halg_rat]
      change (ratThreeVal.shiftedGauss 1 (1 / 2)) (RatFunc.C 1) = 0
      rw [shiftedGauss_C, ratThreeVal.map_one]
    simp only [hc0, hc1, zero_nsmul, one_nsmul, add_zero, min_self] at hf
    have hfalse : (1 / 2 : ℚ) = 0 := WithTop.coe_inj.mp hf
    norm_num at hfalse
  refine ⟨w₁, w₂, hres₁, hg₁, hres₂, hnot_gauss, ?_⟩
  rw [hwX, hw_sub]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

end Witnesses

end AddValuation
