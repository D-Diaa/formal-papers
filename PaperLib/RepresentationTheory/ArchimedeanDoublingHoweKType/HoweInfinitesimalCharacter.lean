/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.UnitaryHoweDuality
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.JointHarmonicDecomposition
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.SignedWeightBijection
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.OscillatorDualPair
public import PaperLib.RepresentationTheory.ArchimedeanDoublingHoweKType.IndefiniteUnitaryGroup
public import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir

import Mathlib.Tactic.FinCases

/-!
# Degree-Minimality and Capelli–Casimir Infinitesimal Character Matching for Unitary Howe Duality

This module completes the representation-theoretic side of the $(\mathrm{U}(p, q), \mathrm{U}(r,
s))$ Bargmann–Fock Howe correspondence under standard Lean axioms:

1. **Compact dual-pair group homomorphism** `UnitaryHoweDuality.compactDualPairFockHom`:
   promotes `compactDualPairFockAction` to a group homomorphism from
   $K_{p,q} \times K_{r,s}$ into linear endomorphisms of
   `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`, preserving `jointHarmonicsSubmodule`,
   `traceIdealSubmodule`, and each `particleSector`.
2. **Degree-minimality of lowest $K$-types**: defines `UnitaryHoweDuality.howeMinDegree` and proves
   `UnitaryHoweDuality.howeMinDegree_le_of_weightVector_pq` and
   `UnitaryHoweDuality.howeMinDegree_le_of_weightVector_rs`, showing that every nonzero polynomial
   in Fock space transforming with the shifted $K$-weight of `w : AdmissibleKWeights p q r s` has
   particle degree at least `howeMinDegree p q r s w`, a bound attained by
   `howeHighestWeightPoly p q r s w`.
3. **Full $\mathfrak{gl}_{p+q} \times \mathfrak{gl}_{r+s}$ UEA Casimir and infinitesimal-character
   matching**: identifies the universal enveloping algebra action of `TauCeti.glCasimir` with
   `casimirPQ` and `casimirRS`, proves `UnitaryHoweDuality.howe_infinitesimal_character_match`, and
   computes explicit noncompact Casimir eigenvalues in the definite boundary cases $q = 0$ and
   $s = 0$.
4. **Explicit joint-harmonic highest-weight and Casimir tables**: verifies multi-weight tables for
   $(\mathrm{U}(2, 0), \mathrm{U}(1, 1))$ and $(\mathrm{U}(2, 1), \mathrm{U}(2, 1))$.
-/

public section

namespace UnitaryHoweDuality

open WeylAlgebra
open scoped InnerProductSpace ComplexOrder Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### 1. Compact Dual-Pair Group Homomorphism -/

section CompactHom

theorem compactDualPairMatrix_one (p q r s : ℕ) :
    compactDualPairMatrix p q r s 1 = 1 := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  rw [compactDualPairMatrix_def, Matrix.one_apply]
  rcases a₁ with i₁ | j₁ <;> rcases c₁ with α₁ | β₁ <;>
    rcases a₂ with i₂ | j₂ <;> rcases c₂ with α₂ | β₂ <;>
    simp [Matrix.one_apply] <;>
    aesop

theorem compactDualPairMatrix_mul (p q r s : ℕ)
    (k₁ k₂ : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ)) :
    compactDualPairMatrix p q r s (k₁ * k₂) =
      compactDualPairMatrix p q r s k₁ * compactDualPairMatrix p q r s k₂ := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, compactDualPairMatrix_def]
  rcases a₁ with i₁ | j₁ <;> rcases c₁ with α₁ | β₁ <;>
    rcases a₂ with i₂ | j₂ <;> rcases c₂ with α₂ | β₂ <;>
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  · simp only [Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
  · simp only [Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul, Matrix.mul_apply,
      star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  · simp only [Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul, Matrix.mul_apply,
      star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
  · simp only [Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

theorem compactDualPairFockAction_one (p q r s : ℕ)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    compactDualPairFockAction p q r s 1 P = P := by
  apply MvPolynomial.FischerSpace.ofFischer_injective
  rw [compactDualPairFockAction_def, ofFischer_fockUnitaryEquiv, compactDualPairMatrix_one,
    TauCeti.polynomialAction_one, AlgHom.id_apply]

theorem compactDualPairFockAction_mul (p q r s : ℕ)
    (k₁ k₂ : (Matrix.unitaryGroup (Fin p) ℂ × Matrix.unitaryGroup (Fin q) ℂ) ×
      (Matrix.unitaryGroup (Fin r) ℂ × Matrix.unitaryGroup (Fin s) ℂ))
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    compactDualPairFockAction p q r s (k₁ * k₂) P =
      compactDualPairFockAction p q r s k₁ (compactDualPairFockAction p q r s k₂ P) := by
  apply MvPolynomial.FischerSpace.ofFischer_injective
  simp only [compactDualPairFockAction_def, ofFischer_fockUnitaryEquiv,
    compactDualPairMatrix_mul, TauCeti.polynomialAction_mul_apply]

/-- Unitary representation homomorphism of $K_{p,q} \times K_{r,s}$ into
$\mathrm{End}_{\mathbb{C}}(\mathcal{F}(\mathcal{M}_{p,q;r,s}))$ factoring through
`maximalCompactMulEquivProd`. -/
noncomputable def compactDualPairFockHom (p q r s : ℕ) :
    maximalCompactSubgroup p q × maximalCompactSubgroup r s →*
      Module.End ℂ (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) where
  toFun k :=
    (compactDualPairFockAction p q r s
      (maximalCompactMulEquivProd p q k.1, maximalCompactMulEquivProd r s k.2)).toLinearMap
  map_one' := LinearMap.ext fun P ↦ by
    rw [one_apply_eq_self]
    change compactDualPairFockAction p q r s
      (maximalCompactMulEquivProd p q 1, maximalCompactMulEquivProd r s 1) P = P
    simp only [map_one]
    exact compactDualPairFockAction_one p q r s P
  map_mul' k₁ k₂ := LinearMap.ext fun P ↦ by
    rw [mul_apply_eq_comp]
    change compactDualPairFockAction p q r s
      (maximalCompactMulEquivProd p q (k₁.1 * k₂.1),
        maximalCompactMulEquivProd r s (k₁.2 * k₂.2)) P =
      compactDualPairFockAction p q r s
        (maximalCompactMulEquivProd p q k₁.1, maximalCompactMulEquivProd r s k₁.2)
        (compactDualPairFockAction p q r s
          (maximalCompactMulEquivProd p q k₂.1, maximalCompactMulEquivProd r s k₂.2) P)
    simp only [map_mul, ← Prod.mk_mul_mk]
    exact compactDualPairFockAction_mul p q r s _ _ P

theorem compactDualPairFockHom_apply (p q r s : ℕ)
    (k : maximalCompactSubgroup p q × maximalCompactSubgroup r s)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    compactDualPairFockHom p q r s k P =
      compactDualPairFockAction p q r s
        (maximalCompactMulEquivProd p q k.1, maximalCompactMulEquivProd r s k.2) P := by
  rfl

theorem compactDualPairFockHom_isometry (p q r s : ℕ)
    (k : maximalCompactSubgroup p q × maximalCompactSubgroup r s) :
    Isometry (compactDualPairFockHom p q r s k) :=
  (compactDualPairFockAction p q r s
    (maximalCompactMulEquivProd p q k.1, maximalCompactMulEquivProd r s k.2)).isometry

theorem compactDualPairFockHom_mem_jointHarmonicsSubmodule (p q r s : ℕ)
    (k : maximalCompactSubgroup p q × maximalCompactSubgroup r s)
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hP : P ∈ jointHarmonicsSubmodule p q r s) :
    compactDualPairFockHom p q r s k P ∈ jointHarmonicsSubmodule p q r s :=
  compactDualPairFockAction_mem_jointHarmonicsSubmodule p q r s _ hP

theorem compactDualPairFockHom_mem_traceIdealSubmodule (p q r s : ℕ)
    (k : maximalCompactSubgroup p q × maximalCompactSubgroup r s)
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hP : P ∈ traceIdealSubmodule p q r s) :
    compactDualPairFockHom p q r s k P ∈ traceIdealSubmodule p q r s :=
  compactDualPairFockAction_mem_traceIdealSubmodule p q r s _ hP

theorem compactDualPairFockHom_mem_particleSector (p q r s : ℕ)
    (k : maximalCompactSubgroup p q × maximalCompactSubgroup r s)
    {n : ℕ} {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hP : P ∈ particleSector (ModeIndex p q r s) n) :
    compactDualPairFockHom p q r s k P ∈ particleSector (ModeIndex p q r s) n :=
  compactDualPairFockAction_mem_particleSector p q r s _ hP

end CompactHom

/-! ### 2. Degree-Minimality of Howe Lowest $K$-Types -/

section DegreeMinimality

/-- Minimal Bargmann–Fock particle degree of the Howe $K$-type corresponding to
`w : AdmissibleKWeights p q r s`:
`|(w.posWeight)^+| + |(w.posWeight)^-| + |(w.negWeight)^-| + |(w.negWeight)^+|`. -/
noncomputable def howeMinDegree (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : ℕ :=
  (posPart w.posWeight).card + (negPart w.posWeight).card +
    (negPart w.negWeight).card + (posPart w.negWeight).card

theorem howeMinDegree_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeMinDegree p q r s w =
      (posPart w.posWeight).card + (negPart w.posWeight).card +
        (negPart w.negWeight).card + (posPart w.negWeight).card := by rfl

@[simp]
theorem howeMinDegree_howeLowestKTypeEquiv (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeMinDegree r s p q (howeLowestKTypeEquiv p q r s w) = howeMinDegree p q r s w := by
  simp only [howeMinDegree_def, howeLowestKTypeEquiv_posPart_posWeight,
    howeLowestKTypeEquiv_negPart_posWeight, howeLowestKTypeEquiv_posPart_negWeight,
    howeLowestKTypeEquiv_negPart_negWeight]
  omega

theorem howeHighestWeightPoly_mem_particleSector_minDegree (p q r s : ℕ)
    (w : AdmissibleKWeights p q r s) :
    howeHighestWeightPoly p q r s w ∈
      particleSector (ModeIndex p q r s) (howeMinDegree p q r s w) :=
  howeHighestWeightPoly_mem_particleSector p q r s w

private lemma coeff_X_mul_pderiv_eq {σ : Type*} (v : σ)
    (Q : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (MvPolynomial.X v * MvPolynomial.pderiv v Q).coeff m = (m v : ℂ) * Q.coeff m := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, mul_add]
    have h1 : (MvPolynomial.X v * MvPolynomial.pderiv v f +
        MvPolynomial.X v * MvPolynomial.pderiv v g).coeff m =
        (MvPolynomial.X v * MvPolynomial.pderiv v f).coeff m +
        (MvPolynomial.X v * MvPolynomial.pderiv v g).coeff m := by
      simp [AddMonoidAlgebra.coeff_add]
    have h2 : (f + g).coeff m = f.coeff m + g.coeff m := by simp [AddMonoidAlgebra.coeff_add]
    rw [h1, h2, hf, hg]; ring
  | monomial d c =>
    rw [MvPolynomial.pderiv_monomial]
    by_cases hdv : d v = 0
    · rw [hdv, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero, mul_zero,
        AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_monomial]
      by_cases hdm : d = m
      · subst hdm; simp [hdv]
      · simp [hdm]
    · have hexp : Finsupp.single v 1 + (d - Finsupp.single v 1) = d := by
        ext x
        by_cases hx : x = v
        · subst hx
          have hpos : 0 < d x := Nat.pos_of_ne_zero hdv
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          omega
        · simp [hx]
      have hX : (MvPolynomial.X v : MvPolynomial σ ℂ) *
          MvPolynomial.monomial (d - Finsupp.single v 1) (c * (d v : ℂ)) =
          MvPolynomial.monomial d (c * (d v : ℂ)) := by
        change MvPolynomial.monomial (Finsupp.single v 1) 1 *
            MvPolynomial.monomial (d - Finsupp.single v 1) (c * (d v : ℂ)) =
          MvPolynomial.monomial d (c * (d v : ℂ))
        rw [MvPolynomial.monomial_mul_monomial, one_mul, hexp]
      rw [hX, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases hdm : d = m
      · subst hdm; simp [mul_comm]
      · simp [hdm]

private lemma coeff_pairSum_diag_eq {σ β : Type*} [Fintype β]
    (pair : β → σ) (Q : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (∑ b : β, MvPolynomial.X (pair b) * MvPolynomial.pderiv (pair b) Q).coeff m =
      (∑ b : β, (m (pair b) : ℂ)) * Q.coeff m := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp_rw [coeff_X_mul_pderiv_eq, ← Finset.sum_mul]

private lemma ofFischer_add {σ : Type*} (u v : MvPolynomial.FischerSpace σ ℂ) :
    (u + v).ofFischer = u.ofFischer + v.ofFischer := by
  rw [← MvPolynomial.FischerSpace.equiv_symm_apply, map_add,
    MvPolynomial.FischerSpace.equiv_symm_apply, MvPolynomial.FischerSpace.equiv_symm_apply]

private lemma ofFischer_sub {σ : Type*} (u v : MvPolynomial.FischerSpace σ ℂ) :
    (u - v).ofFischer = u.ofFischer - v.ofFischer := by
  rw [← MvPolynomial.FischerSpace.equiv_symm_apply, map_sub,
    MvPolynomial.FischerSpace.equiv_symm_apply, MvPolynomial.FischerSpace.equiv_symm_apply]

private lemma ofFischer_neg {σ : Type*} (u : MvPolynomial.FischerSpace σ ℂ) :
    (-u).ofFischer = -u.ofFischer := by
  rw [← MvPolynomial.FischerSpace.equiv_symm_apply, map_neg,
    MvPolynomial.FischerSpace.equiv_symm_apply]

private lemma ofFischer_smul {σ : Type*} (c : ℂ) (u : MvPolynomial.FischerSpace σ ℂ) :
    (c • u).ofFischer = c • u.ofFischer := by
  rw [← MvPolynomial.FischerSpace.equiv_symm_apply, map_smul,
    MvPolynomial.FischerSpace.equiv_symm_apply]

private lemma ofFischer_sum {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial.FischerSpace σ ℂ) :
    (∑ i ∈ s, f i).ofFischer = ∑ i ∈ s, (f i).ofFischer := by
  rw [← MvPolynomial.FischerSpace.equiv_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ MvPolynomial.FischerSpace.equiv_symm_apply (f i)

private lemma coeff_mv_add {σ : Type*} (p q : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp [AddMonoidAlgebra.coeff_add]

private lemma coeff_mv_sub {σ : Type*} (p q : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by simp [AddMonoidAlgebra.coeff_sub]

private lemma coeff_mv_neg {σ : Type*} (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (-p).coeff m = -p.coeff m := by simp [AddMonoidAlgebra.coeff_neg]

private lemma coeff_mv_smul {σ : Type*} (c : ℂ) (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (c • p).coeff m = c * p.coeff m := by simp

private lemma diag_weight_eq_of_fockRep_euler_diff {σ α β : Type*}
    [Fintype α] [Fintype β] (idx₁ : α → σ) (idx₂ : β → σ)
    {P : MvPolynomial.FischerSpace σ ℂ} {m : σ →₀ ℕ} (hm : m ∈ P.ofFischer.support)
    {μ : ℂ} (hbr : fockRep σ
      ((∑ a : α, X ℂ (idx₁ a) * D ℂ (idx₁ a)) -
        (∑ b : β, D ℂ (idx₂ b) * X ℂ (idx₂ b)) +
        (((Fintype.card α : ℂ) + Fintype.card β) / 2) • (1 : WeylAlgebra ℂ σ)) P = μ • P) :
    (∑ a : α, (m (idx₁ a) : ℂ)) - (∑ b : β, (m (idx₂ b) : ℂ)) +
      (((Fintype.card α : ℂ) - Fintype.card β) / 2) = μ := by
  classical
  have hof := congrArg (fun x : MvPolynomial.FischerSpace σ ℂ ↦ x.ofFischer.coeff m) hbr
  rw [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, map_sum, map_sum,
    LinearMap.sum_apply, LinearMap.sum_apply] at hof
  have h1 : (∑ a : α, fockRep σ (X ℂ (idx₁ a) * D ℂ (idx₁ a)) P).ofFischer =
      ∑ a : α, MvPolynomial.X (idx₁ a) * MvPolynomial.pderiv (idx₁ a) P.ofFischer := by
    rw [ofFischer_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, mul_apply_eq_comp, fockRep_D, fockRep_X,
      MvPolynomial.FischerSpace.ofFischer_toFischer, MvPolynomial.FischerSpace.ofFischer_toFischer]
  have h2 : (∑ b : β, fockRep σ (D ℂ (idx₂ b) * X ℂ (idx₂ b)) P).ofFischer =
      (∑ b : β, MvPolynomial.X (idx₂ b) * MvPolynomial.pderiv (idx₂ b) P.ofFischer) +
        (Fintype.card β : ℂ) • P.ofFischer := by
    rw [ofFischer_sum]
    have hterm : ∀ b : β,
        (fockRep σ (D ℂ (idx₂ b) * X ℂ (idx₂ b)) P).ofFischer =
          MvPolynomial.X (idx₂ b) * MvPolynomial.pderiv (idx₂ b) P.ofFischer + P.ofFischer :=
      fun b ↦ by
        rw [map_mul, mul_apply_eq_comp, fockRep_X, fockRep_D,
          MvPolynomial.FischerSpace.ofFischer_toFischer,
          MvPolynomial.FischerSpace.ofFischer_toFischer, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_self, one_mul, add_comm]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  have h3 : (fockRep σ
      ((((Fintype.card α : ℂ) + Fintype.card β) / 2) • (1 : WeylAlgebra ℂ σ)) P).ofFischer =
      (((Fintype.card α : ℂ) + Fintype.card β) / 2) • P.ofFischer := by
    simp only [map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self, ofFischer_smul]
  have hc1 := coeff_pairSum_diag_eq idx₁ P.ofFischer m
  have hc2 := coeff_pairSum_diag_eq idx₂ P.ofFischer m
  rw [ofFischer_add, ofFischer_sub, h1, h2, h3, ofFischer_smul, coeff_mv_add, coeff_mv_sub,
    coeff_mv_add, hc1, hc2, coeff_mv_smul, coeff_mv_smul, coeff_mv_smul] at hof
  have hcoeff : P.ofFischer.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hmul : ((∑ a : α, (m (idx₁ a) : ℂ)) - (∑ b : β, (m (idx₂ b) : ℂ)) +
      (((Fintype.card α : ℂ) - Fintype.card β) / 2)) * P.ofFischer.coeff m =
      μ * P.ofFischer.coeff m := by
    linear_combination hof
  exact mul_right_cancel₀ hcoeff hmul

private lemma diag_weight_eq_of_bracket_pqPos {p q r s : ℕ}
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    {μ : Fin p → ℂ}
    (hP : ∀ i : Fin p, weilPQPosLieHom p q r s (Matrix.single i i (1 : ℂ)) P = μ i • P)
    {m : ModeIndex p q r s →₀ ℕ} (hm : m ∈ P.ofFischer.support) (i : Fin p) :
    (∑ α : Fin r, (m (.inl i, .inl α) : ℂ)) -
      (∑ β : Fin s, (m (.inl i, .inr β) : ℂ)) + (((r : ℂ) - s) / 2) = μ i := by
  have hbr : fockRep (ModeIndex p q r s)
      (weilLieHomPQ p q r s (Matrix.fromBlocks (Matrix.single i i (1 : ℂ)) 0 0 0)) P =
      μ i • P := by
    simpa [← weilPQPosLieHom_apply] using hP i
  have hsingle : Matrix.fromBlocks (Matrix.single i i (1 : ℂ)) (0 : Matrix (Fin p) (Fin q) ℂ)
      (0 : Matrix (Fin q) (Fin p) ℂ) (0 : Matrix (Fin q) (Fin q) ℂ) =
      Matrix.single (.inl i) (.inl i) 1 := by
    ext (_ | _) (_ | _) <;> simp [Matrix.single_apply]
  rw [hsingle, weilLieHomPQ_single_inl_inl] at hbr
  simp only [↓reduceIte] at hbr
  have heq := diag_weight_eq_of_fockRep_euler_diff
    (fun α : Fin r ↦ ((.inl i, .inl α) : ModeIndex p q r s))
    (fun β : Fin s ↦ ((.inl i, .inr β) : ModeIndex p q r s)) hm
    (by simpa only [Fintype.card_fin] using hbr)
  simpa only [Fintype.card_fin] using heq

private lemma diag_weight_eq_of_bracket_pqNeg {p q r s : ℕ}
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    {ν : Fin q → ℂ}
    (hP : ∀ j : Fin q, weilPQNegLieHom p q r s (Matrix.single j j (1 : ℂ)) P = ν j • P)
    {m : ModeIndex p q r s →₀ ℕ} (hm : m ∈ P.ofFischer.support) (j : Fin q) :
    (∑ β : Fin s, (m (.inr j, .inr β) : ℂ)) -
      (∑ α : Fin r, (m (.inr j, .inl α) : ℂ)) + (((s : ℂ) - r) / 2) = ν j := by
  have hbr : fockRep (ModeIndex p q r s)
      (weilLieHomPQ p q r s (Matrix.fromBlocks 0 0 0 (Matrix.single j j (1 : ℂ)))) P =
      ν j • P := by
    simpa [← weilPQNegLieHom_apply] using hP j
  have hsingle : Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin p) (Fin q) ℂ)
      (0 : Matrix (Fin q) (Fin p) ℂ) (Matrix.single j j (1 : ℂ)) =
      Matrix.single (.inr j) (.inr j) 1 := by
    ext (_ | _) (_ | _) <;> simp [Matrix.single_apply]
  rw [hsingle, weilLieHomPQ_single_inr_inr] at hbr
  simp only [↓reduceIte] at hbr
  have heq := diag_weight_eq_of_fockRep_euler_diff
    (fun β : Fin s ↦ ((.inr j, .inr β) : ModeIndex p q r s))
    (fun α : Fin r ↦ ((.inr j, .inl α) : ModeIndex p q r s)) hm
    (by simpa only [Fintype.card_fin, neg_add_eq_sub, add_comm (r : ℂ)] using hbr)
  simpa only [Fintype.card_fin] using heq

private lemma diag_weight_eq_of_bracket_rsPos {p q r s : ℕ}
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    {μ : Fin r → ℂ}
    (hP : ∀ α : Fin r, weilRSPosLieHom p q r s (Matrix.single α α (1 : ℂ)) P = μ α • P)
    {m : ModeIndex p q r s →₀ ℕ} (hm : m ∈ P.ofFischer.support) (α : Fin r) :
    (∑ i : Fin p, (m (.inl i, .inl α) : ℂ)) -
      (∑ j : Fin q, (m (.inr j, .inl α) : ℂ)) + (((p : ℂ) - q) / 2) = μ α := by
  have hbr : fockRep (ModeIndex p q r s)
      (weilLieHomRS p q r s (Matrix.fromBlocks (Matrix.single α α (1 : ℂ)) 0 0 0)) P =
      μ α • P := by
    simpa [← weilRSPosLieHom_apply] using hP α
  have hsingle : Matrix.fromBlocks (Matrix.single α α (1 : ℂ)) (0 : Matrix (Fin r) (Fin s) ℂ)
      (0 : Matrix (Fin s) (Fin r) ℂ) (0 : Matrix (Fin s) (Fin s) ℂ) =
      Matrix.single (.inl α) (.inl α) 1 := by
    ext (_ | _) (_ | _) <;> simp [Matrix.single_apply]
  rw [hsingle, weilLieHomRS_single_inl_inl] at hbr
  simp only [↓reduceIte] at hbr
  have heq := diag_weight_eq_of_fockRep_euler_diff
    (fun i : Fin p ↦ ((.inl i, .inl α) : ModeIndex p q r s))
    (fun j : Fin q ↦ ((.inr j, .inl α) : ModeIndex p q r s)) hm
    (by simpa only [Fintype.card_fin] using hbr)
  simpa only [Fintype.card_fin] using heq

private lemma diag_weight_eq_of_bracket_rsNeg {p q r s : ℕ}
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    {ν : Fin s → ℂ}
    (hP : ∀ β : Fin s, weilRSNegLieHom p q r s (Matrix.single β β (1 : ℂ)) P = ν β • P)
    {m : ModeIndex p q r s →₀ ℕ} (hm : m ∈ P.ofFischer.support) (β : Fin s) :
    (∑ j : Fin q, (m (.inr j, .inr β) : ℂ)) -
      (∑ i : Fin p, (m (.inl i, .inr β) : ℂ)) + (((q : ℂ) - p) / 2) = ν β := by
  have hbr : fockRep (ModeIndex p q r s)
      (weilLieHomRS p q r s (Matrix.fromBlocks 0 0 0 (Matrix.single β β (1 : ℂ)))) P =
      ν β • P := by
    simpa [← weilRSNegLieHom_apply] using hP β
  have hsingle : Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℂ) (0 : Matrix (Fin r) (Fin s) ℂ)
      (0 : Matrix (Fin s) (Fin r) ℂ) (Matrix.single β β (1 : ℂ)) =
      Matrix.single (.inr β) (.inr β) 1 := by
    ext (_ | _) (_ | _) <;> simp [Matrix.single_apply]
  rw [hsingle, weilLieHomRS_single_inr_inr] at hbr
  simp only [↓reduceIte] at hbr
  have heq := diag_weight_eq_of_fockRep_euler_diff
    (fun j : Fin q ↦ ((.inr j, .inr β) : ModeIndex p q r s))
    (fun i : Fin p ↦ ((.inl i, .inr β) : ModeIndex p q r s)) hm
    (by simpa only [Fintype.card_fin, neg_add_eq_sub, add_comm (p : ℂ)] using hbr)
  simpa only [Fintype.card_fin] using heq

private lemma natAbs_sub_le_sum {n : ℕ} (l : TauCeti.DominantWeight n) (i : Fin n)
    {a b : ℕ} (hab : (a : ℂ) - (b : ℂ) = (l.1 i : ℂ)) :
    (posPart l).rowLen i.1 + (negPart l).rowLen (Fin.rev i).1 ≤ a + b := by
  have hint : (a : ℤ) - (b : ℤ) = l.1 i := by
    exact_mod_cast (by simpa using hab : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = ((l.1 i : ℤ) : ℂ))
  have hpos : (posPart l).rowLen i.1 = (l.1 i).toNat := posPart_rowLen l i
  have hneg : (negPart l).rowLen (Fin.rev i).1 = (-l.1 i).toNat := by
    simpa [Fin.rev_rev] using negPart_rowLen l (Fin.rev i)
  omega

private lemma sum_rowLen_nat {n : ℕ} (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    (∑ i : Fin n, μ.rowLen i.1) = μ.card := by
  have h := sum_rowLen_eq_card μ hμ
  exact Nat.cast_injective (R := ℂ) (by simpa using h)

private lemma sum_fin_rev_nat {n : ℕ} (f : Fin n → ℕ) :
    (∑ i : Fin n, f (Fin.rev i)) = ∑ i : Fin n, f i :=
  Fintype.sum_equiv Fin.revPerm (fun i ↦ f (Fin.rev i)) f fun _ ↦ rfl

private lemma monomial_degree_eq_of_isHomogeneous {σ : Type*} {p : MvPolynomial σ ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) {m : σ →₀ ℕ} (hm : m ∈ p.support) :
    m.sum (fun _ k ↦ k) = d := by
  have hw := hp (MvPolynomial.mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hw

/-- **Degree-minimality ($\mathrm{U}(p, q)$ side)**: any nonzero homogeneous polynomial
$P \in \mathcal{F}_d$ carrying the shifted diagonal Cartan weights of `w` on
$\mathfrak{gl}_p \oplus \mathfrak{gl}_q$ has particle degree $d \ge \mathrm{howeMinDegree}(w)$. -/
theorem howeMinDegree_le_of_weightVector_pq {p q r s d : ℕ} (w : AdmissibleKWeights p q r s)
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hP0 : P ≠ 0) (hPd : P ∈ particleSector (ModeIndex p q r s) d)
    (hPos : ∀ i : Fin p, weilPQPosLieHom p q r s (Matrix.single i i (1 : ℂ)) P =
      howeWeightPQPos p q r s w i • P)
    (hNeg : ∀ j : Fin q, weilPQNegLieHom p q r s (Matrix.single j j (1 : ℂ)) P =
      howeWeightPQNeg p q r s w j • P) :
    howeMinDegree p q r s w ≤ d := by
  have hof0 : P.ofFischer ≠ 0 := fun h ↦ hP0 (MvPolynomial.FischerSpace.ofFischer_injective
    (by rw [h, ← MvPolynomial.FischerSpace.toFischer_zero,
      MvPolynomial.FischerSpace.ofFischer_toFischer]))
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hof0
  have hp_le : ∀ i : Fin p,
      (posPart w.posWeight).rowLen i.1 + (negPart w.posWeight).rowLen (Fin.rev i).1 ≤
        (∑ α : Fin r, m (.inl i, .inl α)) + ∑ β : Fin s, m (.inl i, .inr β) := fun i ↦ by
    have hwt := diag_weight_eq_of_bracket_pqPos hPos hm i
    rw [howeWeightPQPos_def] at hwt
    refine natAbs_sub_le_sum w.posWeight i ?_
    push_cast
    linear_combination hwt
  have hq_le : ∀ j : Fin q,
      (posPart w.negWeight).rowLen j.1 + (negPart w.negWeight).rowLen (Fin.rev j).1 ≤
        (∑ β : Fin s, m (.inr j, .inr β)) + ∑ α : Fin r, m (.inr j, .inl α) := fun j ↦ by
    have hwt := diag_weight_eq_of_bracket_pqNeg hNeg hm j
    rw [howeWeightPQNeg_def] at hwt
    refine natAbs_sub_le_sum w.negWeight j ?_
    push_cast
    linear_combination hwt
  have hsum_p := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hp_le i
  have hsum_q := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hq_le j
  simp only [Finset.sum_add_distrib] at hsum_p hsum_q
  rw [sum_rowLen_nat _ (posPart_colLen_zero_le _),
    sum_fin_rev_nat (fun i : Fin p ↦ (negPart w.posWeight).rowLen i.1),
    sum_rowLen_nat _ (negPart_colLen_zero_le _)] at hsum_p
  rw [sum_rowLen_nat _ (posPart_colLen_zero_le _),
    sum_fin_rev_nat (fun j : Fin q ↦ (negPart w.negWeight).rowLen j.1),
    sum_rowLen_nat _ (negPart_colLen_zero_le _)] at hsum_q
  have hdeg : (∑ i : Fin p, ∑ α : Fin r, m (.inl i, .inl α)) +
      (∑ i : Fin p, ∑ β : Fin s, m (.inl i, .inr β)) +
      ((∑ j : Fin q, ∑ β : Fin s, m (.inr j, .inr β)) +
        ∑ j : Fin q, ∑ α : Fin r, m (.inr j, .inl α)) = d := by
    have htot : (∑ v : ModeIndex p q r s, m v) = d := by
      rw [← monomial_degree_eq_of_isHomogeneous (mem_particleSector_iff.mp hPd) hm,
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]
    rw [← htot, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    omega
  rw [howeMinDegree_def]
  omega

/-- **Degree-minimality ($\mathrm{U}(p, q)$ highest-weight vectors)**: any nonzero homogeneous
simultaneous highest-weight vector of weights `howeWeightPQPos` and `howeWeightPQNeg` has degree
at least `howeMinDegree p q r s w`. -/
theorem howeMinDegree_le_of_isGlHighestWeightVector_pq {p q r s d : ℕ}
    (w : AdmissibleKWeights p q r s)
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hPd : P ∈ particleSector (ModeIndex p q r s) d)
    (hPos : (@TauCeti.IsGlHighestWeightVector ℂ _ (Fin p) _ _ _ _ _ _
      (howeLieRingModulePQPos p q r s)) (howeWeightPQPos p q r s w) P)
    (hNeg : (@TauCeti.IsGlHighestWeightVector ℂ _ (Fin q) _ _ _ _ _ _
      (howeLieRingModulePQNeg p q r s)) (howeWeightPQNeg p q r s w) P) :
    howeMinDegree p q r s w ≤ d := by
  have hne : P ≠ 0 :=
    @TauCeti.IsGlHighestWeightVector.ne_zero _ _ (Fin p) _ _ _ _ _ _
      (howeLieRingModulePQPos p q r s) _ _ hPos
  have hPos' : ∀ i : Fin p,
      weilPQPosLieHom p q r s (Matrix.single i i (1 : ℂ)) P =
        howeWeightPQPos p q r s w i • P := fun i ↦ by
    rw [← howeLieRingModulePQPos_bracket]
    exact @TauCeti.IsGlHighestWeightVector.lie_single_self_eq_smul _ _ (Fin p) _ _ _ _ _ _
      (howeLieRingModulePQPos p q r s) _ _ hPos i
  have hNeg' : ∀ j : Fin q,
      weilPQNegLieHom p q r s (Matrix.single j j (1 : ℂ)) P =
        howeWeightPQNeg p q r s w j • P := fun j ↦ by
    rw [← howeLieRingModulePQNeg_bracket]
    exact @TauCeti.IsGlHighestWeightVector.lie_single_self_eq_smul _ _ (Fin q) _ _ _ _ _ _
      (howeLieRingModulePQNeg p q r s) _ _ hNeg j
  exact howeMinDegree_le_of_weightVector_pq w hne hPd hPos' hNeg'

/-- **Degree-minimality ($\mathrm{U}(r, s)$ side)**: any nonzero homogeneous polynomial
$P \in \mathcal{F}_d$ carrying the shifted diagonal Cartan weights of `w` on
$\mathfrak{gl}_r \oplus \mathfrak{gl}_s$ has degree $d \ge \mathrm{howeMinDegree}(w)$. -/
theorem howeMinDegree_le_of_weightVector_rs {p q r s d : ℕ} (w : AdmissibleKWeights p q r s)
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hP0 : P ≠ 0) (hPd : P ∈ particleSector (ModeIndex p q r s) d)
    (hPos : ∀ α : Fin r, weilRSPosLieHom p q r s (Matrix.single α α (1 : ℂ)) P =
      howeWeightRSPos p q r s w α • P)
    (hNeg : ∀ β : Fin s, weilRSNegLieHom p q r s (Matrix.single β β (1 : ℂ)) P =
      howeWeightRSNeg p q r s w β • P) :
    howeMinDegree p q r s w ≤ d := by
  have hof0 : P.ofFischer ≠ 0 := fun h ↦ hP0 (MvPolynomial.FischerSpace.ofFischer_injective
    (by rw [h, ← MvPolynomial.FischerSpace.toFischer_zero,
      MvPolynomial.FischerSpace.ofFischer_toFischer]))
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hof0
  let w' := howeLowestKTypeEquiv p q r s w
  have hr_le : ∀ α : Fin r,
      (posPart w'.posWeight).rowLen α.1 + (negPart w'.posWeight).rowLen (Fin.rev α).1 ≤
        (∑ i : Fin p, m (.inl i, .inl α)) + ∑ j : Fin q, m (.inr j, .inl α) := fun α ↦ by
    have hwt := diag_weight_eq_of_bracket_rsPos hPos hm α
    rw [howeWeightRSPos_def, howeWeightPQPos_def] at hwt
    refine natAbs_sub_le_sum w'.posWeight α ?_
    push_cast
    linear_combination hwt
  have hs_le : ∀ β : Fin s,
      (posPart w'.negWeight).rowLen β.1 + (negPart w'.negWeight).rowLen (Fin.rev β).1 ≤
        (∑ j : Fin q, m (.inr j, .inr β)) + ∑ i : Fin p, m (.inl i, .inr β) := fun β ↦ by
    have hwt := diag_weight_eq_of_bracket_rsNeg hNeg hm β
    rw [howeWeightRSNeg_def, howeWeightPQNeg_def] at hwt
    refine natAbs_sub_le_sum w'.negWeight β ?_
    push_cast
    linear_combination hwt
  have hsum_r := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) ↦ hr_le α
  have hsum_s := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) ↦ hs_le β
  simp only [Finset.sum_add_distrib] at hsum_r hsum_s
  rw [sum_rowLen_nat _ (posPart_colLen_zero_le _),
    sum_fin_rev_nat (fun α : Fin r ↦ (negPart w'.posWeight).rowLen α.1),
    sum_rowLen_nat _ (negPart_colLen_zero_le _)] at hsum_r
  rw [sum_rowLen_nat _ (posPart_colLen_zero_le _),
    sum_fin_rev_nat (fun β : Fin s ↦ (negPart w'.negWeight).rowLen β.1),
    sum_rowLen_nat _ (negPart_colLen_zero_le _)] at hsum_s
  dsimp only [w'] at hsum_r hsum_s
  have hdeg : (∑ α : Fin r, ∑ i : Fin p, m (.inl i, .inl α)) +
      (∑ α : Fin r, ∑ j : Fin q, m (.inr j, .inl α)) +
      ((∑ β : Fin s, ∑ j : Fin q, m (.inr j, .inr β)) +
        ∑ β : Fin s, ∑ i : Fin p, m (.inl i, .inr β)) = d := by
    have htot : (∑ v : ModeIndex p q r s, m v) = d := by
      rw [← monomial_degree_eq_of_isHomogeneous (mem_particleSector_iff.mp hPd) hm,
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]
    rw [← htot, Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have h1 := Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset (Fin r))) (f := fun i α ↦ m (.inl i, .inl α))
    have h2 := Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
      (t := (Finset.univ : Finset (Fin s))) (f := fun i β ↦ m (.inl i, .inr β))
    have h3 := Finset.sum_comm (s := (Finset.univ : Finset (Fin q)))
      (t := (Finset.univ : Finset (Fin r))) (f := fun j α ↦ m (.inr j, .inl α))
    have h4 := Finset.sum_comm (s := (Finset.univ : Finset (Fin q)))
      (t := (Finset.univ : Finset (Fin s))) (f := fun j β ↦ m (.inr j, .inr β))
    omega
  rw [← howeMinDegree_howeLowestKTypeEquiv p q r s w, howeMinDegree_def]
  omega

/-- **Degree-minimality ($\mathrm{U}(r, s)$ highest-weight vectors)**: any nonzero homogeneous
simultaneous highest-weight vector of weights `howeWeightRSPos` and `howeWeightRSNeg` has degree
at least `howeMinDegree p q r s w`. -/
theorem howeMinDegree_le_of_isGlHighestWeightVector_rs {p q r s d : ℕ}
    (w : AdmissibleKWeights p q r s)
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (hPd : P ∈ particleSector (ModeIndex p q r s) d)
    (hPos : (@TauCeti.IsGlHighestWeightVector ℂ _ (Fin r) _ _ _ _ _ _
      (howeLieRingModuleRSPos p q r s)) (howeWeightRSPos p q r s w) P)
    (hNeg : (@TauCeti.IsGlHighestWeightVector ℂ _ (Fin s) _ _ _ _ _ _
      (howeLieRingModuleRSNeg p q r s)) (howeWeightRSNeg p q r s w) P) :
    howeMinDegree p q r s w ≤ d := by
  have hne : P ≠ 0 :=
    @TauCeti.IsGlHighestWeightVector.ne_zero _ _ (Fin r) _ _ _ _ _ _
      (howeLieRingModuleRSPos p q r s) _ _ hPos
  have hPos' : ∀ α : Fin r,
      weilRSPosLieHom p q r s (Matrix.single α α (1 : ℂ)) P =
        howeWeightRSPos p q r s w α • P := fun α ↦ by
    rw [← howeLieRingModuleRSPos_bracket]
    exact @TauCeti.IsGlHighestWeightVector.lie_single_self_eq_smul _ _ (Fin r) _ _ _ _ _ _
      (howeLieRingModuleRSPos p q r s) _ _ hPos α
  have hNeg' : ∀ β : Fin s,
      weilRSNegLieHom p q r s (Matrix.single β β (1 : ℂ)) P =
        howeWeightRSNeg p q r s w β • P := fun β ↦ by
    rw [← howeLieRingModuleRSNeg_bracket]
    exact @TauCeti.IsGlHighestWeightVector.lie_single_self_eq_smul _ _ (Fin s) _ _ _ _ _ _
      (howeLieRingModuleRSNeg p q r s) _ _ hNeg β
  exact howeMinDegree_le_of_weightVector_rs w hne hPd hPos' hNeg'

end DegreeMinimality

/-! ### 3. Full $\mathfrak{gl}_{p+q} \times \mathfrak{gl}_{r+s}$ UEA Casimir -/

section InfinitesimalCharacter

/-- Non-global `LieRingModule` wrapper for the full $\mathfrak{gl}_{p+q}(\mathbb{C})$ oscillator
action on `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`. -/
@[instance_reducible]
noncomputable def howeLieRingModulePQ (p q r s : ℕ) :
    LieRingModule (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
      (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  LieRingModule.compLieHom _ ((fockRep (ModeIndex p q r s)).toLieHom.comp (weilLieHomPQ p q r s))

/-- Explicit `LieModule` proof for `howeLieRingModulePQ`. -/
theorem howeLieModulePQ (p q r s : ℕ) :
    @LieModule ℂ (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
      (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)
      _ _ _ _ _ (howeLieRingModulePQ p q r s) :=
  LieModule.compLieHom _ ((fockRep (ModeIndex p q r s)).toLieHom.comp (weilLieHomPQ p q r s))

/-- Non-global `LieRingModule` wrapper for the full $\mathfrak{gl}_{r+s}(\mathbb{C})$ oscillator
action on `MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ`. -/
@[instance_reducible]
noncomputable def howeLieRingModuleRS (p q r s : ℕ) :
    LieRingModule (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
      (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :=
  LieRingModule.compLieHom _ ((fockRep (ModeIndex p q r s)).toLieHom.comp (weilLieHomRS p q r s))

/-- Explicit `LieModule` proof for `howeLieRingModuleRS`. -/
theorem howeLieModuleRS (p q r s : ℕ) :
    @LieModule ℂ (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
      (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)
      _ _ _ _ _ (howeLieRingModuleRS p q r s) :=
  LieModule.compLieHom _ ((fockRep (ModeIndex p q r s)).toLieHom.comp (weilLieHomRS p q r s))

namespace PQ
end PQ
namespace RS
end RS

scoped[UnitaryHoweDuality.PQ] attribute [instance]
  UnitaryHoweDuality.howeLieRingModulePQ UnitaryHoweDuality.howeLieModulePQ
scoped[UnitaryHoweDuality.RS] attribute [instance]
  UnitaryHoweDuality.howeLieRingModuleRS UnitaryHoweDuality.howeLieModuleRS

open scoped UnitaryHoweDuality.PQ in
/-- The UEA representation of `TauCeti.glCasimir ℂ (Fin p ⊕ Fin q)` coincides with
`fockRep _ (casimirPQ p q r s)`. -/
theorem uea_glCasimir_pq_eq (p q r s : ℕ)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ
        (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
        (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)
        (TauCeti.glCasimir ℂ (Fin p ⊕ Fin q)) P =
      fockRep (ModeIndex p q r s) (casimirPQ p q r s) P := by
  rw [TauCeti.representation_glCasimir_apply, casimirPQ_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp]
  rfl

open scoped UnitaryHoweDuality.RS in
/-- The UEA representation of `TauCeti.glCasimir ℂ (Fin r ⊕ Fin s)` coincides with
`fockRep _ (casimirRS p q r s)`. -/
theorem uea_glCasimir_rs_eq (p q r s : ℕ)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ
        (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
        (MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ)
        (TauCeti.glCasimir ℂ (Fin r ⊕ Fin s)) P =
      fockRep (ModeIndex p q r s) (casimirRS p q r s) P := by
  rw [TauCeti.representation_glCasimir_apply, casimirRS_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp]
  rfl

/-- **Infinitesimal-character Casimir correspondence**: on any nonzero Fock-space vector $P$,
if the $\mathfrak{gl}_{p+q}$ Casimir acts with eigenvalue $\lambda_{\mathrm{PQ}}$, then the
$\mathfrak{gl}_{r+s}$ Casimir automatically acts on $P$ with eigenvalue
$\lambda_{\mathrm{PQ}} - \frac{(p + q)(r + s)((r + s) - (p + q))}{4}$, and conversely. -/
theorem howe_infinitesimal_character_match (p q r s : ℕ)
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ}
    (lamPQ : ℂ)
    (hPQ : fockRep (ModeIndex p q r s) (casimirPQ p q r s) P = lamPQ • P) :
    fockRep (ModeIndex p q r s) (casimirRS p q r s) P =
      (lamPQ - ((p + q : ℂ) * (r + s : ℂ) * ((r + s : ℂ) - (p + q : ℂ))) / 4) • P := by
  have hsub := fockRep_casimirPQ_sub_fockRep_casimirRS p q r s P
  rw [hPQ] at hsub
  rw [sub_smul]
  exact eq_sub_of_add_eq ((add_comm _ _).trans (sub_eq_iff_eq_add.mp hsub).symm)

theorem howe_infinitesimal_character_match_iff (p q r s : ℕ)
    {P : MvPolynomial.FischerSpace (ModeIndex p q r s) ℂ} (hP : P ≠ 0) (lamPQ lamRS : ℂ)
    (hPQ : fockRep (ModeIndex p q r s) (casimirPQ p q r s) P = lamPQ • P)
    (hRS : fockRep (ModeIndex p q r s) (casimirRS p q r s) P = lamRS • P) :
    lamPQ - lamRS = ((p + q : ℂ) * (r + s : ℂ) * ((r + s : ℂ) - (p + q : ℂ))) / 4 := by
  have hsub := fockRep_casimirPQ_sub_fockRep_casimirRS p q r s P
  rw [hPQ, hRS, ← sub_smul] at hsub
  exact smul_left_injective ℂ hP hsub

private lemma casimirPQ_q_zero_eq (p r s : ℕ)
    (P : MvPolynomial.FischerSpace (ModeIndex p 0 r s) ℂ) :
    fockRep (ModeIndex p 0 r s) (casimirPQ p 0 r s) P =
      (@TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin p) (Fin p) ℂ) _ _ _
        (MvPolynomial.FischerSpace (ModeIndex p 0 r s) ℂ) _ _
        (howeLieRingModulePQPos p 0 r s) (howeLieModulePQPos p 0 r s))
        (TauCeti.glCasimir ℂ (Fin p)) P := by
  rw [casimirPQ_def, Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero, map_sum,
    LinearMap.sum_apply, TauCeti.representation_glCasimir_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp]
  have hmk : ∀ a b : Fin p,
      Matrix.single (.inl a : Fin p ⊕ Fin 0) (.inl b) (1 : ℂ) =
        Matrix.fromBlocks (Matrix.single a b (1 : ℂ)) 0 0 0 := fun a b ↦ by
    ext (_ | j) (_ | j')
    · simp [Matrix.single_apply]
    · exact Fin.elim0 j'
    · exact Fin.elim0 j
    · exact Fin.elim0 j
  simp only [howeLieRingModulePQPos_bracket, weilPQPosLieHom_apply, hmk]

private lemma casimirRS_s_zero_eq (p q r : ℕ)
    (P : MvPolynomial.FischerSpace (ModeIndex p q r 0) ℂ) :
    fockRep (ModeIndex p q r 0) (casimirRS p q r 0) P =
      (@TauCeti.UniversalEnvelopingAlgebra.representation ℂ (Matrix (Fin r) (Fin r) ℂ) _ _ _
        (MvPolynomial.FischerSpace (ModeIndex p q r 0) ℂ) _ _
        (howeLieRingModuleRSPos p q r 0) (howeLieModuleRSPos p q r 0))
        (TauCeti.glCasimir ℂ (Fin r)) P := by
  rw [casimirRS_def, Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero, map_sum,
    LinearMap.sum_apply, TauCeti.representation_glCasimir_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun α' _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp]
  have hmk : ∀ a b : Fin r,
      Matrix.single (.inl a : Fin r ⊕ Fin 0) (.inl b) (1 : ℂ) =
        Matrix.fromBlocks (Matrix.single a b (1 : ℂ)) 0 0 0 := fun a b ↦ by
    ext (_ | j) (_ | j')
    · simp [Matrix.single_apply]
    · exact Fin.elim0 j'
    · exact Fin.elim0 j
    · exact Fin.elim0 j
  simp only [howeLieRingModuleRSPos_bracket, weilRSPosLieHom_apply, hmk]

/-- When $q = 0$ ($\mathrm{U}(p, 0) = \mathrm{U}(p)$ compact), `howeHighestWeightPoly p 0 r s w`
is a simultaneous eigenvector of BOTH full noncompact Casimirs `casimirPQ` and `casimirRS`. -/
theorem fockRep_casimirPQ_and_casimirRS_of_q_zero (p r s : ℕ)
    (w : AdmissibleKWeights p 0 r s) :
    fockRep (ModeIndex p 0 r s) (casimirPQ p 0 r s) (howeHighestWeightPoly p 0 r s w) =
      howeCasimirPQPos p 0 r s w • howeHighestWeightPoly p 0 r s w ∧
    fockRep (ModeIndex p 0 r s) (casimirRS p 0 r s) (howeHighestWeightPoly p 0 r s w) =
      (howeCasimirPQPos p 0 r s w -
        ((p : ℂ) * ((r : ℂ) + s) * ((r : ℂ) + s - p)) / 4) •
        howeHighestWeightPoly p 0 r s w := by
  have hPQ : fockRep (ModeIndex p 0 r s) (casimirPQ p 0 r s) (howeHighestWeightPoly p 0 r s w) =
      howeCasimirPQPos p 0 r s w • howeHighestWeightPoly p 0 r s w := by
    rw [casimirPQ_q_zero_eq]
    exact howeCasimirPQPos_eigenvalue p 0 r s w
  have hRS := howe_infinitesimal_character_match p 0 r s (howeCasimirPQPos p 0 r s w) hPQ
  simpa using And.intro hPQ hRS

/-- When $s = 0$ ($\mathrm{U}(r, 0) = \mathrm{U}(r)$ compact), `howeHighestWeightPoly p q r 0 w`
is a simultaneous eigenvector of BOTH full noncompact Casimirs `casimirRS` and `casimirPQ`. -/
theorem fockRep_casimirRS_and_casimirPQ_of_s_zero (p q r : ℕ)
    (w : AdmissibleKWeights p q r 0) :
    fockRep (ModeIndex p q r 0) (casimirRS p q r 0) (howeHighestWeightPoly p q r 0 w) =
      howeCasimirRSPos p q r 0 w • howeHighestWeightPoly p q r 0 w ∧
    fockRep (ModeIndex p q r 0) (casimirPQ p q r 0) (howeHighestWeightPoly p q r 0 w) =
      (howeCasimirRSPos p q r 0 w +
        (((p : ℂ) + q) * r * (r - ((p : ℂ) + q))) / 4) •
        howeHighestWeightPoly p q r 0 w := by
  have hRS : fockRep (ModeIndex p q r 0) (casimirRS p q r 0) (howeHighestWeightPoly p q r 0 w) =
      howeCasimirRSPos p q r 0 w • howeHighestWeightPoly p q r 0 w := by
    rw [casimirRS_s_zero_eq]
    exact howeCasimirRSPos_eigenvalue p q r 0 w
  have hsub := fockRep_casimirPQ_sub_fockRep_casimirRS p q r 0 (howeHighestWeightPoly p q r 0 w)
  rw [hRS] at hsub
  simp only [Nat.cast_zero, add_zero] at hsub
  have hPQ : fockRep (ModeIndex p q r 0) (casimirPQ p q r 0) (howeHighestWeightPoly p q r 0 w) =
      (howeCasimirRSPos p q r 0 w +
        (((p : ℂ) + q) * r * (r - ((p : ℂ) + q))) / 4) •
        howeHighestWeightPoly p q r 0 w := by
    rw [add_smul, ← sub_add_cancel (fockRep (ModeIndex p q r 0) (casimirPQ p q r 0)
      (howeHighestWeightPoly p q r 0 w)) (howeCasimirRSPos p q r 0 w •
      howeHighestWeightPoly p q r 0 w), hsub, add_comm]
  exact ⟨hRS, hPQ⟩

private lemma sum_diag_single_eq_one (n : ℕ) :
    (∑ i : Fin n, Matrix.single i i (1 : ℂ)) = 1 := by
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  · rw [Finset.sum_eq_zero fun k _ ↦ ?_]
    · simp [hij]
    · by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

/-- Central element eigenvalue on `howeHighestWeightPoly`: both `centralPQ` and `centralRS` act by
the common central weight sum. -/
theorem centralPQ_eigenvalue_howeHighestWeightPoly (p q r s : ℕ)
    (w : AdmissibleKWeights p q r s) :
    fockRep (ModeIndex p q r s) (centralPQ p q r s) (howeHighestWeightPoly p q r s w) =
      ((∑ i : Fin p, howeWeightPQPos p q r s w i) +
        (∑ j : Fin q, howeWeightPQNeg p q r s w j)) • howeHighestWeightPoly p q r s w := by
  have h1 : (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) =
      Matrix.fromBlocks (∑ i : Fin p, Matrix.single i i (1 : ℂ)) 0 0 0 +
      Matrix.fromBlocks 0 0 0 (∑ j : Fin q, Matrix.single j j (1 : ℂ)) := by
    rw [sum_diag_single_eq_one, sum_diag_single_eq_one]
    ext (_ | _) (_ | _) <;> simp [Matrix.one_apply]
  rw [centralPQ_def, h1, map_add, map_add, LinearMap.add_apply]
  have hpos : fockRep (ModeIndex p q r s)
      (weilLieHomPQ p q r s (Matrix.fromBlocks (∑ i : Fin p, Matrix.single i i 1) 0 0 0))
      (howeHighestWeightPoly p q r s w) =
      (∑ i : Fin p, howeWeightPQPos p q r s w i) • howeHighestWeightPoly p q r s w := by
    have hfb : Matrix.fromBlocks (∑ i : Fin p, Matrix.single i i (1 : ℂ))
        (0 : Matrix (Fin p) (Fin q) ℂ) (0 : Matrix (Fin q) (Fin p) ℂ) 0 =
        ∑ i : Fin p, Matrix.fromBlocks (Matrix.single i i 1) 0 0 0 := by
      ext (_ | _) (_ | _) <;> simp
    rw [hfb, map_sum, map_sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← weilPQPosLieHom_apply, ← howeLieRingModulePQPos_bracket]
    exact @TauCeti.IsGlHighestWeightVector.lie_single_self_eq_smul _ _ (Fin p) _ _ _ _ _ _
      (howeLieRingModulePQPos p q r s) _ _
      (isGlHighestWeightVector_howeHighestWeightPoly_pqPos p q r s w) i
  have hneg : fockRep (ModeIndex p q r s)
      (weilLieHomPQ p q r s (Matrix.fromBlocks 0 0 0 (∑ j : Fin q, Matrix.single j j 1)))
      (howeHighestWeightPoly p q r s w) =
      (∑ j : Fin q, howeWeightPQNeg p q r s w j) • howeHighestWeightPoly p q r s w := by
    have hfb : Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) (0 : Matrix (Fin p) (Fin q) ℂ)
        (0 : Matrix (Fin q) (Fin p) ℂ) (∑ j : Fin q, Matrix.single j j (1 : ℂ)) =
        ∑ j : Fin q, Matrix.fromBlocks 0 0 0 (Matrix.single j j 1) := by
      ext (_ | _) (_ | _) <;> simp
    rw [hfb, map_sum, map_sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← weilPQNegLieHom_apply, ← howeLieRingModulePQNeg_bracket]
    exact @TauCeti.IsGlHighestWeightVector.lie_single_self_eq_smul _ _ (Fin q) _ _ _ _ _ _
      (howeLieRingModulePQNeg p q r s) _ _
      (isGlHighestWeightVector_howeHighestWeightPoly_pqNeg p q r s w) j
  rw [hpos, hneg, ← add_smul]

end InfinitesimalCharacter

/-! ### 4. Explicit Joint-Harmonic Highest-Weight & Casimir Tables -/

section WitnessTables

private lemma posPart_rowLen_fin2_zero (l : TauCeti.DominantWeight 2) :
    (posPart l).rowLen 0 = (l.1 0).toNat := by simpa using posPart_rowLen l 0

private lemma posPart_rowLen_fin2_one (l : TauCeti.DominantWeight 2) :
    (posPart l).rowLen 1 = (l.1 1).toNat := by simpa using posPart_rowLen l 1

private lemma negPart_rowLen_fin2_zero (l : TauCeti.DominantWeight 2) :
    (negPart l).rowLen 0 = (-l.1 1).toNat := by simpa using negPart_rowLen l 0

private lemma negPart_rowLen_fin2_one (l : TauCeti.DominantWeight 2) :
    (negPart l).rowLen 1 = (-l.1 0).toNat := by simpa using negPart_rowLen l 1

private lemma posPart_rowLen_fin1_zero (l : TauCeti.DominantWeight 1) :
    (posPart l).rowLen 0 = (l.1 0).toNat := by simpa using posPart_rowLen l 0

private lemma negPart_rowLen_fin1_zero (l : TauCeti.DominantWeight 1) :
    (negPart l).rowLen 0 = (-l.1 0).toNat := by simpa using negPart_rowLen l 0

private lemma domWeight_apply_eq_rowLen_sub {n : ℕ} (l : TauCeti.DominantWeight n) (i : Fin n) :
    l.1 i = ((posPart l).rowLen i.1 : ℤ) - ((negPart l).rowLen (Fin.rev i).1 : ℤ) := by
  have h := congrArg (fun x : TauCeti.DominantWeight n ↦ x.1 i)
    (compositeWeight_posPart_negPart n l)
  rw [compositeWeight_apply] at h
  exact h.symm

private lemma zero_colLen_zero_of_rowLen_zero {μ : YoungDiagram} (h0 : μ.rowLen 0 = 0) :
    μ.colLen 0 = 0 := by
  by_contra hne
  have := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
  omega

private lemma colLen_zero_eq_one_of_rowLen {μ : YoungDiagram} (h0 : 0 < μ.rowLen 0)
    (h1 : μ.rowLen 1 = 0) : μ.colLen 0 = 1 := by
  have hm0 : ((0 : ℕ), 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr h0
  have hm1 : ¬((1 : ℕ), 0) ∈ μ := fun hc ↦ by
    have := YoungDiagram.mem_iff_lt_rowLen.mp hc; omega
  have hl0 := YoungDiagram.mem_iff_lt_colLen.mp hm0
  have hl1 : ¬(1 < μ.colLen 0) := fun hc ↦ hm1 (YoungDiagram.mem_iff_lt_colLen.mpr hc)
  omega

private lemma card_fin2_eq {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2) :
    μ.card = μ.rowLen 0 + μ.rowLen 1 := by
  have hsr := sum_rowLen_eq_card μ hμ
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hsr
  exact Nat.cast_injective (R := ℂ) (by rw [Nat.cast_add]; exact hsr.symm)

private lemma card_fin1_eq {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 1) :
    μ.card = μ.rowLen 0 := by
  have hsr := sum_rowLen_eq_card μ hμ
  rw [Fin.sum_univ_one, Fin.val_zero] at hsr
  exact Nat.cast_injective (R := ℂ) hsr.symm

private lemma minDegree_u20_u11_eq (w : AdmissibleKWeights 2 0 1 1) :
    howeMinDegree 2 0 1 1 w =
      (w.posWeight.1 0).toNat + (w.posWeight.1 1).toNat +
        (-w.posWeight.1 1).toNat + (-w.posWeight.1 0).toNat := by
  have h0 : (posPart (0 : TauCeti.DominantWeight 0)).card = 0 := by
    have hle := Nat.eq_zero_of_le_zero (posPart_colLen_zero_le (0 : TauCeti.DominantWeight 0))
    have hsr := sum_rowLen_eq_card (posPart (0 : TauCeti.DominantWeight 0)) hle.le
    rw [Fin.sum_univ_zero] at hsr
    exact Nat.cast_injective (R := ℂ) (by simpa using hsr.symm)
  have h1 : (negPart (0 : TauCeti.DominantWeight 0)).card = 0 := by
    have hle := Nat.eq_zero_of_le_zero (negPart_colLen_zero_le (0 : TauCeti.DominantWeight 0))
    have hsr := sum_rowLen_eq_card (negPart (0 : TauCeti.DominantWeight 0)) hle.le
    rw [Fin.sum_univ_zero] at hsr
    exact Nat.cast_injective (R := ℂ) (by simpa using hsr.symm)
  have hw0 : w.negWeight = 0 := by ext j; exact Fin.elim0 j
  rw [howeMinDegree_def, hw0, h0, h1, card_fin2_eq (posPart_colLen_zero_le _),
    card_fin2_eq (negPart_colLen_zero_le _), posPart_rowLen_fin2_zero, posPart_rowLen_fin2_one,
    negPart_rowLen_fin2_zero, negPart_rowLen_fin2_one]
  omega

private lemma rsWeights_u20_u11_eq (w : AdmissibleKWeights 2 0 1 1) :
    howeWeightRSPos 2 0 1 1 w = ![((w.posWeight.1 0).toNat : ℂ) + 1] ∧
    howeWeightRSNeg 2 0 1 1 w = ![-(((-w.posWeight.1 1).toNat : ℂ) + 1)] := by
  have hw0 : w.negWeight = 0 := by ext j; exact Fin.elim0 j
  constructor
  · ext α; fin_cases α
    rw [howeWeightRSPos_def, howeWeightPQPos_def, domWeight_apply_eq_rowLen_sub]
    simp only [howeLowestKTypeEquiv_posPart_posWeight, howeLowestKTypeEquiv_negPart_posWeight,
      posPart_rowLen_fin2_zero, hw0,
      negPart_rowLen_eq_zero_of_le (0 : TauCeti.DominantWeight 0) (Nat.zero_le _),
      Int.cast_natCast, Nat.cast_zero, sub_zero, Matrix.cons_val_fin_one]
    push_cast; ring
  · ext β; fin_cases β
    rw [howeWeightRSNeg_def, howeWeightPQNeg_def, domWeight_apply_eq_rowLen_sub]
    simp only [howeLowestKTypeEquiv_posPart_negWeight, howeLowestKTypeEquiv_negPart_negWeight,
      hw0, posPart_rowLen_eq_zero_of_le (0 : TauCeti.DominantWeight 0) (Nat.zero_le _)]
    have hrv : (Fin.rev (⟨0, by decide⟩ : Fin 1)).1 = 0 := rfl
    rw [hrv, negPart_rowLen_fin2_zero]
    simp only [Nat.cast_zero, zero_sub, Matrix.cons_val_fin_one]
    push_cast; ring

private lemma casimirRS_u20_u11_eq (w : AdmissibleKWeights 2 0 1 1) :
    howeCasimirRS 2 0 1 1 w =
      (((w.posWeight.1 0).toNat : ℂ) + 1) ^ 2 + (((-w.posWeight.1 1).toNat : ℂ) + 1) ^ 2 := by
  have ⟨hP, hN⟩ := rsWeights_u20_u11_eq w
  rw [howeCasimirRS_def, howeCasimirPQ_def, howeCasimirPQPos_def, howeCasimirPQNeg_def,
    Fin.sum_univ_one, Fin.sum_univ_one, ← howeWeightRSPos_def, ← howeWeightRSNeg_def, hP, hN]
  simp; ring

/-- **Explicit joint-harmonic highest-weight and Casimir table for $(\mathrm{U}(2, 0),
\mathrm{U}(1, 1))$**: verifies 4 admissible weights `![0, 0]`, `![1, 0]`, `![1, -1]`, and
`![2, -1]` simultaneously — checking nonzero joint harmonics, minimal degrees (`0, 1, 2, 3`),
all shifted highest weights on $\mathfrak{gl}_2 \oplus \mathfrak{gl}_1 \oplus \mathfrak{gl}_1$,
and exact compact and full noncompact `casimirPQ` / `casimirRS` eigenvalues (`casimirPQ = casimirRS`
since $p + q = 2 = r + s$). -/
theorem witness_howe_table_u20_u11 :
    (∃ w0 : AdmissibleKWeights 2 0 1 1,
      w0.posWeight.1 = ![0, 0] ∧ howeMinDegree 2 0 1 1 w0 = 0 ∧
      howeHighestWeightPoly 2 0 1 1 w0 ∈
        jointHarmonicsSubmodule 2 0 1 1 ⊓ particleSector (ModeIndex 2 0 1 1) 0 ∧
      howeWeightPQPos 2 0 1 1 w0 = ![0, 0] ∧
      howeWeightRSPos 2 0 1 1 w0 = ![1] ∧ howeWeightRSNeg 2 0 1 1 w0 = ![-1] ∧
      howeCasimirPQPos 2 0 1 1 w0 = 0 ∧ howeCasimirRS 2 0 1 1 w0 = 2 ∧
      fockRep (ModeIndex 2 0 1 1) (casimirRS 2 0 1 1) (howeHighestWeightPoly 2 0 1 1 w0) = 0) ∧
    (∃ w1 : AdmissibleKWeights 2 0 1 1,
      w1.posWeight.1 = ![1, 0] ∧ howeMinDegree 2 0 1 1 w1 = 1 ∧
      howeHighestWeightPoly 2 0 1 1 w1 ∈
        jointHarmonicsSubmodule 2 0 1 1 ⊓ particleSector (ModeIndex 2 0 1 1) 1 ∧
      howeWeightPQPos 2 0 1 1 w1 = ![1, 0] ∧
      howeWeightRSPos 2 0 1 1 w1 = ![2] ∧ howeWeightRSNeg 2 0 1 1 w1 = ![-1] ∧
      howeCasimirPQPos 2 0 1 1 w1 = 2 ∧ howeCasimirRS 2 0 1 1 w1 = 5 ∧
      fockRep (ModeIndex 2 0 1 1) (casimirPQ 2 0 1 1) (howeHighestWeightPoly 2 0 1 1 w1) =
        (2 : ℂ) • howeHighestWeightPoly 2 0 1 1 w1 ∧
      fockRep (ModeIndex 2 0 1 1) (casimirRS 2 0 1 1) (howeHighestWeightPoly 2 0 1 1 w1) =
        (2 : ℂ) • howeHighestWeightPoly 2 0 1 1 w1) ∧
    (∃ w2 : AdmissibleKWeights 2 0 1 1,
      w2.posWeight.1 = ![1, -1] ∧ howeMinDegree 2 0 1 1 w2 = 2 ∧
      howeHighestWeightPoly 2 0 1 1 w2 ∈
        jointHarmonicsSubmodule 2 0 1 1 ⊓ particleSector (ModeIndex 2 0 1 1) 2 ∧
      howeWeightPQPos 2 0 1 1 w2 = ![1, -1] ∧
      howeWeightRSPos 2 0 1 1 w2 = ![2] ∧ howeWeightRSNeg 2 0 1 1 w2 = ![-2] ∧
      howeCasimirPQPos 2 0 1 1 w2 = 4 ∧ howeCasimirRS 2 0 1 1 w2 = 8 ∧
      fockRep (ModeIndex 2 0 1 1) (casimirPQ 2 0 1 1) (howeHighestWeightPoly 2 0 1 1 w2) =
        (4 : ℂ) • howeHighestWeightPoly 2 0 1 1 w2 ∧
      fockRep (ModeIndex 2 0 1 1) (casimirRS 2 0 1 1) (howeHighestWeightPoly 2 0 1 1 w2) =
        (4 : ℂ) • howeHighestWeightPoly 2 0 1 1 w2) ∧
    (∃ w3 : AdmissibleKWeights 2 0 1 1,
      w3.posWeight.1 = ![2, -1] ∧ howeMinDegree 2 0 1 1 w3 = 3 ∧
      howeHighestWeightPoly 2 0 1 1 w3 ∈
        jointHarmonicsSubmodule 2 0 1 1 ⊓ particleSector (ModeIndex 2 0 1 1) 3 ∧
      howeWeightPQPos 2 0 1 1 w3 = ![2, -1] ∧
      howeWeightRSPos 2 0 1 1 w3 = ![3] ∧ howeWeightRSNeg 2 0 1 1 w3 = ![-2] ∧
      howeCasimirPQPos 2 0 1 1 w3 = 8 ∧ howeCasimirRS 2 0 1 1 w3 = 13 ∧
      fockRep (ModeIndex 2 0 1 1) (casimirPQ 2 0 1 1) (howeHighestWeightPoly 2 0 1 1 w3) =
        (8 : ℂ) • howeHighestWeightPoly 2 0 1 1 w3 ∧
      fockRep (ModeIndex 2 0 1 1) (casimirRS 2 0 1 1) (howeHighestWeightPoly 2 0 1 1 w3) =
        (8 : ℂ) • howeHighestWeightPoly 2 0 1 1 w3) := by
  let lp0 : TauCeti.DominantWeight 2 := ⟨![0, 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let lp1 : TauCeti.DominantWeight 2 := ⟨![1, 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let lp2 : TauCeti.DominantWeight 2 := ⟨![1, -1], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let lp3 : TauCeti.DominantWeight 2 := ⟨![2, -1], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hcol0p : (posPart lp0).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [posPart_rowLen_fin2_zero, lp0])
  have hcol0n : (negPart lp0).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [negPart_rowLen_fin2_zero, lp0])
  have hcol1p : (posPart lp1).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [posPart_rowLen_fin2_zero, lp1]) (by simp [posPart_rowLen_fin2_one, lp1])
  have hcol1n : (negPart lp1).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [negPart_rowLen_fin2_zero, lp1])
  have hcol2p : (posPart lp2).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [posPart_rowLen_fin2_zero, lp2]) (by simp [posPart_rowLen_fin2_one, lp2])
  have hcol2n : (negPart lp2).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [negPart_rowLen_fin2_zero, lp2]) (by simp [negPart_rowLen_fin2_one, lp2])
  have hcol3p : (posPart lp3).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [posPart_rowLen_fin2_zero, lp3]) (by simp [posPart_rowLen_fin2_one, lp3])
  have hcol3n : (negPart lp3).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [negPart_rowLen_fin2_zero, lp3]) (by simp [negPart_rowLen_fin2_one, lp3])
  have hz0 := Nat.eq_zero_of_le_zero (negPart_colLen_zero_le (0 : TauCeti.DominantWeight 0))
  have hz1 := Nat.eq_zero_of_le_zero (posPart_colLen_zero_le (0 : TauCeti.DominantWeight 0))
  let w0 : AdmissibleKWeights 2 0 1 1 :=
    ⟨lp0, 0, by rw [hcol0p, hz0]; omega, by rw [hcol0n, hz1]; omega⟩
  let w1 : AdmissibleKWeights 2 0 1 1 :=
    ⟨lp1, 0, by rw [hcol1p, hz0], by rw [hcol1n, hz1]; omega⟩
  let w2 : AdmissibleKWeights 2 0 1 1 :=
    ⟨lp2, 0, by rw [hcol2p, hz0], by rw [hcol2n, hz1]⟩
  let w3 : AdmissibleKWeights 2 0 1 1 :=
    ⟨lp3, 0, by rw [hcol3p, hz0], by rw [hcol3n, hz1]⟩
  have hmem : ∀ (w : AdmissibleKWeights 2 0 1 1) (d : ℕ), howeMinDegree 2 0 1 1 w = d →
      howeHighestWeightPoly 2 0 1 1 w ∈
        jointHarmonicsSubmodule 2 0 1 1 ⊓ particleSector (ModeIndex 2 0 1 1) d :=
    fun w d hd ↦ ⟨howeHighestWeightPoly_mem_jointHarmonicsSubmodule _ _ _ _ _,
      hd ▸ howeHighestWeightPoly_mem_particleSector_minDegree 2 0 1 1 w⟩
  refine ⟨⟨w0, rfl, ?_, hmem w0 0 (by simp [minDegree_u20_u11_eq, w0, lp0]), ?_,
            (rsWeights_u20_u11_eq w0).1.trans (by simp [w0, lp0]),
            (rsWeights_u20_u11_eq w0).2.trans (by simp [w0, lp0]), ?_, ?_, ?_⟩,
          ⟨w1, rfl, ?_, hmem w1 1 (by simp [minDegree_u20_u11_eq, w1, lp1]), ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩,
          ⟨w2, rfl, ?_, hmem w2 2 (by simp [minDegree_u20_u11_eq, w2, lp2]), ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩,
          ⟨w3, rfl, ?_, hmem w3 3 (by simp [minDegree_u20_u11_eq, w3, lp3]), ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩⟩
  · simp [minDegree_u20_u11_eq, w0, lp0]
  · ext i; fin_cases i <;> simp [howeWeightPQPos_def, w0, lp0]
  · rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w0, lp0]
  · rw [casimirRS_u20_u11_eq]; simp [w0, lp0]; norm_num
  · have hcas := (fockRep_casimirPQ_and_casimirRS_of_q_zero 2 1 1 w0).2
    have hval : howeCasimirPQPos 2 0 1 1 w0 = 0 := by
      rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w0, lp0]
    rw [hval] at hcas; push_cast at hcas; norm_num at hcas; exact hcas
  · simp [minDegree_u20_u11_eq, w1, lp1]
  · ext i; fin_cases i <;> simp [howeWeightPQPos_def, w1, lp1]
  · rw [(rsWeights_u20_u11_eq w1).1]; simp [w1, lp1]; norm_num
  · rw [(rsWeights_u20_u11_eq w1).2]; simp [w1, lp1]
  · rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w1, lp1]
  · rw [casimirRS_u20_u11_eq]; simp [w1, lp1]; norm_num
  · have hcas := (fockRep_casimirPQ_and_casimirRS_of_q_zero 2 1 1 w1).1
    have hval : howeCasimirPQPos 2 0 1 1 w1 = 2 := by
      rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w1, lp1]
    rwa [hval] at hcas
  · have hcas := (fockRep_casimirPQ_and_casimirRS_of_q_zero 2 1 1 w1).2
    have hval : howeCasimirPQPos 2 0 1 1 w1 = 2 := by
      rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w1, lp1]
    rw [hval] at hcas; push_cast at hcas; norm_num at hcas; exact hcas
  · simp [minDegree_u20_u11_eq, w2, lp2]
  · ext i; fin_cases i <;> simp [howeWeightPQPos_def, w2, lp2]
  · rw [(rsWeights_u20_u11_eq w2).1]; simp [w2, lp2]; norm_num
  · rw [(rsWeights_u20_u11_eq w2).2]; simp [w2, lp2]; norm_num
  · rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w2, lp2]; norm_num
  · rw [casimirRS_u20_u11_eq]; simp [w2, lp2]; norm_num
  · have hcas := (fockRep_casimirPQ_and_casimirRS_of_q_zero 2 1 1 w2).1
    have hval : howeCasimirPQPos 2 0 1 1 w2 = 4 := by
      rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w2, lp2]; norm_num
    rwa [hval] at hcas
  · have hcas := (fockRep_casimirPQ_and_casimirRS_of_q_zero 2 1 1 w2).2
    have hval : howeCasimirPQPos 2 0 1 1 w2 = 4 := by
      rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w2, lp2]; norm_num
    rw [hval] at hcas; push_cast at hcas; norm_num at hcas; exact hcas
  · simp [minDegree_u20_u11_eq, w3, lp3]
  · ext i; fin_cases i <;> simp [howeWeightPQPos_def, w3, lp3]
  · rw [(rsWeights_u20_u11_eq w3).1]; simp [w3, lp3]; norm_num
  · rw [(rsWeights_u20_u11_eq w3).2]; simp [w3, lp3]; norm_num
  · rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w3, lp3]; norm_num
  · rw [casimirRS_u20_u11_eq]; simp [w3, lp3]; norm_num
  · have hcas := (fockRep_casimirPQ_and_casimirRS_of_q_zero 2 1 1 w3).1
    have hval : howeCasimirPQPos 2 0 1 1 w3 = 8 := by
      rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w3, lp3]; norm_num
    rwa [hval] at hcas
  · have hcas := (fockRep_casimirPQ_and_casimirRS_of_q_zero 2 1 1 w3).2
    have hval : howeCasimirPQPos 2 0 1 1 w3 = 8 := by
      rw [howeCasimirPQPos_def, Fin.sum_univ_two]; simp [howeWeightPQPos_def, w3, lp3]; norm_num
    rw [hval] at hcas; push_cast at hcas; norm_num at hcas; exact hcas

private lemma minDegree_u21_u21_eq (w : AdmissibleKWeights 2 1 2 1) :
    howeMinDegree 2 1 2 1 w =
      (w.posWeight.1 0).toNat + (w.posWeight.1 1).toNat +
        (-w.posWeight.1 1).toNat + (-w.posWeight.1 0).toNat +
        (-w.negWeight.1 0).toNat + (w.negWeight.1 0).toNat := by
  rw [howeMinDegree_def, card_fin2_eq (posPart_colLen_zero_le _),
    card_fin2_eq (negPart_colLen_zero_le _), card_fin1_eq (negPart_colLen_zero_le _),
    card_fin1_eq (posPart_colLen_zero_le _), posPart_rowLen_fin2_zero, posPart_rowLen_fin2_one,
    negPart_rowLen_fin2_zero, negPart_rowLen_fin2_one, negPart_rowLen_fin1_zero,
    posPart_rowLen_fin1_zero]
  omega

private lemma rsWeights_u21_u21_eq (w : AdmissibleKWeights 2 1 2 1) :
    howeWeightRSPos 2 1 2 1 w =
      ![((w.posWeight.1 0).toNat : ℂ) + 1 / 2,
        ((w.posWeight.1 1).toNat : ℂ) - ((-w.negWeight.1 0).toNat : ℂ) + 1 / 2] ∧
    howeWeightRSNeg 2 1 2 1 w =
      ![((w.negWeight.1 0).toNat : ℂ) - ((-w.posWeight.1 1).toNat : ℂ) - 1 / 2] := by
  constructor
  · ext α; fin_cases α
    · rw [howeWeightRSPos_def, howeWeightPQPos_def, domWeight_apply_eq_rowLen_sub]
      simp only [howeLowestKTypeEquiv_posPart_posWeight, howeLowestKTypeEquiv_negPart_posWeight,
        posPart_rowLen_fin2_zero]
      have hrv : (Fin.rev (⟨0, by decide⟩ : Fin 2)).1 = 1 := rfl
      rw [hrv, negPart_rowLen_eq_zero_of_le _ (le_refl 1)]
      simp only [Int.cast_natCast, Nat.cast_zero, sub_zero]
      push_cast; ring
    · rw [howeWeightRSPos_def, howeWeightPQPos_def, domWeight_apply_eq_rowLen_sub]
      simp only [howeLowestKTypeEquiv_posPart_posWeight, howeLowestKTypeEquiv_negPart_posWeight,
        posPart_rowLen_fin2_one]
      have hrv : (Fin.rev (⟨1, by decide⟩ : Fin 2)).1 = 0 := rfl
      rw [hrv, negPart_rowLen_fin1_zero]
      simp only [Int.cast_sub, Int.cast_natCast]
      push_cast; ring
  · ext β; fin_cases β
    rw [howeWeightRSNeg_def, howeWeightPQNeg_def, domWeight_apply_eq_rowLen_sub]
    simp only [howeLowestKTypeEquiv_posPart_negWeight, howeLowestKTypeEquiv_negPart_negWeight,
      posPart_rowLen_fin1_zero]
    have hrv : (Fin.rev (⟨0, by decide⟩ : Fin 1)).1 = 0 := rfl
    rw [hrv, negPart_rowLen_fin2_zero]
    simp only [Int.cast_sub, Int.cast_natCast, Matrix.cons_val_fin_one]
    push_cast; ring

private lemma casimirRS_u21_u21_eq (w : AdmissibleKWeights 2 1 2 1) :
    howeCasimirRS 2 1 2 1 w =
      (howeWeightRSPos 2 1 2 1 w 0) * (howeWeightRSPos 2 1 2 1 w 0 + 1) +
        (howeWeightRSPos 2 1 2 1 w 1) * (howeWeightRSPos 2 1 2 1 w 1 - 1) +
        (howeWeightRSNeg 2 1 2 1 w 0) ^ 2 := by
  rw [howeCasimirRS_def, howeCasimirPQ_def, howeCasimirPQPos_def, howeCasimirPQNeg_def,
    Fin.sum_univ_two, Fin.sum_univ_one, ← howeWeightRSPos_def, ← howeWeightRSNeg_def]
  simp; ring

/-- **Explicit joint-harmonic highest-weight and Casimir table for $(\mathrm{U}(2, 1),
\mathrm{U}(2, 1))$**: verifies 4 admissible bi-partition weights simultaneously — checking nonzero
joint harmonics in exact minimal particle sectors (`0, 1, 2, 3`), all four shifted compact weights
$\mathfrak{gl}_2, \mathfrak{gl}_1, \mathfrak{gl}_2, \mathfrak{gl}_1$, compact Casimir eigenvalues
and differences, and exact Capelli cancellation `(casimirPQ - casimirRS) P = 0`. -/
theorem witness_howe_table_u21_u21 :
    (∃ w0 : AdmissibleKWeights 2 1 2 1,
      w0.posWeight.1 = ![0, 0] ∧ w0.negWeight.1 = ![0] ∧ howeMinDegree 2 1 2 1 w0 = 0 ∧
      howeHighestWeightPoly 2 1 2 1 w0 ∈
        jointHarmonicsSubmodule 2 1 2 1 ⊓ particleSector (ModeIndex 2 1 2 1) 0 ∧
      howeWeightPQPos 2 1 2 1 w0 = ![1 / 2, 1 / 2] ∧
      howeWeightPQNeg 2 1 2 1 w0 = ![-1 / 2] ∧
      howeCasimirPQ 2 1 2 1 w0 = 3 / 4 ∧ howeCasimirRS 2 1 2 1 w0 = 3 / 4 ∧
      fockRep (ModeIndex 2 1 2 1) (casimirPQ 2 1 2 1) (howeHighestWeightPoly 2 1 2 1 w0) -
        fockRep (ModeIndex 2 1 2 1) (casimirRS 2 1 2 1)
          (howeHighestWeightPoly 2 1 2 1 w0) = 0) ∧
    (∃ w1 : AdmissibleKWeights 2 1 2 1,
      w1.posWeight.1 = ![1, 0] ∧ w1.negWeight.1 = ![0] ∧ howeMinDegree 2 1 2 1 w1 = 1 ∧
      howeHighestWeightPoly 2 1 2 1 w1 ∈
        jointHarmonicsSubmodule 2 1 2 1 ⊓ particleSector (ModeIndex 2 1 2 1) 1 ∧
      howeWeightPQPos 2 1 2 1 w1 = ![3 / 2, 1 / 2] ∧
      howeWeightPQNeg 2 1 2 1 w1 = ![-1 / 2] ∧
      howeWeightRSPos 2 1 2 1 w1 = ![3 / 2, 1 / 2] ∧
      howeWeightRSNeg 2 1 2 1 w1 = ![-1 / 2] ∧
      howeCasimirPQ 2 1 2 1 w1 = 15 / 4 ∧ howeCasimirRS 2 1 2 1 w1 = 15 / 4 ∧
      howeCasimirPQ 2 1 2 1 w1 - howeCasimirRS 2 1 2 1 w1 = 0) ∧
    (∃ w2 : AdmissibleKWeights 2 1 2 1,
      w2.posWeight.1 = ![1, -1] ∧ w2.negWeight.1 = ![0] ∧ howeMinDegree 2 1 2 1 w2 = 2 ∧
      howeHighestWeightPoly 2 1 2 1 w2 ∈
        jointHarmonicsSubmodule 2 1 2 1 ⊓ particleSector (ModeIndex 2 1 2 1) 2 ∧
      howeWeightPQPos 2 1 2 1 w2 = ![3 / 2, -1 / 2] ∧
      howeWeightPQNeg 2 1 2 1 w2 = ![-1 / 2] ∧
      howeWeightRSPos 2 1 2 1 w2 = ![3 / 2, 1 / 2] ∧
      howeWeightRSNeg 2 1 2 1 w2 = ![-3 / 2] ∧
      howeCasimirPQ 2 1 2 1 w2 = 19 / 4 ∧ howeCasimirRS 2 1 2 1 w2 = 23 / 4 ∧
      howeCasimirPQ 2 1 2 1 w2 - howeCasimirRS 2 1 2 1 w2 = -1) ∧
    (∃ w3 : AdmissibleKWeights 2 1 2 1,
      w3.posWeight.1 = ![2, 0] ∧ w3.negWeight.1 = ![-1] ∧ howeMinDegree 2 1 2 1 w3 = 3 ∧
      howeHighestWeightPoly 2 1 2 1 w3 ∈
        jointHarmonicsSubmodule 2 1 2 1 ⊓ particleSector (ModeIndex 2 1 2 1) 3 ∧
      howeWeightPQPos 2 1 2 1 w3 = ![5 / 2, 1 / 2] ∧
      howeWeightPQNeg 2 1 2 1 w3 = ![-3 / 2] ∧
      howeWeightRSPos 2 1 2 1 w3 = ![5 / 2, -1 / 2] ∧
      howeWeightRSNeg 2 1 2 1 w3 = ![-1 / 2] ∧
      howeCasimirPQ 2 1 2 1 w3 = 43 / 4 ∧ howeCasimirRS 2 1 2 1 w3 = 39 / 4 ∧
      howeCasimirPQ 2 1 2 1 w3 - howeCasimirRS 2 1 2 1 w3 = 1) := by
  let lp0 : TauCeti.DominantWeight 2 := ⟨![0, 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let lp1 : TauCeti.DominantWeight 2 := ⟨![1, 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let lp2 : TauCeti.DominantWeight 2 := ⟨![1, -1], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let lp3 : TauCeti.DominantWeight 2 := ⟨![2, 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let lq0 : TauCeti.DominantWeight 1 := ⟨![0], fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
  let lqn1 : TauCeti.DominantWeight 1 := ⟨![-1], fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
  have hcol0p : (posPart lp0).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [posPart_rowLen_fin2_zero, lp0])
  have hcol0n : (negPart lp0).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [negPart_rowLen_fin2_zero, lp0])
  have hcol1p : (posPart lp1).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [posPart_rowLen_fin2_zero, lp1]) (by simp [posPart_rowLen_fin2_one, lp1])
  have hcol1n : (negPart lp1).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [negPart_rowLen_fin2_zero, lp1])
  have hcol2p : (posPart lp2).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [posPart_rowLen_fin2_zero, lp2]) (by simp [posPart_rowLen_fin2_one, lp2])
  have hcol2n : (negPart lp2).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [negPart_rowLen_fin2_zero, lp2]) (by simp [negPart_rowLen_fin2_one, lp2])
  have hcol3p : (posPart lp3).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [posPart_rowLen_fin2_zero, lp3]) (by simp [posPart_rowLen_fin2_one, lp3])
  have hcol3n : (negPart lp3).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [negPart_rowLen_fin2_zero, lp3])
  have hq0p : (posPart lq0).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [posPart_rowLen_fin1_zero, lq0])
  have hq0n : (negPart lq0).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [negPart_rowLen_fin1_zero, lq0])
  have hqn1p : (posPart lqn1).colLen 0 = 0 := zero_colLen_zero_of_rowLen_zero
    (by simp [posPart_rowLen_fin1_zero, lqn1])
  have hqn1n : (negPart lqn1).colLen 0 = 1 := colLen_zero_eq_one_of_rowLen
    (by simp [negPart_rowLen_fin1_zero, lqn1])
    (by simpa using negPart_rowLen_eq_zero_of_le lqn1 (le_refl 1))
  let w0 : AdmissibleKWeights 2 1 2 1 :=
    ⟨lp0, lq0, by rw [hcol0p, hq0n]; omega, by rw [hcol0n, hq0p]; omega⟩
  let w1 : AdmissibleKWeights 2 1 2 1 :=
    ⟨lp1, lq0, by rw [hcol1p, hq0n]; omega, by rw [hcol1n, hq0p]; omega⟩
  let w2 : AdmissibleKWeights 2 1 2 1 :=
    ⟨lp2, lq0, by rw [hcol2p, hq0n]; omega, by rw [hcol2n, hq0p]⟩
  let w3 : AdmissibleKWeights 2 1 2 1 :=
    ⟨lp3, lqn1, by rw [hcol3p, hqn1n], by rw [hcol3n, hqn1p]; omega⟩
  have hmem : ∀ (w : AdmissibleKWeights 2 1 2 1) (d : ℕ), howeMinDegree 2 1 2 1 w = d →
      howeHighestWeightPoly 2 1 2 1 w ∈
        jointHarmonicsSubmodule 2 1 2 1 ⊓ particleSector (ModeIndex 2 1 2 1) d :=
    fun w d hd ↦ ⟨howeHighestWeightPoly_mem_jointHarmonicsSubmodule _ _ _ _ _,
      hd ▸ howeHighestWeightPoly_mem_particleSector_minDegree 2 1 2 1 w⟩
  refine ⟨⟨w0, rfl, rfl, ?_, hmem w0 0 (by simp [minDegree_u21_u21_eq, w0, lp0, lq0]), ?_, ?_, ?_,
    ?_, ?_⟩,
          ⟨w1, rfl, rfl, ?_, hmem w1 1 (by simp [minDegree_u21_u21_eq, w1, lp1, lq0]), ?_, ?_, ?_,
            ?_, ?_, ?_, ?_⟩,
          ⟨w2, rfl, rfl, ?_, hmem w2 2 (by simp [minDegree_u21_u21_eq, w2, lp2, lq0]), ?_, ?_, ?_,
            ?_, ?_, ?_, ?_⟩,
          ⟨w3, rfl, rfl, ?_, hmem w3 3 (by simp [minDegree_u21_u21_eq, w3, lp3, lqn1]), ?_, ?_, ?_,
            ?_, ?_, ?_, ?_⟩⟩
  · simp [minDegree_u21_u21_eq, w0, lp0, lq0]
  · ext i; fin_cases i <;> simp [howeWeightPQPos_def, w0, lp0] <;> norm_num
  · ext j; fin_cases j; simp [howeWeightPQNeg_def, w0, lq0]; norm_num
  · rw [howeCasimirPQ_def, howeCasimirPQPos_def, howeCasimirPQNeg_def, Fin.sum_univ_two,
      Fin.sum_univ_one]; simp [howeWeightPQPos_def, howeWeightPQNeg_def, w0, lp0, lq0]; norm_num
  · rw [casimirRS_u21_u21_eq, (rsWeights_u21_u21_eq w0).1, (rsWeights_u21_u21_eq w0).2]
    simp [w0, lp0, lq0]; norm_num
  · rw [fockRep_casimirPQ_sub_fockRep_casimirRS]; norm_num
  · simp [minDegree_u21_u21_eq, w1, lp1, lq0]
  · ext i; fin_cases i <;> simp [howeWeightPQPos_def, w1, lp1] <;> norm_num
  · ext j; fin_cases j; simp [howeWeightPQNeg_def, w1, lq0]; norm_num
  · rw [(rsWeights_u21_u21_eq w1).1]; ext α; fin_cases α <;> simp [w1, lp1, lq0]; norm_num
  · rw [(rsWeights_u21_u21_eq w1).2]; simp [w1, lp1, lq0]; norm_num
  · rw [howeCasimirPQ_def, howeCasimirPQPos_def, howeCasimirPQNeg_def, Fin.sum_univ_two,
      Fin.sum_univ_one]; simp [howeWeightPQPos_def, howeWeightPQNeg_def, w1, lp1, lq0]; norm_num
  · rw [casimirRS_u21_u21_eq, (rsWeights_u21_u21_eq w1).1, (rsWeights_u21_u21_eq w1).2]
    simp [w1, lp1, lq0]; norm_num
  · rw [howeCasimirPQ_sub_howeCasimirRS_eq, card_fin2_eq (negPart_colLen_zero_le _),
      card_fin1_eq (negPart_colLen_zero_le _), negPart_rowLen_fin2_zero, negPart_rowLen_fin2_one,
      negPart_rowLen_fin1_zero]
    simp [w1, lp1, lq0]
  · simp [minDegree_u21_u21_eq, w2, lp2, lq0]
  · ext i; fin_cases i <;> simp [howeWeightPQPos_def, w2, lp2] <;> norm_num
  · ext j; fin_cases j; simp [howeWeightPQNeg_def, w2, lq0]; norm_num
  · rw [(rsWeights_u21_u21_eq w2).1]; ext α; fin_cases α <;> simp [w2, lp2, lq0]; norm_num
  · rw [(rsWeights_u21_u21_eq w2).2]; simp [w2, lp2, lq0]; norm_num
  · rw [howeCasimirPQ_def, howeCasimirPQPos_def, howeCasimirPQNeg_def, Fin.sum_univ_two,
      Fin.sum_univ_one]; simp [howeWeightPQPos_def, howeWeightPQNeg_def, w2, lp2, lq0]; norm_num
  · rw [casimirRS_u21_u21_eq, (rsWeights_u21_u21_eq w2).1, (rsWeights_u21_u21_eq w2).2]
    simp [w2, lp2, lq0]; norm_num
  · rw [howeCasimirPQ_sub_howeCasimirRS_eq, card_fin2_eq (negPart_colLen_zero_le _),
      card_fin1_eq (negPart_colLen_zero_le _), negPart_rowLen_fin2_zero, negPart_rowLen_fin2_one,
      negPart_rowLen_fin1_zero]
    simp [w2, lp2, lq0]; norm_num
  · simp [minDegree_u21_u21_eq, w3, lp3, lqn1]
  · ext i; fin_cases i <;> simp [howeWeightPQPos_def, w3, lp3] <;> norm_num
  · ext j; fin_cases j; simp [howeWeightPQNeg_def, w3, lqn1]; norm_num
  · rw [(rsWeights_u21_u21_eq w3).1]; ext α; fin_cases α <;> simp [w3, lp3, lqn1] <;> norm_num
  · rw [(rsWeights_u21_u21_eq w3).2]; simp [w3, lp3, lqn1]; norm_num
  · rw [howeCasimirPQ_def, howeCasimirPQPos_def, howeCasimirPQNeg_def, Fin.sum_univ_two,
      Fin.sum_univ_one]; simp [howeWeightPQPos_def, howeWeightPQNeg_def, w3, lp3, lqn1]; norm_num
  · rw [casimirRS_u21_u21_eq, (rsWeights_u21_u21_eq w3).1, (rsWeights_u21_u21_eq w3).2]
    simp [w3, lp3, lqn1]; norm_num
  · rw [howeCasimirPQ_sub_howeCasimirRS_eq, card_fin2_eq (negPart_colLen_zero_le _),
      card_fin1_eq (negPart_colLen_zero_le _), negPart_rowLen_fin2_zero, negPart_rowLen_fin2_one,
      negPart_rowLen_fin1_zero]
    simp [w3, lp3, lqn1]; norm_num

end WitnessTables

end UnitaryHoweDuality
