/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Pseudodifferential.CoordinateSymbolCalculus
public import PaperLib.Analysis.Pseudodifferential.WodzickiResidue
public import TauCeti.Analysis.Pseudodifferential.Composition.Classical

import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol

/-!
# Normal-Coordinate Classical Parametrix and Residue Symbol

Connects the normal-coordinate jets `WodzickiResidue.SecondOrderSymbolJet` and
`WodzickiResidue.LaplaceSymbolJet` directly to `TauCeti.ClassicalSymbol` and its Kohn–Nirenberg
composition expansion `TauCeti.ClassicalSymbol.sharpTerms`.
-/

public section

noncomputable section

open Finset Metric
open scoped BigOperators ContDiff Topology

namespace WodzickiResidue

open TauCeti

section ClassicalParametrix

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem real_smul_eq_complex (r : ℝ) (w : F) : r • w = (r : ℂ) • w := by
  rw [← smul_one_smul ℂ r w, Complex.real_smul, mul_one]

private theorem abel4_param {M : Type*} [AddCommGroup M]
    (q₁ p₁ r₁ s₁ s₂ q₂ p₂ r₂ : M) :
    (q₁ + p₁ - r₁ - s₁) + s₂ + q₂ + p₂ + r₂ =
      (q₁ + q₂) + (p₁ + p₂) + (-r₁ + r₂) + (-s₁ + s₂) := by
  abel

private theorem abel4_step {M : Type*} [AddCommGroup M]
    (q₁ p₁ r₁ s₁ s₂ q₂ p₂ r₂ s₃ p₃ r₃ : M) :
    (q₁ + p₁ - r₁ - s₁) + s₂ + (q₂ + p₂ - r₂ - s₃) + p₃ + r₃ =
      (q₁ + q₂) + (p₁ + p₂ + p₃) + (-r₁ - r₂ + r₃) + (-s₁ + s₂ - s₃) := by
  abel

variable [FiniteDimensional ℂ F]

/-- Normal-coordinate `TauCeti.ClassicalSymbol` of order `2` representing `O : SecondOrderSymbolJet`
at `x = 0`, with homogeneous terms `σ₂ = F^{ab} ξ_a ξ_b`, `σ₁ = i G^a ξ_a`, `σ₀ = H`. -/
def SecondOrderSymbolJet.toClassicalSymbol (O : SecondOrderSymbolJet n F)
    (χ : FrequencyCutoff (CoordinateSpace n)) : ClassicalSymbol n F F 2 :=
  mkThreeTermSymbol χ
    (∑ a : Fin n, ∑ b : Fin n,
      ((constEndo (O.principal a b)).comp ((xiCoord a).comp (xiCoord b))).castDegree (by ring))
    ((Complex.I • ∑ a : Fin n,
      (constEndo (O.subprincipal a)).comp (xiCoord a)).castDegree (by ring))
    ((constEndo O.zeroOrder).castDegree (by ring))

/-- Normal-coordinate `TauCeti.ClassicalSymbol` of order `2` representing `L : LaplaceSymbolJet`
through quadratic spatial jet order at `x = 0`:
`𝔞₂ = (|ξ|^2 + (1/3) R_{acbd} x^c x^d ξ_a ξ_b)`, `𝔞₁ = i(P_{ab} x^b + S_a) ξ_a`, `𝔞₀ = Q`. -/
def LaplaceSymbolJet.toClassicalSymbol (L : LaplaceSymbolJet n F)
    (χ : FrequencyCutoff (CoordinateSpace n)) : ClassicalSymbol n F F 2 :=
  mkThreeTermSymbol χ
    (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F 2 +
      (1 / 3 : ℂ) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (L.riemann a c b d : ℂ) •
          (((xCoord c).comp (xCoord d)).comp ((xiCoord a).comp (xiCoord b))).castDegree (by ring))
    ((Complex.I •
      ((∑ a : Fin n, ∑ b : Fin n,
          ((constEndo (L.linSubprincipal a b)).comp ((xCoord b).comp (xiCoord a))).castDegree
            (by ring : (0 : ℝ) + (0 + 1) = 1)) +
        ∑ a : Fin n,
          ((constEndo (L.constSubprincipal a)).comp (xiCoord a)).castDegree
            (by ring : (0 : ℝ) + 1 = 1))
      ).castDegree (by ring : (1 : ℝ) = 2 - 1))
    ((constEndo L.zeroOrder).castDegree (by ring))

/-- Normal-coordinate `TauCeti.ClassicalSymbol` of order `-2m` representing the `m`-th inverse
power `L^{-m}` of `L : LaplaceSymbolJet` through quadratic spatial jet order at `x = 0`. -/
def invPowerClassicalSymbol (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (m : ℕ) : ClassicalSymbol n F F (-(2 * (m : ℝ))) :=
  mkThreeTermSymbol χ
    (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F (-(2 * (m : ℝ))) -
      ((m : ℂ) / 3) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (L.riemann a c b d : ℂ) •
          (((xCoord c).comp (xCoord d)).comp
            ((xiCoord a).comp ((xiCoord b).comp
              (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
                (-(2 * (m : ℝ)) - 2))))).castDegree (by ring))
    ((-Complex.I * (m : ℂ)) •
      ((∑ a : Fin n, ∑ b : Fin n,
          ((constEndo (L.linSubprincipal a b)).comp
            ((xCoord b).comp ((xiCoord a).comp
              (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
                (-(2 * (m : ℝ)) - 2))))).castDegree
            (by ring : (0 : ℝ) + (0 + (1 + (-(2 * (m : ℝ)) - 2))) = -(2 * (m : ℝ)) - 1)) +
        ∑ a : Fin n,
          ((constEndo (L.constSubprincipal a)).comp
            ((xiCoord a).comp
              (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
                (-(2 * (m : ℝ)) - 2)))).castDegree
            (by ring : (0 : ℝ) + (1 + (-(2 * (m : ℝ)) - 2)) = -(2 * (m : ℝ)) - 1)))
    ((((-(m : ℂ)) • (constEndo L.zeroOrder).comp
        (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
          (-(2 * (m : ℝ)) - 2))).castDegree
        (by ring : (0 : ℝ) + (-(2 * (m : ℝ)) - 2) = -(2 * (m : ℝ)) - 2)
      + ((m : ℂ) * ((m : ℂ) + 1)) • ∑ a : Fin n, ∑ b : Fin n,
          ((constEndo (L.linSubprincipal a b)).comp
            ((xiCoord a).comp ((xiCoord b).comp
              (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
                (-(2 * (m : ℝ)) - 4))))).castDegree
            (by ring : (0 : ℝ) + (1 + (1 + (-(2 * (m : ℝ)) - 4))) = -(2 * (m : ℝ)) - 2)
      - (((m : ℂ) * ((m : ℂ) + 1)) / 3) • ∑ a : Fin n, ∑ b : Fin n,
          (L.ricci a b : ℂ) •
            ((xiCoord a).comp ((xiCoord b).comp
              (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
                (-(2 * (m : ℝ)) - 4)))).castDegree
              (by ring : (1 : ℝ) + (1 + (-(2 * (m : ℝ)) - 4)) = -(2 * (m : ℝ)) - 2)
      - (((m : ℂ) * ((m : ℂ) + 1)) / 2) • ∑ a : Fin n, ∑ b : Fin n,
          ((constEndo (L.constSubprincipal a ∘ₗ L.constSubprincipal b)).comp
            ((xiCoord a).comp ((xiCoord b).comp
              (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
                (-(2 * (m : ℝ)) - 4))))).castDegree
            (by ring : (0 : ℝ) + (1 + (1 + (-(2 * (m : ℝ)) - 4))) = -(2 * (m : ℝ)) - 2)))

/-- Normal-coordinate `TauCeti.ClassicalSymbol` parametrix `L^{-1}` of order `-2` associated with
`L : LaplaceSymbolJet`. -/
def invClassicalSymbol (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) : ClassicalSymbol n F F (-2) :=
  ClassicalSymbol.inclusion 0 (by norm_num) (invPowerClassicalSymbol χ L 1)

/-- Term coefficients of `invClassicalSymbol` agree with `invPowerClassicalSymbol χ L 1`. -/
@[simp]
theorem invClassicalSymbol_term_coe (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (j : ℕ) :
    ((invClassicalSymbol χ L).term j).coefficient =
      ((invPowerClassicalSymbol χ L 1).term j).coefficient := by
  rw [invClassicalSymbol, ClassicalSymbol.term_inclusion_zero,
    HomogeneousSymbol.coefficient_castDegree]

private theorem invClassicalSymbol_term_eq (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (j : ℕ) :
    (invClassicalSymbol χ L).term j =
      ((invPowerClassicalSymbol χ L 1).term j).castDegree (by push_cast; ring) := by
  rw [invClassicalSymbol, ClassicalSymbol.term_inclusion_zero]

private theorem invPower_term0_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (m : ℕ) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((invPowerClassicalSymbol χ L m).term 0).coefficient (0, ξ) =
      ‖ξ‖ ^ (-(2 * (m : ℝ))) • ContinuousLinearMap.id ℂ F := by
  rw [invPowerClassicalSymbol, mkThreeTermSymbol_term_zero]
  simp [HomogeneousSymbol.coefficient_sub, HomogeneousSymbol.coefficient_normRpow_of_ne_zero
    (CoordinateSpace n) F _ hξ, HomogeneousSymbol.coefficient_sum,
    HomogeneousSymbol.coefficient_smul, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.coefficient_comp, coefficient_xCoord_zero]

private theorem invPower_term1_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (m : ℕ) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((invPowerClassicalSymbol χ L m).term 1).coefficient (0, ξ) =
      (-Complex.I * (m : ℂ) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ)) •
        (∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.constSubprincipal a).toContinuousLinearMap) := by
  rw [invPowerClassicalSymbol, mkThreeTermSymbol_term_one]
  simp only [HomogeneousSymbol.coefficient_smul, Pi.smul_apply, HomogeneousSymbol.coefficient_add,
    Pi.add_apply, HomogeneousSymbol.coefficient_sum, Finset.sum_apply,
    HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp,
    coefficient_xCoord_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
    Finset.sum_const_zero, zero_add, coefficient_constEndo _ 0 hξ, coefficient_xiCoord _ 0 hξ,
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F _ hξ]
  ext v
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  simp_rw [real_smul_eq_complex, ← smul_assoc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_smul, smul_smul]
  congr 1; ring

private theorem invPower_term2_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (m : ℕ) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((invPowerClassicalSymbol χ L m).term 2).coefficient (0, ξ) =
      ((-(m : ℂ) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ)) • L.zeroOrder.toContinuousLinearMap)
        + (((m : ℂ) * ((m : ℂ) + 1) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 4) : ℝ)) •
            ∑ a : Fin n, ∑ b : Fin n,
              ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.linSubprincipal a b).toContinuousLinearMap)
        - ((((m : ℂ) * ((m : ℂ) + 1) / 3) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 4) : ℝ)) •
            ∑ a : Fin n, ∑ b : Fin n,
              ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
                ((L.ricci a b : ℂ) • ContinuousLinearMap.id ℂ F))
        - ((((m : ℂ) * ((m : ℂ) + 1) / 2) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 4) : ℝ)) •
            ∑ a : Fin n, ∑ b : Fin n,
              ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
                (L.constSubprincipal a ∘ₗ L.constSubprincipal b).toContinuousLinearMap) := by
  rw [invPowerClassicalSymbol, mkThreeTermSymbol_term_two]
  simp only [HomogeneousSymbol.coefficient_sub, HomogeneousSymbol.coefficient_add, Pi.sub_apply,
    Pi.add_apply, HomogeneousSymbol.coefficient_smul, Pi.smul_apply,
    HomogeneousSymbol.coefficient_sum, Finset.sum_apply, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.coefficient_comp, coefficient_constEndo _ 0 hξ, coefficient_xiCoord _ 0 hξ,
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F _ hξ]
  ext v
  simp only [sub_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  simp_rw [real_smul_eq_complex, map_smul, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  refine congr (congrArg HSub.hSub (congr (congrArg HSub.hSub
    (congr (congrArg HAdd.hAdd ?_) ?_)) ?_)) ?_
  · rfl
  all_goals
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; ring

private theorem laplace_term0_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (ξ : CoordinateSpace n) :
    ((L.toClassicalSymbol χ).term 0).coefficient (0, ξ) =
      (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F 2).coefficient
        (0, ξ) := by
  rw [LaplaceSymbolJet.toClassicalSymbol, mkThreeTermSymbol_term_zero]
  simp [HomogeneousSymbol.coefficient_add, HomogeneousSymbol.coefficient_sum,
    HomogeneousSymbol.coefficient_smul, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.coefficient_comp, coefficient_xCoord_zero]

private theorem laplace_term1_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((L.toClassicalSymbol χ).term 1).coefficient (0, ξ) =
      Complex.I • ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.constSubprincipal a).toContinuousLinearMap := by
  rw [LaplaceSymbolJet.toClassicalSymbol, mkThreeTermSymbol_term_one]
  simp only [HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_smul,
    Pi.smul_apply, HomogeneousSymbol.coefficient_add, Pi.add_apply,
    HomogeneousSymbol.coefficient_sum, Finset.sum_apply, HomogeneousSymbol.coefficient_comp,
    coefficient_xCoord_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
    Finset.sum_const_zero, zero_add, coefficient_constEndo _ 0 hξ, coefficient_xiCoord _ 0 hξ]
  ext v
  simp [Finset.smul_sum]

private theorem laplace_term2_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((L.toClassicalSymbol χ).term 2).coefficient (0, ξ) =
      L.zeroOrder.toContinuousLinearMap := by
  rw [LaplaceSymbolJet.toClassicalSymbol, mkThreeTermSymbol_term_two,
    HomogeneousSymbol.coefficient_castDegree, coefficient_constEndo _ 0 hξ]

private theorem inv_term0_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((invClassicalSymbol χ L).term 0).coefficient (0, ξ) =
      (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F (-2)).coefficient
        (0, ξ) := by
  rw [invClassicalSymbol_term_coe, invPower_term0_at_zero χ L 1 hξ,
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F (-2) hξ]
  norm_num

private theorem invPower_term0_spatialDeriv_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (m : ℕ) (e : Fin n) (ξ : CoordinateSpace n) :
    (((invPowerClassicalSymbol χ L m).term 0).spatialDeriv
      (EuclideanSpace.single e 1)).coefficient (0, ξ) = 0 := by
  rw [invPowerClassicalSymbol, mkThreeTermSymbol_term_zero_eq,
    HomogeneousSymbol.spatialDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.sub_spatialDeriv, HomogeneousSymbol.smul_spatialDeriv, sum_spatialDeriv,
    normRpow_spatialDeriv, zero_sub]
  simp only [HomogeneousSymbol.coefficient_neg, Pi.neg_apply, HomogeneousSymbol.coefficient_smul,
    Pi.smul_apply, HomogeneousSymbol.coefficient_sum, Finset.sum_apply, sum_spatialDeriv,
    HomogeneousSymbol.smul_spatialDeriv, HomogeneousSymbol.spatialDeriv_castDegree,
    HomogeneousSymbol.coefficient_castDegree]
  have hzero : ∀ a b c d : Fin n,
      ((((xCoord (n := n) (F := F) c).comp (xCoord d)).comp
        ((xiCoord a).comp ((xiCoord b).comp
          (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
            (-(2 * (m : ℝ)) - 2))))).spatialDeriv (EuclideanSpace.single e 1)).coefficient
        (0, ξ) = 0 := by
    intro a b c d
    have hright :
        ((xiCoord (n := n) (F := F) a).comp ((xiCoord b).comp
          (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
            (-(2 * (m : ℝ)) - 2)))).spatialDeriv (EuclideanSpace.single e 1) = 0 := by
      rw [HomogeneousSymbol.spatialDeriv_comp, HomogeneousSymbol.spatialDeriv_comp,
        xiCoord_spatialDeriv, xiCoord_spatialDeriv, normRpow_spatialDeriv]
      simp
    rw [HomogeneousSymbol.spatialDeriv_comp]
    simp only [hright, HomogeneousSymbol.comp_zero, add_zero, HomogeneousSymbol.coefficient_comp,
      xCoordPair_spatialDeriv_zero c d e ξ, ContinuousLinearMap.zero_comp]
  simp [hzero]

private theorem invPower_term0_spatialDeriv2_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (m : ℕ) (f e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((((invPowerClassicalSymbol χ L m).term 0).spatialDeriv
      (EuclideanSpace.single f 1)).spatialDeriv
      (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      (-((m : ℂ) / 3) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ)) •
        ∑ a : Fin n, ∑ b : Fin n,
          ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            (((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) •
              ContinuousLinearMap.id ℂ F) := by
  rw [invPowerClassicalSymbol, mkThreeTermSymbol_term_zero_eq,
    HomogeneousSymbol.spatialDeriv_castDegree, HomogeneousSymbol.spatialDeriv_castDegree,
    HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.sub_spatialDeriv,
    HomogeneousSymbol.sub_spatialDeriv, normRpow_spatialDeriv, HomogeneousSymbol.zero_spatialDeriv,
    zero_sub, HomogeneousSymbol.smul_spatialDeriv, HomogeneousSymbol.smul_spatialDeriv,
    sum_spatialDeriv, sum_spatialDeriv]
  simp_rw [sum_spatialDeriv, HomogeneousSymbol.smul_spatialDeriv,
    HomogeneousSymbol.spatialDeriv_castDegree]
  have hterm : ∀ a b c d : Fin n,
      (((((xCoord (n := n) (F := F) c).comp (xCoord d)).comp
        ((xiCoord a).comp ((xiCoord b).comp
          (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
            (-(2 * (m : ℝ)) - 2))))).spatialDeriv (EuclideanSpace.single f 1)).spatialDeriv
        (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      (((if c = f ∧ d = e then (1 : ℂ) else 0) +
        if c = e ∧ d = f then (1 : ℂ) else 0) *
          ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
          ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
        ContinuousLinearMap.id ℂ F := by
    intro a b c d
    have hright : ∀ v : CoordinateSpace n,
        ((xiCoord (n := n) (F := F) a).comp ((xiCoord b).comp
          (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
            (-(2 * (m : ℝ)) - 2)))).spatialDeriv v = 0 := by
      intro v
      rw [HomogeneousSymbol.spatialDeriv_comp, HomogeneousSymbol.spatialDeriv_comp,
        xiCoord_spatialDeriv, xiCoord_spatialDeriv, normRpow_spatialDeriv]
      simp
    rw [HomogeneousSymbol.spatialDeriv_comp]
    simp only [hright, HomogeneousSymbol.comp_zero, add_zero]
    rw [HomogeneousSymbol.spatialDeriv_comp]
    simp only [hright, HomogeneousSymbol.comp_zero, add_zero,
      HomogeneousSymbol.coefficient_comp, xCoordPair_spatialDeriv2_zero c d f e hξ,
      coefficient_xiCoord a 0 hξ, coefficient_xiCoord b 0 hξ,
      HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F _ hξ]
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [real_smul_eq_complex _ v, smul_smul, smul_smul, smul_smul]
    congr 1; push_cast; ring
  simp only [HomogeneousSymbol.coefficient_neg, Pi.neg_apply, HomogeneousSymbol.coefficient_smul,
    Pi.smul_apply, HomogeneousSymbol.coefficient_sum, Finset.sum_apply,
    HomogeneousSymbol.coefficient_castDegree, hterm]
  have hcollapse : ∀ a b : Fin n,
      (∑ c : Fin n, ∑ d : Fin n,
        (L.riemann a c b d : ℂ) •
          (((if c = f ∧ d = e then (1 : ℂ) else 0) +
            if c = e ∧ d = f then (1 : ℂ) else 0) *
              ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
              ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
            ContinuousLinearMap.id ℂ F) =
      (((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ) *
        ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ)) •
        ContinuousLinearMap.id ℂ F := by
    intro a b
    have hsplit : ∀ c d : Fin n,
        (L.riemann a c b d : ℂ) •
          (((if c = f ∧ d = e then (1 : ℂ) else 0) +
            if c = e ∧ d = f then (1 : ℂ) else 0) *
              ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
              ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
            ContinuousLinearMap.id ℂ F =
        (if e = d then if f = c then
            (((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ) *
              (L.riemann a f b e : ℂ)) • ContinuousLinearMap.id ℂ F else 0 else 0) +
        (if f = d then if e = c then
            (((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ) *
              (L.riemann a e b f : ℂ)) • ContinuousLinearMap.id ℂ F else 0 else 0) := by
      have hite : ∀ (p q c d : Fin n),
          (L.riemann a c b d : ℂ) •
            ((if c = p ∧ d = q then (1 : ℂ) else 0) *
              ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
              ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
              ContinuousLinearMap.id ℂ F =
          if q = d then if p = c then
              (((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ) *
                (L.riemann a p b q : ℂ)) • ContinuousLinearMap.id ℂ F else 0 else 0 := by
        intro p q c d
        by_cases hcp : c = p
        · subst hcp; by_cases hdq : d = q
          · subst hdq; simp [smul_smul]; congr 1; ring
          · simp [hdq, Ne.symm hdq]
        · simp [hcp, Ne.symm hcp]
      intro c d
      simp_rw [add_mul, add_smul, smul_add, hite]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← add_smul]
    congr 1; push_cast; ring
  simp_rw [hcollapse]
  ext v
  simp only [neg_apply, smul_apply, sum_apply, ContinuousLinearMap.id_apply, Finset.smul_sum,
    smul_smul]
  simp_rw [← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1; ring

private theorem invPower_term1_spatialDeriv_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (m : ℕ) (e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (((invPowerClassicalSymbol χ L m).term 1).spatialDeriv
      (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      (-Complex.I * (m : ℂ) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ)) •
        ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.linSubprincipal a e).toContinuousLinearMap := by
  rw [invPowerClassicalSymbol, mkThreeTermSymbol_term_one_eq,
    HomogeneousSymbol.spatialDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.smul_spatialDeriv, HomogeneousSymbol.add_spatialDeriv, sum_spatialDeriv,
    sum_spatialDeriv]
  simp_rw [sum_spatialDeriv, HomogeneousSymbol.spatialDeriv_castDegree]
  have hzero2 : ∀ a : Fin n,
      (((constEndo (L.constSubprincipal a)).comp
        ((xiCoord a).comp
          (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
            (-(2 * (m : ℝ)) - 2)))).spatialDeriv (EuclideanSpace.single e 1)).coefficient
        (0, ξ) = 0 := by
    intro a
    rw [HomogeneousSymbol.spatialDeriv_comp, HomogeneousSymbol.spatialDeriv_comp,
      constEndo_spatialDeriv, xiCoord_spatialDeriv, normRpow_spatialDeriv]
    simp
  have hterm1 : ∀ a b : Fin n,
      (((constEndo (L.linSubprincipal a b)).comp
        ((xCoord b).comp ((xiCoord a).comp
          (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F
            (-(2 * (m : ℝ)) - 2))))).spatialDeriv (EuclideanSpace.single e 1)).coefficient
        (0, ξ) =
      if e = b then
        ((ξ.ofLp a : ℂ) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ)) •
          (L.linSubprincipal a e).toContinuousLinearMap
      else 0 := by
    intro a b
    rw [HomogeneousSymbol.spatialDeriv_comp, HomogeneousSymbol.spatialDeriv_comp,
      HomogeneousSymbol.spatialDeriv_comp, constEndo_spatialDeriv, xiCoord_spatialDeriv,
      normRpow_spatialDeriv]
    simp only [HomogeneousSymbol.zero_comp, HomogeneousSymbol.comp_zero, add_zero, zero_add,
      xCoord_spatialDeriv]
    by_cases hbe : e = b
    · subst hbe
      simp only [ite_true, HomogeneousSymbol.coefficient_comp, coefficient_constEndo _ 0 hξ,
        HomogeneousSymbol.coefficient_id (hξ := hξ), ContinuousLinearMap.id_comp,
        coefficient_xiCoord a 0 hξ,
        HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F _ hξ]
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
      rw [real_smul_eq_complex _ v, map_smul, map_smul, smul_smul]
    · simp [Ne.symm hbe, hbe]
  simp only [HomogeneousSymbol.coefficient_smul, Pi.smul_apply,
    HomogeneousSymbol.coefficient_add, Pi.add_apply, HomogeneousSymbol.coefficient_sum,
    Finset.sum_apply, HomogeneousSymbol.coefficient_castDegree, hzero2, Finset.sum_const_zero,
    add_zero, hterm1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ext v
  simp only [smul_apply, sum_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; ring

private theorem inv_term0_spatialDeriv_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (e : Fin n) {ξ : CoordinateSpace n} (_hξ : ξ ≠ 0) :
    (((invClassicalSymbol χ L).term 0).spatialDeriv (EuclideanSpace.single e 1)).coefficient
      (0, ξ) = 0 := by
  rw [invClassicalSymbol_term_eq, HomogeneousSymbol.spatialDeriv_castDegree,
    HomogeneousSymbol.coefficient_castDegree]
  exact invPower_term0_spatialDeriv_zero χ L 1 e ξ

private theorem inv_term0_spatialDeriv2_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (f e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((((invClassicalSymbol χ L).term 0).spatialDeriv (EuclideanSpace.single f 1)).spatialDeriv
      (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      (-(1 / 3 : ℂ) * (‖ξ‖ ^ (-4 : ℝ) : ℝ)) •
        ∑ a : Fin n, ∑ b : Fin n,
          ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            (((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) •
              ContinuousLinearMap.id ℂ F) := by
  rw [invClassicalSymbol_term_eq, HomogeneousSymbol.spatialDeriv_castDegree,
    HomogeneousSymbol.spatialDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree,
    invPower_term0_spatialDeriv2_zero χ L 1 f e hξ]
  have h4 : (-(2 * ((1 : ℕ) : ℝ)) - 2) = (-4 : ℝ) := by norm_num
  rw [h4]
  simp

private theorem inv_term1_spatialDeriv_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (((invClassicalSymbol χ L).term 1).spatialDeriv (EuclideanSpace.single e 1)).coefficient
      (0, ξ) =
      (-Complex.I * (‖ξ‖ ^ (-4 : ℝ) : ℝ)) •
        ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.linSubprincipal a e).toContinuousLinearMap := by
  rw [invClassicalSymbol_term_eq, HomogeneousSymbol.spatialDeriv_castDegree,
    HomogeneousSymbol.coefficient_castDegree, invPower_term1_spatialDeriv_zero χ L 1 e hξ]
  have h4 : (-(2 * ((1 : ℕ) : ℝ)) - 2) = (-4 : ℝ) := by norm_num
  rw [h4]
  simp

private theorem laplace_term0_frequencyDeriv_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (((L.toClassicalSymbol χ).term 0).frequencyDeriv (EuclideanSpace.single e 1)).coefficient
      (0, ξ) =
      (2 * (ξ.ofLp e : ℂ)) • ContinuousLinearMap.id ℂ F := by
  rw [coefficient_frequencyDeriv_congr_zero _
      ((HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F 2).castDegree
        (by simp : (2 : ℝ) = 2 - (0 : ℕ)))
      (fun η _ ↦ by
        rw [HomogeneousSymbol.coefficient_castDegree]
        exact laplace_term0_at_zero χ L η) _ hξ,
    HomogeneousSymbol.frequencyDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree,
    normRpow_frequencyDeriv, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.coefficient_smul, Pi.smul_apply, HomogeneousSymbol.coefficient_comp,
    coefficient_xiCoord e 0 hξ, show (2 - 2 : ℝ) = 0 by norm_num,
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F 0 hξ,
    Real.rpow_zero]
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, one_smul,
    smul_smul]
  congr 1

private theorem laplace_term0_frequencyDeriv2_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (f e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((((L.toClassicalSymbol χ).term 0).frequencyDeriv (EuclideanSpace.single f 1)).frequencyDeriv
      (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      (2 : ℂ) • (if f = e then ContinuousLinearMap.id ℂ F else 0) := by
  rw [coefficient_frequencyDeriv2_congr_zero _
      ((HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F 2).castDegree
        (by simp : (2 : ℝ) = 2 - (0 : ℕ)))
      (fun η _ ↦ by
        rw [HomogeneousSymbol.coefficient_castDegree]
        exact laplace_term0_at_zero χ L η) _ _ hξ,
    HomogeneousSymbol.frequencyDeriv_castDegree, HomogeneousSymbol.frequencyDeriv_castDegree,
    HomogeneousSymbol.coefficient_castDegree, normRpow_frequencyDeriv,
    HomogeneousSymbol.frequencyDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.smul_frequencyDeriv, HomogeneousSymbol.frequencyDeriv_comp,
    xiCoord_frequencyDeriv, normRpow_frequencyDeriv]
  simp only [HomogeneousSymbol.coefficient_smul, Pi.smul_apply, HomogeneousSymbol.coefficient_add,
    Pi.add_apply, HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp]
  rw [show (2 - 2 : ℝ) = 0 by norm_num,
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F 0 hξ]
  split_ifs with hfe
  · simp [HomogeneousSymbol.coefficient_id (hξ := hξ)]
  · simp

private theorem inv_term0_frequencyDeriv_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (((invClassicalSymbol χ L).term 0).frequencyDeriv (EuclideanSpace.single e 1)).coefficient
      (0, ξ) =
      ((-2 : ℂ) * (ξ.ofLp e : ℂ) * (‖ξ‖ ^ (-4 : ℝ) : ℝ)) • ContinuousLinearMap.id ℂ F := by
  rw [coefficient_frequencyDeriv_congr_zero _
      ((HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F (-2)).castDegree
        (by simp : (-2 : ℝ) = -2 - (0 : ℕ)))
      (fun _ hη ↦ by
        rw [HomogeneousSymbol.coefficient_castDegree]
        exact inv_term0_at_zero χ L hη) _ hξ,
    HomogeneousSymbol.frequencyDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree,
    normRpow_frequencyDeriv, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.coefficient_smul, Pi.smul_apply, HomogeneousSymbol.coefficient_comp,
    coefficient_xiCoord e 0 hξ, show (-2 - 2 : ℝ) = -4 by norm_num,
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F (-4) hξ]
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [real_smul_eq_complex _ v, smul_smul, smul_smul]
  congr 1; push_cast; ring

private theorem inv_term0_frequencyDeriv2_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (f e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((((invClassicalSymbol χ L).term 0).frequencyDeriv (EuclideanSpace.single f 1)).frequencyDeriv
      (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      ((-2 : ℂ) * (‖ξ‖ ^ (-4 : ℝ) : ℝ)) • (if f = e then ContinuousLinearMap.id ℂ F else 0) +
        (8 * ((ξ.ofLp f * ξ.ofLp e : ℝ) : ℂ) * (‖ξ‖ ^ (-6 : ℝ) : ℝ)) •
          ContinuousLinearMap.id ℂ F := by
  rw [coefficient_frequencyDeriv2_congr_zero _
      ((HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F (-2)).castDegree
        (by simp : (-2 : ℝ) = -2 - (0 : ℕ)))
      (fun _ hη ↦ by
        rw [HomogeneousSymbol.coefficient_castDegree]
        exact inv_term0_at_zero χ L hη) _ _ hξ,
    HomogeneousSymbol.frequencyDeriv_castDegree, HomogeneousSymbol.frequencyDeriv_castDegree,
    HomogeneousSymbol.coefficient_castDegree, normRpow_frequencyDeriv,
    HomogeneousSymbol.frequencyDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.smul_frequencyDeriv, HomogeneousSymbol.frequencyDeriv_comp,
    xiCoord_frequencyDeriv, normRpow_frequencyDeriv]
  simp only [HomogeneousSymbol.coefficient_smul, Pi.smul_apply, HomogeneousSymbol.coefficient_add,
    Pi.add_apply, HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp,
    coefficient_xiCoord f 0 hξ, coefficient_xiCoord e 0 hξ]
  rw [show (-2 - 2 : ℝ) = -4 by norm_num, show (-4 - 2 : ℝ) = -6 by norm_num,
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F (-4) hξ,
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F (-6) hξ]
  ext v
  by_cases hfe : f = e
  · subst hfe
    simp only [ite_true, HomogeneousSymbol.coefficient_id (hξ := hξ), add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, real_smul_eq_complex, smul_add,
      smul_smul]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  · simp only [hfe, ite_false, HomogeneousSymbol.coefficient_zero, Pi.zero_apply,
      ContinuousLinearMap.zero_comp, zero_add, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_zero, real_smul_eq_complex, smul_smul]
    congr 1; push_cast; ring

private theorem jet_term0_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (O : SecondOrderSymbolJet n F) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((O.toClassicalSymbol χ).term 0).coefficient (0, ξ) =
      ∑ a : Fin n, ∑ b : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.principal a b).toContinuousLinearMap := by
  rw [SecondOrderSymbolJet.toClassicalSymbol, mkThreeTermSymbol_term_zero]
  simp only [HomogeneousSymbol.coefficient_sum, Finset.sum_apply,
    HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp,
    coefficient_constEndo _ 0 hξ, coefficient_xiCoord _ 0 hξ]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [map_smul, map_smul, smul_smul, ← Complex.ofReal_mul]

private theorem jet_term1_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (O : SecondOrderSymbolJet n F) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((O.toClassicalSymbol χ).term 1).coefficient (0, ξ) =
      Complex.I • ∑ a : Fin n, (ξ.ofLp a : ℂ) • (O.subprincipal a).toContinuousLinearMap := by
  rw [SecondOrderSymbolJet.toClassicalSymbol, mkThreeTermSymbol_term_one]
  simp only [HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_smul,
    Pi.smul_apply, HomogeneousSymbol.coefficient_sum, Finset.sum_apply,
    HomogeneousSymbol.coefficient_comp, coefficient_constEndo _ 0 hξ,
    coefficient_xiCoord _ 0 hξ]
  ext v
  simp [Finset.smul_sum]

private theorem jet_term2_at_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (O : SecondOrderSymbolJet n F) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((O.toClassicalSymbol χ).term 2).coefficient (0, ξ) =
      O.zeroOrder.toContinuousLinearMap := by
  rw [SecondOrderSymbolJet.toClassicalSymbol, mkThreeTermSymbol_term_two,
    HomogeneousSymbol.coefficient_castDegree, coefficient_constEndo _ 0 hξ]

private theorem jet_term0_frequencyDeriv_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (O : SecondOrderSymbolJet n F) (e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (((O.toClassicalSymbol χ).term 0).frequencyDeriv (EuclideanSpace.single e 1)).coefficient
      (0, ξ) =
      (2 : ℂ) • ∑ a : Fin n, (ξ.ofLp a : ℂ) • (O.principal a e).toContinuousLinearMap := by
  rw [SecondOrderSymbolJet.toClassicalSymbol, mkThreeTermSymbol_term_zero_eq,
    HomogeneousSymbol.frequencyDeriv_castDegree, HomogeneousSymbol.coefficient_castDegree,
    sum_frequencyDeriv]
  simp_rw [sum_frequencyDeriv, HomogeneousSymbol.frequencyDeriv_castDegree,
    HomogeneousSymbol.frequencyDeriv_comp, constEndo_frequencyDeriv, HomogeneousSymbol.zero_comp,
    HomogeneousSymbol.castDegree_zero, zero_add, xiCoord_frequencyDeriv]
  simp only [HomogeneousSymbol.coefficient_sum, Finset.sum_apply,
    HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp,
    coefficient_constEndo _ 0 hξ, HomogeneousSymbol.coefficient_add, Pi.add_apply,
    coefficient_xiCoord _ 0 hξ]
  have h1 :
      (∑ a : Fin n, ∑ b : Fin n,
        (O.principal a b).toContinuousLinearMap.comp
          (((if a = e then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
            ).coefficient (0, ξ)).comp ((ξ.ofLp b : ℂ) • ContinuousLinearMap.id ℂ F))) =
      ∑ a : Fin n, (ξ.ofLp a : ℂ) • (O.principal a e).toContinuousLinearMap := by
    have ht : ∀ a b : Fin n,
        (O.principal a b).toContinuousLinearMap.comp
          (((if a = e then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
            ).coefficient (0, ξ)).comp ((ξ.ofLp b : ℂ) • ContinuousLinearMap.id ℂ F)) =
        if e = a then (ξ.ofLp b : ℂ) • (O.principal e b).toContinuousLinearMap else 0 := by
      intro a b
      by_cases hae : e = a
      · subst hae
        simp only [ite_true, HomogeneousSymbol.coefficient_id (hξ := hξ),
          ContinuousLinearMap.id_comp]
        ext v; simp
      · simp [Ne.symm hae, hae]
    simp_rw [ht]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [O.principal_symm e a]
  have h2 :
      (∑ a : Fin n, ∑ b : Fin n,
        (O.principal a b).toContinuousLinearMap.comp
          (((ξ.ofLp a : ℂ) • ContinuousLinearMap.id ℂ F).comp
            ((if b = e then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
              ).coefficient (0, ξ)))) =
      ∑ a : Fin n, (ξ.ofLp a : ℂ) • (O.principal a e).toContinuousLinearMap := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ht : ∀ b : Fin n,
        (O.principal a b).toContinuousLinearMap.comp
          (((ξ.ofLp a : ℂ) • ContinuousLinearMap.id ℂ F).comp
            ((if b = e then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
              ).coefficient (0, ξ))) =
        if e = b then (ξ.ofLp a : ℂ) • (O.principal a e).toContinuousLinearMap else 0 := by
      intro b
      by_cases hbe : e = b
      · subst hbe
        simp only [ite_true, HomogeneousSymbol.coefficient_id (hξ := hξ),
          ContinuousLinearMap.comp_id]
        ext v; simp
      · simp [Ne.symm hbe, hbe]
    simp_rw [ht, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [ContinuousLinearMap.comp_add, Finset.sum_add_distrib]
  rw [h1, h2, ← two_smul ℂ]

private theorem jet_term0_frequencyDeriv2_zero (χ : FrequencyCutoff (CoordinateSpace n))
    (O : SecondOrderSymbolJet n F) (f e : Fin n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((((O.toClassicalSymbol χ).term 0).frequencyDeriv (EuclideanSpace.single f 1)).frequencyDeriv
      (EuclideanSpace.single e 1)).coefficient (0, ξ) =
      (2 : ℂ) • (O.principal e f).toContinuousLinearMap := by
  rw [SecondOrderSymbolJet.toClassicalSymbol, mkThreeTermSymbol_term_zero_eq,
    HomogeneousSymbol.frequencyDeriv_castDegree, HomogeneousSymbol.frequencyDeriv_castDegree,
    HomogeneousSymbol.coefficient_castDegree, sum_frequencyDeriv, sum_frequencyDeriv]
  have hid_fd : ∀ c : Fin n,
      (if c = f then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
        ).frequencyDeriv (EuclideanSpace.single e 1) = 0 := by
    intro c; split_ifs <;> simp [id_frequencyDeriv, HomogeneousSymbol.zero_frequencyDeriv]
  simp only [sum_frequencyDeriv, HomogeneousSymbol.frequencyDeriv_castDegree,
    HomogeneousSymbol.frequencyDeriv_comp, constEndo_frequencyDeriv, HomogeneousSymbol.zero_comp,
    HomogeneousSymbol.castDegree_zero, zero_add, xiCoord_frequencyDeriv,
    HomogeneousSymbol.add_frequencyDeriv, hid_fd, HomogeneousSymbol.comp_zero, add_zero,
    HomogeneousSymbol.coefficient_sum, Finset.sum_apply, HomogeneousSymbol.coefficient_castDegree,
    HomogeneousSymbol.coefficient_comp, coefficient_constEndo _ 0 hξ,
    HomogeneousSymbol.coefficient_add, Pi.add_apply]
  have hclean : ∀ a b : Fin n,
      (O.principal a b).toContinuousLinearMap.comp
        (((if a = f then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
          ).coefficient (0, ξ)).comp
            ((if b = e then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
              ).coefficient (0, ξ)) +
          ((if a = e then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
            ).coefficient (0, ξ)).comp
              ((if b = f then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
                ).coefficient (0, ξ))) =
      (if e = b then if f = a then (O.principal e f).toContinuousLinearMap else 0 else 0) +
        (if f = b then if e = a then (O.principal e f).toContinuousLinearMap else 0 else 0) := by
    intro a b
    have ht : ∀ p q : Fin n,
        (O.principal a b).toContinuousLinearMap.comp
          (((if a = p then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
            ).coefficient (0, ξ)).comp
              ((if b = q then HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F else 0
                ).coefficient (0, ξ))) =
        if q = b then if p = a then (O.principal p q).toContinuousLinearMap else 0 else 0 := by
      intro p q
      by_cases hbq : q = b
      · subst hbq
        by_cases hap : p = a
        · subst hap; simp [HomogeneousSymbol.coefficient_id (hξ := hξ)]
        · simp [hap, Ne.symm]
      · simp [hbq, Ne.symm]
    rw [ContinuousLinearMap.comp_add, ht f e, ht e f, O.principal_symm f e]
  simp_rw [hclean, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [two_smul]

private theorem riemann_double_contraction_eq_zero (L : LaplaceSymbolJet n F)
    (ξ : CoordinateSpace n) :
    ∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (ξ.ofLp f * ξ.ofLp e * ξ.ofLp a * ξ.ofLp b) *
        (L.riemann a f b e + L.riemann a e b f) = 0 := by
  have h1 :
      ∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        (ξ.ofLp f * ξ.ofLp e * ξ.ofLp a * ξ.ofLp b) * L.riemann a f b e = 0 := by
    have hswap :
        (∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (ξ.ofLp f * ξ.ofLp e * ξ.ofLp a * ξ.ofLp b) * L.riemann a f b e) =
        -(∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (ξ.ofLp f * ξ.ofLp e * ξ.ofLp a * ξ.ofLp b) * L.riemann a f b e) := by
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext e; rw [Finset.sum_comm]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [L.riemann_antisymm_left f a b e]; ring
    linarith
  have h2 :
      ∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        (ξ.ofLp f * ξ.ofLp e * ξ.ofLp a * ξ.ofLp b) * L.riemann a e b f = 0 := by
    have hswap :
        (∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (ξ.ofLp f * ξ.ofLp e * ξ.ofLp a * ξ.ofLp b) * L.riemann a e b f) =
        -(∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (ξ.ofLp f * ξ.ofLp e * ξ.ofLp a * ξ.ofLp b) * L.riemann a e b f) := by
      conv_lhs => arg 2; ext f; rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]; arg 2; ext f; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [L.riemann_antisymm_right a e f b]; ring
    linarith
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, add_zero]

private theorem ricci_contraction_from_diag (L : LaplaceSymbolJet n F) (ξ : CoordinateSpace n)
    (v : F) :
    (∑ f : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
        ((L.riemann a f b f + L.riemann a f b f : ℝ) : ℂ) • v) =
      (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.ricci a b : ℂ) • v := by
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [smul_smul, ← Finset.sum_smul]
  rw [LaplaceSymbolJet.ricci_def]
  congr 1
  push_cast
  have hric : (∑ f : Fin n, ((L.riemann a f b f : ℂ) + L.riemann a f b f)) =
      2 * ∑ c : Fin n, (L.riemann c a c b : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [L.riemann_antisymm_left f a f b, L.riemann_antisymm_right a f f b]
    push_cast; ring
  simp_rw [← Finset.mul_sum, hric]
  ring

private theorem diag_riemann_sum_reduce (L : LaplaceSymbolJet n F) (ξ : CoordinateSpace n)
    (c₁ c₂ : ℂ) (v : F) :
    (∑ f : Fin n, ∑ e : Fin n,
      c₁ • ((if f = e then ContinuousLinearMap.id ℂ F else 0)
        (c₂ • ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
          ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) • v))) =
      (2 * c₁ * c₂) • ∑ a : Fin n, ∑ b : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.ricci a b : ℂ) • v := by
  have hdiag : ∀ f : Fin n,
      (∑ e : Fin n,
        c₁ • ((if f = e then ContinuousLinearMap.id ℂ F else 0)
          (c₂ • ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) • v))) =
      (c₁ * c₂) • ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
        ((L.riemann a f b f + L.riemann a f b f : ℝ) : ℂ) • v := by
    intro f
    have ht : ∀ e : Fin n,
        c₁ • ((if f = e then ContinuousLinearMap.id ℂ F else 0)
          (c₂ • ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) • v)) =
        if f = e then
          (c₁ * c₂) • ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            ((L.riemann a f b f + L.riemann a f b f : ℝ) : ℂ) • v else 0 := by
      intro e; split_ifs with hfe <;> simp [hfe, smul_smul]
    simp_rw [ht, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hdiag, ← Finset.smul_sum, ricci_contraction_from_diag, smul_smul]
  congr 1; ring

/-- **Normal-coordinate parametrix identity**: the Kohn–Nirenberg composition
`σ(L) ⋆ σ(L^{-1})` equals `1` at the center `x = 0` through symbol orders `j = 0, 1, 2`. -/
theorem invClassicalSymbol_param (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) {j : ℕ} (hj : j ≤ 2) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ClassicalSymbol.sharpTerms (L.toClassicalSymbol χ).term
        (invClassicalSymbol χ L).term j).coefficient (0, ξ) =
      ((ClassicalSymbol.ofHomogeneous χ
        (HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F)).term j).coefficient
        (0, ξ) := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hr2m2 : ‖ξ‖ ^ (2 : ℝ) * ‖ξ‖ ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_add hpos]; norm_num
  have hr2m4 : ‖ξ‖ ^ (2 : ℝ) * ‖ξ‖ ^ (-4 : ℝ) = ‖ξ‖ ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hpos]; norm_num
  have h26c :
      ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) =
        ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]; norm_num
  have hnorm2_coe :
      (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F 2).coefficient
        (0, ξ) = ‖ξ‖ ^ (2 : ℝ) • ContinuousLinearMap.id ℂ F :=
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F 2 hξ
  have hnormm2_coe :
      (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F (-2)).coefficient
        (0, ξ) = ‖ξ‖ ^ (-2 : ℝ) • ContinuousLinearMap.id ℂ F :=
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F (-2) hξ
  have hinv0_sd : ∀ e : Fin n,
      (((invClassicalSymbol χ L).term 0).spatialDeriv (EuclideanSpace.single e 1)).coefficient
        (0, ξ) = 0 := fun e ↦ inv_term0_spatialDeriv_zero χ L e hξ
  interval_cases j
  · rw [ClassicalSymbol.coefficient_sharpTerms_zero,
      laplace_term0_at_zero χ L ξ, inv_term0_at_zero χ L hξ, hnorm2_coe, hnormm2_coe]
    have hrhs :
        ((ClassicalSymbol.ofHomogeneous χ
          (HomogeneousSymbol.id (CoordinateSpace n) (CoordinateSpace n) F)).term 0).coefficient
            (0, ξ) = ContinuousLinearMap.id ℂ F := by
      rw [← HomogeneousSymbol.coefficient_castDegree (by simp : (0 : ℝ) - (0 : ℕ) = 0) _,
        ← ClassicalSymbol.principal_def, ClassicalSymbol.principal_ofHomogeneous,
        HomogeneousSymbol.coefficient_id (hξ := hξ)]
    rw [hrhs]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [real_smul_eq_complex, real_smul_eq_complex, smul_smul, ← Complex.ofReal_mul, hr2m2]
    simp
  · rw [ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm,
      ClassicalSymbol.term_ofHomogeneous_succ, HomogeneousSymbol.coefficient_zero, Pi.zero_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      coefficient_sharpTerm_zero, coefficient_sharpTerm_one, hinv0_sd,
      ContinuousLinearMap.comp_zero, Finset.sum_const_zero, smul_zero, add_zero]
    rw [inv_term0_at_zero χ L hξ, invClassicalSymbol_term_coe, laplace_term0_at_zero χ L ξ,
      hnorm2_coe, hnormm2_coe, invPower_term1_at_zero χ L 1 hξ, laplace_term1_at_zero χ L hξ]
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      sum_apply]
    rw [show (-(2 * ((1 : ℕ) : ℝ)) - 2) = -4 by norm_num]
    simp_rw [real_smul_eq_complex, map_smul, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [Nat.cast_one, mul_one, smul_smul]
    have hc :
        ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) * (-Complex.I * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) * (ξ.ofLp a : ℂ)) +
          (Complex.I * (ξ.ofLp a : ℂ)) * ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) = 0 := by
      have hmul : ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) =
          ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hr2m4]
      linear_combination (-Complex.I * (ξ.ofLp a : ℂ)) * hmul
    rw [← add_smul, ← mul_assoc Complex.I, hc, zero_smul]
  · have hlap0_fd : ∀ e : Fin n,
        (((L.toClassicalSymbol χ).term 0).frequencyDeriv (EuclideanSpace.single e 1)).coefficient
          (0, ξ) = (2 * (ξ.ofLp e : ℂ)) • ContinuousLinearMap.id ℂ F :=
      fun e ↦ laplace_term0_frequencyDeriv_zero χ L e hξ
    have hinv1_sd : ∀ e : Fin n,
        (((invClassicalSymbol χ L).term 1).spatialDeriv (EuclideanSpace.single e 1)).coefficient
          (0, ξ) = (-Complex.I * (‖ξ‖ ^ (-4 : ℝ) : ℝ)) •
            ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.linSubprincipal a e).toContinuousLinearMap :=
      fun e ↦ inv_term1_spatialDeriv_zero χ L e hξ
    have hlap0_fd2 : ∀ f e : Fin n,
        ((((L.toClassicalSymbol χ).term 0).frequencyDeriv
            (EuclideanSpace.single f 1)).frequencyDeriv
          (EuclideanSpace.single e 1)).coefficient (0, ξ) =
          (2 : ℂ) • (if f = e then ContinuousLinearMap.id ℂ F else 0) :=
      fun f e ↦ laplace_term0_frequencyDeriv2_zero χ L f e hξ
    have hinv0_sd2 : ∀ f e : Fin n,
        ((((invClassicalSymbol χ L).term 0).spatialDeriv (EuclideanSpace.single f 1)).spatialDeriv
          (EuclideanSpace.single e 1)).coefficient (0, ξ) =
          (-(1 / 3 : ℂ) * (‖ξ‖ ^ (-4 : ℝ) : ℝ)) •
            ∑ a : Fin n, ∑ b : Fin n,
              ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
                (((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) •
                  ContinuousLinearMap.id ℂ F) :=
      fun f e ↦ inv_term0_spatialDeriv2_zero χ L f e hξ
    rw [ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm,
      ClassicalSymbol.term_ofHomogeneous_succ, HomogeneousSymbol.coefficient_zero, Pi.zero_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      coefficient_sharpTerm_zero, coefficient_sharpTerm_one, coefficient_sharpTerm_two_zero,
      hinv0_sd, ContinuousLinearMap.comp_zero, add_zero]
    simp_rw [invClassicalSymbol_term_coe]
    rw [invPower_term2_at_zero χ L 1 hξ, invPower_term1_at_zero χ L 1 hξ,
      invPower_term0_at_zero χ L 1 hξ, laplace_term0_at_zero χ L ξ, laplace_term1_at_zero χ L hξ,
      laplace_term2_at_zero χ L hξ, hnorm2_coe]
    simp_rw [hlap0_fd, hinv1_sd, hlap0_fd2, hinv0_sd2]
    ext v
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, sum_apply, zero_apply, Nat.cast_one]
    rw [show (-(2 * (1 : ℝ)) - 2) = -4 by norm_num,
      show (-(2 * (1 : ℝ)) - 4) = -6 by norm_num,
      show (-(2 * (1 : ℝ))) = -2 by norm_num]
    simp_rw [real_smul_eq_complex]
    have hq_cancel :
        ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) •
          ((-1 * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) • L.zeroOrder.toContinuousLinearMap v) +
          L.zeroOrder.toContinuousLinearMap (((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) • v) = 0 := by
      rw [map_smul, smul_smul]
      have hmul : ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) =
          ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hr2m4]
      rw [← add_smul]
      convert zero_smul ℂ (L.zeroOrder.toContinuousLinearMap v) using 2
      linear_combination -hmul
    have hp_cancel :
        ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) • (((1 * (1 + 1) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) •
          ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.linSubprincipal a b).toContinuousLinearMap v) +
        (-Complex.I) • ∑ e : Fin n, (2 * (ξ.ofLp e : ℂ)) •
          ((-Complex.I * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
            ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.linSubprincipal a e).toContinuousLinearMap v) = 0 := by
      simp only [Finset.smul_sum, smul_smul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hc :
          ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((1 * (1 + 1) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) *
            ((ξ.ofLp a * ξ.ofLp e : ℝ) : ℂ)) +
          (-Complex.I) * (2 * (ξ.ofLp e : ℂ) * ((-Complex.I * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) *
            (ξ.ofLp a : ℂ))) = 0 := by
        push_cast
        linear_combination (2 * (ξ.ofLp a : ℂ) * (ξ.ofLp e : ℂ)) * h26c +
          (2 * (ξ.ofLp a : ℂ) * (ξ.ofLp e : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) * hi
      rw [← add_smul, hc, zero_smul]
    have hric_cancel :
        -(((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) • (((1 * (1 + 1) / 3 : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) •
          ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.ricci a b : ℂ) • v)) +
        (-1 / 2 : ℂ) • ∑ f : Fin n, ∑ e : Fin n, (2 : ℂ) •
          ((if f = e then ContinuousLinearMap.id ℂ F else 0)
            ((-(1 / 3 : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
              ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
                ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) • v)) = 0 := by
      rw [diag_riemann_sum_reduce, smul_smul, smul_smul, ← neg_smul, ← add_smul]
      convert zero_smul ℂ _ using 2
      linear_combination -(2 / 3 : ℂ) * h26c
    have hss_cancel :
        -(((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) • (((1 * (1 + 1) / 2 : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) •
          ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            (L.constSubprincipal a ∘ₗ L.constSubprincipal b).toContinuousLinearMap v)) +
        (Complex.I • ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.constSubprincipal a).toContinuousLinearMap)
          ((-Complex.I * 1 * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
            ∑ b : Fin n, (ξ.ofLp b : ℂ) • (L.constSubprincipal b).toContinuousLinearMap v) = 0 := by
      simp only [smul_apply, sum_apply, map_smul, map_sum, Finset.smul_sum, smul_smul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hcomp :
          (L.constSubprincipal a ∘ₗ L.constSubprincipal b).toContinuousLinearMap v =
            (L.constSubprincipal a).toContinuousLinearMap
              ((L.constSubprincipal b).toContinuousLinearMap v) := rfl
      rw [hcomp, ← neg_smul, ← add_smul]
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      convert zero_smul ℂ _ using 2
      push_cast
      linear_combination -((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ)) * h26c -
        ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) * hi
    simp only [smul_add, smul_sub]
    simp only [smul_apply, sum_apply] at hss_cancel
    rw [abel4_param, hq_cancel, hp_cancel, hric_cancel, hss_cancel, add_zero, add_zero, add_zero]

/-- Multiplicative recursion for normal-coordinate inverse powers:
`σ(L^{-1}) ⋆ σ(L^{-m}) = σ(L^{-(m+1)})` at `x = 0` through symbol orders `j = 0, 1, 2`. -/
theorem invPowerClassicalSymbol_step (χ : FrequencyCutoff (CoordinateSpace n))
    (L : LaplaceSymbolJet n F) (m : ℕ) {j : ℕ} (hj : j ≤ 2) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ClassicalSymbol.sharpTerms (invClassicalSymbol χ L).term
        (invPowerClassicalSymbol χ L m).term j).coefficient (0, ξ) =
      ((invPowerClassicalSymbol χ L (m + 1)).term j).coefficient (0, ξ) := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hpow : ∀ a b : ℝ, ‖ξ‖ ^ a * ‖ξ‖ ^ b = ‖ξ‖ ^ (a + b) :=
    fun a b ↦ (Real.rpow_add hpos a b).symm
  have hpow_c : ∀ a b : ℝ,
      ((‖ξ‖ ^ a : ℝ) : ℂ) * ((‖ξ‖ ^ b : ℝ) : ℂ) = ((‖ξ‖ ^ (a + b) : ℝ) : ℂ) := by
    intro a b; rw [← Complex.ofReal_mul, hpow]
  have hnorm_m2 :
      (HomogeneousSymbol.normRpow (CoordinateSpace n) (CoordinateSpace n) F (-2)).coefficient
        (0, ξ) = ‖ξ‖ ^ (-2 : ℝ) • ContinuousLinearMap.id ℂ F :=
    HomogeneousSymbol.coefficient_normRpow_of_ne_zero (CoordinateSpace n) F (-2) hξ
  have hm_sd : ∀ e : Fin n,
      (((invPowerClassicalSymbol χ L m).term 0).spatialDeriv
        (EuclideanSpace.single e 1)).coefficient (0, ξ) = 0 :=
    fun e ↦ invPower_term0_spatialDeriv_zero χ L m e ξ
  interval_cases j
  · rw [ClassicalSymbol.coefficient_sharpTerms_zero, inv_term0_at_zero χ L hξ,
      hnorm_m2, invPower_term0_at_zero χ L m hξ, invPower_term0_at_zero χ L (m + 1) hξ]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    simp_rw [real_smul_eq_complex]
    rw [smul_smul, ← Complex.ofReal_mul, hpow]
    congr 2; push_cast; ring_nf
  · rw [ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      coefficient_sharpTerm_zero, coefficient_sharpTerm_one, hm_sd, ContinuousLinearMap.comp_zero,
      Finset.sum_const_zero, smul_zero, add_zero]
    rw [inv_term0_at_zero χ L hξ, hnorm_m2, invClassicalSymbol_term_coe,
      invPower_term1_at_zero χ L m hξ, invPower_term1_at_zero χ L 1 hξ,
      invPower_term0_at_zero χ L m hξ, invPower_term1_at_zero χ L (m + 1) hξ]
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      sum_apply]
    simp_rw [real_smul_eq_complex, map_smul, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Nat.cast_one, mul_one, smul_smul, ← add_smul]
    congr 1
    have hm2' : ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ) =
        ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 2) : ℝ) : ℂ) := by
      rw [hpow_c]; congr 2; ring
    have hm4'' : ((‖ξ‖ ^ (-2 - 2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) =
        ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 2) : ℝ) : ℂ) := by
      rw [hpow_c]; congr 2; ring
    push_cast
    linear_combination (-Complex.I * (m : ℂ) * (ξ.ofLp a : ℂ)) * hm2' +
      (-Complex.I * (ξ.ofLp a : ℂ)) * hm4''
  · have hinv0_fd : ∀ e : Fin n,
        (((invClassicalSymbol χ L).term 0).frequencyDeriv (EuclideanSpace.single e 1)).coefficient
          (0, ξ) =
          ((-2 : ℂ) * (ξ.ofLp e : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
            ContinuousLinearMap.id ℂ F :=
      fun e ↦ inv_term0_frequencyDeriv_zero χ L e hξ
    have hm1_sd : ∀ e : Fin n,
        (((invPowerClassicalSymbol χ L m).term 1).spatialDeriv
          (EuclideanSpace.single e 1)).coefficient (0, ξ) =
          (-Complex.I * (m : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
            ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.linSubprincipal a e).toContinuousLinearMap :=
      fun e ↦ invPower_term1_spatialDeriv_zero χ L m e hξ
    have hinv0_fd2 : ∀ f e : Fin n,
        ((((invClassicalSymbol χ L).term 0).frequencyDeriv
          (EuclideanSpace.single f 1)).frequencyDeriv (EuclideanSpace.single e 1)).coefficient
          (0, ξ) =
          ((-2 : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
            (if f = e then ContinuousLinearMap.id ℂ F else 0) +
            (8 * ((ξ.ofLp f * ξ.ofLp e : ℝ) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) •
              ContinuousLinearMap.id ℂ F :=
      fun f e ↦ inv_term0_frequencyDeriv2_zero χ L f e hξ
    have hm0_sd2 : ∀ f e : Fin n,
        ((((invPowerClassicalSymbol χ L m).term 0).spatialDeriv
          (EuclideanSpace.single f 1)).spatialDeriv (EuclideanSpace.single e 1)).coefficient
          (0, ξ) =
          (-((m : ℂ) / 3) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
            ∑ a : Fin n, ∑ b : Fin n,
              ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
                (((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) •
                  ContinuousLinearMap.id ℂ F) :=
      fun f e ↦ invPower_term0_spatialDeriv2_zero χ L m f e hξ
    rw [ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
      coefficient_sharpTerm_zero, coefficient_sharpTerm_one, coefficient_sharpTerm_two_zero,
      hm_sd, ContinuousLinearMap.comp_zero, add_zero]
    rw [inv_term0_at_zero χ L hξ, hnorm_m2]
    simp_rw [invClassicalSymbol_term_coe]
    rw [invPower_term0_at_zero χ L m hξ, invPower_term1_at_zero χ L 1 hξ,
      invPower_term1_at_zero χ L m hξ, invPower_term2_at_zero χ L 1 hξ,
      invPower_term2_at_zero χ L m hξ, invPower_term2_at_zero χ L (m + 1) hξ]
    simp_rw [hinv0_fd, hm1_sd, hinv0_fd2, hm0_sd2]
    ext v
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, sum_apply, Nat.cast_one, Nat.cast_add]
    rw [show (-(2 * (1 : ℝ)) - 2) = -4 by norm_num,
      show (-(2 * (1 : ℝ)) - 4) = -6 by norm_num]
    simp_rw [real_smul_eq_complex]
    have hm2 : ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ) =
        ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 2) : ℝ) : ℂ) := by
      rw [hpow_c]; congr 2; ring
    have hm4 : ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 4) : ℝ) : ℂ) =
        ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 4) : ℝ) : ℂ) := by
      rw [hpow_c]; congr 2; ring
    have hm4' : ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ) =
        ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 4) : ℝ) : ℂ) := by
      rw [hpow_c]; congr 2; ring
    have hm6' : ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) =
        ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 4) : ℝ) : ℂ) := by
      rw [hpow_c]; congr 2; ring
    have hm4'' : ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) =
        ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 2) : ℝ) : ℂ) := by
      rw [hpow_c]; congr 2; ring
    have hq_piece :
        ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) • ((-(m : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
          L.zeroOrder.toContinuousLinearMap v) +
        ((-1 * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) • L.zeroOrder.toContinuousLinearMap)
          (((‖ξ‖ ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) • v) =
        (-((m : ℂ) + 1) * ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 2) : ℝ) : ℂ)) •
          L.zeroOrder.toContinuousLinearMap v := by
      rw [smul_apply, map_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      linear_combination -(m : ℂ) * hm2 - hm4''
    have hp_piece :
        ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) •
          (((m : ℂ) * ((m : ℂ) + 1) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 4) : ℝ) : ℂ)) •
          ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.linSubprincipal a b).toContinuousLinearMap v) +
        ((1 * (1 + 1) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) • (∑ a : Fin n, ∑ b : Fin n,
          ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.linSubprincipal a b).toContinuousLinearMap)
          (((‖ξ‖ ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) • v) +
        (-Complex.I) • ∑ e : Fin n, ((-2 : ℂ) * (ξ.ofLp e : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
          ((-Complex.I * (m : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
            ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.linSubprincipal a e).toContinuousLinearMap v) =
        (((m : ℂ) + 1) * ((m : ℂ) + 1 + 1) * ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 4) : ℝ) : ℂ)) •
          ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            (L.linSubprincipal a b).toContinuousLinearMap v := by
      simp only [sum_apply, smul_apply, map_smul, Finset.smul_sum, smul_smul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [← add_smul]
      congr 1
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination ((m : ℂ) * ((m : ℂ) + 1) * ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ))) * hm4 +
        (2 * ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ))) * hm6' +
        (2 * (m : ℂ) * ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ))) * hm4' -
        (2 * (m : ℂ) * ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ)) *
          ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) * hi
    have hss_piece :
        -(((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) • (((m : ℂ) * ((m : ℂ) + 1) / 2 *
          ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 4) : ℝ) : ℂ)) •
          ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            (L.constSubprincipal a ∘ₗ L.constSubprincipal b).toContinuousLinearMap v)) +
        ((-Complex.I * 1 * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
          ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.constSubprincipal a).toContinuousLinearMap)
          ((-Complex.I * (m : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
            ∑ b : Fin n, (ξ.ofLp b : ℂ) • (L.constSubprincipal b).toContinuousLinearMap v) -
        ((1 * (1 + 1) / 2 : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) • (∑ a : Fin n, ∑ b : Fin n,
          ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            (L.constSubprincipal a ∘ₗ L.constSubprincipal b).toContinuousLinearMap)
          (((‖ξ‖ ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) • v) =
        -((((m : ℂ) + 1) * ((m : ℂ) + 1 + 1) / 2 *
          ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 4) : ℝ) : ℂ)) •
          ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            (L.constSubprincipal a ∘ₗ L.constSubprincipal b).toContinuousLinearMap v) := by
      simp only [smul_apply, sum_apply, map_smul, map_sum, Finset.smul_sum, smul_smul,
        sub_eq_add_neg]
      conv_lhs => arg 1; arg 2; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib, ← neg_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hcomp :
          (L.constSubprincipal a ∘ₗ L.constSubprincipal b).toContinuousLinearMap v =
            (L.constSubprincipal a).toContinuousLinearMap
              ((L.constSubprincipal b).toContinuousLinearMap v) := rfl
      rw [hcomp, ← add_smul, ← add_smul]
      congr 1
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination -(((m : ℂ) * ((m : ℂ) + 1) / 2) *
          ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ))) * hm4 -
        ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ)) * hm6' -
        ((m : ℂ) * ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ))) * hm4' +
        ((m : ℂ) * ((ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ)) *
          ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) * hi
    have hric_piece :
        -(((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ) • (((m : ℂ) * ((m : ℂ) + 1) / 3 *
          ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 4) : ℝ) : ℂ)) •
          ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.ricci a b : ℂ) • v)) -
        ((1 * (1 + 1) / 3 : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) • (∑ a : Fin n, ∑ b : Fin n,
          ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • ((L.ricci a b : ℂ) • ContinuousLinearMap.id ℂ F))
          (((‖ξ‖ ^ (-(2 * (m : ℝ))) : ℝ) : ℂ) • v) +
        (-1 / 2 : ℂ) • ∑ f : Fin n, ∑ e : Fin n,
          (((-2 : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
            (if f = e then ContinuousLinearMap.id ℂ F else 0) +
            (8 * ((ξ.ofLp f * ξ.ofLp e : ℝ) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) •
              ContinuousLinearMap.id ℂ F)
          ((-((m : ℂ) / 3) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
            ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
              ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) • v) =
        -((((m : ℂ) + 1) * ((m : ℂ) + 1 + 1) / 3 *
          ((‖ξ‖ ^ (-(2 * ((m : ℝ) + 1)) - 4) : ℝ) : ℂ)) •
          ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.ricci a b : ℂ) • v) := by
      have hvanish :
          (∑ f : Fin n, ∑ e : Fin n,
            (8 * ((ξ.ofLp f * ξ.ofLp e : ℝ) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) •
              ((-((m : ℂ) / 3) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
                ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
                  ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) • v)) = 0 := by
        have hsum0c :
            (∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              ((ξ.ofLp f * ξ.ofLp e * ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
                ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ)) = 0 := by
          have := congrArg Complex.ofReal (riemann_double_contraction_eq_zero L ξ)
          push_cast at this; simpa using this
        have hsum_eq :
            (∑ f : Fin n, ∑ e : Fin n,
              (8 * ((ξ.ofLp f * ξ.ofLp e : ℝ) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) •
                ((-((m : ℂ) / 3) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
                  ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
                    ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) • v)) =
            (8 * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ) *
              (-((m : ℂ) / 3) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) *
              ∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                ((ξ.ofLp f * ξ.ofLp e * ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
                  ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ)) • v := by
          simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_smul]
          congr 1
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun e _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          push_cast; ring
        rw [hsum_eq, hsum0c, mul_zero, zero_smul]
      have hsplit2 :
          (∑ f : Fin n, ∑ e : Fin n,
            (((-2 : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) •
              (if f = e then ContinuousLinearMap.id ℂ F else 0) +
              (8 * ((ξ.ofLp f * ξ.ofLp e : ℝ) : ℂ) * ((‖ξ‖ ^ (-6 : ℝ) : ℝ) : ℂ)) •
                ContinuousLinearMap.id ℂ F)
            ((-((m : ℂ) / 3) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ)) •
              ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
                ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) • v)) =
          (2 * ((-2 : ℂ) * ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ)) *
            (-((m : ℂ) / 3) * ((‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ) : ℂ))) •
            ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (L.ricci a b : ℂ) • v := by
        simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, Finset.sum_add_distrib]
        rw [diag_riemann_sum_reduce, hvanish, add_zero]
      rw [hsplit2, smul_smul]
      simp only [smul_apply, sum_apply, ContinuousLinearMap.id_apply,
        Finset.smul_sum, smul_smul, sub_eq_add_neg, ← neg_smul, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← add_smul, ← add_smul]
      congr 1
      linear_combination -(((m : ℂ) * ((m : ℂ) + 1) / 3) *
          ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) * (L.ricci a b : ℂ)) * hm4 -
        ((2 / 3 : ℂ) * ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) * (L.ricci a b : ℂ)) * hm6' -
        ((2 * (m : ℂ) / 3) * ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) * (L.ricci a b : ℂ)) * hm4'
    simp only [smul_add, smul_sub]
    simp only [smul_apply, sum_apply] at hq_piece hp_piece hss_piece
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.id_apply] at hric_piece
    rw [abel4_step, hq_piece, hp_piece, hric_piece, hss_piece]
    simp only [sub_eq_add_neg]

/-- On the unit cosphere `‖ξ‖ = 1`, `WodzickiResidue.LaplaceSymbolJet.compResidueSymbol` agrees
with the order-`-2m` homogeneous term of the Kohn–Nirenberg composition
`σ(O) ⋆ σ(L^{-m})` at `x = 0`. -/
theorem compResidueSymbol_eq_homogeneousSharpTerms (χ : FrequencyCutoff (CoordinateSpace n))
    (O : SecondOrderSymbolJet n F) (L : LaplaceSymbolJet n F) (m : ℕ)
    {ξ : CoordinateSpace n} (hξ : ‖ξ‖ = 1) :
    (ClassicalSymbol.sharpTerms (O.toClassicalSymbol χ).term
        (invPowerClassicalSymbol χ L m).term 2).coefficient (0, ξ) =
      (L.compResidueSymbol O m ξ).toContinuousLinearMap := by
  have hξ0 : ξ ≠ 0 := by intro h; simp [h] at hξ
  have hrpow : ∀ r : ℝ, ‖ξ‖ ^ r = 1 := fun r ↦ by rw [hξ, Real.one_rpow]
  have hm_sd : ∀ e : Fin n,
      (((invPowerClassicalSymbol χ L m).term 0).spatialDeriv
        (EuclideanSpace.single e 1)).coefficient (0, ξ) = 0 :=
    fun e ↦ invPower_term0_spatialDeriv_zero χ L m e ξ
  have ho0_fd : ∀ e : Fin n,
      (((O.toClassicalSymbol χ).term 0).frequencyDeriv (EuclideanSpace.single e 1)).coefficient
        (0, ξ) =
        (2 : ℂ) • ∑ a : Fin n, (ξ.ofLp a : ℂ) • (O.principal a e).toContinuousLinearMap :=
    fun e ↦ jet_term0_frequencyDeriv_zero χ O e hξ0
  have hm1_sd : ∀ e : Fin n,
      (((invPowerClassicalSymbol χ L m).term 1).spatialDeriv
        (EuclideanSpace.single e 1)).coefficient (0, ξ) =
        (-Complex.I * (m : ℂ) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ)) •
          ∑ a : Fin n, (ξ.ofLp a : ℂ) • (L.linSubprincipal a e).toContinuousLinearMap :=
    fun e ↦ invPower_term1_spatialDeriv_zero χ L m e hξ0
  have ho0_fd2 : ∀ f e : Fin n,
      ((((O.toClassicalSymbol χ).term 0).frequencyDeriv
        (EuclideanSpace.single f 1)).frequencyDeriv (EuclideanSpace.single e 1)).coefficient
        (0, ξ) =
        (2 : ℂ) • (O.principal e f).toContinuousLinearMap :=
    fun f e ↦ jet_term0_frequencyDeriv2_zero χ O f e hξ0
  have hm0_sd2 : ∀ f e : Fin n,
      ((((invPowerClassicalSymbol χ L m).term 0).spatialDeriv
        (EuclideanSpace.single f 1)).spatialDeriv (EuclideanSpace.single e 1)).coefficient
        (0, ξ) =
        (-((m : ℂ) / 3) * (‖ξ‖ ^ (-(2 * (m : ℝ)) - 2) : ℝ)) •
          ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
              (((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) •
                ContinuousLinearMap.id ℂ F) :=
    fun f e ↦ invPower_term0_spatialDeriv2_zero χ L m f e hξ0
  rw [ClassicalSymbol.coefficient_sharpTerms_eq_sum_term_sharpTerm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    coefficient_sharpTerm_zero, coefficient_sharpTerm_one, coefficient_sharpTerm_two_zero,
    hm_sd, ContinuousLinearMap.comp_zero, add_zero, jet_term0_at_zero χ O hξ0,
    jet_term1_at_zero χ O hξ0, jet_term2_at_zero χ O hξ0, invPower_term0_at_zero χ L m hξ0,
    invPower_term1_at_zero χ L m hξ0, invPower_term2_at_zero χ L m hξ0, ho0_fd, hm1_sd, ho0_fd2,
    hm0_sd2, hrpow]
  ext v
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, sum_apply, Complex.ofReal_one, mul_one, one_smul]
  have hzero : O.zeroOrder.toContinuousLinearMap v = O.zeroOrder v := rfl
  have hsub :
      (Complex.I • ∑ a : Fin n, (ξ.ofLp a : ℂ) • (O.subprincipal a).toContinuousLinearMap)
        ((-Complex.I * (m : ℂ)) • ∑ b : Fin n,
          (ξ.ofLp b : ℂ) • (L.constSubprincipal b).toContinuousLinearMap v) =
      (m : ℂ) • ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
        (O.subprincipal a) ((L.constSubprincipal b) v) := by
    simp only [smul_apply, sum_apply, map_smul, map_sum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hcomp :
        (O.subprincipal a).toContinuousLinearMap
          ((L.constSubprincipal b).toContinuousLinearMap v) =
          O.subprincipal a (L.constSubprincipal b v) := rfl
    rw [hcomp]
    congr 1
    push_cast
    linear_combination -((m : ℂ) * (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ)) * hi
  have hinv2 :
      (∑ a : Fin n, ∑ b : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.principal a b).toContinuousLinearMap)
        (((-(m : ℂ)) • L.zeroOrder.toContinuousLinearMap v +
          ((m : ℂ) * ((m : ℂ) + 1)) • ∑ c : Fin n, ∑ d : Fin n,
            ((ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) • (L.linSubprincipal c d).toContinuousLinearMap v -
          ((m : ℂ) * ((m : ℂ) + 1) / 3) • ∑ c : Fin n, ∑ d : Fin n,
            ((ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) • ((L.ricci c d : ℂ) • v)) -
          ((m : ℂ) * ((m : ℂ) + 1) / 2) • ∑ c : Fin n, ∑ d : Fin n,
            ((ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) •
              (L.constSubprincipal c ∘ₗ L.constSubprincipal d).toContinuousLinearMap v) =
      ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
        (O.principal a b)
          (((-(m : ℂ)) • L.zeroOrder +
            ((m : ℂ) * ((m : ℂ) + 1)) • ∑ c : Fin n, ∑ d : Fin n,
              ((ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) • L.linSubprincipal c d -
            ((m : ℂ) * ((m : ℂ) + 1) / 3) • ∑ c : Fin n, ∑ d : Fin n,
              ((ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) •
                ((L.ricci c d : ℂ) • (LinearMap.id : F →ₗ[ℂ] F)) -
            ((m : ℂ) * ((m : ℂ) + 1) / 2) • ∑ c : Fin n, ∑ d : Fin n,
              ((ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) •
                (L.constSubprincipal c ∘ₗ L.constSubprincipal d)) v) := by
    simp only [sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    refine congrArg (fun x ↦ ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.principal a b) x) ?_
    simp only [LinearMap.coe_toContinuousLinearMap', neg_smul, Complex.ofReal_mul,
      Complex.coe_smul, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.coe_sum,
      LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.id_coe, id_eq]
  have hlin :
      (-Complex.I) • ∑ e : Fin n, ((2 : ℂ) • ∑ a : Fin n,
        (ξ.ofLp a : ℂ) • (O.principal a e).toContinuousLinearMap)
          ((-Complex.I * (m : ℂ)) • ∑ b : Fin n,
            (ξ.ofLp b : ℂ) • (L.linSubprincipal b e).toContinuousLinearMap v) =
      -((2 * (m : ℂ)) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • (O.principal a c) ((L.linSubprincipal b c) v)) := by
    simp only [smul_apply, sum_apply, map_smul, map_sum, Finset.smul_sum, smul_smul]
    conv_rhs => simp only [← Finset.sum_neg_distrib, ← neg_smul]
    conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hcomp :
        (O.principal a c).toContinuousLinearMap ((L.linSubprincipal b c).toContinuousLinearMap v) =
          O.principal a c (L.linSubprincipal b c v) := rfl
    rw [hcomp]
    congr 1
    push_cast
    linear_combination (2 * (m : ℂ) * (ξ.ofLp a : ℂ) * (ξ.ofLp b : ℂ)) * hi
  have hriem :
      (-1 / 2 : ℂ) • ∑ f : Fin n, ∑ e : Fin n,
        (2 : ℂ) • (O.principal e f).toContinuousLinearMap
          ((-((m : ℂ) / 3)) • ∑ a : Fin n, ∑ b : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
              ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ) • v) =
      ((2 * (m : ℂ)) / 3) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • ((L.riemann a c b d : ℂ) • O.principal c d v) := by
    simp only [map_smul, map_sum, Finset.smul_sum, smul_smul]
    have h1 :
        (∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          ((-1 / 2 : ℂ) * 2 * (-((m : ℂ) / 3)) * ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
            ((L.riemann a f b e : ℝ) : ℂ)) • O.principal e f v) =
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (((m : ℂ) / 3) * ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) * (L.riemann a c b d : ℂ)) •
            O.principal c d v) := by
      conv_lhs => arg 2; ext f; rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [O.principal_symm d c]
      congr 1; ring
    have h2 :
        (∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          ((-1 / 2 : ℂ) * 2 * (-((m : ℂ) / 3)) * ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
            ((L.riemann a e b f : ℝ) : ℂ)) • O.principal e f v) =
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (((m : ℂ) / 3) * ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) * (L.riemann a c b d : ℂ)) •
            O.principal c d v) := by
      conv_lhs => arg 2; ext f; rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1; ring
    have hsplit :
        (∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          ((-1 / 2 : ℂ) * (2 * (-((m : ℂ) / 3) * (((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
            ((L.riemann a f b e + L.riemann a e b f : ℝ) : ℂ))))) •
            (O.principal e f).toContinuousLinearMap v) =
        (∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          ((-1 / 2 : ℂ) * 2 * (-((m : ℂ) / 3)) * ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
            ((L.riemann a f b e : ℝ) : ℂ)) • O.principal e f v) +
        (∑ f : Fin n, ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          ((-1 / 2 : ℂ) * 2 * (-((m : ℂ) / 3)) * ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) *
            ((L.riemann a e b f : ℝ) : ℂ)) • O.principal e f v) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun e _ ↦
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have ho : (O.principal e f).toContinuousLinearMap v = O.principal e f v := rfl
      rw [ho, ← add_smul]
      congr 1; push_cast; ring
    rw [hsplit, h1, h2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← add_smul]; congr 1; ring
  have hgoal :
      ((L.compResidueSymbol O m ξ).toContinuousLinearMap) v =
        O.zeroOrder v +
          (m : ℂ) • ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            O.subprincipal a (L.constSubprincipal b v) +
          ∑ a : Fin n, ∑ b : Fin n, ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) •
            (O.principal a b)
              (((-(m : ℂ)) • L.zeroOrder +
                ((m : ℂ) * ((m : ℂ) + 1)) • ∑ c : Fin n, ∑ d : Fin n,
                  ((ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) • L.linSubprincipal c d -
                ((m : ℂ) * ((m : ℂ) + 1) / 3) • ∑ c : Fin n, ∑ d : Fin n,
                  ((ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) •
                    ((L.ricci c d : ℂ) • (LinearMap.id : F →ₗ[ℂ] F)) -
                ((m : ℂ) * ((m : ℂ) + 1) / 2) • ∑ c : Fin n, ∑ d : Fin n,
                  ((ξ.ofLp c * ξ.ofLp d : ℝ) : ℂ) •
                    (L.constSubprincipal c ∘ₗ L.constSubprincipal d)) v) -
          (2 * (m : ℂ)) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • O.principal a c (L.linSubprincipal b c v) +
          ((2 * (m : ℂ)) / 3) • ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            ((ξ.ofLp a * ξ.ofLp b : ℝ) : ℂ) • ((L.riemann a c b d : ℂ) • O.principal c d v) := by
    rw [LaplaceSymbolJet.compResidueSymbol_def, LaplaceSymbolJet.invPowerSubsubprincipalEven_def]
    simp [LinearMap.toContinuousLinearMap]
  simp only [smul_apply, sum_apply] at hinv2 hsub hlin hriem
  rw [hgoal, hinv2, hsub, hzero, hlin, hriem]
  abel

end ClassicalParametrix
end WodzickiResidue
end
