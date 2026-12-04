module

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Random Access Code Bound for Matching Correlations

This module proves the uniform-cube Holevo coordinate-sum inequality (Nayak) and the
Kerenidis--de Wolf quantum random access code (QRAC) exponential lower bound for codes with
vertex-disjoint matching correlations, under standard Lean axioms.

## Main definitions

* `PaperLib.coordAvg`: single-coordinate averaged density matrix on the Boolean cube.

## Main results

* `PaperLib.binEntropy_half_sub_le`: binary entropy Pinsker bound
  `Real.binEntropy (1 / 2 - t) ≤ Real.log 2 - 2 * t ^ 2` for `t ∈ [0, 1 / 2]`.
* `PaperLib.sum_holevoInformation_coordAvg_le`: uniform-cube Holevo coordinate-sum inequality
  `∑ i, χ(U_1, coordAvg ρ i) ≤ χ(U_n, ρ)`.
* `PaperLib.holevo_matching_bound`: Kerenidis--de Wolf matching QRAC bound
  `Real.exp ((γ₀ ^ 2 / 2) * |I₂|) ≤ m`.

## References

* A. Nayak, *Optimal lower bounds for quantum automata and random access codes*, FOCS 1999,
  pp. 369--376.
* I. Kerenidis and R. de Wolf, *Exponential lower bound for 2-query locally decodable codes
  via a quantum argument*, J. Comput. System Sci. 69 (2004), no. 3, 395--420.
-/

public section

noncomputable section

open scoped BigOperators ENNReal ComplexOrder Matrix MatrixOrder

namespace PaperLib

open Cslib.BitString (signVal signVal_false signVal_true signVal_mul_self)
open Cslib.Quantum (IsDensityMatrix POVM SupportLE classicalQuantumState holevoInformation
  holevoInformation_le_logb_card holevoInformation_nonneg isDensityMatrix_classicalQuantumState
  isDensityMatrix_pureState mutualInfo_measureDensity_le_holevoInformation
  mutualInformation_classicalQuantumState_eq_coe_sum
  mutualInformation_classicalQuantumState_eq_holevoInformation partialTraceRight
  partialTraceRight_classicalQuantumState pureState relativeEntropyReal
  relativeEntropy_of_supportLE relativeEntropy_sum_smul_le
  sum_weighted_relativeEntropy_eq_mutualInformation_add
  supportLE_partialTraceRight_classicalQuantumState)

private def matchingMatrix {m : ℕ} (P : Finset (Fin m × Fin m)) (sgn : Fin m × Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ ∑ e ∈ P, if (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) then sgn e else 0

private lemma matchingMatrix_row_fst {m : ℕ} {P : Finset (Fin m × Fin m)}
    (sgn : Fin m × Fin m → ℝ) (hP_lt : ∀ e ∈ P, e.1 < e.2)
    (hP_disj : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
      Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2})
    {e : Fin m × Fin m} (he : e ∈ P) (b : Fin m) :
    matchingMatrix P sgn e.1 b = if b = e.2 then sgn e else 0 := by
  classical
  dsimp only [matchingMatrix]
  rw [Matrix.of_apply, Finset.sum_eq_single e]
  · have hne : e.1 ≠ e.2 := (hP_lt e he).ne
    by_cases hb : b = e.2 <;> simp [hb, hne]
  · intro e' he' hne
    have h1 : e.1 ∉ ({e'.1, e'.2} : Finset (Fin m)) :=
      Finset.disjoint_right.mp (hP_disj e' he' e he hne) (Finset.mem_insert_self _ _)
    have hne1 : e.1 ≠ e'.1 := fun h ↦ h1 (Finset.mem_insert.mpr (Or.inl h))
    have hne2 : e.1 ≠ e'.2 :=
      fun h ↦ h1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    simp [hne1, hne2]
  · intro hnot; exact False.elim (hnot he)

private lemma matchingMatrix_row_snd {m : ℕ} {P : Finset (Fin m × Fin m)}
    (sgn : Fin m × Fin m → ℝ) (hP_lt : ∀ e ∈ P, e.1 < e.2)
    (hP_disj : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
      Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2})
    {e : Fin m × Fin m} (he : e ∈ P) (b : Fin m) :
    matchingMatrix P sgn e.2 b = if b = e.1 then sgn e else 0 := by
  classical
  dsimp only [matchingMatrix]
  rw [Matrix.of_apply, Finset.sum_eq_single e]
  · have hne : e.2 ≠ e.1 := (hP_lt e he).ne'
    by_cases hb : b = e.1 <;> simp [hb, hne]
  · intro e' he' hne
    have h2 : e.2 ∉ ({e'.1, e'.2} : Finset (Fin m)) :=
      Finset.disjoint_right.mp (hP_disj e' he' e he hne)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne1 : e.2 ≠ e'.1 := fun h ↦ h2 (Finset.mem_insert.mpr (Or.inl h))
    have hne2 : e.2 ≠ e'.2 :=
      fun h ↦ h2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    simp [hne1, hne2]
  · intro hnot; exact False.elim (hnot he)

private lemma matchingMatrix_row_not_mem {m : ℕ} {P : Finset (Fin m × Fin m)}
    (sgn : Fin m × Fin m → ℝ) {a : Fin m}
    (ha : a ∉ P.biUnion fun e ↦ ({e.1, e.2} : Finset (Fin m))) (b : Fin m) :
    matchingMatrix P sgn a b = 0 := by
  dsimp only [matchingMatrix]
  rw [Matrix.of_apply]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have h1 : a ∉ ({e.1, e.2} : Finset (Fin m)) := fun hmem ↦
    ha (Finset.mem_biUnion.mpr ⟨e, he, hmem⟩)
  have hne1 : a ≠ e.1 := fun h ↦ h1 (Finset.mem_insert.mpr (Or.inl h))
  have hne2 : a ≠ e.2 := fun h ↦ h1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  simp [hne1, hne2]

private lemma dotProduct_matchingMatrix_mulVec {m : ℕ} (P : Finset (Fin m × Fin m))
    (sgn : Fin m × Fin m → ℝ) (hP_lt : ∀ e ∈ P, e.1 < e.2) (v : Fin m → ℝ) :
    v ⬝ᵥ (matchingMatrix P sgn *ᵥ v) = ∑ e ∈ P, 2 * sgn e * v e.1 * v e.2 := by
  classical
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, matchingMatrix, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  have hswap : (∑ a : Fin m, ∑ b : Fin m, ∑ e ∈ P,
      v a * ((if (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) then sgn e else 0) * v b)) =
      ∑ e ∈ P, ∑ a : Fin m, ∑ b : Fin m,
        if (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) then sgn e * v a * v b else 0 := by
    calc
      (∑ a : Fin m, ∑ b : Fin m, ∑ e ∈ P,
          v a * ((if (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) then sgn e else 0) * v b))
          = ∑ a : Fin m, ∑ e ∈ P, ∑ b : Fin m,
              v a * ((if (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) then sgn e else 0) * v b) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ e ∈ P, ∑ a : Fin m, ∑ b : Fin m,
            v a * ((if (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) then sgn e else 0) * v b) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  rw [hswap]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hne : e.1 ≠ e.2 := (hP_lt e he).ne
  have ha (a : Fin m) :
      (∑ b : Fin m,
        if (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) then sgn e * v a * v b else 0) =
      (if a = e.1 then sgn e * v e.1 * v e.2 else 0) +
        (if a = e.2 then sgn e * v e.2 * v e.1 else 0) := by
    by_cases ha1 : a = e.1
    · subst ha1; simp [hne]
    · by_cases ha2 : a = e.2
      · subst ha2; simp [hne.symm]
      · simp [ha1, ha2]
  simp_rw [ha, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp
  ring

private lemma posSemidef_one_add_sign_matchingMatrixC {m : ℕ} (P : Finset (Fin m × Fin m))
    (sgn : Fin m × Fin m → ℝ) (hP_lt : ∀ e ∈ P, e.1 < e.2)
    (hP_disj : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
      Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2})
    (hsgn : ∀ e ∈ P, sgn e ^ 2 = 1) (ε : ℝ) (hε : ε ^ 2 = 1) :
    ((1 : Matrix (Fin m) (Fin m) ℂ) +
      ((ε : ℂ) • (matchingMatrix P sgn).map Complex.ofReal)).PosSemidef := by
  classical
  let B : Matrix (Fin m) (Fin m) ℂ := (matchingMatrix P sgn).map Complex.ofReal
  have hB_herm : B.IsHermitian := by
    ext a b
    simp only [B, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal, matchingMatrix, Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : (b = e.1 ∧ a = e.2) ∨ (b = e.2 ∧ a = e.1)
    · have h2 : (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)) := by tauto
      simp [h1, h2]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB_herm.eq]
  · let VP : Finset (Fin m) := P.biUnion fun e ↦ {e.1, e.2}
    have hsplit : star v ⬝ᵥ ((1 + (ε : ℂ) • B) *ᵥ v) =
        ∑ a : Fin m, (star v a * v a + (ε : ℂ) * (star v a * (B *ᵥ v) a)) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, dotProduct, dotProduct, Finset.mul_sum,
        ← Finset.sum_add_distrib]
    rw [hsplit, ← Finset.sum_add_sum_compl VP]
    have hcompl : 0 ≤ ∑ a ∈ VPᶜ, (star v a * v a + (ε : ℂ) * (star v a * (B *ᵥ v) a)) := by
      refine Finset.sum_nonneg fun a ha ↦ ?_
      have hBa : (B *ᵥ v) a = 0 := by
        rw [Matrix.mulVec_apply_eq_sum]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [B, matchingMatrix_row_not_mem sgn (Finset.mem_compl.mp ha) b]
      rw [hBa, mul_zero, mul_zero, add_zero]
      exact mul_star_self_nonneg (v a) |> fun h ↦ by rwa [mul_comm] at h
    have hVP : 0 ≤ ∑ a ∈ VP, (star v a * v a + (ε : ℂ) * (star v a * (B *ᵥ v) a)) := by
      dsimp only [VP]
      rw [Finset.sum_biUnion (fun e₁ he₁ e₂ he₂ hne ↦ hP_disj e₁ he₁ e₂ he₂ hne)]
      refine Finset.sum_nonneg fun e he ↦ ?_
      have hne : e.1 ≠ e.2 := (hP_lt e he).ne
      rw [Finset.sum_pair hne]
      have hBe1 : (B *ᵥ v) e.1 = (sgn e : ℂ) * v e.2 := by
        rw [Matrix.mulVec_apply_eq_sum]
        simp_rw [B, Matrix.map_apply, matchingMatrix_row_fst sgn hP_lt hP_disj he]
        simp only [apply_ite, Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      have hBe2 : (B *ᵥ v) e.2 = (sgn e : ℂ) * v e.1 := by
        rw [Matrix.mulVec_apply_eq_sum]
        simp_rw [B, Matrix.map_apply, matchingMatrix_row_snd sgn hP_lt hP_disj he]
        simp only [apply_ite, Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hBe1, hBe2]
      let w : ℂ := v e.1 + ((ε * sgn e : ℝ) : ℂ) * v e.2
      have hw_eq : star w * w =
          (star v e.1 * v e.1 + (ε : ℂ) * (star v e.1 * ((sgn e : ℂ) * v e.2))) +
          (star v e.2 * v e.2 + (ε : ℂ) * (star v e.2 * ((sgn e : ℂ) * v e.1))) := by
        have hsq : ((ε * sgn e : ℝ) : ℂ) * ((ε * sgn e : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, show ε * sgn e * (ε * sgn e) = ε ^ 2 * sgn e ^ 2 by ring,
            hε, hsgn e he, mul_one, Complex.ofReal_one]
        simp only [w, Pi.star_apply, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_mul] at hsq ⊢
        linear_combination ((starRingEnd ℂ) (v e.2) * v e.2) * hsq
      rw [← hw_eq]
      have hnn := mul_star_self_nonneg w
      rwa [mul_comm] at hnn
    exact add_nonneg hVP hcompl

private noncomputable def matchingPOVM {m : ℕ} (P : Finset (Fin m × Fin m))
    (sgn : Fin m × Fin m → ℝ) (hP_lt : ∀ e ∈ P, e.1 < e.2)
    (hP_disj : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
      Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2})
    (hsgn : ∀ e ∈ P, sgn e ^ 2 = 1) : POVM Bool (Fin m) where
  effect b := (1 / 2 : ℝ) • ((1 : Matrix (Fin m) (Fin m) ℂ) +
    ((signVal b : ℂ) • (matchingMatrix P sgn).map Complex.ofReal))
  posSemidef b :=
    (posSemidef_one_add_sign_matchingMatrixC P sgn hP_lt hP_disj hsgn (signVal b)
      (by rw [sq, signVal_mul_self])).smul (by norm_num)
  sum_effect := by
    rw [Fintype.sum_bool]
    simp only [signVal_true, signVal_false, Complex.ofReal_neg, Complex.ofReal_one,
      one_smul, neg_smul, smul_add]
    ext a b
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul]
    split_ifs <;> · push_cast; ring

private lemma matchingPOVM_prob_codeword {n m : ℕ} (hm : 0 < m)
    (C : (Fin n → Bool) → (Fin m → Bool))
    (P : Finset (Fin m × Fin m)) (sgn : Fin m × Fin m → ℝ)
    (hP_lt : ∀ e ∈ P, e.1 < e.2)
    (hP_disj : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
      Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2})
    (hsgn : ∀ e ∈ P, sgn e ^ 2 = 1) (x : Fin n → Bool) (b : Bool) :
    let ψ : EuclideanSpace ℂ (Fin m) :=
      WithLp.toLp 2 (fun j : Fin m ↦ (((1 / Real.sqrt (m : ℝ)) * signVal (C x j) : ℝ) : ℂ))
    (matchingPOVM P sgn hP_lt hP_disj hsgn).prob ψ b =
      1 / 2 + (signVal b / (2 * (m : ℝ))) *
        ((fun j ↦ signVal (C x j)) ⬝ᵥ (matchingMatrix P sgn *ᵥ fun j ↦ signVal (C x j))) := by
  intro ψ
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_sq : (1 / Real.sqrt (m : ℝ)) ^ 2 = 1 / (m : ℝ) := by
    rw [one_div, inv_pow, Real.sq_sqrt hm_rpos.le, one_div]
  let c : Fin m → ℝ := fun j ↦ signVal (C x j)
  let B : Matrix (Fin m) (Fin m) ℝ := matchingMatrix P sgn
  have hψ_real : ψ.ofLp = fun j ↦ (((1 / Real.sqrt (m : ℝ)) * c j : ℝ) : ℂ) := rfl
  have hdot1 : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    simp only [hψ_real, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    have hterm (j : Fin m) :
        (((1 / Real.sqrt (m : ℝ)) * c j : ℝ) : ℂ) *
          (((1 / Real.sqrt (m : ℝ)) * c j : ℝ) : ℂ) = ((1 / (m : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have hc : c j * c j = 1 := signVal_mul_self (C x j)
      calc
        (1 / Real.sqrt (m : ℝ)) * c j * ((1 / Real.sqrt (m : ℝ)) * c j)
            = (1 / Real.sqrt (m : ℝ)) ^ 2 * (c j * c j) := by ring
        _ = 1 / (m : ℝ) := by rw [hsqrt_sq, hc, mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_one_div_cancel hm_rpos.ne',
      Complex.ofReal_one]
  have hdotB : star ψ.ofLp ⬝ᵥ (B.map Complex.ofReal *ᵥ ψ.ofLp) =
      (((1 / (m : ℝ)) * (c ⬝ᵥ (B *ᵥ c)) : ℝ) : ℂ) := by
    simp only [hψ_real, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.mulVec_apply_eq_sum, Matrix.map_apply, Finset.mul_sum]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Complex.ofReal_mul]
    congr 1
    calc
      (1 / Real.sqrt (m : ℝ)) * c j * (B j k * ((1 / Real.sqrt (m : ℝ)) * c k))
          = (1 / Real.sqrt (m : ℝ)) ^ 2 * (c j * (B j k * c k)) := by ring
      _ = 1 / (m : ℝ) * (c j * (B j k * c k)) := by rw [hsqrt_sq]
  simp only [POVM.prob, matchingPOVM, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_add, Complex.real_smul, smul_eq_mul, hdot1]
  change ((((1 / 2 : ℝ) : ℂ) * (1 + (signVal b : ℂ) *
    (star ψ.ofLp ⬝ᵥ (B.map Complex.ofReal *ᵥ ψ.ofLp)))).re) = _
  rw [hdotB, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  dsimp only [B, c]
  ring

/-! ### Binary entropy Pinsker bound and uniform-cube Holevo coordinate sum -/

/-- Binary entropy Pinsker bound: `binEntropy (1 / 2 - t) ≤ log 2 - 2 * t ^ 2` for
`t ∈ [0, 1 / 2]`. -/
theorem binEntropy_half_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.binEntropy (1 / 2 - t) ≤ Real.log 2 - 2 * t ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ Real.log 2 - Real.binEntropy (1 / 2 - s) - 2 * s ^ 2
  let g : ℝ → ℝ := fun s ↦ Real.log (1 / 2 + s) - Real.log (1 / 2 - s) - 4 * s
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g
      ((1 / 2 + s)⁻¹ + (1 / 2 - s)⁻¹ - 4) s := by
    intro s hs
    have h1 : 0 < 1 / 2 + s := by linarith [hs.1]
    have h2 : 0 < 1 / 2 - s := by linarith [hs.2]
    have hd1 : HasDerivAt (fun x ↦ Real.log (1 / 2 + x)) (1 / (1 / 2 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add (1 / 2 : ℝ)).log h1.ne'
    have hd2 : HasDerivAt (fun x ↦ Real.log (1 / 2 - x)) ((-1) / (1 / 2 - s)) s := by
      simpa using ((hasDerivAt_id s).const_sub (1 / 2 : ℝ)).log h2.ne'
    have hd3 : HasDerivAt (fun x ↦ 4 * x) 4 s := by
      simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
    convert (hd1.sub hd2).sub hd3 using 1
    field_simp [h1.ne', h2.ne']
    ring
  have hg_nonneg : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ g s := by
    intro s hs
    have hcont : ContinuousOn g (Set.Ico 0 (1 / 2)) := by
      intro x hx
      have h1 : (1 / 2 + x : ℝ) ≠ 0 := by linarith [hx.1]
      have h2 : (1 / 2 - x : ℝ) ≠ 0 := by linarith [hx.2]
      exact (((continuousAt_const.add continuousAt_id).log h1).sub
        ((continuousAt_const.sub continuousAt_id).log h2)).sub
        (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
    have hmono : MonotoneOn g (Set.Ico 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 (1 / 2)) hcont ?_ ?_
      · rw [interior_Ico]
        exact fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Ico]
        intro x hx
        rw [(hg_deriv x hx).deriv]
        have h1 : 0 < 1 / 2 + x := by linarith [hx.1]
        have h2 : 0 < 1 / 2 - x := by linarith [hx.2]
        have hprod : 0 < (1 / 2 + x) * (1 / 2 - x) := mul_pos h1 h2
        have hcalc : (1 / 2 + x)⁻¹ + (1 / 2 - x)⁻¹ - 4 =
            4 * x ^ 2 / ((1 / 2 + x) * (1 / 2 - x)) := by
          rw [eq_div_iff (mul_pos h1 h2).ne', sub_mul, add_mul,
            show (1 / 2 + x)⁻¹ * ((1 / 2 + x) * (1 / 2 - x)) = 1 / 2 - x by
              rw [← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul],
            show (1 / 2 - x)⁻¹ * ((1 / 2 + x) * (1 / 2 - x)) = 1 / 2 + x by
              rw [mul_comm (1 / 2 + x), ← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]]
          ring
        rw [hcalc]
        positivity
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2⟩ hs.1.le
  have hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f (g s) s := by
    intro s hs
    have h1 : 0 < 1 / 2 + s := by linarith [hs.1]
    have h2 : 0 < 1 / 2 - s := by linarith [hs.2]
    have hf_eq : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
        f x = Real.log 2 + (1 / 2 - x) * Real.log (1 / 2 - x) +
          (1 / 2 + x) * Real.log (1 / 2 + x) - 2 * x ^ 2 := by
      intro x _
      dsimp only [f]
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [Real.negMulLog, show 1 - (1 / 2 - x) = 1 / 2 + x by ring]
      ring
    have h_eq_nhds : f =ᶠ[nhds s] fun x ↦ Real.log 2 + (1 / 2 - x) * Real.log (1 / 2 - x) +
        (1 / 2 + x) * Real.log (1 / 2 + x) - 2 * x ^ 2 :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) hf_eq
    refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq_nhds
    have hd1 : HasDerivAt (fun x ↦ (1 / 2 - x) * Real.log (1 / 2 - x))
        ((-1) * Real.log (1 / 2 - s) + (1 / 2 - s) * ((-1) / (1 / 2 - s))) s := by
      have hlin : HasDerivAt (fun x ↦ 1 / 2 - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 / 2 : ℝ)
      exact hlin.mul (hlin.log h2.ne')
    have hd2 : HasDerivAt (fun x ↦ (1 / 2 + x) * Real.log (1 / 2 + x))
        (1 * Real.log (1 / 2 + s) + (1 / 2 + s) * (1 / (1 / 2 + s))) s := by
      have hlin : HasDerivAt (fun x ↦ 1 / 2 + x) 1 s := by
        simpa using (hasDerivAt_id s).const_add (1 / 2 : ℝ)
      exact hlin.mul (hlin.log h1.ne')
    have hd3 : HasDerivAt (fun x ↦ 2 * x ^ 2) (4 * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul (2 : ℝ)) using 1
      ring
    convert (((hasDerivAt_const s (Real.log 2)).add hd1).add hd2).sub hd3 using 1
    dsimp only [g]
    rw [mul_div_cancel₀ (-1 : ℝ) h2.ne', mul_div_cancel₀ (1 : ℝ) h1.ne']
    ring
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) := by
    have hcont : Continuous f :=
      (continuous_const.sub (Real.binEntropy_continuous.comp
        (continuous_const.sub continuous_id))).sub
        (continuous_const.mul (continuous_pow 2))
    exact hcont.continuousOn
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hf_cont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hf_deriv x hx).deriv]
      exact hg_nonneg x hx
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [sub_zero, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    ring
  have hft : 0 ≤ f t := by
    rw [← hf0]
    exact hf_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [f] at hft
  linarith

/-- Average density matrix conditioned on coordinate `i` taking value `b`. -/
def coordAvg {n m : ℕ} (ρ : (Fin n → Bool) → Matrix (Fin m) (Fin m) ℂ)
    (i : Fin n) (b : Bool) : Matrix (Fin m) (Fin m) ℂ :=
  ((2 : ℝ) / (2 : ℝ) ^ n) • ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = b), ρ x

/-- Each coordinate-averaged state of a density-matrix ensemble is a density matrix. -/
theorem isDensityMatrix_coordAvg {n m : ℕ}
    {ρ : (Fin n → Bool) → Matrix (Fin m) (Fin m) ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (i : Fin n) (b : Bool) :
    IsDensityMatrix (coordAvg ρ i b) := by
  classical
  have hcard : (Finset.univ.filter fun x : Fin n → Bool ↦ x i = b).card = 2 ^ (n - 1) := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ k =>
      let e := Fin.insertNthEquiv (fun _ : Fin (k + 1) ↦ Bool) i
      have hbij : (Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ x i = b).card =
          Fintype.card (Fin k → Bool) := by
        refine Finset.card_bij (fun x _ ↦ (e.symm x).2)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
          (fun y _ ↦ ⟨e (b, y), ?_, by simp [e]⟩)
        · have hx₁' : (e.symm x₁).1 = b := by
            simpa [e, Fin.insertNthEquiv] using (Finset.mem_filter.mp hx₁).2
          have hx₂' : (e.symm x₂).1 = b := by
            simpa [e, Fin.insertNthEquiv] using (Finset.mem_filter.mp hx₂).2
          exact e.symm.injective (Prod.ext (hx₁'.trans hx₂'.symm) h)
        · simp [e, Fin.insertNthEquiv]
      simpa [Fintype.card_pi, Fintype.card_bool] using hbij
  have hpos : (0 : ℝ) ≤ (2 : ℝ) / (2 : ℝ) ^ n := by positivity
  refine ⟨(Matrix.posSemidef_sum _ fun x _ ↦ (hρ x).posSemidef).smul hpos, ?_⟩
  rw [coordAvg, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [(hρ _).trace_eq_one, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
    Complex.real_smul]
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt i.pos
  have hpow : (2 : ℝ) / (2 : ℝ) ^ n * ((2 : ℝ) ^ (n - 1)) = 1 := by
    have h2 : (2 : ℝ) ^ n = (2 : ℝ) * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn1]
    rw [h2]
    field_simp
  exact_mod_cast hpow

/-- **Nayak uniform-cube Holevo coordinate sum**: the sum of single-coordinate Holevo
informations over a uniform `n`-bit prior is at most the total Holevo information. -/
theorem sum_holevoInformation_coordAvg_le {n m : ℕ}
    {ρ : (Fin n → Bool) → Matrix (Fin m) (Fin m) ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    ∑ i : Fin n, holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ i) ≤
      holevoInformation (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) ρ := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices h :
      ∑ i : Fin n,
          Real.log 2 *
            holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ i) ≤
        Real.log 2 *
          holevoInformation (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) ρ by
    rw [← Finset.mul_sum] at h
    exact le_of_mul_le_mul_left h hlog2_pos
  have hMI_real {X : Type} [Fintype X] [DecidableEq X]
      (p : PMF X) {τ : X → Matrix (Fin m) (Fin m) ℂ} (hτ : ∀ x, IsDensityMatrix (τ x)) :
      Real.log 2 * holevoInformation p τ =
        ∑ x : X, (p x).toReal *
          relativeEntropyReal (τ x) (partialTraceRight (classicalQuantumState p τ)) := by
    apply WithTop.coe_injective
    rw [← mutualInformation_classicalQuantumState_eq_holevoInformation p hτ,
      mutualInformation_classicalQuantumState_eq_coe_sum p hτ]
  induction n with
  | zero =>
    rw [Finset.sum_eq_zero (fun i ↦ Fin.elim0 i)]
    exact mul_nonneg hlog2_pos.le (holevoInformation_nonneg _ hρ)
  | succ k ih =>
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) := Fin.consEquiv (fun _ ↦ Bool)
    let σ : Bool × (Fin k → Bool) → Matrix (Fin m) (Fin m) ℂ := ρ ∘ e
    have hσ : ∀ z, IsDensityMatrix (σ z) := fun z ↦ hρ (e z)
    let μ := partialTraceRight
      (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype (Fin (k + 1) → Bool)) ρ)
    have hside (i : Fin (k + 1)) :
        partialTraceRight
          (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ i)) =
          ∑ x : Fin (k + 1) → Bool, ((2 : ℝ) ^ (k + 1))⁻¹ • ρ x := by
      rw [partialTraceRight_classicalQuantumState]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, coordAvg, smul_smul, Finset.smul_sum]
      have hcoeff : (2 : ℝ)⁻¹ * ((2 : ℝ) / (2 : ℝ) ^ (k + 1)) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
        ring
      simp_rw [hcoeff]
      rw [Fintype.sum_bool, ← Finset.sum_union]
      · congr 1; ext x; cases hx : x i <;> simp [hx]
      · rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; cases h2
    have hμ_eq : μ = ∑ x : Fin (k + 1) → Bool, ((2 : ℝ) ^ (k + 1))⁻¹ • ρ x := by
      dsimp only [μ]
      rw [partialTraceRight_classicalQuantumState]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool]
    have havg_eq (i : Fin (k + 1)) :
        partialTraceRight
          (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ i)) =
          μ := by
      rw [hside i, hμ_eq]
    have hμb_eq (b : Bool) :
        partialTraceRight
          (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
            (fun y ↦ σ (b, y))) = coordAvg ρ 0 b := by
      rw [partialTraceRight_classicalQuantumState, coordAvg, Finset.smul_sum]
      refine Finset.sum_bij (fun y _ ↦ e (b, y))
        (fun y _ ↦ by simp [e])
        (fun y₁ _ y₂ _ h ↦ congrArg Prod.snd (e.injective h))
        (fun x hx ↦ ⟨(e.symm x).2, Finset.mem_univ _, by
          have hx0 : (e.symm x).1 = b := by simpa [e] using (Finset.mem_filter.mp hx).2
          rw [← hx0]
          exact e.apply_symm_apply x⟩)
        (fun y _ ↦ ?_)
      congr 1
      simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool,
        pow_succ]
      ring
    have havg_split :
        μ = ∑ b : Bool, (1 / 2 : ℝ) •
          partialTraceRight
            (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
              (fun y ↦ σ (b, y))) := by
      rw [← havg_eq 0, partialTraceRight_classicalQuantumState]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hμb_eq b]
      congr 1
      simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    have hsplit :
        Real.log 2 *
          holevoInformation (Cslib.Probability.PMF.uniformOfFintype (Fin (k + 1) → Bool)) ρ =
        Real.log 2 *
          holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ 0) +
        ∑ b : Bool, (1 / 2 : ℝ) *
          (Real.log 2 *
            holevoInformation (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
              (fun y ↦ σ (b, y))) := by
      have hstep (b : Bool) :
          ∑ y : Fin k → Bool,
              ((Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool) y).toReal) *
                relativeEntropyReal (σ (b, y)) μ =
            Real.log 2 *
              holevoInformation (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
                (fun y ↦ σ (b, y)) +
            relativeEntropyReal (coordAvg ρ 0 b) μ := by
        have h := sum_weighted_relativeEntropy_eq_mutualInformation_add
          (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool)) (fun y ↦ hσ (b, y)) μ
        have hsup_y (y : Fin k → Bool) : SupportLE (σ (b, y)) μ :=
          supportLE_partialTraceRight_classicalQuantumState _ hρ
            (Cslib.Probability.PMF.mem_support_uniformOfFintype (e (b, y)))
        have hsup_b : SupportLE (coordAvg ρ 0 b) μ := by
          rw [← havg_eq 0]
          exact supportLE_partialTraceRight_classicalQuantumState _
            (isDensityMatrix_coordAvg hρ 0) (Cslib.Probability.PMF.mem_support_uniformOfFintype b)
        simp_rw [relativeEntropy_of_supportLE (hsup_y _), ← WithTop.coe_mul, ← WithTop.coe_sum] at h
        rw [mutualInformation_classicalQuantumState_eq_holevoInformation _ (fun y ↦ hσ (b, y)),
          hμb_eq b, relativeEntropy_of_supportLE hsup_b, ← WithTop.coe_add] at h
        exact WithTop.coe_injective h
      have hhalf :
          ∑ b : Bool, (1 / 2 : ℝ) *
              (∑ y : Fin k → Bool,
                ((Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool) y).toReal) *
                  relativeEntropyReal (σ (b, y)) μ) =
            ∑ b : Bool, (1 / 2 : ℝ) *
              (Real.log 2 *
                holevoInformation (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
                  (fun y ↦ σ (b, y))) +
            ∑ b : Bool, (1 / 2 : ℝ) * relativeEntropyReal (coordAvg ρ 0 b) μ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hstep b, mul_add]
      have hlhs :
          ∑ b : Bool, (1 / 2 : ℝ) *
              (∑ y : Fin k → Bool,
                ((Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool) y).toReal) *
                  relativeEntropyReal (σ (b, y)) μ) =
            Real.log 2 *
              holevoInformation
                (Cslib.Probability.PMF.uniformOfFintype (Fin (k + 1) → Bool)) ρ := by
        rw [hMI_real _ hρ]
        change _ = ∑ x : Fin (k + 1) → Bool,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin (k + 1) → Bool) x).toReal) *
            relativeEntropyReal (ρ x) μ
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ fun ⟨b, y⟩ ↦ ?_
        change (1 / 2 : ℝ) *
            ((Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool) y).toReal *
              relativeEntropyReal (ρ (e (b, y))) μ) = _
        rw [← mul_assoc]
        congr 1
        simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_pi, Fintype.card_bool,
          pow_succ]
      have hrhs2 :
          ∑ b : Bool, (1 / 2 : ℝ) * relativeEntropyReal (coordAvg ρ 0 b) μ =
            Real.log 2 *
              holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ 0) := by
        rw [hMI_real _ (isDensityMatrix_coordAvg hρ 0), havg_eq 0]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [hlhs, hrhs2] at hhalf
      linarith
    have hcoord_succ (j : Fin k) (a : Bool) :
        coordAvg ρ j.succ a = ∑ b : Bool, (1 / 2 : ℝ) • coordAvg (fun y ↦ σ (b, y)) j a := by
      rw [Fintype.sum_bool, coordAvg, coordAvg, coordAvg]
      have hsplit_sum :
          ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) → Bool ↦ x j.succ = a), ρ x =
          (∑ y ∈ Finset.univ.filter (fun y : Fin k → Bool ↦ y j = a), σ (true, y)) +
            ∑ y ∈ Finset.univ.filter (fun y : Fin k → Bool ↦ y j = a), σ (false, y) := by
        have hdisj : Disjoint
            (Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ x j.succ = a ∧ x 0 = true)
            (Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ x j.succ = a ∧ x 0 = false) := by
          rw [Finset.disjoint_filter]
          intro x _ h1 h2; rw [h1.2] at h2; cases h2.2
        have hunion :
            (Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ x j.succ = a) =
              (Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ x j.succ = a ∧ x 0 = true) ∪
              (Finset.univ.filter fun x : Fin (k + 1) → Bool ↦ x j.succ = a ∧ x 0 = false) := by
          ext x; cases h0 : x 0 <;> simp [h0]
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_bij (fun x _ ↦ (e.symm x).2)
            (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
            (fun x₁ hx₁ x₂ hx₂ h ↦ e.symm.injective (Prod.ext
              ((by simpa [e] using (Finset.mem_filter.mp hx₁).2.2 : (e.symm x₁).1 = true).trans
                (by simpa [e] using (Finset.mem_filter.mp hx₂).2.2 : (e.symm x₂).1 = true).symm)
              h))
            (fun y hy ↦ ⟨e (true, y), by simp [e, (Finset.mem_filter.mp hy).2], by simp [e]⟩)
            (fun x hx ↦ by
              have h1 : (e.symm x).1 = true := by simpa [e] using (Finset.mem_filter.mp hx).2.2
              simp [σ, ← h1])
        · refine Finset.sum_bij (fun x _ ↦ (e.symm x).2)
            (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
            (fun x₁ hx₁ x₂ hx₂ h ↦ e.symm.injective (Prod.ext
              ((by simpa [e] using (Finset.mem_filter.mp hx₁).2.2 : (e.symm x₁).1 = false).trans
                (by simpa [e] using (Finset.mem_filter.mp hx₂).2.2 :
                  (e.symm x₂).1 = false).symm)
              h))
            (fun y hy ↦ ⟨e (false, y), by simp [e, (Finset.mem_filter.mp hy).2], by simp [e]⟩)
            (fun x hx ↦ by
              have h1 : (e.symm x).1 = false := by simpa [e] using (Finset.mem_filter.mp hx).2.2
              simp [σ, ← h1])
      rw [hsplit_sum, smul_add, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> rw [pow_succ] <;> ring
    have hconv (j : Fin k) :
        Real.log 2 *
          holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ j.succ) ≤
        ∑ b : Bool, (1 / 2 : ℝ) *
          (Real.log 2 *
            holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool)
              (coordAvg (fun y ↦ σ (b, y)) j)) := by
      have havg_b (b : Bool) :
          partialTraceRight
            (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype Bool)
              (coordAvg (fun y ↦ σ (b, y)) j)) =
            partialTraceRight
              (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
                (fun y ↦ σ (b, y))) := by
        rw [partialTraceRight_classicalQuantumState, partialTraceRight_classicalQuantumState]
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
          ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, coordAvg, smul_smul,
          Finset.smul_sum]
        have hcoeff : (2 : ℝ)⁻¹ * ((2 : ℝ) / (2 : ℝ) ^ k) = ((2 : ℝ) ^ k)⁻¹ := by ring
        simp_rw [hcoeff]
        rw [Fintype.sum_bool, ← Finset.sum_union]
        · congr 1; ext y; cases hy : y j <;> simp [hy]
        · rw [Finset.disjoint_filter]; intro y _ h1 h2; rw [h1] at h2; cases h2
      have hterm_le (a : Bool) :
          relativeEntropyReal (coordAvg ρ j.succ a) μ ≤
          ∑ b : Bool, (1 / 2 : ℝ) *
            relativeEntropyReal (coordAvg (fun y ↦ σ (b, y)) j a)
              (partialTraceRight
                (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
                  (fun y ↦ σ (b, y)))) := by
        have hrel := relativeEntropy_sum_smul_le (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
          (fun b ↦ coordAvg (fun y ↦ σ (b, y)) j a)
          (fun b ↦ partialTraceRight
            (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
              (fun y ↦ σ (b, y))))
          (fun b ↦ (isDensityMatrix_coordAvg (fun y ↦ hσ (b, y)) j a).posSemidef)
          (fun b ↦ (isDensityMatrix_classicalQuantumState _
            (fun y ↦ hσ (b, y))).partialTraceRight.posSemidef)
        rw [← hcoord_succ j a, ← havg_split] at hrel
        have hsup_l : SupportLE (coordAvg ρ j.succ a) μ := by
          rw [← havg_eq j.succ]
          exact supportLE_partialTraceRight_classicalQuantumState _
            (isDensityMatrix_coordAvg hρ j.succ)
            (Cslib.Probability.PMF.mem_support_uniformOfFintype a)
        have hsup_r (b : Bool) :
            SupportLE (coordAvg (fun y ↦ σ (b, y)) j a)
              (partialTraceRight
                (classicalQuantumState (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
                  (fun y ↦ σ (b, y)))) := by
          rw [← havg_b b]
          exact supportLE_partialTraceRight_classicalQuantumState _
            (isDensityMatrix_coordAvg (fun y ↦ hσ (b, y)) j)
            (Cslib.Probability.PMF.mem_support_uniformOfFintype a)
        rw [relativeEntropy_of_supportLE hsup_l] at hrel
        simp_rw [relativeEntropy_of_supportLE (hsup_r _), ← WithTop.coe_mul,
          ← WithTop.coe_sum] at hrel
        exact WithTop.coe_le_coe.mp hrel
      rw [hMI_real _ (isDensityMatrix_coordAvg hρ j.succ), havg_eq j.succ]
      have hsum_le :
          ∑ a : Bool,
              ((Cslib.Probability.PMF.uniformOfFintype Bool a).toReal) *
                relativeEntropyReal (coordAvg ρ j.succ a) μ ≤
            ∑ a : Bool, (1 / 2 : ℝ) *
              ∑ b : Bool, (1 / 2 : ℝ) *
                relativeEntropyReal (coordAvg (fun y ↦ σ (b, y)) j a)
                  (partialTraceRight
                    (classicalQuantumState
                      (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
                      (fun y ↦ σ (b, y)))) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hpa : (Cslib.Probability.PMF.uniformOfFintype Bool a).toReal = (1 / 2 : ℝ) := by
          simp [Cslib.Probability.PMF.uniformOfFintype_apply]
        rw [hpa]
        exact mul_le_mul_of_nonneg_left (hterm_le a) (by norm_num)
      refine hsum_le.trans_eq ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hMI_real _ (isDensityMatrix_coordAvg (fun y ↦ hσ (b, y)) j), havg_b b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hpa : (Cslib.Probability.PMF.uniformOfFintype Bool a).toReal = (1 / 2 : ℝ) := by
        simp [Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [hpa]
    rw [Fin.sum_univ_succ, hsplit]
    refine add_le_add le_rfl ?_
    calc
      ∑ j : Fin k,
          Real.log 2 *
            holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ j.succ)
          ≤ ∑ j : Fin k, ∑ b : Bool, (1 / 2 : ℝ) *
              (Real.log 2 *
                holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool)
                  (coordAvg (fun y ↦ σ (b, y)) j)) :=
            Finset.sum_le_sum fun j _ ↦ hconv j
      _ = ∑ b : Bool, (1 / 2 : ℝ) *
            ∑ j : Fin k,
              Real.log 2 *
                holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool)
                  (coordAvg (fun y ↦ σ (b, y)) j) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ b : Bool, (1 / 2 : ℝ) *
            (Real.log 2 *
              holevoInformation (Cslib.Probability.PMF.uniformOfFintype (Fin k → Bool))
                (fun y ↦ σ (b, y))) :=
            Finset.sum_le_sum fun b _ ↦
              mul_le_mul_of_nonneg_left (ih (fun y ↦ hσ (b, y))) (by norm_num)

private lemma mutualInfo_swap {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    Cslib.Probability.PMF.mutualInfo (joint.map Prod.swap) =
      Cslib.Probability.PMF.mutualInfo joint := by
  have hL : joint.map Prod.swap = joint.map fun z ↦ (z.2, z.1) := rfl
  have hR : joint = joint.map fun z ↦ (z.1, z.2) := (PMF.map_id joint).symm
  rw [hL, Cslib.Probability.PMF.mutualInfo_map,
    show Cslib.Probability.PMF.mutualInfo joint =
      Cslib.Probability.PMF.mutualInfo (joint.map fun z ↦ (z.1, z.2)) from by rw [← hR],
    Cslib.Probability.PMF.mutualInfo_map,
    show (joint.map fun ω ↦ (ω.2, ω.1)) = joint.map Prod.swap from rfl,
    Cslib.Probability.PMF.entropy_map_of_injective joint Prod.swap_injective, ← hR]
  ring

/-- **Kerenidis--de Wolf matching QRAC bound**: if each coordinate `i ∈ I₂` has a vertex-disjoint
matching `P_of i` with signed quadratic correlation at least `γ₀ * m`, then
`exp ((γ₀ ^ 2 / 2) * |I₂|) ≤ m`. -/
theorem holevo_matching_bound {n m : ℕ} (hm_pos : 0 < m)
    (C : (Fin n → Bool) → (Fin m → Bool)) (I₂ : Finset (Fin n))
    (P_of : Fin n → Finset (Fin m × Fin m))
    (hP_lt : ∀ i, ∀ e ∈ P_of i, e.1 < e.2)
    (hP_disj : ∀ i, ∀ e₁ ∈ P_of i, ∀ e₂ ∈ P_of i, e₁ ≠ e₂ →
      Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2})
    (sgn_of : Fin n → Fin m × Fin m → ℝ)
    (hsgn_sq : ∀ i e, sgn_of i e ^ 2 = 1)
    {γ₀ : ℝ} (hγ₀_pos : 0 < γ₀)
    (hquad_i : ∀ i ∈ I₂, γ₀ * (m : ℝ) ≤
      ∑ e ∈ P_of i, 2 * sgn_of i e *
        𝔼 x : Fin n → Bool, signVal (x i) * signVal (C x e.1) * signVal (C x e.2)) :
    Real.exp ((γ₀ ^ 2 / 2) * (I₂.card : ℝ)) ≤ (m : ℝ) := by
  classical
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ψ : (Fin n → Bool) → EuclideanSpace ℂ (Fin m) := fun x ↦
    WithLp.toLp 2 (fun j : Fin m ↦ (((1 / Real.sqrt (m : ℝ)) * signVal (C x j) : ℝ) : ℂ))
  have hψ_norm (x : Fin n → Bool) : ‖ψ x‖ = 1 := by
    have hsq : ‖ψ x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (j : Fin m) : ‖(ψ x).ofLp j‖ ^ 2 = 1 / (m : ℝ) := by
        change ‖(((1 / Real.sqrt (m : ℝ)) * signVal (C x j) : ℝ) : ℂ)‖ ^ 2 = 1 / (m : ℝ)
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
          show signVal (C x j) ^ 2 = 1 by rw [sq, signVal_mul_self], mul_one,
          one_div, inv_pow, Real.sq_sqrt hm_rpos.le, one_div]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hm_rpos.ne'
    nlinarith [norm_nonneg (ψ x)]
  let ρ : (Fin n → Bool) → Matrix (Fin m) (Fin m) ℂ := fun x ↦ pureState (ψ x)
  have hρ : ∀ x, IsDensityMatrix (ρ x) := fun x ↦ isDensityMatrix_pureState (hψ_norm x)
  have hcoord_lb : ∀ i ∈ I₂, γ₀ ^ 2 / (2 * Real.log 2) ≤
      holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ i) := by
    intro i hi
    let M : POVM Bool (Fin m) :=
      matchingPOVM (P_of i) (sgn_of i) (hP_lt i) (hP_disj i) (fun e _ ↦ hsgn_sq i e)
    let joint : PMF (Bool × Bool) :=
      (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
        (M.measureDensity (coordAvg ρ i b) (isDensityMatrix_coordAvg hρ i b)).map (b, ·)
    have hHolevo : Cslib.Probability.PMF.mutualInfo joint ≤
        holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ i) :=
      mutualInfo_measureDensity_le_holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool)
        (isDensityMatrix_coordAvg hρ i) M
    have hFano :
        let Pe := ((joint.map Prod.swap).toOuterMeasure {z | z.1 ≠ z.2}).toReal
        1 - Real.binEntropy Pe / Real.log 2 ≤ Cslib.Probability.PMF.mutualInfo joint := by
      intro Pe
      have hswap := mutualInfo_swap joint
      have hf := Cslib.Probability.PMF.conditionalEntropy_le_binEntropy_add_mul_logb
        (joint.map Prod.swap) id
      have hsnd :
          (joint.map Prod.swap).map Prod.snd = Cslib.Probability.PMF.uniformOfFintype Bool := by
        rw [PMF.map_comp]
        change joint.map Prod.fst = _
        dsimp only [joint]
        rw [PMF.map_bind]
        simp_rw [PMF.map_comp]
        change (Cslib.Probability.PMF.uniformOfFintype Bool).bind (fun b ↦
          (M.measureDensity (coordAvg ρ i b) (isDensityMatrix_coordAvg hρ i b)).map (fun _ ↦ b)) = _
        have hmap (b : Bool) :
            (M.measureDensity (coordAvg ρ i b) (isDensityMatrix_coordAvg hρ i b)).map
              (fun _ ↦ b) = PMF.pure b := by
          ext c
          rw [PMF.map_apply, PMF.pure_apply]
          by_cases hcb : c = b
          · simp only [hcb, ↓reduceIte, PMF.tsum_coe]
          · simp [hcb]
        simp_rw [hmap, PMF.bind_pure]
      rw [← hswap,
        Cslib.Probability.PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hsnd,
        Cslib.Probability.PMF.entropy_uniform, Fintype.card_bool, Nat.cast_ofNat,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      simp only [id_eq, Fintype.card_bool, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by ring,
        Real.logb_one, mul_zero, add_zero] at hf
      linarith
    -- Compute the success probability `1 - Pe = Pr[Y = X]` and show it is `≥ 1 / 2 + γ₀ / 2`.
    let Pe := ((joint.map Prod.swap).toOuterMeasure {z | z.1 ≠ z.2}).toReal
    have hPe_nonneg : 0 ≤ Pe := ENNReal.toReal_nonneg
    have hsucc_eq : 1 - Pe =
        (1 / 2 : ℝ) * ∑ b : Bool, M.densityProb (coordAvg ρ i b) b := by
      have htot : (joint.toOuterMeasure {z : Bool × Bool | z.1 = z.2}).toReal + Pe = 1 := by
        have hcomp : ({z : Bool × Bool | z.1 = z.2} : Set (Bool × Bool))ᶜ = {z | z.1 ≠ z.2} := by
          ext z; simp
        have h1 : (joint.map Prod.swap).toOuterMeasure {z | z.1 ≠ z.2} =
            joint.toOuterMeasure {z | z.1 ≠ z.2} := by
          rw [PMF.toOuterMeasure_map_apply]
          congr 1; ext ⟨a, b⟩; simp [ne_comm]
        rw [show Pe = (joint.toOuterMeasure {z | z.1 ≠ z.2}).toReal from by
          dsimp only [Pe]; rw [h1]]
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        have hsum1 : ∑ z : Bool × Bool, (joint z).toReal = 1 :=
          Cslib.Probability.PMF.sum_toReal joint
        rw [← hsum1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z.1 = z.2 <;> simp [hz]
      have hsucc : (joint.toOuterMeasure {z : Bool × Bool | z.1 = z.2}).toReal =
          (1 / 2 : ℝ) * ∑ b : Bool, M.densityProb (coordAvg ρ i b) b := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Fintype.sum_bool]
        have hdiag :
            (if (b, true) ∈ {z : Bool × Bool | z.1 = z.2} then (joint (b, true)).toReal else 0) +
              (if (b, false) ∈ {z : Bool × Bool | z.1 = z.2} then (joint (b, false)).toReal
                else 0) = (joint (b, b)).toReal := by
          cases b <;> simp
        convert hdiag.trans _ using 1
        · congr 1 <;> congr 1
        · simp only [joint, Cslib.Probability.PMF.bind_map_prodMk_apply,
            Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
            POVM.measureDensity_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat]
          rw [ENNReal.toReal_ofReal (M.densityProb_nonneg
            (isDensityMatrix_coordAvg hρ i b).posSemidef b)]
          ring
      linarith
    have hsucc_ge : 1 / 2 + γ₀ / 2 ≤ 1 - Pe := by
      rw [hsucc_eq]
      have hlin (b : Bool) :
          M.densityProb (coordAvg ρ i b) b =
            ((2 : ℝ) / (2 : ℝ) ^ n) *
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = b),
                M.densityProb (ρ x) b := by
        rw [coordAvg, POVM.densityProb_smul]
        congr 1
        induction (Finset.univ.filter fun x : Fin n → Bool ↦ x i = b) using Finset.induction with
        | empty => simp [POVM.densityProb]
        | @insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, POVM.densityProb_add, ih]
      simp_rw [hlin, ← Finset.mul_sum]
      have hcombine :
          (1 / 2 : ℝ) * (((2 : ℝ) / (2 : ℝ) ^ n) *
            ∑ b : Bool, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = b),
              M.densityProb (ρ x) b) =
          𝔼 x : Fin n → Bool, M.densityProb (ρ x) (x i) := by
        have hpart : ∑ b : Bool, ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = b),
              M.densityProb (ρ x) b =
            ∑ x : Fin n → Bool, M.densityProb (ρ x) (x i) := by
          have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = true),
                M.densityProb (ρ x) true =
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = true),
                M.densityProb (ρ x) (x i) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
          have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = false),
                M.densityProb (ρ x) false =
              ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x i = false),
                M.densityProb (ρ x) (x i) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
          rw [Fintype.sum_bool, h1, h2, ← Finset.sum_union]
          · congr 1; ext x; cases x i <;> simp
          · rw [Finset.disjoint_filter]; intro x _ ha hb; rw [ha] at hb; cases hb
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
          hpart]
        ring
      rw [hcombine]
      have hpt (x : Fin n → Bool) :
          M.densityProb (ρ x) (x i) =
            1 / 2 + (1 / (2 * (m : ℝ))) *
              ∑ e ∈ P_of i,
                2 * sgn_of i e * (signVal (x i) * signVal (C x e.1) * signVal (C x e.2)) := by
        rw [POVM.densityProb_pureState,
          matchingPOVM_prob_codeword hm_pos C (P_of i) (sgn_of i) (hP_lt i) (hP_disj i)
            (fun e _ ↦ hsgn_sq i e) x (x i),
          dotProduct_matchingMatrix_mulVec (P_of i) (sgn_of i) (hP_lt i),
          show signVal (x i) / (2 * (m : ℝ)) = (1 / (2 * (m : ℝ))) * signVal (x i) by ring,
          mul_assoc, Finset.mul_sum]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun e _ ↦ by ring
      simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect, Finset.expect_sum_comm]
      have hsum_ge : γ₀ * (m : ℝ) ≤
          ∑ e ∈ P_of i,
            𝔼 x : Fin n → Bool,
              2 * sgn_of i e * (signVal (x i) * signVal (C x e.1) * signVal (C x e.2)) := by
        refine (hquad_i i hi).trans_eq (Finset.sum_congr rfl fun e _ ↦ ?_)
        rw [← Finset.mul_expect]
      have hdiv_ge := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ 1 / (2 * (m : ℝ)))
      have hlhs : 1 / (2 * (m : ℝ)) * (γ₀ * (m : ℝ)) = γ₀ / 2 := by
        field_simp [hm_rpos.ne']
      linarith
    have hPe_le : Pe ≤ 1 / 2 - γ₀ / 2 := by linarith
    have ht0 : 0 ≤ 1 / 2 - Pe := by linarith
    have ht1 : 1 / 2 - Pe ≤ 1 / 2 := by linarith
    have hbin := binEntropy_half_sub_le ht0 ht1
    rw [show 1 / 2 - (1 / 2 - Pe) = Pe by ring] at hbin
    have hsq : γ₀ ^ 2 / 2 ≤ 2 * (1 / 2 - Pe) ^ 2 := by nlinarith
    have hdiv : γ₀ ^ 2 / (2 * Real.log 2) ≤ 1 - Real.binEntropy Pe / Real.log 2 := by
      have h1 : (Real.log 2 - Real.binEntropy Pe) / Real.log 2 =
          1 - Real.binEntropy Pe / Real.log 2 := by
        rw [sub_div, div_self hlog2_pos.ne']
      rw [← h1]
      have h2 : γ₀ ^ 2 / (2 * Real.log 2) = (γ₀ ^ 2 / 2) / Real.log 2 := by ring
      rw [h2]
      exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
    exact hdiv.trans (hFano.trans hHolevo)
  have hsum_lb : (I₂.card : ℝ) * (γ₀ ^ 2 / (2 * Real.log 2)) ≤
      ∑ i : Fin n,
        holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ i) := by
    calc
      (I₂.card : ℝ) * (γ₀ ^ 2 / (2 * Real.log 2))
          = ∑ _i ∈ I₂, γ₀ ^ 2 / (2 * Real.log 2) := by simp [Finset.sum_const]
      _ ≤ ∑ i ∈ I₂,
            holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ i) :=
          Finset.sum_le_sum hcoord_lb
      _ ≤ ∑ i : Fin n,
            holevoInformation (Cslib.Probability.PMF.uniformOfFintype Bool) (coordAvg ρ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I₂) fun i _ _ ↦
            holevoInformation_nonneg _ (isDensityMatrix_coordAvg hρ i)
  have hlog_ub :
      holevoInformation (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) ρ ≤
        Real.logb 2 (m : ℝ) := by
    simpa [Fintype.card_fin] using holevoInformation_le_logb_card
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)) hρ
  have hcomb : (I₂.card : ℝ) * (γ₀ ^ 2 / (2 * Real.log 2)) ≤ Real.log (m : ℝ) / Real.log 2 :=
    (hsum_lb.trans (sum_holevoInformation_coordAvg_le hρ)).trans (hlog_ub.trans_eq (by rfl))
  have hlog_le : (γ₀ ^ 2 / 2) * (I₂.card : ℝ) ≤ Real.log (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hcomb hlog2_pos.le
    have hLHS : (I₂.card : ℝ) * (γ₀ ^ 2 / (2 * Real.log 2)) * Real.log 2 =
        (γ₀ ^ 2 / 2) * (I₂.card : ℝ) := by field_simp [hlog2_pos.ne']
    have hRHS : Real.log (m : ℝ) / Real.log 2 * Real.log 2 = Real.log (m : ℝ) :=
      div_mul_cancel₀ _ hlog2_pos.ne'
    linarith
  calc
    Real.exp ((γ₀ ^ 2 / 2) * (I₂.card : ℝ)) ≤ Real.exp (Real.log (m : ℝ)) :=
      Real.exp_le_exp.mpr hlog_le
    _ = (m : ℝ) := Real.exp_log hm_rpos


end PaperLib
