/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic

import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Continuous-Time Stabilizability, Detectability, and Kleinman Iteration

This module develops continuous-time Hurwitz stabilizability and detectability, the Lyapunov
stability criterion under Hurwitz detectability, Kleinman's Newton–Lyapunov iteration for the
continuous-time algebraic Riccati equation (CARE), and general existence, uniqueness, and
positive-definiteness theorems on canonical real `Matrix` carriers (including empty index types):

1. **Hurwitz stabilizability and detectability**: `Matrix.IsHurwitzStabilizable`,
   `Matrix.IsHurwitzDetectable`, additive/subtractive and transpose dual characterizations, and
   automatic stabilizability/detectability for Hurwitz-stable or square-invertible systems.
2. **Detectability Lyapunov criterion**:
   `Matrix.isHurwitzStable_of_lyapunov_of_isHurwitzDetectable`, deducing Hurwitz stability of `A`
   from `Aᵀ * P + P * A = -(Cᵀ * C + G)` with `P, G ≥ 0` and Hurwitz detectability of `(A, C)`.
3. **Kleinman Newton–Lyapunov step and convergence**: continuous Lyapunov equation solving via
   `Matrix.infiniteControllabilityGramian` (`Matrix.kleinmanLyapunov`), the exact algebraic
   Kleinman step identity (`Matrix.careClosedLoop_lyapunov_sub_eq`,
   `Matrix.kleinman_next_lyapunov_eq`), closed-loop Hurwitz stability and Loewner antitone descent
   of the Kleinman sequence (`Matrix.kleinmanGainIter`, `Matrix.kleinmanIter`), Loewner-antitone
   convergence via `tendsto_atTop_ciInf` and polarization
   (`Matrix.tendsto_dotProduct_mulVec_of_posSemidef_antitone`,
   `Matrix.exists_tendsto_of_posSemidef_antitone`), and convergence to a stabilizing CARE solution
   (`Matrix.kleinmanLim`, `Matrix.isStabilizingCARE_kleinmanLim`).
4. **Existence, uniqueness, and positive definiteness**:
   `Matrix.existsUnique_isStabilizingCARE_of_factored`, `Matrix.existsUnique_isStabilizingCARE`,
   `Matrix.posDef_of_isStabilizingCARE_of_posDef`, and
   `Matrix.existsUnique_isStabilizingCARE_and_posDef_of_posDef`.
5. **Nontrivial `Fin 2` existence and sharpness witnesses**: an unstable open-loop `Fin 2` system
   with rank-1 input admitting a unique stabilizing CARE solution, alongside detectability-failure
   (`Q = 0`) and stabilizability-failure (`B = 0`) sharpness counterexamples.

## Main declarations

* `Matrix.IsHurwitzStabilizable`, `Matrix.isHurwitzStabilizable_def`,
  `Matrix.isHurwitzStabilizable_iff`, `Matrix.isHurwitzStabilizable_iff_exists_add`,
  `Matrix.IsHurwitzStable.isHurwitzStabilizable`, `Matrix.isHurwitzStabilizable_of_isUnit_right`.
* `Matrix.IsHurwitzDetectable`, `Matrix.isHurwitzDetectable_def`, `Matrix.isHurwitzDetectable_iff`,
  `Matrix.isHurwitzDetectable_iff_exists_sub`, `Matrix.isHurwitzDetectable_iff_exists_add`,
  `Matrix.IsHurwitzStable.isHurwitzDetectable`, `Matrix.isHurwitzDetectable_of_isUnit_right`,
  `Matrix.isHurwitzDetectable_iff_isHurwitzStabilizable_transpose`,
  `Matrix.isHurwitzStabilizable_iff_isHurwitzDetectable_transpose`.
* `Matrix.isHurwitzStable_of_lyapunov_of_isHurwitzDetectable`.
* `Matrix.isSymm_cfc_sqrt`, `Matrix.PosSemidef.transpose_cfc_sqrt_mul_cfc_sqrt`,
  `Matrix.kleinmanLyapunov`, `Matrix.kleinmanLyapunov_def`, `Matrix.isSymm_kleinmanLyapunov`,
  `Matrix.posSemidef_kleinmanLyapunov`, `Matrix.kleinmanLyapunov_lyapunov_eq`,
  `Matrix.eq_kleinmanLyapunov_of_lyapunov_eq`, `Matrix.existsUnique_lyapunov_eq_of_isHurwitzStable`,
  `Matrix.careClosedLoop_lyapunov_sub_eq`, `Matrix.kleinman_next_lyapunov_eq`,
  `Matrix.isHurwitzStable_careGain_of_lyapunov`, `Matrix.kleinmanGainIter`,
  `Matrix.kleinmanGainIter_zero`, `Matrix.kleinmanGainIter_succ`, `Matrix.kleinmanIter`,
  `Matrix.kleinmanIter_def`, `Matrix.kleinmanIter_zero`, `Matrix.kleinmanIter_succ`,
  `Matrix.isSymm_kleinmanIter`, `Matrix.posSemidef_kleinmanIter`,
  `Matrix.isHurwitzStable_kleinmanGainIter`, `Matrix.kleinmanIter_lyapunov_eq`,
  `Matrix.posSemidef_kleinmanIter_sub_succ`,
  `Matrix.tendsto_dotProduct_mulVec_of_posSemidef_antitone`,
  `Matrix.exists_tendsto_of_posSemidef_antitone`, `Matrix.kleinmanLim`, `Matrix.kleinmanLim_def`,
  `Matrix.tendsto_kleinmanIter`, `Matrix.posSemidef_kleinmanLim`,
  `Matrix.isStabilizingCARE_kleinmanLim`.
* `Matrix.existsUnique_isStabilizingCARE_of_factored`, `Matrix.existsUnique_isStabilizingCARE`,
  `Matrix.posDef_of_isStabilizingCARE_of_posDef`,
  `Matrix.existsUnique_isStabilizingCARE_and_posDef_of_posDef`.
* `Matrix.kleinmanWitnessAFinTwo`, `Matrix.kleinmanWitnessAFinTwo_def`,
  `Matrix.kleinmanWitnessAFinTwo_apply`, `Matrix.kleinmanWitnessBFinTwo`,
  `Matrix.kleinmanWitnessBFinTwo_def`, `Matrix.kleinmanWitnessBFinTwo_apply`,
  `Matrix.not_isHurwitzStable_kleinmanWitnessAFinTwo`,
  `Matrix.isHurwitzStabilizable_kleinmanWitness_fin_two`,
  `Matrix.existsUnique_isStabilizingCARE_kleinmanWitness_fin_two`,
  `Matrix.not_isHurwitzDetectable_one_zero_fin_two`,
  `Matrix.exists_two_posSemidef_isContinuousARE_zero_fin_two`,
  `Matrix.not_isHurwitzStabilizable_one_zero_fin_two`,
  `Matrix.not_exists_isStabilizingCARE_zero_input_fin_two`.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Continuous-Time Hurwitz Stabilizability and Detectability -/

section HurwitzStabilizableDetectable

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- A real linear matrix pair `(A, B)` is **Hurwitz stabilizable** if there exists a state-feedback
gain `K : Matrix m n ℝ` such that the closed-loop matrix `A - B * K` is Hurwitz stable. -/
def IsHurwitzStabilizable [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∃ K : Matrix m n ℝ, (A - B * K).IsHurwitzStable

/-- Definitional unfolding of `Matrix.IsHurwitzStabilizable`. -/
theorem isHurwitzStabilizable_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    A.IsHurwitzStabilizable B = ∃ K : Matrix m n ℝ, (A - B * K).IsHurwitzStable := rfl

/-- Characterization of `Matrix.IsHurwitzStabilizable`. -/
@[simp, grind =]
theorem isHurwitzStabilizable_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    A.IsHurwitzStabilizable B ↔ ∃ K : Matrix m n ℝ, (A - B * K).IsHurwitzStable := Iff.rfl

/-- `(A, B)` is Hurwitz stabilizable if and only if `(A + B * F).IsHurwitzStable` for some
`F : Matrix m n ℝ`. -/
theorem isHurwitzStabilizable_iff_exists_add [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    A.IsHurwitzStabilizable B ↔ ∃ F : Matrix m n ℝ, (A + B * F).IsHurwitzStable := by
  rw [isHurwitzStabilizable_iff]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨-K, by simpa [sub_eq_add_neg] using hK⟩,
    fun ⟨F, hF⟩ ↦ ⟨-F, by simpa [sub_eq_add_neg] using hF⟩⟩

/-- Every Hurwitz-stable matrix `A` makes `(A, B)` Hurwitz stabilizable via zero feedback
`K = 0`. -/
theorem IsHurwitzStable.isHurwitzStabilizable [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) : A.IsHurwitzStabilizable B :=
  ⟨0, by simpa using hA⟩

/-- If `B : Matrix n n ℝ` is invertible (`IsUnit B`), then `(A, B)` is Hurwitz stabilizable via
`K = B⁻¹ * (A + 1)`. -/
theorem isHurwitzStabilizable_of_isUnit_right (A : Matrix n n ℝ) {B : Matrix n n ℝ}
    (hB : IsUnit B) : A.IsHurwitzStabilizable B := by
  refine ⟨B⁻¹ * (A + 1), ?_⟩
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hcl : A - B * (B⁻¹ * (A + 1)) = -1 := by
    rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]; abel
  rw [hcl]
  exact isHurwitzStable_neg_one

/-- A real linear matrix pair `(A, C)` is **Hurwitz detectable** if the dual pair `(Aᵀ, Cᵀ)` is
Hurwitz stabilizable. -/
def IsHurwitzDetectable [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Prop :=
  Aᵀ.IsHurwitzStabilizable Cᵀ

/-- Definitional unfolding of `Matrix.IsHurwitzDetectable`. -/
theorem isHurwitzDetectable_def [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    A.IsHurwitzDetectable C = Aᵀ.IsHurwitzStabilizable Cᵀ := rfl

/-- Characterization of `Matrix.IsHurwitzDetectable`. -/
@[simp, grind =]
theorem isHurwitzDetectable_iff [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    A.IsHurwitzDetectable C ↔ Aᵀ.IsHurwitzStabilizable Cᵀ := Iff.rfl

/-- `(A, C)` is Hurwitz detectable if and only if there exists an output-injection gain
`L : Matrix n p ℝ` such that `(A - L * C).IsHurwitzStable`. -/
theorem isHurwitzDetectable_iff_exists_sub [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    A.IsHurwitzDetectable C ↔ ∃ L : Matrix n p ℝ, (A - L * C).IsHurwitzStable := by
  rw [isHurwitzDetectable_iff, isHurwitzStabilizable_iff]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨Kᵀ, ?_⟩, fun ⟨L, hL⟩ ↦ ⟨Lᵀ, ?_⟩⟩
  · have htr := hK.transpose
    rwa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose] at htr
  · have htr := hL.transpose
    rwa [Matrix.transpose_sub, Matrix.transpose_mul] at htr

/-- `(A, C)` is Hurwitz detectable if and only if `(A + L * C).IsHurwitzStable` for some
`L : Matrix n p ℝ`. -/
theorem isHurwitzDetectable_iff_exists_add [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    A.IsHurwitzDetectable C ↔ ∃ L : Matrix n p ℝ, (A + L * C).IsHurwitzStable := by
  rw [isHurwitzDetectable_iff_exists_sub]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨-L, by simpa [sub_eq_add_neg] using hL⟩,
    fun ⟨L, hL⟩ ↦ ⟨-L, by simpa [sub_eq_add_neg] using hL⟩⟩

/-- Every Hurwitz-stable matrix `A` makes `(A, C)` Hurwitz detectable via zero output injection
`L = 0`. -/
theorem IsHurwitzStable.isHurwitzDetectable [Fintype p] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) : A.IsHurwitzDetectable C :=
  hA.transpose.isHurwitzStabilizable Cᵀ

/-- If `C : Matrix n n ℝ` is invertible (`IsUnit C`), then `(A, C)` is Hurwitz detectable. -/
theorem isHurwitzDetectable_of_isUnit_right (A : Matrix n n ℝ) {C : Matrix n n ℝ}
    (hC : IsUnit C) : A.IsHurwitzDetectable C := by
  rw [isHurwitzDetectable_iff]
  have hC_det : IsUnit Cᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det C).mp hC
  exact isHurwitzStabilizable_of_isUnit_right Aᵀ ((Matrix.isUnit_iff_isUnit_det Cᵀ).mpr hC_det)

/-- Hurwitz detectability of `(A, C)` is equivalent to Hurwitz stabilizability of `(Aᵀ, Cᵀ)`. -/
theorem isHurwitzDetectable_iff_isHurwitzStabilizable_transpose [Fintype p] {A : Matrix n n ℝ}
    {C : Matrix p n ℝ} : A.IsHurwitzDetectable C ↔ Aᵀ.IsHurwitzStabilizable Cᵀ := Iff.rfl

/-- Hurwitz stabilizability of `(A, B)` is equivalent to Hurwitz detectability of `(Aᵀ, Bᵀ)`. -/
theorem isHurwitzStabilizable_iff_isHurwitzDetectable_transpose [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} : A.IsHurwitzStabilizable B ↔ Aᵀ.IsHurwitzDetectable Bᵀ := by
  rw [isHurwitzDetectable_iff, Matrix.transpose_transpose, Matrix.transpose_transpose]

end HurwitzStabilizableDetectable

/-! ### 2. Hurwitz Detectability Lyapunov Stability Criterion -/

section DetectableLyapunovCriterion

private lemma re_star_dotProduct_map_algebraMap_mulVec {n : Type*} [Fintype n]
    (S : Matrix n n ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (S *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (S *ᵥ fun i ↦ (v i).im) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posSemidef_re_map_algebraMap_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ v)).re := by
  rw [re_star_dotProduct_map_algebraMap_mulVec]
  have hre : 0 ≤ (fun i ↦ (v i).re) ⬝ᵥ (S *ᵥ fun i ↦ (v i).re) := by
    simpa [star_trivial] using hS.dotProduct_mulVec_nonneg (fun i ↦ (v i).re)
  have him : 0 ≤ (fun i ↦ (v i).im) ⬝ᵥ (S *ᵥ fun i ↦ (v i).im) := by
    simpa [star_trivial] using hS.dotProduct_mulVec_nonneg (fun i ↦ (v i).im)
  exact add_nonneg hre him

/-- **Hurwitz detectability Lyapunov stability criterion**: if `(A, C)` is Hurwitz detectable,
`P` and `G` are positive semidefinite, and `Aᵀ * P + P * A = -(Cᵀ * C + G)`, then `A` is Hurwitz
stable. -/
theorem isHurwitzStable_of_lyapunov_of_isHurwitzDetectable {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] {A P G : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hDet : A.IsHurwitzDetectable C) (hP : P.PosSemidef) (hG : G.PosSemidef)
    (hLyap : Aᵀ * P + P * A = -(Cᵀ * C + G)) : A.IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hAv
  by_contra! hz
  let Aℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let Pℂ : Matrix n n ℂ := P.map (algebraMap ℝ ℂ)
  let Gℂ : Matrix n n ℂ := G.map (algebraMap ℝ ℂ)
  let Cℂ : Matrix p n ℂ := C.map (algebraMap ℝ ℂ)
  have hPv_nonneg : 0 ≤ (star v ⬝ᵥ (Pℂ *ᵥ v)).re := posSemidef_re_map_algebraMap_nonneg hP v
  have hGv_nonneg : 0 ≤ (star v ⬝ᵥ (Gℂ *ᵥ v)).re := posSemidef_re_map_algebraMap_nonneg hG v
  have hLHS_map : (Aᵀ * P + P * A).map (algebraMap ℝ ℂ) = Aℂᴴ * Pℂ + Pℂ * Aℂ := by
    ext i j
    simp [Aℂ, Pℂ, Matrix.mul_apply]
  have hRHS_map : (-(Cᵀ * C + G)).map (algebraMap ℝ ℂ) = -(Cℂᴴ * Cℂ + Gℂ) := by
    ext i j
    simp [Cℂ, Gℂ, Matrix.mul_apply]
  have hlhs_eq :
      (star v ⬝ᵥ (((Aᵀ * P + P * A).map (algebraMap ℝ ℂ)) *ᵥ v)).re =
        2 * z.re * (star v ⬝ᵥ (Pℂ *ᵥ v)).re := by
    rw [hLHS_map, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_mulVec (star v) Aℂᴴ (Pℂ *ᵥ v),
      Matrix.vecMul_conjTranspose, star_star]
    have hAv' : Aℂ *ᵥ v = z • v := hAv
    rw [hAv', star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, RCLike.star_def, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hCv_eq : (star v ⬝ᵥ ((Cℂᴴ * Cℂ) *ᵥ v)).re = ∑ i : p, Complex.normSq ((Cℂ *ᵥ v) i) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hrhs_eq :
      (star v ⬝ᵥ (((-(Cᵀ * C + G)).map (algebraMap ℝ ℂ)) *ᵥ v)).re =
        -(∑ i : p, Complex.normSq ((Cℂ *ᵥ v) i) + (star v ⬝ᵥ (Gℂ *ᵥ v)).re) := by
    rw [hRHS_map, Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add,
      Complex.neg_re, Complex.add_re, hCv_eq]
  have heq :
      (star v ⬝ᵥ (((Aᵀ * P + P * A).map (algebraMap ℝ ℂ)) *ᵥ v)).re =
        (star v ⬝ᵥ (((-(Cᵀ * C + G)).map (algebraMap ℝ ℂ)) *ᵥ v)).re := by
    rw [hLyap]
  rw [hlhs_eq, hrhs_eq] at heq
  have hlhs_nonneg : 0 ≤ 2 * z.re * (star v ⬝ᵥ (Pℂ *ᵥ v)).re := by positivity
  have hsum_nn : 0 ≤ ∑ i : p, Complex.normSq ((Cℂ *ᵥ v) i) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hsum_zero : ∑ i : p, Complex.normSq ((Cℂ *ᵥ v) i) = 0 := by linarith
  have hCv_zero : Cℂ *ᵥ v = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Complex.normSq_nonneg ((Cℂ *ᵥ v) b)).mp hsum_zero i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  obtain ⟨L, hL⟩ := isHurwitzDetectable_iff_exists_sub.mp hDet
  have hALC_v : ((A - L * C).map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    have hsub_map :
        (A - L * C).map (algebraMap ℝ ℂ) = Aℂ - (L.map (algebraMap ℝ ℂ)) * Cℂ := by
      ext i j
      simp [Aℂ, Cℂ, Matrix.mul_apply]
    rw [hsub_map, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hCv_zero, Matrix.mulVec_zero,
      sub_zero]
    exact hAv
  have hz_lt : z.re < 0 := (isHurwitzStable_iff_forall_eigenvector (A - L * C)).mp hL z v hv hALC_v
  linarith

end DetectableLyapunovCriterion

/-! ### 3. Kleinman Newton–Lyapunov Step and Convergence -/

section PrivateKleinmanHelpers

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_transpose_mul_self {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M

private lemma isSymm_cfc_sqrt_aux {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) : (cfc Real.sqrt S).IsSymm := by
  rw [IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (IsSelfAdjoint.cfc : IsSelfAdjoint (cfc Real.sqrt S)).isHermitian.eq

private lemma cfc_sqrt_mul_cfc_sqrt_aux {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) : cfc Real.sqrt S * cfc Real.sqrt S = S := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ S) := S.finite_real_spectrum.continuousOn _
  rw [← cfc_mul Real.sqrt Real.sqrt S hcont hcont]
  have hspec : ∀ t ∈ spectrum ℝ S, Real.sqrt t * Real.sqrt t = t := fun t ht ↦ by
    obtain ⟨i, rfl⟩ := (hS.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht :
      t ∈ Set.range hS.isHermitian.eigenvalues)
    exact Real.mul_self_sqrt (hS.eigenvalues_nonneg i)
  rw [cfc_congr hspec, cfc_id' ℝ S hS.isHermitian.isSelfAdjoint]

private lemma isSymm_inv_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef) : R⁻¹.IsSymm := by
  rw [IsSymm, Matrix.transpose_nonsing_inv, hR.isHermitian.isSymm.eq]

private lemma mul_inv_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef) : R * R⁻¹ = 1 :=
  Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)

private lemma inv_mul_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef) : R⁻¹ * R = 1 :=
  Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)

private lemma careResidual_eq_lyapunov_add_gain {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.IsSymm) :
    let K := careGain B R P
    careResidual A B R⁻¹ Q P =
      (A - B * K)ᵀ * P + P * (A - B * K) + (Q + Kᵀ * R * K) := by
  intro K
  have hK : K = R⁻¹ * Bᵀ * P := careGain_def B R P
  have hKt : Kᵀ = P * B * R⁻¹ := by
    rw [hK, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP.eq, (isSymm_inv_of_posDef hR).eq, Matrix.mul_assoc]
  have hKRK : Kᵀ * R * K = P * B * R⁻¹ * Bᵀ * P := by
    rw [hKt, hK]
    calc
      P * B * R⁻¹ * R * (R⁻¹ * Bᵀ * P)
          = P * B * (R⁻¹ * R) * (R⁻¹ * Bᵀ * P) := by simp only [Matrix.mul_assoc]
      _ = P * B * (1 : Matrix m m ℝ) * (R⁻¹ * Bᵀ * P) := by rw [inv_mul_of_posDef hR]
      _ = P * B * R⁻¹ * Bᵀ * P := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hBKtP : (B * K)ᵀ * P = P * B * R⁻¹ * Bᵀ * P := by
    rw [Matrix.transpose_mul, hKt, Matrix.mul_assoc, Matrix.mul_assoc]
  have hPBK : P * (B * K) = P * B * R⁻¹ * Bᵀ * P := by
    rw [hK]; simp only [Matrix.mul_assoc]
  have h1 : (A - B * K)ᵀ * P = Aᵀ * P - P * B * R⁻¹ * Bᵀ * P := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, hBKtP]
  have h2 : P * (A - B * K) = P * A - P * B * R⁻¹ * Bᵀ * P := by
    rw [Matrix.mul_sub, hPBK]
  rw [careResidual_def, h1, h2, hKRK]
  abel

private lemma isHurwitzStable_careClosedLoop_of_lyapunov {n m p : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype p] {A P G : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hDet : A.IsHurwitzDetectable C) (hP : P.PosSemidef) (hG : G.PosSemidef)
    (hLyap : (A - B * K)ᵀ * P + P * (A - B * K) = -(Cᵀ * C + Kᵀ * R * K + G)) :
    (A - B * K).IsHurwitzStable := by
  classical
  let S_R : Matrix m m ℝ := cfc Real.sqrt R
  have hSR_symm : S_R.IsSymm := isSymm_cfc_sqrt_aux R
  have hSR_sq : S_R * S_R = R := cfc_sqrt_mul_cfc_sqrt_aux hR.posSemidef
  let D : Matrix (p ⊕ m) n ℝ := Matrix.fromRows C (S_R * K)
  have hDTD : Dᵀ * D = Cᵀ * C + Kᵀ * R * K := by
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, Matrix.transpose_mul, hSR_symm.eq,
      Matrix.mul_assoc Kᵀ S_R (S_R * K), ← Matrix.mul_assoc S_R S_R K, hSR_sq, Matrix.mul_assoc]
  have hLyapD : (A - B * K)ᵀ * P + P * (A - B * K) = -(Dᵀ * D + G) := by
    rw [hLyap, hDTD]
  obtain ⟨L, hL⟩ := isHurwitzDetectable_iff_exists_sub.mp hDet
  have hDetD : (A - B * K).IsHurwitzDetectable D := by
    rw [isHurwitzDetectable_iff_exists_sub]
    refine ⟨Matrix.fromCols L (-(B * R⁻¹ * S_R)), ?_⟩
    have hBR : B * R⁻¹ * S_R * (S_R * K) = B * K := by
      calc
        B * R⁻¹ * S_R * (S_R * K)
            = B * (R⁻¹ * (S_R * S_R)) * K := by simp only [Matrix.mul_assoc]
        _ = B * (R⁻¹ * R) * K := by rw [hSR_sq]
        _ = B * K := by rw [inv_mul_of_posDef hR, Matrix.mul_one]
    have hLD : Matrix.fromCols L (-(B * R⁻¹ * S_R)) * D = L * C - B * K := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, hBR, sub_eq_add_neg]
    have hcl : A - B * K - Matrix.fromCols L (-(B * R⁻¹ * S_R)) * D = A - L * C := by
      rw [hLD]; abel
    rwa [hcl]
  exact isHurwitzStable_of_lyapunov_of_isHurwitzDetectable hDetD hP hG hLyapD

end PrivateKleinmanHelpers

section MatrixSqrtHelpers

/-- For any real square matrix `Q`, its continuous functional-calculus square root
`cfc Real.sqrt Q` is symmetric. -/
theorem isSymm_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) :
    (cfc Real.sqrt Q).IsSymm :=
  isSymm_cfc_sqrt_aux Q

/-- For any positive-semidefinite real matrix `Q`, `(cfc Real.sqrt Q)ᵀ * cfc Real.sqrt Q = Q`. -/
theorem PosSemidef.transpose_cfc_sqrt_mul_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    (cfc Real.sqrt Q)ᵀ * cfc Real.sqrt Q = Q := by
  rw [(isSymm_cfc_sqrt_aux Q).eq]
  exact cfc_sqrt_mul_cfc_sqrt_aux hQ

end MatrixSqrtHelpers

section KleinmanLyapunovSolver

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The **Kleinman Lyapunov solution** `P` solving `(A - B * K)ᵀ * P + P * (A - B * K) =
-(Q + Kᵀ * R * K)`, constructed via `Matrix.infiniteControllabilityGramian` on `(A - B * K)ᵀ`
and the functional-calculus square root of `Q + Kᵀ * R * K`. -/
noncomputable def kleinmanLyapunov (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  infiniteControllabilityGramian (A - B * K)ᵀ (cfc Real.sqrt (Q + Kᵀ * R * K))

/-- Definitional unfolding of `Matrix.kleinmanLyapunov`. -/
theorem kleinmanLyapunov_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) :
    kleinmanLyapunov A B Q R K =
      infiniteControllabilityGramian (A - B * K)ᵀ (cfc Real.sqrt (Q + Kᵀ * R * K)) := rfl

/-- Symmetry of `Matrix.kleinmanLyapunov`. -/
theorem isSymm_kleinmanLyapunov (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : (kleinmanLyapunov A B Q R K).IsSymm :=
  isSymm_infiniteControllabilityGramian _ _

/-- Positive semidefiniteness of `Matrix.kleinmanLyapunov`. -/
theorem posSemidef_kleinmanLyapunov (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K : Matrix m n ℝ) : (kleinmanLyapunov A B Q R K).PosSemidef :=
  posSemidef_infiniteControllabilityGramian _ _

/-- **Lyapunov equation for `Matrix.kleinmanLyapunov`**: if `A - B * K` is Hurwitz stable,
`Q.PosSemidef`, and `R.PosSemidef`, then `P := kleinmanLyapunov A B Q R K` satisfies
`(A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)`. -/
theorem kleinmanLyapunov_lyapunov_eq {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (hK : (A - B * K).IsHurwitzStable) (hQ : Q.PosSemidef)
    (hR : R.PosSemidef) :
    (A - B * K)ᵀ * kleinmanLyapunov A B Q R K + kleinmanLyapunov A B Q R K * (A - B * K) =
      -(Q + Kᵀ * R * K) := by
  let S : Matrix n n ℝ := Q + Kᵀ * R * K
  have hS : S.PosSemidef := hQ.add (posSemidef_transpose_mul_mul K hR)
  have hfac : cfc Real.sqrt S * (cfc Real.sqrt S)ᵀ = S := by
    rw [(isSymm_cfc_sqrt_aux S).eq]
    exact cfc_sqrt_mul_cfc_sqrt_aux hS
  have hgram := hK.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (cfc Real.sqrt S)
  rw [Matrix.transpose_transpose, hfac] at hgram
  exact hgram

/-- Uniqueness of the continuous Lyapunov solution `Matrix.kleinmanLyapunov`. -/
theorem eq_kleinmanLyapunov_of_lyapunov_eq {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {K : Matrix m n ℝ} (hK : (A - B * K).IsHurwitzStable)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hP : (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)) :
    P = kleinmanLyapunov A B Q R K :=
  hK.transpose.eq_of_mul_add_mul_transpose_eq <| by
    simpa only [Matrix.transpose_transpose] using
      hP.trans (kleinmanLyapunov_lyapunov_eq hK hQ hR).symm

/-- **Unique solvability of the Kleinman Lyapunov equation**: given `(A - B * K).IsHurwitzStable`,
`Q.PosSemidef`, and `R.PosSemidef`, there exists a unique `P` solving
`(A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)`. -/
theorem existsUnique_lyapunov_eq_of_isHurwitzStable {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {K : Matrix m n ℝ} (hK : (A - B * K).IsHurwitzStable)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    ∃! P : Matrix n n ℝ, (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K) :=
  ⟨kleinmanLyapunov A B Q R K, kleinmanLyapunov_lyapunov_eq hK hQ hR,
    fun _ hP ↦ eq_kleinmanLyapunov_of_lyapunov_eq hK hQ hR hP⟩

end KleinmanLyapunovSolver

section KleinmanStepIdentity

variable {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Exact algebraic Kleinman step identity**: for symmetric `P`, positive definite `R`, and
`K' := careGain B R P`, shifting the closed-loop gain from `K` to `K'` changes the Lyapunov
operator by `Kᵀ * R * K - K'ᵀ * R * K' - (K - K')ᵀ * R * (K - K')`. -/
theorem careClosedLoop_lyapunov_sub_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (K : Matrix m n ℝ) (hR : R.PosDef) (hP : P.IsSymm) :
    let K' := careGain B R P
    (A - B * K')ᵀ * P + P * (A - B * K') =
      (A - B * K)ᵀ * P + P * (A - B * K) +
        (Kᵀ * R * K - K'ᵀ * R * K' - (K - K')ᵀ * R * (K - K')) := by
  intro K'
  have hK' : K' = R⁻¹ * Bᵀ * P := careGain_def B R P
  have hRK' : R * K' = Bᵀ * P := by
    rw [hK', ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_of_posDef hR, Matrix.one_mul]
  have hBtP : Bᵀ * P = R * K' := hRK'.symm
  have hPB : P * B = K'ᵀ * R := by
    calc
      P * B = (Bᵀ * P)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq]
      _ = (R * K')ᵀ := by rw [hBtP]
      _ = K'ᵀ * R := by rw [Matrix.transpose_mul, hR.isHermitian.isSymm.eq]
  have hlhs :
      ((A - B * K')ᵀ * P + P * (A - B * K')) - ((A - B * K)ᵀ * P + P * (A - B * K)) =
        (K - K')ᵀ * R * K' + K'ᵀ * R * (K - K') := by
    calc
      ((A - B * K')ᵀ * P + P * (A - B * K')) - ((A - B * K)ᵀ * P + P * (A - B * K))
          = (B * (K - K'))ᵀ * P + P * (B * (K - K')) := by
              simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub]
              abel
      _ = (K - K')ᵀ * (Bᵀ * P) + (P * B) * (K - K') := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (K - K')ᵀ * R * K' + K'ᵀ * R * (K - K') := by
            rw [hBtP, hPB, Matrix.mul_assoc, Matrix.mul_assoc]
  have hrhs :
      Kᵀ * R * K - K'ᵀ * R * K' - (K - K')ᵀ * R * (K - K') =
        (K - K')ᵀ * R * K' + K'ᵀ * R * (K - K') := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [← hrhs] at hlhs
  exact eq_add_of_sub_eq' hlhs

/-- **Kleinman updated Lyapunov identity**: if `P` is symmetric, `R.PosDef`, and
`(A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)`, then `K' := careGain B R P`
satisfies `(A - B * K')ᵀ * P + P * (A - B * K') = -(Q + K'ᵀ * R * K' + (K - K')ᵀ * R * (K - K'))`.
-/
theorem kleinman_next_lyapunov_eq {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (hR : R.PosDef) (hP : P.IsSymm)
    (hLyap : (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K)) :
    let K' := careGain B R P
    (A - B * K')ᵀ * P + P * (A - B * K') =
      -(Q + K'ᵀ * R * K' + (K - K')ᵀ * R * (K - K')) := by
  intro K'
  rw [careClosedLoop_lyapunov_sub_eq A B K hR hP, hLyap]
  abel

/-- **Closed-loop Hurwitz stability of the Kleinman update**: if `(A, C)` is Hurwitz detectable,
`R.PosDef`, `P.PosSemidef`, and `(A - B * K)ᵀ * P + P * (A - B * K) = -(Cᵀ * C + Kᵀ * R * K)`,
then `A - B * careGain B R P` is Hurwitz stable. -/
theorem isHurwitzStable_careGain_of_lyapunov [DecidableEq n] [Fintype p] {A P : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hDet : A.IsHurwitzDetectable C) (hP : P.PosSemidef)
    (hLyap : (A - B * K)ᵀ * P + P * (A - B * K) = -(Cᵀ * C + Kᵀ * R * K)) :
    (A - B * careGain B R P).IsHurwitzStable :=
  isHurwitzStable_careClosedLoop_of_lyapunov hR hDet hP
    (posSemidef_transpose_mul_mul (K - careGain B R P) hR.posSemidef)
    (kleinman_next_lyapunov_eq hR hP.isHermitian.isSymm hLyap)

end KleinmanStepIdentity

section KleinmanIteration

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The sequence of **Kleinman feedback gains** `K_k` starting from `K₀`, defined recursively by
`K_0 = K₀` and `K_{k+1} = careGain B R (kleinmanLyapunov A B Q R K_k)`. -/
noncomputable def kleinmanGainIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : ℕ → Matrix m n ℝ
  | 0 => K₀
  | k + 1 => careGain B R (kleinmanLyapunov A B Q R (kleinmanGainIter A B Q R K₀ k))

/-- Base value of `Matrix.kleinmanGainIter`. -/
@[simp, grind =]
theorem kleinmanGainIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : kleinmanGainIter A B Q R K₀ 0 = K₀ := rfl

/-- The sequence of **Kleinman Riccati iterates** `P_k = kleinmanLyapunov A B Q R (K_k)`. -/
noncomputable def kleinmanIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : Matrix n n ℝ :=
  kleinmanLyapunov A B Q R (kleinmanGainIter A B Q R K₀ k)

/-- Definitional unfolding of `Matrix.kleinmanIter`. -/
theorem kleinmanIter_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    kleinmanIter A B Q R K₀ k = kleinmanLyapunov A B Q R (kleinmanGainIter A B Q R K₀ k) := rfl

/-- Recursive step `kleinmanGainIter A B Q R K₀ (k + 1) = careGain B R (kleinmanIter ... k)`. -/
@[simp, grind =]
theorem kleinmanGainIter_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    kleinmanGainIter A B Q R K₀ (k + 1) = careGain B R (kleinmanIter A B Q R K₀ k) := rfl

/-- Zero-th Kleinman iterate. -/
@[simp, grind =]
theorem kleinmanIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    kleinmanIter A B Q R K₀ 0 = kleinmanLyapunov A B Q R K₀ := rfl

/-- Successor Kleinman iterate. -/
@[simp, grind =]
theorem kleinmanIter_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) :
    kleinmanIter A B Q R K₀ (k + 1) =
      kleinmanLyapunov A B Q R (careGain B R (kleinmanIter A B Q R K₀ k)) := rfl

/-- Symmetry of every Kleinman iterate `kleinmanIter A B Q R K₀ k`. -/
theorem isSymm_kleinmanIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : (kleinmanIter A B Q R K₀ k).IsSymm :=
  isSymm_kleinmanLyapunov _ _ _ _ _

/-- Positive semidefiniteness of every Kleinman iterate `kleinmanIter A B Q R K₀ k`. -/
theorem posSemidef_kleinmanIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (k : ℕ) : (kleinmanIter A B Q R K₀ k).PosSemidef :=
  posSemidef_kleinmanLyapunov _ _ _ _ _

/-- **Closed-loop Hurwitz stability along Kleinman iteration**: under `R.PosDef`,
`A.IsHurwitzDetectable C`, and `(A - B * K₀).IsHurwitzStable`, every closed-loop matrix
`A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k` is Hurwitz stable. -/
theorem isHurwitzStable_kleinmanGainIter [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k).IsHurwitzStable := by
  induction k with
  | zero => simpa using hK₀
  | succ k ih =>
    have hLyap := kleinmanLyapunov_lyapunov_eq ih (posSemidef_transpose_mul_self C) hR.posSemidef
    rw [← kleinmanIter_def] at hLyap
    exact isHurwitzStable_careGain_of_lyapunov hR hDet (posSemidef_kleinmanIter _ _ _ _ _ k) hLyap

/-- **Lyapunov equation along Kleinman iteration**: under `R.PosDef`, `A.IsHurwitzDetectable C`,
and `(A - B * K₀).IsHurwitzStable`, `P_k := kleinmanIter A B (Cᵀ * C) R K₀ k` solves
`(A - B * K_k)ᵀ * P_k + P_k * (A - B * K_k) = -(Cᵀ * C + K_kᵀ * R * K_k)`. -/
theorem kleinmanIter_lyapunov_eq [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k)ᵀ * kleinmanIter A B (Cᵀ * C) R K₀ k +
        kleinmanIter A B (Cᵀ * C) R K₀ k * (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ k) =
      -(Cᵀ * C + (kleinmanGainIter A B (Cᵀ * C) R K₀ k)ᵀ * R *
        kleinmanGainIter A B (Cᵀ * C) R K₀ k) :=
  kleinmanLyapunov_lyapunov_eq (isHurwitzStable_kleinmanGainIter hR hDet hK₀ k)
    (posSemidef_transpose_mul_self C) hR.posSemidef

/-- **Loewner antitone descent of Kleinman iterates**: under `R.PosDef`, `A.IsHurwitzDetectable C`,
and `(A - B * K₀).IsHurwitzStable`, `(P_k - P_{k+1}).PosSemidef` holds for every `k : ℕ`. -/
theorem posSemidef_kleinmanIter_sub_succ [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) (k : ℕ) :
    (kleinmanIter A B (Cᵀ * C) R K₀ k - kleinmanIter A B (Cᵀ * C) R K₀ (k + 1)).PosSemidef := by
  let Kk := kleinmanGainIter A B (Cᵀ * C) R K₀ k
  let Kk1 := kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1)
  let Pk := kleinmanIter A B (Cᵀ * C) R K₀ k
  let Pk1 := kleinmanIter A B (Cᵀ * C) R K₀ (k + 1)
  have hLyap_k := kleinmanIter_lyapunov_eq hR hDet hK₀ k
  have hLyap_next := kleinman_next_lyapunov_eq hR (isSymm_kleinmanIter A B (Cᵀ * C) R K₀ k) hLyap_k
  have hLyap_k1 := kleinmanIter_lyapunov_eq hR hDet hK₀ (k + 1)
  have hstab1 : (A - B * Kk1).IsHurwitzStable :=
    isHurwitzStable_kleinmanGainIter hR hDet hK₀ (k + 1)
  have hdiff :
      (A - B * Kk1)ᵀ * (Pk - Pk1) + (Pk - Pk1) * (A - B * Kk1) =
        -((Kk - Kk1)ᵀ * R * (Kk - Kk1)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have hnext' : (A - B * Kk1)ᵀ * Pk + Pk * (A - B * Kk1) =
        -(Cᵀ * C + Kk1ᵀ * R * Kk1 + (Kk - Kk1)ᵀ * R * (Kk - Kk1)) := hLyap_next
    have hk1' : (A - B * Kk1)ᵀ * Pk1 + Pk1 * (A - B * Kk1) = -(Cᵀ * C + Kk1ᵀ * R * Kk1) :=
      hLyap_k1
    calc
      (A - B * Kk1)ᵀ * Pk - (A - B * Kk1)ᵀ * Pk1 + (Pk * (A - B * Kk1) - Pk1 * (A - B * Kk1))
          = ((A - B * Kk1)ᵀ * Pk + Pk * (A - B * Kk1)) -
              ((A - B * Kk1)ᵀ * Pk1 + Pk1 * (A - B * Kk1)) := by abel
      _ = -(Cᵀ * C + Kk1ᵀ * R * Kk1 + (Kk - Kk1)ᵀ * R * (Kk - Kk1)) -
            -(Cᵀ * C + Kk1ᵀ * R * Kk1) := by rw [hnext', hk1']
      _ = -((Kk - Kk1)ᵀ * R * (Kk - Kk1)) := by abel
  have hG_psd : ((Kk - Kk1)ᵀ * R * (Kk - Kk1)).PosSemidef :=
    posSemidef_transpose_mul_mul (Kk - Kk1) hR.posSemidef
  let D := cfc Real.sqrt ((Kk - Kk1)ᵀ * R * (Kk - Kk1))
  have hD_fac : D * Dᵀ = (Kk - Kk1)ᵀ * R * (Kk - Kk1) := by
    rw [(isSymm_cfc_sqrt_aux _).eq]
    exact cfc_sqrt_mul_cfc_sqrt_aux hG_psd
  have heq_gram : Pk - Pk1 = infiniteControllabilityGramian (A - B * Kk1)ᵀ D :=
    hstab1.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq <| by
      simpa only [Matrix.transpose_transpose, hD_fac] using hdiff
  rw [heq_gram]
  exact posSemidef_infiniteControllabilityGramian _ _

end KleinmanIteration

section LoewnerAntitoneConvergence

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma single_dotProduct_mulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (i : n) :
    Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℝ)) = M i i := by
  simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]

private lemma add_single_dotProduct_mulVec_add_single {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (i j : n) :
    (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
        (M *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) =
      M i i + 2 * M i j + M j j := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    single_dotProduct_mulVec_single, single_dotProduct_mulVec_single]
  have hij : Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j (1 : ℝ)) = M i j := by
    simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
  have hji : Pi.single j (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℝ)) = M i j := by
    simp [dotProduct, Matrix.mulVec_single, Pi.single_apply, (hM.apply i j).symm]
  rw [hij, hji]
  ring

/-- For any Loewner-antitone sequence of positive semidefinite matrices `P`, each quadratic form
`k ↦ x ⬝ᵥ (P k *ᵥ x)` converges to its infimum `⨅ k, x ⬝ᵥ (P k *ᵥ x)`. -/
theorem tendsto_dotProduct_mulVec_of_posSemidef_antitone {n : Type*} [Fintype n]
    {P : ℕ → Matrix n n ℝ} (hP_psd : ∀ k, (P k).PosSemidef)
    (hanti : ∀ k, (P k - P (k + 1)).PosSemidef) (x : n → ℝ) :
    Tendsto (fun k ↦ x ⬝ᵥ (P k *ᵥ x)) atTop (𝓝 (⨅ k, x ⬝ᵥ (P k *ᵥ x))) := by
  refine tendsto_atTop_ciInf ?_ ⟨0, ?_⟩
  · refine antitone_nat_of_succ_le fun k ↦ ?_
    have hsub : 0 ≤ x ⬝ᵥ ((P k - P (k + 1)) *ᵥ x) := by
      simpa [star_trivial] using (hanti k).dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hsub
    exact hsub
  · rintro _ ⟨k, rfl⟩
    simpa [star_trivial] using (hP_psd k).dotProduct_mulVec_nonneg x

/-- **Loewner-antitone matrix convergence**: any sequence `P : ℕ → Matrix n n ℝ` of positive
semidefinite matrices with `(P k - P (k + 1)).PosSemidef` for all `k` converges entrywise to a
positive semidefinite limit `P_inf : Matrix n n ℝ`. -/
theorem exists_tendsto_of_posSemidef_antitone {n : Type*} [Finite n]
    {P : ℕ → Matrix n n ℝ} (hP_psd : ∀ k, (P k).PosSemidef)
    (hanti : ∀ k, (P k - P (k + 1)).PosSemidef) :
    ∃ P_inf : Matrix n n ℝ, P_inf.PosSemidef ∧ Tendsto P atTop (𝓝 P_inf) := by
  have := Fintype.ofFinite n
  classical
  have hquad_tendsto := tendsto_dotProduct_mulVec_of_posSemidef_antitone hP_psd hanti
  let e : n → n → ℝ := fun i ↦ Pi.single i 1
  let P_inf : Matrix n n ℝ := Matrix.of fun i j ↦
    ((⨅ k, (e i + e j) ⬝ᵥ (P k *ᵥ (e i + e j))) -
      (⨅ k, e i ⬝ᵥ (P k *ᵥ e i)) - (⨅ k, e j ⬝ᵥ (P k *ᵥ e j))) / 2
  have hlim : Tendsto P atTop (𝓝 P_inf) := by
    rw [tendsto_matrix_iff]
    intro i j
    have hq := (((hquad_tendsto (e i + e j)).sub (hquad_tendsto (e i))).sub
      (hquad_tendsto (e j))).div_const 2
    refine hq.congr fun k ↦ ?_
    have hsymm : (P k).IsSymm := (hP_psd k).isHermitian.isSymm
    rw [add_single_dotProduct_mulVec_add_single hsymm i j,
      single_dotProduct_mulVec_single, single_dotProduct_mulVec_single]
    ring
  exact ⟨P_inf, isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall hP_psd),
    hlim⟩

end LoewnerAntitoneConvergence

section KleinmanConvergence

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Entrywise limit candidate for the Kleinman iteration `kleinmanIter A B Q R K₀`, defined as
`Filter.limUnder Filter.atTop (kleinmanIter A B Q R K₀)`. -/
noncomputable def kleinmanLim (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : Matrix n n ℝ :=
  Filter.limUnder atTop (kleinmanIter A B Q R K₀)

/-- Definitional unfolding of `Matrix.kleinmanLim`. -/
theorem kleinmanLim_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    kleinmanLim A B Q R K₀ = Filter.limUnder atTop (kleinmanIter A B Q R K₀) := rfl

/-- Under `R.PosDef`, `A.IsHurwitzDetectable C`, and `(A - B * K₀).IsHurwitzStable`, the
Kleinman iterates `kleinmanIter A B (Cᵀ * C) R K₀` converge entrywise to
`kleinmanLim A B (Cᵀ * C) R K₀`. -/
theorem tendsto_kleinmanIter [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef) (hDet : A.IsHurwitzDetectable C)
    (hK₀ : (A - B * K₀).IsHurwitzStable) :
    Tendsto (kleinmanIter A B (Cᵀ * C) R K₀) atTop
      (𝓝 (kleinmanLim A B (Cᵀ * C) R K₀)) := by
  obtain ⟨P_inf, -, hlim⟩ := exists_tendsto_of_posSemidef_antitone
    (posSemidef_kleinmanIter A B (Cᵀ * C) R K₀)
    (posSemidef_kleinmanIter_sub_succ hR hDet hK₀)
  rwa [kleinmanLim_def, hlim.limUnder_eq]

/-- The Kleinman limit `kleinmanLim A B (Cᵀ * C) R K₀` is positive semidefinite under
`R.PosDef`, `A.IsHurwitzDetectable C`, and `(A - B * K₀).IsHurwitzStable`. -/
theorem posSemidef_kleinmanLim [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) :
    (kleinmanLim A B (Cᵀ * C) R K₀).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto (tendsto_kleinmanIter hR hDet hK₀)
    (Eventually.of_forall (posSemidef_kleinmanIter A B (Cᵀ * C) R K₀))

/-- **Kleinman convergence to the stabilizing CARE solution**: under `R.PosDef`,
`A.IsHurwitzDetectable C`, and `(A - B * K₀).IsHurwitzStable`, the Kleinman limit
`kleinmanLim A B (Cᵀ * C) R K₀` satisfies `IsStabilizingCARE A B R (Cᵀ * C)`. -/
theorem isStabilizingCARE_kleinmanLim [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ} (hR : R.PosDef)
    (hDet : A.IsHurwitzDetectable C) (hK₀ : (A - B * K₀).IsHurwitzStable) :
    IsStabilizingCARE A B R (Cᵀ * C) (kleinmanLim A B (Cᵀ * C) R K₀) := by
  set Pstar := kleinmanLim A B (Cᵀ * C) R K₀
  set Kstar := careGain B R Pstar
  have hKstar : Kstar = R⁻¹ * Bᵀ * Pstar := careGain_def B R Pstar
  have hPstar_psd : Pstar.PosSemidef := posSemidef_kleinmanLim hR hDet hK₀
  have hPstar_symm : Pstar.IsSymm := hPstar_psd.isHermitian.isSymm
  have hlimP : Tendsto (kleinmanIter A B (Cᵀ * C) R K₀) atTop (𝓝 Pstar) :=
    tendsto_kleinmanIter hR hDet hK₀
  have hlimP1 : Tendsto (fun k ↦ kleinmanIter A B (Cᵀ * C) R K₀ (k + 1)) atTop (𝓝 Pstar) :=
    hlimP.comp (tendsto_add_atTop_nat 1)
  have hlimK1 :
      Tendsto (fun k ↦ kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1)) atTop (𝓝 Kstar) := by
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ R⁻¹ * Bᵀ * M) :=
      continuous_const.matrix_mul continuous_id
    rw [hKstar]
    simpa only [Function.comp_def, kleinmanGainIter_succ, careGain_def] using
      (hcont.tendsto Pstar).comp hlimP
  have hLHS_lim :
      Tendsto (fun k ↦
          (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1))ᵀ *
            kleinmanIter A B (Cᵀ * C) R K₀ (k + 1) +
            kleinmanIter A B (Cᵀ * C) R K₀ (k + 1) *
              (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1)))
        atTop (𝓝 ((A - B * Kstar)ᵀ * Pstar + Pstar * (A - B * Kstar))) := by
    have hcont :
        Continuous fun p : Matrix m n ℝ × Matrix n n ℝ ↦
          (A - B * p.1)ᵀ * p.2 + p.2 * (A - B * p.1) :=
      (((continuous_const.sub (continuous_const.matrix_mul
        continuous_fst)).matrix_transpose).matrix_mul continuous_snd).add
        (continuous_snd.matrix_mul
          (continuous_const.sub (continuous_const.matrix_mul continuous_fst)))
    simpa only [Function.comp_def] using (hcont.tendsto (Kstar, Pstar)).comp
      (hlimK1.prodMk_nhds hlimP1)
  have hRHS_lim :
      Tendsto (fun k ↦
          -(Cᵀ * C + (kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1))ᵀ * R *
            kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1)))
        atTop (𝓝 (-(Cᵀ * C + Kstarᵀ * R * Kstar))) := by
    have hcont : Continuous fun K : Matrix m n ℝ ↦ -(Cᵀ * C + Kᵀ * R * K) :=
      (continuous_const.add ((continuous_id.matrix_transpose.matrix_mul
        continuous_const).matrix_mul continuous_id)).neg
    simpa only [Function.comp_def] using (hcont.tendsto Kstar).comp hlimK1
  have hLyap_eq_fun :
      (fun k ↦
        (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1))ᵀ *
          kleinmanIter A B (Cᵀ * C) R K₀ (k + 1) +
          kleinmanIter A B (Cᵀ * C) R K₀ (k + 1) *
            (A - B * kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1))) =
      fun k ↦
        -(Cᵀ * C + (kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1))ᵀ * R *
          kleinmanGainIter A B (Cᵀ * C) R K₀ (k + 1)) :=
    funext fun k ↦ kleinmanIter_lyapunov_eq hR hDet hK₀ (k + 1)
  rw [hLyap_eq_fun] at hLHS_lim
  have hLyap_star :
      (A - B * Kstar)ᵀ * Pstar + Pstar * (A - B * Kstar) = -(Cᵀ * C + Kstarᵀ * R * Kstar) :=
    tendsto_nhds_unique hLHS_lim hRHS_lim
  have hres : careResidual A B R⁻¹ (Cᵀ * C) Pstar = 0 := by
    rw [careResidual_eq_lyapunov_add_gain A B (Cᵀ * C) hR hPstar_symm]
    change (A - B * Kstar)ᵀ * Pstar + Pstar * (A - B * Kstar) +
      (Cᵀ * C + Kstarᵀ * R * Kstar) = 0
    rw [hLyap_star, neg_add_cancel]
  have hstab : (careClosedLoop A B R Pstar).IsHurwitzStable := by
    rw [careClosedLoop_def]
    refine isHurwitzStable_careClosedLoop_of_lyapunov hR hDet hPstar_psd PosSemidef.zero ?_
    simpa only [add_zero] using hLyap_star
  rw [isStabilizingCARE_iff]
  exact ⟨⟨hPstar_symm, hres⟩, hstab⟩

end KleinmanConvergence

/-! ### 4. Main CARE Existence, Uniqueness, and Positive Definiteness -/

section MainExistenceUniqueness

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Existence and uniqueness of the stabilizing CARE solution (factored cost `Q = Cᵀ * C`)**:
if `R.PosDef`, `(A, B)` is Hurwitz stabilizable, and `(A, C)` is Hurwitz detectable, then there
exists a unique `P : Matrix n n ℝ` satisfying `IsStabilizingCARE A B R (Cᵀ * C) P`. -/
theorem existsUnique_isStabilizingCARE_of_factored [Fintype p] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ} (hR : R.PosDef)
    (hStab : A.IsHurwitzStabilizable B) (hDet : A.IsHurwitzDetectable C) :
    ∃! P : Matrix n n ℝ, IsStabilizingCARE A B R (Cᵀ * C) P := by
  obtain ⟨K₀, hK₀⟩ := isHurwitzStabilizable_iff.mp hStab
  exact ⟨kleinmanLim A B (Cᵀ * C) R K₀, isStabilizingCARE_kleinmanLim hR hDet hK₀,
    fun _ hP ↦ eq_of_isStabilizingCARE hR.isHermitian.isSymm hP
      (isStabilizingCARE_kleinmanLim hR hDet hK₀)⟩

/-- **Existence and uniqueness of the stabilizing CARE solution (general PSD `Q`)**: if
`Q.PosSemidef`, `R.PosDef`, `(A, B)` is Hurwitz stabilizable, and `(A, cfc Real.sqrt Q)` is Hurwitz
detectable, then there exists a unique `P : Matrix n n ℝ` satisfying `IsStabilizingCARE A B R Q P`.
-/
theorem existsUnique_isStabilizingCARE {A Q : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hStab : A.IsHurwitzStabilizable B)
    (hDet : A.IsHurwitzDetectable (cfc Real.sqrt Q)) :
    ∃! P : Matrix n n ℝ, IsStabilizingCARE A B R Q P := by
  have hfac : (cfc Real.sqrt Q)ᵀ * cfc Real.sqrt Q = Q := hQ.transpose_cfc_sqrt_mul_cfc_sqrt
  simpa only [hfac] using existsUnique_isStabilizingCARE_of_factored hR hStab hDet

/-- **Positive definiteness of stabilizing CARE solutions when `Q.PosDef`**: if `Q.PosDef` and
`R.PosDef`, then any stabilizing CARE solution `P` of `(A, B, R, Q)` is strictly positive definite.
-/
theorem posDef_of_isStabilizingCARE_of_posDef {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : IsStabilizingCARE A B R Q P) : P.PosDef := by
  obtain ⟨⟨hPsymm, hres⟩, hcl⟩ := isStabilizingCARE_iff.mp hP
  rw [careClosedLoop_def] at hcl
  set K := careGain B R P
  have hLyap : (A - B * K)ᵀ * P + P * (A - B * K) = -(Q + Kᵀ * R * K) := by
    have hres' := careResidual_eq_lyapunov_add_gain A B Q hR hPsymm
    change careResidual A B R⁻¹ Q P =
      (A - B * K)ᵀ * P + P * (A - B * K) + (Q + Kᵀ * R * K) at hres'
    rw [hres] at hres'
    exact eq_neg_of_add_eq_zero_left hres'.symm
  have hP_eq : P = kleinmanLyapunov A B Q R K :=
    eq_kleinmanLyapunov_of_lyapunov_eq hcl hQ.posSemidef hR.posSemidef hLyap
  have hP_psd : P.PosSemidef := by
    rw [hP_eq]
    exact posSemidef_kleinmanLyapunov A B Q R K
  have hRHS_pos : (Q + Kᵀ * R * K).PosDef :=
    hQ.add_posSemidef (posSemidef_transpose_mul_mul K hR.posSemidef)
  refine PosDef.of_dotProduct_mulVec_pos hP_psd.isHermitian fun v hv ↦ ?_
  have hv_nn : 0 ≤ star v ⬝ᵥ (P *ᵥ v) := hP_psd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hv_nn fun hv0 ↦ hv ?_
  have hPv : P *ᵥ v = 0 := hP_psd.dotProduct_mulVec_zero_iff.mp hv0.symm
  have hvP : v ᵥ* P = 0 := by
    rw [← Matrix.mulVec_transpose, hPsymm.eq, hPv]
  have hLyap_quad : v ⬝ᵥ (((A - B * K)ᵀ * P + P * (A - B * K)) *ᵥ v) = 0 := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec v (A - B * K)ᵀ (P *ᵥ v), hPv, dotProduct_zero,
      Matrix.dotProduct_mulVec v P ((A - B * K) *ᵥ v), hvP, zero_dotProduct, add_zero]
  rw [hLyap, Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero] at hLyap_quad
  by_contra hv_ne
  have hpos : 0 < v ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ v) := by
    simpa [star_trivial] using hRHS_pos.dotProduct_mulVec_pos hv_ne
  exact hpos.ne' hLyap_quad

/-- **Positive-definite CARE existence and uniqueness corollary**: if `Q.PosDef`, `R.PosDef`, and
`(A, B)` is Hurwitz stabilizable, then there exists a unique stabilizing CARE solution for
`(A, B, R, Q)`, and every stabilizing CARE solution is strictly positive definite. -/
theorem existsUnique_isStabilizingCARE_and_posDef_of_posDef {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hStab : A.IsHurwitzStabilizable B) :
    (∃! P : Matrix n n ℝ, IsStabilizingCARE A B R Q P) ∧
      ∀ P : Matrix n n ℝ, IsStabilizingCARE A B R Q P → P.PosDef := by
  let S_Q := cfc Real.sqrt Q
  have hSQ_sq : S_Q * S_Q = Q := cfc_sqrt_mul_cfc_sqrt_aux hQ.posSemidef
  have hSQ_det : S_Q.det ≠ 0 := fun h0 ↦ by
    have hpos : 0 < Q.det := hQ.det_pos
    rw [← hSQ_sq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hSQ_unit : IsUnit S_Q :=
    (Matrix.isUnit_iff_isUnit_det S_Q).mpr (isUnit_iff_ne_zero.mpr hSQ_det)
  exact ⟨existsUnique_isStabilizingCARE hQ.posSemidef hR hStab
      (isHurwitzDetectable_of_isUnit_right A hSQ_unit),
    fun _ hP ↦ posDef_of_isStabilizingCARE_of_posDef hQ hR hP⟩

end MainExistenceUniqueness

/-! ### 5. Nontrivial `Fin 2` Existence and Sharpness Witnesses -/

section FinTwoWitnesses

/-- Unstable open-loop diagonal matrix `diag(1, -1)` on `Fin 2`. -/
def kleinmanWitnessAFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

/-- Definitional unfolding of `Matrix.kleinmanWitnessAFinTwo`. -/
theorem kleinmanWitnessAFinTwo_def :
    kleinmanWitnessAFinTwo = Matrix.diagonal ![1, -1] := rfl

/-- Entrywise evaluation of `Matrix.kleinmanWitnessAFinTwo`. -/
@[simp, grind =]
lemma kleinmanWitnessAFinTwo_apply (i j : Fin 2) :
    kleinmanWitnessAFinTwo i j = Matrix.diagonal ![1, -1] i j := rfl

/-- Rank-1 control input matrix `[[1], [0]]` on `Fin 2 × Fin 1`. -/
def kleinmanWitnessBFinTwo : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 1, 0 => 0

/-- Definitional unfolding of `Matrix.kleinmanWitnessBFinTwo`. -/
theorem kleinmanWitnessBFinTwo_def :
    kleinmanWitnessBFinTwo = Matrix.of fun | 0, 0 => 1 | 1, 0 => 0 := rfl

/-- Entrywise evaluation of `Matrix.kleinmanWitnessBFinTwo`. -/
@[simp, grind =]
lemma kleinmanWitnessBFinTwo_apply (i : Fin 2) (j : Fin 1) :
    kleinmanWitnessBFinTwo i j = (Matrix.of fun | 0, 0 => 1 | 1, 0 => 0) i j := rfl

/-- `kleinmanWitnessAFinTwo` is not Hurwitz stable. -/
theorem not_isHurwitzStable_kleinmanWitnessAFinTwo :
    ¬ kleinmanWitnessAFinTwo.IsHurwitzStable := by
  rw [kleinmanWitnessAFinTwo_def, isHurwitzStable_diagonal_iff]
  intro h
  have h0 : (1 : ℝ) < 0 := by simpa using h 0
  linarith

/-- `(kleinmanWitnessAFinTwo, kleinmanWitnessBFinTwo)` is Hurwitz stabilizable via
`K₀ = [[2, 0]]`. -/
theorem isHurwitzStabilizable_kleinmanWitness_fin_two :
    kleinmanWitnessAFinTwo.IsHurwitzStabilizable kleinmanWitnessBFinTwo := by
  let K₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 2 | 0, 1 => 0
  refine ⟨K₀, ?_⟩
  have hcl :
      kleinmanWitnessAFinTwo - kleinmanWitnessBFinTwo * K₀ = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K₀, kleinmanWitnessAFinTwo_def, kleinmanWitnessBFinTwo_def, Matrix.mul_apply]
    norm_num
  rw [hcl]
  exact isHurwitzStable_neg_one

/-- **Positive unstable rank-1 `Fin 2` witness**: `(kleinmanWitnessAFinTwo, kleinmanWitnessBFinTwo,
1, 1)` admits a unique stabilizing CARE solution. -/
theorem existsUnique_isStabilizingCARE_kleinmanWitness_fin_two :
    ∃! P : Matrix (Fin 2) (Fin 2) ℝ,
      IsStabilizingCARE kleinmanWitnessAFinTwo kleinmanWitnessBFinTwo 1 1 P :=
  (existsUnique_isStabilizingCARE_and_posDef_of_posDef PosDef.one PosDef.one
    isHurwitzStabilizable_kleinmanWitness_fin_two).1

/-- **Detectability failure sharpness witness**: `(1, 0)` on `Fin 2` is not Hurwitz detectable. -/
theorem not_isHurwitzDetectable_one_zero_fin_two :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzDetectable (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isHurwitzDetectable_iff_exists_sub]
  rintro ⟨L, hL⟩
  rw [Matrix.mul_zero, sub_zero] at hL
  exact not_isHurwitzStable_one hL

/-- **Detectability failure non-uniqueness witness**: for `A = 1, B = 1, R = 1, Q = 0` on `Fin 2`,
both `0` and `(2 : ℝ) • 1` are positive semidefinite `IsContinuousARE` solutions, so uniqueness of
PSD `IsContinuousARE` solutions fails. -/
theorem exists_two_posSemidef_isContinuousARE_zero_fin_two :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 ∧
      IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
        ((2 : ℝ) • 1) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (2 : ℝ) • 1 ∧
      ¬ ∃! P : Matrix (Fin 2) (Fin 2) ℝ,
        P.PosSemidef ∧
          IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 P := by
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h 0 0)⟩⟩
  have hP2_psd : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    (PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef
  have hcare0 : IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 0 := by
    refine ⟨isSymm_zero, ?_⟩
    rw [careResidual_def]
    simp
  have hcare2 : IsContinuousARE (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ((2 : ℝ) • 1) := by
    refine ⟨isSymm_one.smul 2, ?_⟩
    rw [careResidual_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hne : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (2 : ℝ) • 1 := fun h ↦ by
    have h00 : (0 : ℝ) = 2 := by simpa using congr_fun₂ h 0 0
    norm_num at h00
  refine ⟨hnt, PosSemidef.zero, hP2_psd, hcare0, hcare2, hne, ?_⟩
  rintro ⟨P, -, huniq⟩
  have h0_eq : (0 : Matrix (Fin 2) (Fin 2) ℝ) = P := huniq 0 ⟨PosSemidef.zero, hcare0⟩
  have h2_eq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = P := huniq ((2 : ℝ) • 1) ⟨hP2_psd, hcare2⟩
  exact hne (h0_eq.trans h2_eq.symm)

/-- **Stabilizability failure sharpness witness**: `(1, 0)` on `Fin 2 × Fin 1` is not Hurwitz
stabilizable. -/
theorem not_isHurwitzStabilizable_one_zero_fin_two :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStabilizable (0 : Matrix (Fin 2) (Fin 1) ℝ) := by
  rw [isHurwitzStabilizable_iff]
  rintro ⟨K, hK⟩
  rw [Matrix.zero_mul, sub_zero] at hK
  exact not_isHurwitzStable_one hK

/-- **Stabilizability failure non-existence witness**: for `A = 1, B = 0, Q = 1, R = 1` on `Fin 2`,
no stabilizing CARE solution exists. -/
theorem not_exists_isStabilizingCARE_zero_input_fin_two :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      IsStabilizingCARE (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 P := by
  rintro ⟨P, hP⟩
  have hstab := (isStabilizingCARE_iff.mp hP).2
  rw [careClosedLoop_def, Matrix.zero_mul, sub_zero] at hstab
  exact not_isHurwitzStable_one hstab

end FinTwoWitnesses

end Matrix
