module

public import PaperLib.Probability.MarkovProcess.ReverseDuality
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Embedded Jump Chains, Stationary Distributions, and Holding-Rate Rescaling

This module develops the embedded discrete-time jump chain
(`PaperLib.ProbabilityTheory.embeddedJumpChain`), canonical continuous-time and jump-chain
stationary probability distributions (`PaperLib.ProbabilityTheory.ctmcStationaryDist` and
`PaperLib.ProbabilityTheory.jumpChainStationaryDist`), Perron–Frobenius stationary existence and
uniqueness for irreducible row-stochastic matrices, the holding-rate rescaling identity and its
logarithmic local–global decomposition, inverse generator reconstruction
(`PaperLib.ProbabilityTheory.ctmcGeneratorOfJumpChain`), and explicit two-state and three-state
separation witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.IsIrreducible.of_pos_iff`,
  `PaperLib.ProbabilityTheory.isIrreducible_iff_of_pos_iff`,
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.nontrivial_of_isIrreducible`,
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.departureRate_pos_of_isIrreducible`,
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.diag_neg_of_isIrreducible`.
* `PaperLib.ProbabilityTheory.ctmcStationaryDist`,
  `PaperLib.ProbabilityTheory.isProbDist_ctmcStationaryDist`,
  `PaperLib.ProbabilityTheory.ctmcStationaryDist_vecMul_eq_zero`,
  `PaperLib.ProbabilityTheory.ctmcStationaryDist_pos`,
  `PaperLib.ProbabilityTheory.eq_ctmcStationaryDist_of_stationary`.
* `PaperLib.ProbabilityTheory.embeddedJumpChain`,
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.isStochasticMatrix_embeddedJumpChain`,
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.isIrreducible_embeddedJumpChain`.
* `PaperLib.ProbabilityTheory.IsIrreducible.exists_pos_isStationaryMeasure_isProbDist`,
  `PaperLib.ProbabilityTheory.IsIrreducible.eq_of_isStationaryMeasure`,
  `PaperLib.ProbabilityTheory.IsIrreducible.existsUnique_isStationaryMeasure_isProbDist`,
  `PaperLib.ProbabilityTheory.IsIrreducible.pos_of_isStationaryMeasure_isProbDist`,
  `PaperLib.ProbabilityTheory.jumpChainStationaryDist`,
  `PaperLib.ProbabilityTheory.isProbDist_jumpChainStationaryDist`,
  `PaperLib.ProbabilityTheory.isStationaryMeasure_jumpChainStationaryDist`,
  `PaperLib.ProbabilityTheory.jumpChainStationaryDist_pos`,
  `PaperLib.ProbabilityTheory.eq_jumpChainStationaryDist_of_stationary`,
  `PaperLib.ProbabilityTheory.jumpChainStationaryDist_eq_const_of_mem_doublyStochastic`.
* `PaperLib.ProbabilityTheory.sum_jumpChainStationaryDist_div_departureRate_pos`,
  `PaperLib.ProbabilityTheory.ctmcStationaryDist_apply_eq_jumpChainStationaryDist_div`,
  `PaperLib.ProbabilityTheory.log_ctmcStationaryDist_eq`.
* `PaperLib.ProbabilityTheory.ctmcGeneratorOfJumpChain`,
  `PaperLib.ProbabilityTheory.ctmcGeneratorOfJumpChain_embeddedJumpChain`,
  `PaperLib.ProbabilityTheory.IsMarkovGenerator.ctmcGeneratorOfJumpChain_embeddedJumpChain`,
  `PaperLib.ProbabilityTheory.isMarkovGenerator_ctmcGeneratorOfJumpChain`,
  `PaperLib.ProbabilityTheory.departureRate_ctmcGeneratorOfJumpChain`,
  `PaperLib.ProbabilityTheory.embeddedJumpChain_ctmcGeneratorOfJumpChain`,
  `PaperLib.ProbabilityTheory.isIrreducible_offDiagPart_ctmcGeneratorOfJumpChain_iff`.
* `PaperLib.ProbabilityTheory.asymFlipGeneratorFinTwo`,
  `PaperLib.ProbabilityTheory.asymmetricGeneratorFinThree`,
  `PaperLib.ProbabilityTheory.not_isIrreducible_offDiagPart_zero_fin_two`,
  `PaperLib.ProbabilityTheory.ctmcStationaryDist_zero_fin_two`, and
`PaperLib.ProbabilityTheory.ctmcStationaryDist_asymFlipGeneratorFinTwo_ne_jumpChainStationaryDist`.
-/

public section

open Finset ProbabilityTheory Matrix
open scoped BigOperators Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Sign-pattern irreducibility transfer and strictly positive departure rates -/

section IrreducibilityAndDeparture

private noncomputable def mapQuiverPath {S : Type*} {A B : Matrix S S ℝ}
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) {i j : S}
    (p : @Quiver.Path S A.toQuiver i j) : @Quiver.Path S B.toQuiver i j := by
  let _ : Quiver S := A.toQuiver
  induction p with
  | nil => exact @Quiver.Path.nil S B.toQuiver i
  | @cons b c q e ih =>
    exact @Quiver.Path.cons S B.toQuiver i b c ih (PLift.up (hpos b c e.down))

private lemma mapQuiverPath_length {S : Type*} {A B : Matrix S S ℝ}
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) {i j : S}
    (p : @Quiver.Path S A.toQuiver i j) :
    (@Quiver.Path.length S B.toQuiver i j (mapQuiverPath hpos p)) =
      @Quiver.Path.length S A.toQuiver i j p := by
  let _ : Quiver S := A.toQuiver
  induction p with
  | nil => rfl
  | @cons b c q e ih =>
    simpa [mapQuiverPath, @Quiver.Path.length_cons S B.toQuiver,
      @Quiver.Path.length_cons S A.toQuiver] using ih

/-- If `A` is irreducible, `B` is entrywise nonnegative, and every strictly positive entry of `A`
is also strictly positive in `B`, then `B` is irreducible. -/
theorem IsIrreducible.of_pos_iff {S : Type*} {A B : Matrix S S ℝ} (hA : A.IsIrreducible)
    (hnn : ∀ i j, 0 ≤ B i j) (hpos : ∀ i j, 0 < A i j → 0 < B i j) : B.IsIrreducible := by
  refine ⟨hnn, fun i j ↦ ?_⟩
  let _ : Quiver S := A.toQuiver
  obtain ⟨p, hp⟩ := hA.connected i j
  let _ : Quiver S := B.toQuiver
  exact ⟨mapQuiverPath hpos p, (mapQuiverPath_length hpos p).symm ▸ hp⟩

/-- Two square real matrices with identical entrywise nonnegativity and strict positivity patterns
are simultaneously irreducible or reducible. -/
theorem isIrreducible_iff_of_pos_iff {S : Type*} {A B : Matrix S S ℝ}
    (hnn : ∀ i j, 0 ≤ A i j ↔ 0 ≤ B i j) (hpos : ∀ i j, 0 < A i j ↔ 0 < B i j) :
    A.IsIrreducible ↔ B.IsIrreducible :=
  ⟨fun hA ↦ IsIrreducible.of_pos_iff hA (fun i j ↦ (hnn i j).mp (hA.nonneg i j))
      fun i j ↦ (hpos i j).mp,
    fun hB ↦ IsIrreducible.of_pos_iff hB (fun i j ↦ (hnn i j).mpr (hB.nonneg i j))
      fun i j ↦ (hpos i j).mpr⟩

private lemma exists_ne_pos_of_isIrreducible_offDiagPart {S : Type*} [DecidableEq S]
    {A : Matrix S S ℝ} (hIrr : A.offDiagPart.IsIrreducible) (i : S) :
    ∃ j : S, j ≠ i ∧ 0 < A i j := by
  let _ : Quiver S := (A.offDiagPart)ᵀ.toQuiver
  obtain ⟨p, hp⟩ := hIrr.transpose.connected i i
  cases p with
  | nil => simp at hp
  | @cons j _ _ e =>
    have hpos : 0 < A.offDiagPart i j := by simpa [Matrix.transpose_apply] using e.down
    have hji : j ≠ i := by
      rintro rfl
      simp at hpos
    exact ⟨j, hji, (offDiagPart_apply_of_ne A hji.symm) ▸ hpos⟩

/-- Any nonempty finite state space carrying a conservative Markov generator whose off-diagonal
rate matrix is irreducible has at least two distinct states (`Nontrivial S`). -/
theorem IsMarkovGenerator.nontrivial_of_isIrreducible {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) : Nontrivial S := by
  obtain ⟨i₀⟩ := ‹Nonempty S›
  obtain ⟨j₀, hj₀, hQpos⟩ := exists_ne_pos_of_isIrreducible_offDiagPart hIrr i₀
  have hdep_pos : 0 < Q.departureRate i₀ := by
    rw [departureRate_def]
    exact Finset.sum_pos' (fun j hj ↦ hQ.offDiag (Finset.ne_of_mem_erase hj).symm)
      ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩, hQpos⟩
  have hdiag_neg : Q i₀ i₀ < 0 := by linarith [hQ.diag_eq_neg_departureRate i₀]
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hrow := hQ.row_sum i₀
  rw [Fintype.sum_subsingleton _ i₀] at hrow
  linarith

/-- For any conservative Markov generator `Q` whose off-diagonal rate matrix is irreducible, every
state `i` has strictly positive departure rate `0 < Q.departureRate i`. -/
theorem IsMarkovGenerator.departureRate_pos_of_isIrreducible {S : Type*} [Fintype S]
    [DecidableEq S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) (i : S) : 0 < Q.departureRate i := by
  have : Nonempty S := ⟨i⟩
  have : Nontrivial S := IsMarkovGenerator.nontrivial_of_isIrreducible hQ hIrr
  obtain ⟨j, hj⟩ := hIrr.exists_pos i
  have hji : j ≠ i := by
    rintro rfl
    simp at hj
  rw [offDiagPart_apply_of_ne Q hji.symm] at hj
  rw [departureRate_def]
  exact Finset.sum_pos' (fun k hk ↦ hQ.offDiag (Finset.ne_of_mem_erase hk).symm)
    ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hj⟩

/-- Every diagonal entry of an irreducible finite-state Markov generator is strictly negative. -/
theorem IsMarkovGenerator.diag_neg_of_isIrreducible {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) (i : S) :
    Q i i < 0 := by
  linarith [hQ.diag_eq_neg_departureRate i,
    IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr i]

end IrreducibilityAndDeparture

/-! ### 2. Canonical continuous-time stationary distribution -/

section CtmcStationaryDist
variable {S : Type*} [Fintype S]

/-- Canonical stationary probability distribution of a matrix `Q : Matrix S S ℝ`: returns the
unique probability distribution `π : S → ℝ` satisfying `π ᵥ* Q = 0` if one exists uniquely, and `0`
otherwise. -/
@[expose] noncomputable def ctmcStationaryDist (Q : Matrix S S ℝ) : S → ℝ :=
  @dite _ (∃! π : S → ℝ, IsProbDist π ∧ π ᵥ* Q = 0) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ctmcStationaryDist`. -/
theorem ctmcStationaryDist_def (Q : Matrix S S ℝ) :
    ctmcStationaryDist Q =
      @dite _ (∃! π : S → ℝ, IsProbDist π ∧ π ᵥ* Q = 0) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- When `Q` does not admit a unique stationary probability distribution, `ctmcStationaryDist Q`
is the zero vector. -/
theorem ctmcStationaryDist_eq_zero_of_not_existsUnique {Q : Matrix S S ℝ}
    (h : ¬∃! π : S → ℝ, IsProbDist π ∧ π ᵥ* Q = 0) : ctmcStationaryDist Q = 0 := by
  rw [ctmcStationaryDist_def, dite_eq_right h]

section Irreducible
variable [DecidableEq S] [Nonempty S]

/-- For an irreducible finite-state Markov generator on a nonempty state space,
`ctmcStationaryDist Q` is a probability distribution. -/
theorem isProbDist_ctmcStationaryDist {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) : IsProbDist (ctmcStationaryDist Q) := by
  have hex := hQ.existsUnique_stationary_isProbDist_of_isIrreducible hIrr
  rw [ctmcStationaryDist_def, dite_eq_left hex]; exact hex.choose_spec.1.1

/-- For an irreducible finite-state Markov generator on a nonempty state space,
`ctmcStationaryDist Q` is stationary (`ctmcStationaryDist Q ᵥ* Q = 0`). -/
theorem ctmcStationaryDist_vecMul_eq_zero {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) : ctmcStationaryDist Q ᵥ* Q = 0 := by
  have hex := hQ.existsUnique_stationary_isProbDist_of_isIrreducible hIrr
  rw [ctmcStationaryDist_def, dite_eq_left hex]; exact hex.choose_spec.1.2

/-- Every coordinate of `ctmcStationaryDist Q` is strictly positive for an irreducible Markov
generator on a nonempty finite state space. -/
theorem ctmcStationaryDist_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) (i : S) : 0 < ctmcStationaryDist Q i :=
  hQ.pos_of_isStationary_isProbDist_of_isIrreducible hIrr
    (isProbDist_ctmcStationaryDist hQ hIrr) (ctmcStationaryDist_vecMul_eq_zero hQ hIrr) i

/-- Any stationary probability distribution `π` of an irreducible Markov generator on a nonempty
finite state space coincides with `ctmcStationaryDist Q`. -/
theorem eq_ctmcStationaryDist_of_stationary {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : π ᵥ* Q = 0) : π = ctmcStationaryDist Q := by
  have hex := hQ.existsUnique_stationary_isProbDist_of_isIrreducible hIrr
  rw [ctmcStationaryDist_def, dite_eq_left hex]; exact hex.choose_spec.2 π ⟨hπ_prob, hπ_stat⟩

end Irreducible
end CtmcStationaryDist

/-! ### 3. Embedded jump chain -/

section EmbeddedJumpChain
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The embedded discrete-time jump chain of `Q : Matrix S S ℝ`, with `(i, j)`-entry
`Q.offDiagPart i j / Q.departureRate i` (hence zero on the diagonal and `Q i j / Q.departureRate i`
off the diagonal). -/
@[expose] noncomputable def embeddedJumpChain (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ Q.offDiagPart i j / Q.departureRate i

/-- Definitional expansion of `PaperLib.ProbabilityTheory.embeddedJumpChain`. -/
theorem embeddedJumpChain_def (Q : Matrix S S ℝ) :
    embeddedJumpChain Q = Matrix.of fun i j ↦ Q.offDiagPart i j / Q.departureRate i := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.embeddedJumpChain`. -/
@[simp, grind =] theorem embeddedJumpChain_apply (Q : Matrix S S ℝ) (i j : S) :
    embeddedJumpChain Q i j = Q.offDiagPart i j / Q.departureRate i := rfl

/-- Every diagonal entry of `embeddedJumpChain Q` vanishes. -/
@[grind =] theorem embeddedJumpChain_diag (Q : Matrix S S ℝ) (i : S) :
    embeddedJumpChain Q i i = 0 := by simp

/-- Off-diagonal entry of `embeddedJumpChain Q`: `Q i j / Q.departureRate i` for `i ≠ j`. -/
theorem embeddedJumpChain_of_ne (Q : Matrix S S ℝ) {i j : S} (hij : i ≠ j) :
    embeddedJumpChain Q i j = Q i j / Q.departureRate i := by simp [hij]

/-- The embedded jump chain of the zero matrix is the zero matrix. -/
@[simp, grind =] theorem embeddedJumpChain_zero : embeddedJumpChain (0 : Matrix S S ℝ) = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- For any conservative Markov generator `Q` whose off-diagonal rate matrix is irreducible, the
embedded jump chain `embeddedJumpChain Q` is row-stochastic. -/
theorem IsMarkovGenerator.isStochasticMatrix_embeddedJumpChain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) :
    IsStochasticMatrix (embeddedJumpChain Q) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ div_nonneg (hIrr.nonneg i j)
    (IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr i).le, fun i ↦ ?_⟩
  have hq : 0 < Q.departureRate i := IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr i
  calc
    ∑ j : S, embeddedJumpChain Q i j
        = (∑ j : S, Q.offDiagPart i j) / Q.departureRate i := by
            simp only [embeddedJumpChain_apply, ← Finset.sum_div]
    _ = Q.departureRate i / Q.departureRate i := by
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), offDiagPart_apply_diag, zero_add,
            departureRate_def]
          exact Finset.sum_congr rfl fun j hj ↦
            offDiagPart_apply_of_ne Q (Finset.ne_of_mem_erase hj).symm
    _ = 1 := div_self hq.ne'

/-- For any conservative Markov generator `Q` whose off-diagonal rate matrix is irreducible, the
embedded jump chain `embeddedJumpChain Q` is itself irreducible. -/
theorem IsMarkovGenerator.isIrreducible_embeddedJumpChain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) :
    (embeddedJumpChain Q).IsIrreducible := by
  refine (isIrreducible_iff_of_pos_iff (A := Q.offDiagPart) (B := embeddedJumpChain Q)
    (fun i j ↦ ?_) (fun i j ↦ ?_)).mp hIrr
  · have hq : 0 < Q.departureRate i :=
      IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr i
    rw [embeddedJumpChain_apply]
    exact ⟨fun h ↦ div_nonneg h hq.le,
      fun h ↦ nonneg_of_mul_nonneg_left
        (by simpa [div_mul_cancel₀ _ hq.ne'] using mul_nonneg h hq.le)
        (by norm_num : (0 : ℝ) < 1)⟩
  · rw [embeddedJumpChain_apply]
    exact (div_pos_iff_of_pos_right
      (IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr i)).symm

end EmbeddedJumpChain

/-! ### 4. Perron–Frobenius stationary distribution of irreducible stochastic matrices -/

section JumpChainStationaryDist

section IrreducibleStochastic

variable {S : Type*} [Fintype S]

/-- Every irreducible row-stochastic matrix on a nonempty finite state space admits a strictly
positive stationary probability distribution. -/
theorem IsIrreducible.exists_pos_isStationaryMeasure_isProbDist [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃ ψ : S → ℝ, IsProbDist ψ ∧ (∀ i, 0 < ψ i) ∧ IsStationaryMeasure P ψ := by
  obtain ⟨r, -, v, hv_pos, hv⟩ := hIrr.transpose.exists_mulVec_eq_smul
  have hv_vec : v ᵥ* P = r • v := by simpa [Matrix.mulVec_transpose] using hv
  have hsum_pos : 0 < ∑ i : S, v i := Finset.sum_pos (fun i _ ↦ hv_pos i) Finset.univ_nonempty
  have hr_eq : r = 1 := by
    have hsum1 : ∑ j : S, (v ᵥ* P) j = ∑ i : S, v i := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      calc
        ∑ i : S, ∑ j : S, v i * P i j = ∑ i : S, v i * ∑ j : S, P i j :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i : S, v i := by simp [hP.row_sum]
    have hsum2 : ∑ j : S, (v ᵥ* P) j = r * ∑ i : S, v i := by
      rw [hv_vec]
      simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_right_cancel₀ hsum_pos.ne' (by rw [← hsum2, hsum1, one_mul])
  let c : ℝ := (∑ i : S, v i)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hsum_pos
  let ψ : S → ℝ := c • v
  have hψ_pos (i : S) : 0 < ψ i := mul_pos hc_pos (hv_pos i)
  have hψ_prob : IsProbDist ψ := isProbDist_iff.mpr
    ⟨fun i ↦ (hψ_pos i).le, by
      simp [ψ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, c, inv_mul_cancel₀ hsum_pos.ne']⟩
  refine ⟨ψ, hψ_prob, hψ_pos, (isStationaryMeasure_iff P ψ).mpr ?_⟩
  dsimp only [ψ]
  rw [Matrix.smul_vecMul, hv_vec, hr_eq, one_smul]

/-- Any two unit-sum stationary vectors of an irreducible row-stochastic matrix coincide. -/
theorem IsIrreducible.eq_of_isStationaryMeasure {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {ψ₁ ψ₂ : S → ℝ} (hψ₁ : IsStationaryMeasure P ψ₁)
    (hψ₂ : IsStationaryMeasure P ψ₂) (hs₁ : ∑ i : S, ψ₁ i = 1) (hs₂ : ∑ i : S, ψ₂ i = 1) :
    ψ₁ = ψ₂ := by
  by_cases hE : IsEmpty S
  · exact funext isEmptyElim
  have : Nonempty S := not_isEmpty_iff.mp hE
  obtain ⟨ψ₀, hψ₀_prob, hψ₀_pos, hψ₀_stat⟩ :=
    IsIrreducible.exists_pos_isStationaryMeasure_isProbDist hP hIrr
  have hmul₀ : Pᵀ *ᵥ ψ₀ = (1 : ℝ) • ψ₀ := by
    rw [one_smul, Matrix.mulVec_transpose]
    exact (isStationaryMeasure_iff P ψ₀).mp hψ₀_stat
  have hscale {ψ : S → ℝ} (hψ : IsStationaryMeasure P ψ) (hs : ∑ i : S, ψ i = 1) : ψ = ψ₀ := by
    have hmul : Pᵀ *ᵥ ψ = (1 : ℝ) • ψ := by
      rw [one_smul, Matrix.mulVec_transpose]
      exact (isStationaryMeasure_iff P ψ).mp hψ
    obtain ⟨c, hc⟩ := hIrr.transpose.exists_eq_smul_of_mulVec_eq_smul hψ₀_pos hmul₀ hmul
    have hc1 : c = 1 := by
      have hsum : ∑ i : S, ψ i = c * ∑ i : S, ψ₀ i := by
        simp [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hs, hψ₀_prob.sum_eq_one, mul_one] at hsum
      exact hsum.symm
    rw [hc, hc1, one_smul]
  exact (hscale hψ₁ hs₁).trans (hscale hψ₂ hs₂).symm

/-- Existence and uniqueness of the stationary probability distribution for an irreducible
row-stochastic matrix on a nonempty finite state space. -/
theorem IsIrreducible.existsUnique_isStationaryMeasure_isProbDist [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    ∃! ψ : S → ℝ, IsProbDist ψ ∧ IsStationaryMeasure P ψ := by
  obtain ⟨ψ, hψ_prob, -, hψ_stat⟩ :=
    IsIrreducible.exists_pos_isStationaryMeasure_isProbDist hP hIrr
  exact ⟨ψ, ⟨hψ_prob, hψ_stat⟩, fun ψ' ⟨hψ'_prob, hψ'_stat⟩ ↦
    IsIrreducible.eq_of_isStationaryMeasure hP hIrr hψ'_stat hψ_stat hψ'_prob.sum_eq_one
      hψ_prob.sum_eq_one⟩

/-- Any stationary probability distribution of an irreducible row-stochastic matrix on a nonempty
finite state space is strictly positive at every state. -/
theorem IsIrreducible.pos_of_isStationaryMeasure_isProbDist [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {ψ : S → ℝ} (hψ_prob : IsProbDist ψ)
    (hψ_stat : IsStationaryMeasure P ψ) (i : S) : 0 < ψ i := by
  obtain ⟨ψ₀, hψ₀_prob, hψ₀_pos, hψ₀_stat⟩ :=
    IsIrreducible.exists_pos_isStationaryMeasure_isProbDist hP hIrr
  rw [IsIrreducible.eq_of_isStationaryMeasure hP hIrr hψ_stat hψ₀_stat hψ_prob.sum_eq_one
    hψ₀_prob.sum_eq_one]
  exact hψ₀_pos i

end IrreducibleStochastic

section Selector
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Canonical stationary probability distribution of the embedded jump chain `embeddedJumpChain Q`:
returns the unique probability distribution `ψ : S → ℝ` satisfying
`IsStationaryMeasure (embeddedJumpChain Q) ψ` if one exists uniquely, and `0` otherwise. -/
@[expose] noncomputable def jumpChainStationaryDist (Q : Matrix S S ℝ) : S → ℝ :=
  @dite _ (∃! ψ : S → ℝ, IsProbDist ψ ∧ IsStationaryMeasure (embeddedJumpChain Q) ψ)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.jumpChainStationaryDist`. -/
theorem jumpChainStationaryDist_def (Q : Matrix S S ℝ) :
    jumpChainStationaryDist Q =
      @dite _ (∃! ψ : S → ℝ, IsProbDist ψ ∧ IsStationaryMeasure (embeddedJumpChain Q) ψ)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- When `embeddedJumpChain Q` does not admit a unique stationary probability distribution,
`jumpChainStationaryDist Q` equals `0`. -/
theorem jumpChainStationaryDist_eq_zero_of_not_existsUnique {Q : Matrix S S ℝ}
    (h : ¬∃! ψ : S → ℝ, IsProbDist ψ ∧ IsStationaryMeasure (embeddedJumpChain Q) ψ) :
    jumpChainStationaryDist Q = 0 := by
  rw [jumpChainStationaryDist_def, dite_eq_right h]

section Irreducible
variable [Nonempty S]

/-- For an irreducible finite-state Markov generator on a nonempty state space,
`jumpChainStationaryDist Q` is a probability distribution. -/
theorem isProbDist_jumpChainStationaryDist {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) : IsProbDist (jumpChainStationaryDist Q) := by
  have hex := IsIrreducible.existsUnique_isStationaryMeasure_isProbDist
    (IsMarkovGenerator.isStochasticMatrix_embeddedJumpChain hQ hIrr)
    (IsMarkovGenerator.isIrreducible_embeddedJumpChain hQ hIrr)
  rw [jumpChainStationaryDist_def, dite_eq_left hex]; exact hex.choose_spec.1.1

/-- For an irreducible finite-state Markov generator on a nonempty state space,
`jumpChainStationaryDist Q` is a stationary measure for `embeddedJumpChain Q`. -/
theorem isStationaryMeasure_jumpChainStationaryDist {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) :
    IsStationaryMeasure (embeddedJumpChain Q) (jumpChainStationaryDist Q) := by
  have hex := IsIrreducible.existsUnique_isStationaryMeasure_isProbDist
    (IsMarkovGenerator.isStochasticMatrix_embeddedJumpChain hQ hIrr)
    (IsMarkovGenerator.isIrreducible_embeddedJumpChain hQ hIrr)
  rw [jumpChainStationaryDist_def, dite_eq_left hex]; exact hex.choose_spec.1.2

/-- Every coordinate of `jumpChainStationaryDist Q` is strictly positive for an irreducible Markov
generator on a nonempty finite state space. -/
theorem jumpChainStationaryDist_pos {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) (i : S) : 0 < jumpChainStationaryDist Q i :=
  IsIrreducible.pos_of_isStationaryMeasure_isProbDist
    (IsMarkovGenerator.isStochasticMatrix_embeddedJumpChain hQ hIrr)
    (IsMarkovGenerator.isIrreducible_embeddedJumpChain hQ hIrr)
    (isProbDist_jumpChainStationaryDist hQ hIrr)
    (isStationaryMeasure_jumpChainStationaryDist hQ hIrr) i

/-- Any stationary probability distribution `ψ` of `embeddedJumpChain Q` for an irreducible Markov
generator on a nonempty finite state space coincides with `jumpChainStationaryDist Q`. -/
theorem eq_jumpChainStationaryDist_of_stationary {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) {ψ : S → ℝ} (hψ_prob : IsProbDist ψ)
    (hψ_stat : IsStationaryMeasure (embeddedJumpChain Q) ψ) : ψ = jumpChainStationaryDist Q := by
  have hex := IsIrreducible.existsUnique_isStationaryMeasure_isProbDist
    (IsMarkovGenerator.isStochasticMatrix_embeddedJumpChain hQ hIrr)
    (IsMarkovGenerator.isIrreducible_embeddedJumpChain hQ hIrr)
  rw [jumpChainStationaryDist_def, dite_eq_left hex]; exact hex.choose_spec.2 ψ ⟨hψ_prob, hψ_stat⟩

/-- Whenever the embedded jump chain of an irreducible finite-state Markov generator on a nonempty
state space `S` is doubly stochastic, `jumpChainStationaryDist Q` is the uniform distribution
`i ↦ (Fintype.card S : ℝ)⁻¹`. -/
theorem jumpChainStationaryDist_eq_const_of_mem_doublyStochastic {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible)
    (hDS : embeddedJumpChain Q ∈ doublyStochastic ℝ S) (i : S) :
    jumpChainStationaryDist Q i = (Fintype.card S : ℝ)⁻¹ := by
  let u : S → ℝ := (Fintype.card S : ℝ)⁻¹ • (1 : S → ℝ)
  have hu_prob : IsProbDist u := isProbDist_iff.mpr ⟨fun _ ↦ by simp [u], by simp [u]⟩
  have hu_stat : IsStationaryMeasure (embeddedJumpChain Q) u := by
    rw [isStationaryMeasure_iff]; dsimp only [u]
    rw [Matrix.smul_vecMul, one_vecMul_of_mem_doublyStochastic hDS]
  simpa [u] using (congr_fun (eq_jumpChainStationaryDist_of_stationary hQ hIrr hu_prob hu_stat)
    i).symm

end Irreducible
end Selector
end JumpChainStationaryDist

/-! ### 5. Holding-rate rescaling theorem and logarithmic decomposition -/

section HoldingRateRescaling

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- For an irreducible finite-state Markov generator on a nonempty state space, the holding-time
partition sum `∑ k : S, jumpChainStationaryDist Q k / Q.departureRate k` is strictly positive. -/
theorem sum_jumpChainStationaryDist_div_departureRate_pos {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) :
    0 < ∑ k : S, jumpChainStationaryDist Q k / Q.departureRate k :=
  Finset.sum_pos
    (fun k _ ↦ div_pos (jumpChainStationaryDist_pos hQ hIrr k)
      (IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr k))
    Finset.univ_nonempty

/-- **Holding-rate rescaling formula**: for an irreducible finite-state Markov generator `Q` on a
nonempty state space, `ctmcStationaryDist Q` equals `jumpChainStationaryDist Q / Q.departureRate`
normalized by its total sum. -/
theorem ctmcStationaryDist_apply_eq_jumpChainStationaryDist_div {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) (i : S) :
    ctmcStationaryDist Q i =
      (jumpChainStationaryDist Q i / Q.departureRate i) /
        ∑ k : S, (jumpChainStationaryDist Q k / Q.departureRate k) := by
  set ψ : S → ℝ := jumpChainStationaryDist Q
  set q : S → ℝ := Q.departureRate
  set Z : ℝ := ∑ k : S, ψ k / q k
  have hZ : 0 < Z := sum_jumpChainStationaryDist_div_departureRate_pos hQ hIrr
  let ν : S → ℝ := fun x ↦ (ψ x / q x) / Z
  have hν_prob : IsProbDist ν := isProbDist_iff.mpr
    ⟨fun x ↦ div_nonneg (div_nonneg (jumpChainStationaryDist_pos hQ hIrr x).le
      (IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr x).le) hZ.le,
      by simp only [ν, ← Finset.sum_div]; exact div_self hZ.ne'⟩
  have hψ_stat : ψ ᵥ* embeddedJumpChain Q = ψ :=
    (isStationaryMeasure_iff (embeddedJumpChain Q) ψ).mp
      (isStationaryMeasure_jumpChainStationaryDist hQ hIrr)
  have hw_stat : (fun x ↦ ψ x / q x) ᵥ* Q = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hqj : q j ≠ 0 := (IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr j).ne'
    have hdiag : (ψ j / q j) * Q j j = -ψ j := by
      rw [hQ.diag_eq_neg_departureRate j]
      change (ψ j / q j) * -q j = -ψ j
      field_simp [hqj]
    have hoff : ∑ x ∈ Finset.univ.erase j, (ψ x / q x) * Q x j = ψ j := by
      calc
        ∑ x ∈ Finset.univ.erase j, (ψ x / q x) * Q x j
            = ∑ x ∈ Finset.univ.erase j, ψ x * embeddedJumpChain Q x j := by
                refine Finset.sum_congr rfl fun x hx ↦ ?_
                rw [embeddedJumpChain_of_ne Q (Finset.ne_of_mem_erase hx)]
                change (ψ x / q x) * Q x j = ψ x * (Q x j / q x)
                ring
        _ = ψ j * embeddedJumpChain Q j j +
              ∑ x ∈ Finset.univ.erase j, ψ x * embeddedJumpChain Q x j := by
              rw [embeddedJumpChain_diag, mul_zero, zero_add]
        _ = (ψ ᵥ* embeddedJumpChain Q) j := by
              rw [Finset.add_sum_erase univ (fun x : S ↦ ψ x * embeddedJumpChain Q x j)
                (Finset.mem_univ j)]
              rfl
        _ = ψ j := congr_fun hψ_stat j
    linarith
  have hν_stat : ν ᵥ* Q = 0 := by
    have hsmul : ν = Z⁻¹ • fun x ↦ ψ x / q x := by ext x; simp [ν, div_eq_mul_inv, mul_comm]
    rw [hsmul, Matrix.smul_vecMul, hw_stat, smul_zero]
  exact (congr_fun (eq_ctmcStationaryDist_of_stationary hQ hIrr hν_prob hν_stat) i).symm

/-- **Logarithmic local–global decomposition** of the stationary distribution of an irreducible
finite-state Markov generator on a nonempty state space:
`log π_i = -log q_i + log ψ_i - log (∑ k, ψ_k / q_k)`. -/
theorem log_ctmcStationaryDist_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hIrr : Q.offDiagPart.IsIrreducible) (i : S) :
    Real.log (ctmcStationaryDist Q i) =
      -Real.log (Q.departureRate i) + Real.log (jumpChainStationaryDist Q i) -
        Real.log (∑ k : S, jumpChainStationaryDist Q k / Q.departureRate k) := by
  have hψ : 0 < jumpChainStationaryDist Q i := jumpChainStationaryDist_pos hQ hIrr i
  have hq : 0 < Q.departureRate i := IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr i
  have hZ : 0 < ∑ k : S, jumpChainStationaryDist Q k / Q.departureRate k :=
    sum_jumpChainStationaryDist_div_departureRate_pos hQ hIrr
  rw [ctmcStationaryDist_apply_eq_jumpChainStationaryDist_div hQ hIrr i,
    Real.log_div (div_pos hψ hq).ne' hZ.ne', Real.log_div hψ.ne' hq.ne']
  ring

end HoldingRateRescaling

/-! ### 6. Inverse reconstruction of a Markov generator from jump chain and departure rates -/

section GeneratorReconstruction
section Basic
variable {S : Type*} [DecidableEq S]

/-- Reconstruct a Markov generator from a jump-probability matrix `P : Matrix S S ℝ` and a
departure-rate vector `q : S → ℝ`, with diagonal `-q i` and off-diagonal `P i j * q i`. -/
@[expose] noncomputable def ctmcGeneratorOfJumpChain (P : Matrix S S ℝ) (q : S → ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun i j ↦ if i = j then -q i else P i j * q i

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ctmcGeneratorOfJumpChain`. -/
theorem ctmcGeneratorOfJumpChain_def (P : Matrix S S ℝ) (q : S → ℝ) :
    ctmcGeneratorOfJumpChain P q = Matrix.of fun i j ↦ if i = j then -q i else P i j * q i := rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.ctmcGeneratorOfJumpChain`. -/
@[simp, grind =] theorem ctmcGeneratorOfJumpChain_apply (P : Matrix S S ℝ) (q : S → ℝ) (i j : S) :
    ctmcGeneratorOfJumpChain P q i j = if i = j then -q i else P i j * q i := rfl

/-- Diagonal entry of `ctmcGeneratorOfJumpChain P q`. -/
@[grind =] theorem ctmcGeneratorOfJumpChain_diag (P : Matrix S S ℝ) (q : S → ℝ) (i : S) :
    ctmcGeneratorOfJumpChain P q i i = -q i := by simp

/-- Off-diagonal entry of `ctmcGeneratorOfJumpChain P q` (`i ≠ j`). -/
theorem ctmcGeneratorOfJumpChain_of_ne (P : Matrix S S ℝ) (q : S → ℝ) {i j : S} (hij : i ≠ j) :
    ctmcGeneratorOfJumpChain P q i j = P i j * q i := by simp [hij]

/-- When `P` has zero diagonal and `q` is strictly positive at every state, the off-diagonal rate
matrix of `ctmcGeneratorOfJumpChain P q` is irreducible if and only if `P` is irreducible. -/
theorem isIrreducible_offDiagPart_ctmcGeneratorOfJumpChain_iff {P : Matrix S S ℝ} {q : S → ℝ}
    (hdiag : ∀ i, P i i = 0) (hq : ∀ i, 0 < q i) :
    (ctmcGeneratorOfJumpChain P q).offDiagPart.IsIrreducible ↔ P.IsIrreducible := by
  refine isIrreducible_iff_of_pos_iff (fun i j ↦ ?_) (fun i j ↦ ?_)
  · by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp only [offDiagPart_apply_of_ne _ hij, ctmcGeneratorOfJumpChain_of_ne P q hij]
      exact mul_nonneg_iff_of_pos_right (hq i)
  · by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · simp only [offDiagPart_apply_of_ne _ hij, ctmcGeneratorOfJumpChain_of_ne P q hij]
      exact mul_pos_iff_of_pos_right (hq i)

end Basic

section Fintype

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Any conservative Markov generator `Q` with strictly positive departure rates is recovered from
its embedded jump chain and departure-rate vector via `ctmcGeneratorOfJumpChain`. -/
theorem ctmcGeneratorOfJumpChain_embeddedJumpChain {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hq : ∀ i, 0 < Q.departureRate i) :
    ctmcGeneratorOfJumpChain (embeddedJumpChain Q) Q.departureRate = Q := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [ctmcGeneratorOfJumpChain_diag, ← hQ.diag_eq_neg_departureRate i]
  · rw [ctmcGeneratorOfJumpChain_of_ne _ _ hij, embeddedJumpChain_of_ne Q hij,
      div_mul_cancel₀ _ (hq i).ne']

/-- Every irreducible finite-state Markov generator is recovered from its embedded jump chain and
departure rates via `ctmcGeneratorOfJumpChain`. -/
theorem IsMarkovGenerator.ctmcGeneratorOfJumpChain_embeddedJumpChain {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hIrr : Q.offDiagPart.IsIrreducible) :
    ctmcGeneratorOfJumpChain (embeddedJumpChain Q) Q.departureRate = Q :=
  PaperLib.ProbabilityTheory.ctmcGeneratorOfJumpChain_embeddedJumpChain hQ
    (IsMarkovGenerator.departureRate_pos_of_isIrreducible hQ hIrr)

/-- For any zero-diagonal row-stochastic matrix `P` and any vector `q : S → ℝ`, the departure-rate
vector of `ctmcGeneratorOfJumpChain P q` equals `q`. -/
theorem departureRate_ctmcGeneratorOfJumpChain {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hdiag : ∀ i, P i i = 0) (q : S → ℝ) :
    departureRate (ctmcGeneratorOfJumpChain P q) = q := by
  ext i
  rw [departureRate_def]
  have hsum : ∑ j ∈ Finset.univ.erase i, P i j = 1 := by
    have hrow := hP.row_sum i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, zero_add] at hrow
    exact hrow
  calc
    ∑ j ∈ Finset.univ.erase i, ctmcGeneratorOfJumpChain P q i j
        = ∑ j ∈ Finset.univ.erase i, P i j * q i :=
          Finset.sum_congr rfl fun j hj ↦
            ctmcGeneratorOfJumpChain_of_ne P q (Finset.ne_of_mem_erase hj).symm
    _ = (∑ j ∈ Finset.univ.erase i, P i j) * q i := (Finset.sum_mul _ _ _).symm
    _ = q i := by rw [hsum, one_mul]

/-- If `P` is a row-stochastic matrix with zero diagonal and `q` is entrywise nonnegative, then
`ctmcGeneratorOfJumpChain P q` is a conservative Markov generator. -/
theorem isMarkovGenerator_ctmcGeneratorOfJumpChain {P : Matrix S S ℝ} {q : S → ℝ}
    (hP : IsStochasticMatrix P) (hdiag : ∀ i, P i i = 0) (hq : ∀ i, 0 ≤ q i) :
    (ctmcGeneratorOfJumpChain P q).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [ctmcGeneratorOfJumpChain_of_ne P q hij]
    exact mul_nonneg (hP.nonneg i j) (hq i)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ctmcGeneratorOfJumpChain_diag]
    have hdep := congr_fun (departureRate_ctmcGeneratorOfJumpChain hP hdiag q) i
    rw [departureRate_def] at hdep
    linarith

/-- If `P` is a row-stochastic matrix with zero diagonal and `q` is strictly positive at every
state, then the embedded jump chain of `ctmcGeneratorOfJumpChain P q` equals `P`. -/
theorem embeddedJumpChain_ctmcGeneratorOfJumpChain {P : Matrix S S ℝ} {q : S → ℝ}
    (hP : IsStochasticMatrix P) (hdiag : ∀ i, P i i = 0) (hq : ∀ i, 0 < q i) :
    embeddedJumpChain (ctmcGeneratorOfJumpChain P q) = P := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [embeddedJumpChain_diag, hdiag i]
  · rw [embeddedJumpChain_of_ne _ hij, ctmcGeneratorOfJumpChain_of_ne P q hij,
      departureRate_ctmcGeneratorOfJumpChain hP hdiag q, mul_div_cancel_right₀ _ (hq i).ne']

end Fintype

end GeneratorReconstruction

/-! ### 7. Concrete two-state and three-state separation witnesses -/

section Witnesses

/-- Asymmetric two-state Markov generator `Q = [[-1, 1], [2, -2]]` on `Fin 2`. -/
@[expose] def asymFlipGeneratorFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 2 else -2)

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.asymFlipGeneratorFinTwo`. -/
@[simp, grind =] theorem asymFlipGeneratorFinTwo_apply (i j : Fin 2) :
    asymFlipGeneratorFinTwo i j =
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 2 else -2) := rfl

/-- `PaperLib.ProbabilityTheory.asymFlipGeneratorFinTwo` is a conservative Markov generator on
`Fin 2`. -/
theorem isMarkovGenerator_asymFlipGeneratorFinTwo : asymFlipGeneratorFinTwo.IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two]⟩

/-- The off-diagonal part of `PaperLib.ProbabilityTheory.asymFlipGeneratorFinTwo` is irreducible. -/
theorem isIrreducible_offDiagPart_asymFlipGeneratorFinTwo :
    asymFlipGeneratorFinTwo.offDiagPart.IsIrreducible := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i j ↦ ?_⟩
  let _ : Quiver (Fin 2) := asymFlipGeneratorFinTwo.offDiagPart.toQuiver
  have e01 : (0 : Fin 2) ⟶ 1 := PLift.up (by norm_num)
  have e10 : (1 : Fin 2) ⟶ 0 := PLift.up (by norm_num)
  fin_cases i <;> fin_cases j
  · exact ⟨(Quiver.Path.nil.cons e01).cons e10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e01, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e10, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e10).cons e01, by simp⟩

/-- The embedded jump chain of `PaperLib.ProbabilityTheory.asymFlipGeneratorFinTwo` is doubly
stochastic. -/
theorem embeddedJumpChain_asymFlipGeneratorFinTwo_mem_doublyStochastic :
    embeddedJumpChain asymFlipGeneratorFinTwo ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  exact ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [departureRate_def, Fin.sum_univ_two],
    fun i ↦ by fin_cases i <;> norm_num [departureRate_def, Fin.sum_univ_two],
    fun j ↦ by fin_cases j <;> norm_num [departureRate_def, Fin.sum_univ_two]⟩

/-- The jump-chain stationary distribution of `PaperLib.ProbabilityTheory.asymFlipGeneratorFinTwo`
is uniform `(1 / 2, 1 / 2)`. -/
theorem jumpChainStationaryDist_asymFlipGeneratorFinTwo (i : Fin 2) :
    jumpChainStationaryDist asymFlipGeneratorFinTwo i = 1 / 2 := by
  simpa using jumpChainStationaryDist_eq_const_of_mem_doublyStochastic
    isMarkovGenerator_asymFlipGeneratorFinTwo isIrreducible_offDiagPart_asymFlipGeneratorFinTwo
    embeddedJumpChain_asymFlipGeneratorFinTwo_mem_doublyStochastic i

/-- The continuous-time stationary distribution of
`PaperLib.ProbabilityTheory.asymFlipGeneratorFinTwo` is `(2 / 3, 1 / 3)`. -/
theorem ctmcStationaryDist_asymFlipGeneratorFinTwo :
    ctmcStationaryDist asymFlipGeneratorFinTwo 0 = 2 / 3 ∧
      ctmcStationaryDist asymFlipGeneratorFinTwo 1 = 1 / 3 := by
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
  have hπ_prob : IsProbDist π := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [π], by norm_num [π, Fin.sum_univ_two]⟩
  have hπ_stat : π ᵥ* asymFlipGeneratorFinTwo = 0 := by
    ext j; fin_cases j <;> norm_num [π, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have heq := (eq_ctmcStationaryDist_of_stationary isMarkovGenerator_asymFlipGeneratorFinTwo
    isIrreducible_offDiagPart_asymFlipGeneratorFinTwo hπ_prob hπ_stat).symm
  exact ⟨by simpa [π] using congr_fun heq 0, by simpa [π] using congr_fun heq 1⟩

/-- Separation witness on `Fin 2`: `asymFlipGeneratorFinTwo` has non-coinciding continuous-time and
jump-chain stationary distributions. -/
theorem ctmcStationaryDist_asymFlipGeneratorFinTwo_ne_jumpChainStationaryDist :
    ctmcStationaryDist asymFlipGeneratorFinTwo ≠
      jumpChainStationaryDist asymFlipGeneratorFinTwo := by
  intro h; have h0 := congr_fun h 0
  rw [ctmcStationaryDist_asymFlipGeneratorFinTwo.1,
    jumpChainStationaryDist_asymFlipGeneratorFinTwo 0] at h0
  norm_num at h0

/-- Negative witness on `Fin 2`: the zero generator's off-diagonal part is not irreducible. -/
theorem not_isIrreducible_offDiagPart_zero_fin_two :
    ¬((0 : Matrix (Fin 2) (Fin 2) ℝ).offDiagPart).IsIrreducible := by
  intro hIrr
  obtain ⟨j, -, hj⟩ := exists_ne_pos_of_isIrreducible_offDiagPart hIrr (0 : Fin 2)
  simp at hj

/-- Negative witness on `Fin 2`: the embedded jump chain of the zero generator is not
row-stochastic. -/
theorem not_isStochasticMatrix_embeddedJumpChain_zero_fin_two :
    ¬IsStochasticMatrix (embeddedJumpChain (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [embeddedJumpChain_zero, isStochasticMatrix_iff]
  rintro ⟨-, hrow⟩; simpa using hrow 0

/-- Negative witness on `Fin 2`: because the zero generator has multiple stationary probability
distributions, its canonical selector `ctmcStationaryDist` returns `0`. -/
theorem ctmcStationaryDist_zero_fin_two :
    ctmcStationaryDist (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  apply ctmcStationaryDist_eq_zero_of_not_existsUnique
  rintro ⟨π, -, huniq⟩
  have h0 : Pi.single (0 : Fin 2) (1 : ℝ) = π := huniq _ ⟨isProbDist_pi_single 0, by simp⟩
  have h1 : Pi.single (1 : Fin 2) (1 : ℝ) = π := huniq _ ⟨isProbDist_pi_single 1, by simp⟩
  have heq := congr_fun (h0.trans h1.symm) 0
  norm_num at heq

/-- Three-state Markov generator `Q = [[-1, 1, 0], [1, -2, 1], [1, 0, -1]]` on `Fin 3` whose
embedded jump chain is irreducible but not doubly stochastic. -/
@[expose] def asymmetricGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else if j = 1 then 1 else 0)
    else if i = 1 then (if j = 1 then -2 else 1)
    else (if j = 0 then 1 else if j = 2 then -1 else 0)

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.asymmetricGeneratorFinThree`. -/
@[simp, grind =] theorem asymmetricGeneratorFinThree_apply (i j : Fin 3) :
    asymmetricGeneratorFinThree i j =
      if i = 0 then (if j = 0 then -1 else if j = 1 then 1 else 0)
      else if i = 1 then (if j = 1 then -2 else 1)
      else (if j = 0 then 1 else if j = 2 then -1 else 0) := rfl

/-- `PaperLib.ProbabilityTheory.asymmetricGeneratorFinThree` is a conservative Markov generator on
`Fin 3`. -/
theorem isMarkovGenerator_asymmetricGeneratorFinThree :
    asymmetricGeneratorFinThree.IsMarkovGenerator := by
  rw [isMarkovGenerator_iff, isMetzler_iff]
  exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_three]⟩

/-- The off-diagonal part of `PaperLib.ProbabilityTheory.asymmetricGeneratorFinThree` is
irreducible. -/
theorem isIrreducible_offDiagPart_asymmetricGeneratorFinThree :
    asymmetricGeneratorFinThree.offDiagPart.IsIrreducible := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i j ↦ ?_⟩
  let _ : Quiver (Fin 3) := asymmetricGeneratorFinThree.offDiagPart.toQuiver
  have e01 : (0 : Fin 3) ⟶ 1 := PLift.up (by norm_num)
  have e12 : (1 : Fin 3) ⟶ 2 := PLift.up (by norm_num)
  have e20 : (2 : Fin 3) ⟶ 0 := PLift.up (by norm_num)
  fin_cases i <;> fin_cases j
  · exact ⟨((Quiver.Path.nil.cons e01).cons e12).cons e20, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e01, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e01).cons e12, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e12).cons e20, by simp⟩
  · exact ⟨((Quiver.Path.nil.cons e12).cons e20).cons e01, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e12, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e20, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e20).cons e01, by simp⟩
  · exact ⟨((Quiver.Path.nil.cons e20).cons e01).cons e12, by simp⟩

/-- The embedded jump chain of `PaperLib.ProbabilityTheory.asymmetricGeneratorFinThree` is not
doubly stochastic. -/
theorem embeddedJumpChain_asymmetricGeneratorFinThree_not_mem_doublyStochastic :
    embeddedJumpChain asymmetricGeneratorFinThree ∉ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  rintro ⟨-, -, hcol⟩; have h0 := hcol 0
  norm_num [departureRate_def, Fin.sum_univ_three] at h0

/-- The jump-chain stationary distribution of
`PaperLib.ProbabilityTheory.asymmetricGeneratorFinThree` is `(2 / 5, 2 / 5, 1 / 5)`. -/
theorem jumpChainStationaryDist_asymmetricGeneratorFinThree :
    jumpChainStationaryDist asymmetricGeneratorFinThree 0 = 2 / 5 ∧
      jumpChainStationaryDist asymmetricGeneratorFinThree 1 = 2 / 5 ∧
      jumpChainStationaryDist asymmetricGeneratorFinThree 2 = 1 / 5 := by
  let ψ : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 / 5 else if i = 1 then 2 / 5 else 1 / 5
  have hψ_prob : IsProbDist ψ := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [ψ], by norm_num [ψ, Fin.sum_univ_three]⟩
  have hψ_stat : IsStationaryMeasure (embeddedJumpChain asymmetricGeneratorFinThree) ψ := by
    rw [isStationaryMeasure_iff]; ext j
    fin_cases j <;>
      norm_num [ψ, Matrix.vecMul, dotProduct, departureRate_def, Fin.sum_univ_three]
  have heq := (eq_jumpChainStationaryDist_of_stationary
    isMarkovGenerator_asymmetricGeneratorFinThree
    isIrreducible_offDiagPart_asymmetricGeneratorFinThree hψ_prob hψ_stat).symm
  exact ⟨by simpa [ψ] using congr_fun heq 0, by simpa [ψ] using congr_fun heq 1,
    by simpa [ψ] using congr_fun heq 2⟩

/-- The continuous-time stationary distribution of
`PaperLib.ProbabilityTheory.asymmetricGeneratorFinThree` is `(1 / 2, 1 / 4, 1 / 4)`. -/
theorem ctmcStationaryDist_asymmetricGeneratorFinThree :
    ctmcStationaryDist asymmetricGeneratorFinThree 0 = 1 / 2 ∧
      ctmcStationaryDist asymmetricGeneratorFinThree 1 = 1 / 4 ∧
      ctmcStationaryDist asymmetricGeneratorFinThree 2 = 1 / 4 := by
  let π : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 4
  have hπ_prob : IsProbDist π := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [π], by norm_num [π, Fin.sum_univ_three]⟩
  have hπ_stat : π ᵥ* asymmetricGeneratorFinThree = 0 := by
    ext j; fin_cases j <;> norm_num [π, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have heq := (eq_ctmcStationaryDist_of_stationary isMarkovGenerator_asymmetricGeneratorFinThree
    isIrreducible_offDiagPart_asymmetricGeneratorFinThree hπ_prob hπ_stat).symm
  exact ⟨by simpa [π] using congr_fun heq 0, by simpa [π] using congr_fun heq 1,
    by simpa [π] using congr_fun heq 2⟩

end Witnesses

end PaperLib.ProbabilityTheory
