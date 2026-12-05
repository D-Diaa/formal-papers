module

public import PaperLib.Probability.StochasticGroup.Basic

import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility

/-!
# Finite-State Standard Matrix Semigroups, Brémaud's Theorem, and Time Reversal

This module establishes the Banach–Lie generator theory and probabilistic classification of
finite-state standard matrix semigroups and standard stochastic semigroups:

1. **Standard matrix semigroups (`existsUnique_generator_of_standard_matrix_semigroup`)**: any
   family $P : \mathbb{R} \to M_S(\mathbb{R})$ on a finite state space $S$ satisfying $P(0) = I_S$,
   $P(s + t) = P(s) P(t)$ for $s, t \ge 0$, and $\lim_{t \to 0^+} P(t) = I_S$ consists entirely of
   invertible matrices for $t \ge 0$, extends uniquely to a continuous one-parameter subgroup
   $\widetilde{P} : (\mathbb{R}, +) \to \mathrm{GL}_S(\mathbb{R})$ via
    $\widetilde{P}(-t) = P(t)^{-1}$, and satisfies $P(t) = \exp(t Q)$ for a unique
    $Q \in M_S(\mathbb{R})$.
2. **Brémaud's theorem (`isStandardStochasticSemigroup_iff_exists_generator`)**: finite-state
   standard stochastic semigroups `ProbabilityTheory.IsStandardStochasticSemigroup` stand in exact
   bijection with conservative Metzler rate matrices `Matrix.IsMarkovGenerator`, satisfy Forward and
   Backward Kolmogorov differential equations and Jacobi's positive-determinant identity
   $\det(P(t)) = \exp(t\,\mathrm{tr}(Q)) > 0$, and extend to continuous one-parameter subgroups of
   `Matrix.stochasticGroup S` and `Matrix.realAffineSubgroup n`.
3. **Time reversal and detailed balance (`ProbabilityTheory.timeReversedGenerator`)**: for a
   strictly positive vector $\pi$ with $\pi^\top Q = 0$, $Q^*_{ij} = (\pi_j / \pi_i) Q_{ji}$ is a
   Markov generator satisfying $\pi_i \exp(t Q^*)_{ij} = \pi_j \exp(t Q)_{ji}$, with $Q^* = Q$ iff
   detailed balance $\pi_i Q_{ij} = \pi_j Q_{ji}$ holds.

## Main declarations

* `ProbabilityTheory.IsStandardStochasticSemigroup`,
  `ProbabilityTheory.IsStandardStochasticSemigroup.isMatrixTransitionSemigroup`,
  `ProbabilityTheory.isStandardStochasticSemigroup_iff_isMatrixTransitionSemigroup_and_tendsto`.
* `ProbabilityTheory.isUnit_of_standard_matrix_semigroup`,
  `ProbabilityTheory.existsUnique_extension_of_standard_matrix_semigroup`,
  `ProbabilityTheory.existsUnique_generator_of_standard_matrix_semigroup`.
* `ProbabilityTheory.existsUnique_isMarkovGenerator_of_isStandardStochasticSemigroup`,
  `ProbabilityTheory.isStandardStochasticSemigroup_iff_exists_generator`,
  `ProbabilityTheory.standardSemigroupGenerator`,
  `ProbabilityTheory.hasDerivWithinAt_forward_of_isStandardStochasticSemigroup`,
  `ProbabilityTheory.hasDerivWithinAt_backward_of_isStandardStochasticSemigroup`,
  `ProbabilityTheory.det_of_isStandardStochasticSemigroup`,
  `ProbabilityTheory.standardSemigroupOneParameterSubgroup`,
  `ProbabilityTheory.standardSemigroupAffineOneParameterSubgroup`.
* `ProbabilityTheory.timeReversedGenerator`,
  `ProbabilityTheory.isMarkovGenerator_timeReversedGenerator`,
  `ProbabilityTheory.mul_exp_smul_timeReversedGenerator`,
  `ProbabilityTheory.timeReversedGenerator_eq_self_iff`,
  `ProbabilityTheory.forall_exp_smul_detailedBalance_iff`,
  `ProbabilityTheory.cycleGeneratorFinThree`,
  `ProbabilityTheory.timeReversedGenerator_cycleGeneratorFinThree_ne`.
-/

public section

section LieClassificationAux
open Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
private lemma exists_exp_smul_of_continuousMonoidHom_aux {S : Type*} [Fintype S] [DecidableEq S]
    (γ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix S S ℝ)ˣ) :
    ∃ Q : Matrix S S ℝ, ∀ t : ℝ, (γ (Multiplicative.ofAdd t)).val = NormedSpace.exp (t • Q) := by
  obtain ⟨X, hX⟩ :=
    oneParameterSubgroup_surjective (I := 𝓘(ℝ, Matrix S S ℝ)) (G := (Matrix S S ℝ)ˣ) γ
  rw [oneParameterSubgroup_eq_expUnitHom] at hX
  refine ⟨unitsLieAlgebraEquiv X, fun t ↦ ?_⟩
  have ht := congrArg (fun φ : ContinuousMonoidHom (Multiplicative ℝ) (Matrix S S ℝ)ˣ ↦
    (φ (Multiplicative.ofAdd t)).val) hX.symm
  simpa only [TauCeti.expUnitHom_apply, TauCeti.expUnit_coe] using ht
end LieClassificationAux

open Filter Matrix
open scoped Matrix Topology

namespace ProbabilityTheory
/-! ### 1. Finite-state standard stochastic semigroups -/
section Defs
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- A matrix-valued family $P : \mathbb{R} \to M_S(\mathbb{R})$ on a finite state space $S$ is a
**standard stochastic semigroup** if $P(t)$ is row-stochastic for all $t \ge 0$, $P(0) = I_S$,
$P(s + t) = P(s) P(t)$ for all $s, t \ge 0$, and $\lim_{t \to 0^+} P(t) = I_S$. -/
def IsStandardStochasticSemigroup (P : ℝ → Matrix S S ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → IsStochasticMatrix (P t)) ∧ P 0 = 1 ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t) ∧ Tendsto P (𝓝[≥] 0) (𝓝 1)

/-- Definitional unfolding of `ProbabilityTheory.IsStandardStochasticSemigroup`. -/
theorem isStandardStochasticSemigroup_def (P : ℝ → Matrix S S ℝ) :
    IsStandardStochasticSemigroup P ↔
      (∀ t : ℝ, 0 ≤ t → IsStochasticMatrix (P t)) ∧ P 0 = 1 ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t) ∧ Tendsto P (𝓝[≥] 0) (𝓝 1) := Iff.rfl

@[simp, grind =] theorem isStandardStochasticSemigroup_iff {P : ℝ → Matrix S S ℝ} :
    IsStandardStochasticSemigroup P ↔
      (∀ t : ℝ, 0 ≤ t → IsStochasticMatrix (P t)) ∧ P 0 = 1 ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t) ∧ Tendsto P (𝓝[≥] 0) (𝓝 1) := Iff.rfl

/-- Every matrix $P(t)$ ($t \ge 0$) of a standard stochastic semigroup is row-stochastic. -/
theorem IsStandardStochasticSemigroup.isStochasticMatrix {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 ≤ t) :
    IsStochasticMatrix (P t) := hP.1 t ht

/-- At $t = 0$, a standard stochastic semigroup evaluates to the identity matrix. -/
theorem IsStandardStochasticSemigroup.zero {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) : P 0 = 1 := hP.2.1

/-- Chapman–Kolmogorov semigroup identity $P(s + t) = P(s) P(t)$ for $s, t \ge 0$. -/
theorem IsStandardStochasticSemigroup.add {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P (s + t) = P s * P t := hP.2.2.1 s t hs ht

/-- Standard right-continuity $\lim_{t \to 0^+} P(t) = I_S$ at zero. -/
theorem IsStandardStochasticSemigroup.tendsto_nhdsWithin_zero {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) : Tendsto P (𝓝[≥] 0) (𝓝 1) := hP.2.2.2

/-- Restricting a standard stochastic semigroup to $\mathbb{R}_{\ge 0}$ yields a
`ProbabilityTheory.IsMatrixTransitionSemigroup`. -/
theorem IsStandardStochasticSemigroup.isMatrixTransitionSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) :
    IsMatrixTransitionSemigroup (fun t : NNReal ↦ P t) :=
  ⟨hP.zero, fun s t ↦ hP.add s.coe_nonneg t.coe_nonneg,
    fun t ↦ hP.isStochasticMatrix t.coe_nonneg⟩

/-- Characterization of `ProbabilityTheory.IsStandardStochasticSemigroup` as a matrix transition
semigroup on $\mathbb{R}_{\ge 0}$ that is right-continuous at $0$. -/
theorem isStandardStochasticSemigroup_iff_isMatrixTransitionSemigroup_and_tendsto
    (P : ℝ → Matrix S S ℝ) :
    IsStandardStochasticSemigroup P ↔
      IsMatrixTransitionSemigroup (fun t : NNReal ↦ P t) ∧ Tendsto P (𝓝[≥] 0) (𝓝 1) := by
  refine ⟨fun hP ↦ ⟨hP.isMatrixTransitionSemigroup, hP.tendsto_nhdsWithin_zero⟩, ?_⟩
  rintro ⟨hsemi, htend⟩
  exact ⟨fun t ht ↦ hsemi.isStochasticMatrix ⟨t, ht⟩, hsemi.zero,
    fun s t hs ht ↦ hsemi.add ⟨s, hs⟩ ⟨t, ht⟩, htend⟩

/-- The constant identity family `fun _ ↦ 1` is a standard stochastic semigroup. -/
theorem isStandardStochasticSemigroup_const_one :
    IsStandardStochasticSemigroup (fun _ : ℝ ↦ (1 : Matrix S S ℝ)) :=
  ⟨fun _ _ ↦ isStochasticMatrix_one, rfl, fun _ _ _ _ ↦ (Matrix.one_mul 1).symm, tendsto_const_nhds⟩
end Defs

/-! ### 2. General Banach–Lie generator theorem for standard matrix semigroups -/

section GeneralGenerator
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma semigroup_nat_mul {P : ℝ → Matrix S S ℝ} (h0 : P 0 = 1)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t) {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    P ((m : ℝ) * a) = P a ^ m := by
  induction m with
  | zero => simp [h0]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ (mul_nonneg k.cast_nonneg ha) ha, ih, pow_succ]

/-- **Automatic invertibility of a standard matrix semigroup:** if $P(0) = I_S$,
$P(s + t) = P(s) P(t)$ for $s, t \ge 0$, and $\lim_{t \to 0^+} P(t) = I_S$, then $P(t)$ is
invertible in $M_S(\mathbb{R})$ for every $t \ge 0$. -/
theorem isUnit_of_standard_matrix_semigroup {P : ℝ → Matrix S S ℝ} (h0 : P 0 = 1)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (htendsto : Tendsto P (𝓝[≥] 0) (𝓝 1)) {t : ℝ} (ht : 0 ≤ t) : IsUnit (P t) := by
  have hopen : IsOpen {M : Matrix S S ℝ | IsUnit M} := by
    have heq : {M : Matrix S S ℝ | IsUnit M} = {M : Matrix S S ℝ | M.det ≠ 0} := by
      ext M; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact heq ▸ isOpen_compl_singleton.preimage continuous_id.matrix_det
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (htendsto (hopen.mem_nhds isUnit_one))
  obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
  let m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.succ_pos k
  have hstep_nonneg : 0 ≤ t / m := div_nonneg ht hm_pos.le
  have hstep_lt : t / m < δ := by
    rw [div_lt_iff₀ hm_pos]
    have hkm : (t / δ) < m := lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
    linarith [(div_lt_iff₀ hδ).mp hkm]
  have hunit_step : IsUnit (P (t / m)) := by
    refine hball ⟨?_, hstep_nonneg⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hstep_nonneg]; exact hstep_lt
  have hpow : P t = P (t / m) ^ m := by
    simpa [mul_div_cancel₀ t hm_pos.ne'] using semigroup_nat_mul h0 hadd hstep_nonneg m
  exact hpow ▸ hunit_step.pow m

private abbrev IsStdMatSemigroup (P : ℝ → Matrix S S ℝ) : Prop :=
  P 0 = 1 ∧ (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t) ∧ Tendsto P (𝓝[≥] 0) (𝓝 1)

private noncomputable def semigroupUnitAux {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P)
    (t : ℝ) (ht : 0 ≤ t) : GL S ℝ :=
  (isUnit_of_standard_matrix_semigroup h.1 h.2.1 h.2.2 ht).unit

private lemma semigroupUnitAux_coe {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P)
    (t : ℝ) (ht : 0 ≤ t) : (semigroupUnitAux h t ht).val = P t := IsUnit.unit_spec _

private lemma semigroupUnitAux_zero {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P) :
    semigroupUnitAux h 0 le_rfl = 1 := Units.ext h.1

private lemma semigroupUnitAux_add {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    semigroupUnitAux h (s + t) (add_nonneg hs ht) =
      semigroupUnitAux h s hs * semigroupUnitAux h t ht := Units.ext (h.2.1 s t hs ht)

private lemma semigroupUnitAux_comm {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    semigroupUnitAux h s hs * semigroupUnitAux h t ht =
      semigroupUnitAux h t ht * semigroupUnitAux h s hs := by
  rw [← semigroupUnitAux_add h hs ht, ← semigroupUnitAux_add h ht hs]; congr 1; ring

private noncomputable def twoSidedCurve {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P) (t : ℝ) :
    GL S ℝ :=
  if ht : 0 ≤ t then semigroupUnitAux h t ht else (semigroupUnitAux h (-t) (by linarith))⁻¹

private lemma twoSidedCurve_of_nonneg {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P)
    {t : ℝ} (ht : 0 ≤ t) : twoSidedCurve h t = semigroupUnitAux h t ht := by
  simp [twoSidedCurve, ht]

private lemma twoSidedCurve_of_neg {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P)
    {t : ℝ} (ht : t < 0) : twoSidedCurve h t = (semigroupUnitAux h (-t) (by linarith))⁻¹ := by
  simp [twoSidedCurve, not_le.mpr ht]

private lemma twoSidedCurve_neg {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P) (t : ℝ) :
    twoSidedCurve h (-t) = (twoSidedCurve h t)⁻¹ := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [twoSidedCurve_of_nonneg h (by linarith), twoSidedCurve_of_neg h ht, inv_inv]
  · simp [twoSidedCurve, semigroupUnitAux_zero]
  · rw [twoSidedCurve_of_neg h (by linarith : -t < 0), twoSidedCurve_of_nonneg h ht.le]
    congr 2; ring

private lemma twoSidedCurve_sub_of_nonneg {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    twoSidedCurve h (a - b) = semigroupUnitAux h a ha * (semigroupUnitAux h b hb)⁻¹ := by
  by_cases hba : b ≤ a
  · have hab : 0 ≤ a - b := sub_nonneg.mpr hba
    rw [twoSidedCurve_of_nonneg h hab]; apply eq_mul_inv_of_mul_eq
    rw [← semigroupUnitAux_add h hab hb]; congr 1; ring
  · have hab : a - b < 0 := sub_lt_zero.mpr (lt_of_not_ge hba)
    have hpos : 0 ≤ -(a - b) := by linarith
    rw [twoSidedCurve_of_neg h hab]
    have hsum : semigroupUnitAux h b hb =
        semigroupUnitAux h (-(a - b)) hpos * semigroupUnitAux h a ha := by
      rw [← semigroupUnitAux_add h hpos ha]; congr 1; ring
    apply mul_right_cancel (b := semigroupUnitAux h b hb)
    rw [inv_mul_cancel_right, hsum, inv_mul_cancel_left]

private lemma twoSidedCurve_add {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P) (s t : ℝ) :
    twoSidedCurve h (s + t) = twoSidedCurve h s * twoSidedCurve h t := by
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · rw [twoSidedCurve_of_nonneg h (add_nonneg hs ht), twoSidedCurve_of_nonneg h hs,
      twoSidedCurve_of_nonneg h ht, semigroupUnitAux_add h hs ht]
  · have ht' : t < 0 := lt_of_not_ge ht
    rw [twoSidedCurve_of_nonneg h hs, twoSidedCurve_of_neg h ht', show s + t = s - (-t) by ring,
      twoSidedCurve_sub_of_nonneg h hs (by linarith)]
  · have hs' : s < 0 := lt_of_not_ge hs
    have hns : 0 ≤ -s := neg_nonneg.mpr hs'.le
    rw [twoSidedCurve_of_neg h hs', twoSidedCurve_of_nonneg h ht, show s + t = t - (-s) by ring,
      twoSidedCurve_sub_of_nonneg h ht hns]
    calc
      semigroupUnitAux h t ht * (semigroupUnitAux h (-s) hns)⁻¹ =
          ((semigroupUnitAux h (-s) hns)⁻¹ *
            (semigroupUnitAux h (-s) hns * semigroupUnitAux h t ht)) *
            (semigroupUnitAux h (-s) hns)⁻¹ := by rw [inv_mul_cancel_left]
      _ = ((semigroupUnitAux h (-s) hns)⁻¹ *
            (semigroupUnitAux h t ht * semigroupUnitAux h (-s) hns)) *
            (semigroupUnitAux h (-s) hns)⁻¹ := by rw [semigroupUnitAux_comm h hns ht]
      _ = (semigroupUnitAux h (-s) hns)⁻¹ * semigroupUnitAux h t ht := by
        rw [← mul_assoc, mul_inv_cancel_right]
  · have hs' : s < 0 := lt_of_not_ge hs
    have ht' : t < 0 := lt_of_not_ge ht
    have hns : 0 ≤ -s := neg_nonneg.mpr hs'.le
    have hnt : 0 ≤ -t := neg_nonneg.mpr ht'.le
    rw [twoSidedCurve_of_neg h (add_neg hs' ht'), twoSidedCurve_of_neg h hs',
      twoSidedCurve_of_neg h ht']
    have hmul : semigroupUnitAux h (-(s + t)) (by linarith) =
        semigroupUnitAux h (-t) hnt * semigroupUnitAux h (-s) hns := by
      simpa [show -(s + t) = -t + -s by ring] using semigroupUnitAux_add h hnt hns
    rw [hmul, _root_.mul_inv_rev]

private lemma continuous_twoSidedCurve {P : ℝ → Matrix S S ℝ} (h : IsStdMatSemigroup P) :
    Continuous (twoSidedCurve h) := by
  let f := twoSidedCurve h
  have hval : Tendsto (fun t : ℝ ↦ (f t).val) (𝓝[≥] 0) (𝓝 (1 : Matrix S S ℝ)) :=
    h.2.2.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      dsimp only [f]; rw [twoSidedCurve_of_nonneg h ht, semigroupUnitAux_coe])
  have hinv : Tendsto (fun t : ℝ ↦ ((f t)⁻¹).val) (𝓝[≥] 0) (𝓝 (1 : Matrix S S ℝ)) := by
    have hdet : Tendsto (fun t : ℝ ↦ ((P t).det)⁻¹) (𝓝[≥] 0) (𝓝 (1 : ℝ)) := by
      have hd := (continuous_id.matrix_det.tendsto (1 : Matrix S S ℝ)).comp h.2.2
      dsimp only [id] at hd; rw [Matrix.det_one] at hd; simpa using hd.inv₀ one_ne_zero
    have hadj : Tendsto (fun t : ℝ ↦ (P t).adjugate) (𝓝[≥] 0) (𝓝 (1 : Matrix S S ℝ)) := by
      have ha := (continuous_id.matrix_adjugate.tendsto (1 : Matrix S S ℝ)).comp h.2.2
      dsimp only [id] at ha; rw [Matrix.adjugate_one] at ha; exact ha.congr fun _ ↦ rfl
    have hcramer := hdet.smul hadj; rw [one_smul] at hcramer
    refine hcramer.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    have hdet_ne : (P t).det ≠ 0 := isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_standard_matrix_semigroup h.1 h.2.1 h.2.2 ht))
    have hmul : (f t).val * (((P t).det)⁻¹ • (P t).adjugate) = 1 := by
      dsimp only [f]; rw [twoSidedCurve_of_nonneg h ht, semigroupUnitAux_coe, Matrix.mul_smul,
        Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    calc
      ((P t).det)⁻¹ • (P t).adjugate =
          (((f t)⁻¹).val * (f t).val) * (((P t).det)⁻¹ • (P t).adjugate) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = ((f t)⁻¹).val := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
  have hright : Tendsto f (𝓝[≥] 0) (𝓝 (1 : GL S ℝ)) :=
    Units.isInducing_embedProduct.tendsto_nhds_iff.mpr
      (hval.prodMk_nhds ((MulOpposite.continuous_op.tendsto 1).comp hinv))
  have hleft : Tendsto f (𝓝[≤] 0) (𝓝 (1 : GL S ℝ)) := by
    have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[≤] (0 : ℝ)) (𝓝[≥] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hn := continuous_neg.tendsto (0 : ℝ); rw [neg_zero] at hn
        exact hn.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ 0); change 0 ≤ -t; linarith
    have hcomp := (continuous_inv.tendsto (1 : GL S ℝ)).comp (hright.comp hneg_map)
    rw [inv_one] at hcomp
    exact hcomp.congr fun t ↦ by
      dsimp only [Function.comp_apply, f]; rw [twoSidedCurve_neg, inv_inv]
  have hzero : Tendsto f (𝓝 0) (𝓝 (1 : GL S ℝ)) := nhdsLE_sup_nhdsGE (0 : ℝ) ▸ hleft.sup hright
  rw [continuous_iff_continuousAt]; intro t₀; change Tendsto f (𝓝 t₀) (𝓝 (f t₀))
  have hsub : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa [sub_self] using (tendsto_id.sub (tendsto_const_nhds (x := t₀) (f := 𝓝 t₀)))
  have hmul_lim := (tendsto_const_nhds (x := f t₀)).mul (hzero.comp hsub)
  rw [mul_one] at hmul_lim
  exact hmul_lim.congr fun t ↦ by
    dsimp only [Function.comp_apply, f]; rw [← twoSidedCurve_add, add_sub_cancel]

/-- **Unique continuation of a standard matrix semigroup to a continuous one-parameter subgroup:**
every standard matrix semigroup $P$ on $[0, \infty)$ extends uniquely to a
`ContinuousMonoidHom (Multiplicative ℝ) (GL S ℝ)`. -/
theorem existsUnique_extension_of_standard_matrix_semigroup {P : ℝ → Matrix S S ℝ}
    (h0 : P 0 = 1) (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (htendsto : Tendsto P (𝓝[≥] 0) (𝓝 1)) :
    ∃! γ : ContinuousMonoidHom (Multiplicative ℝ) (GL S ℝ),
      ∀ t : ℝ, 0 ≤ t → (γ (Multiplicative.ofAdd t) : Matrix S S ℝ) = P t := by
  have h : IsStdMatSemigroup P := ⟨h0, hadd, htendsto⟩
  let γ₀ : ContinuousMonoidHom (Multiplicative ℝ) (GL S ℝ) :=
    { toFun := fun x ↦ twoSidedCurve h (Multiplicative.toAdd x)
      map_one' := by
        change twoSidedCurve h 0 = 1; rw [twoSidedCurve_of_nonneg h le_rfl, semigroupUnitAux_zero]
      map_mul' := fun x y ↦ twoSidedCurve_add h _ _
      continuous_toFun := (continuous_twoSidedCurve h).comp continuous_toAdd }
  refine ⟨γ₀, fun t ht ↦ ?_, fun γ hγ ↦ ?_⟩
  · change (twoSidedCurve h t).val = P t
    rw [twoSidedCurve_of_nonneg h ht, semigroupUnitAux_coe]
  · apply ContinuousMonoidHom.ext; intro x
    let t : ℝ := Multiplicative.toAdd x
    rw [show x = Multiplicative.ofAdd t from (ofAdd_toAdd x).symm]
    by_cases ht : 0 ≤ t
    · apply Units.ext; rw [hγ t ht]; change _ = (twoSidedCurve h t).val
      rw [twoSidedCurve_of_nonneg h ht, semigroupUnitAux_coe]
    · have hnt : 0 ≤ -t := by linarith
      have hpos : γ (Multiplicative.ofAdd (-t)) = γ₀ (Multiplicative.ofAdd (-t)) := by
        apply Units.ext; rw [hγ (-t) hnt]; change _ = (twoSidedCurve h (-t)).val
        rw [twoSidedCurve_of_nonneg h hnt, semigroupUnitAux_coe]
      have hinv (φ : ContinuousMonoidHom (Multiplicative ℝ) (GL S ℝ)) :
          φ (Multiplicative.ofAdd t) = (φ (Multiplicative.ofAdd (-t)))⁻¹ := by
        rw [← map_inv, ← ofAdd_neg, neg_neg]
      rw [hinv γ, hinv γ₀, hpos]

/-- **Finite-state standard matrix semigroup generator theorem:** for any
$P : \mathbb{R} \to M_S(\mathbb{R})$ on a finite state space $S$ satisfying $P(0) = I_S$,
$P(s + t) = P(s) P(t)$ for $s, t \ge 0$, and $\lim_{t \to 0^+} P(t) = I_S$, there exists a unique
generator $Q \in M_S(\mathbb{R})$ such that $P(t) = \exp(t Q)$ for every $t \ge 0$. -/
theorem existsUnique_generator_of_standard_matrix_semigroup {P : ℝ → Matrix S S ℝ}
    (h0 : P 0 = 1) (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t)
    (htendsto : Tendsto P (𝓝[≥] 0) (𝓝 1)) :
    ∃! Q : Matrix S S ℝ, ∀ t : ℝ, 0 ≤ t → P t = NormedSpace.exp (t • Q) := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_extension_of_standard_matrix_semigroup h0 hadd htendsto
  obtain ⟨Q, hQ⟩ := exists_exp_smul_of_continuousMonoidHom_aux ⟨γ.toMonoidHom, γ.continuous⟩
  refine ⟨Q, fun t ht ↦ (hγ t ht).symm.trans (hQ t), fun Q' hQ' ↦ ?_⟩
  open scoped Matrix.Norms.Operator in
  refine TauCeti.eq_of_forall_exp_smul_eq fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · exact (hQ' t ht).symm.trans ((hγ t ht).symm.trans (hQ t))
  · have hnt : 0 ≤ -t := by linarith
    have hneg_eq : NormedSpace.exp ((-t) • Q') = NormedSpace.exp ((-t) • Q) :=
      (hQ' (-t) hnt).symm.trans ((hγ (-t) hnt).symm.trans (hQ (-t)))
    calc
      NormedSpace.exp (t • Q') =
          NormedSpace.exp (t • Q') *
            (NormedSpace.exp (-(t • Q)) * NormedSpace.exp (t • Q)) := by
        rw [Matrix.exp_neg_mul_exp, Matrix.mul_one]
      _ = (NormedSpace.exp (t • Q') * NormedSpace.exp (-(t • Q'))) *
            NormedSpace.exp (t • Q) := by
        rw [← neg_smul, ← neg_smul, hneg_eq, Matrix.mul_assoc]
      _ = NormedSpace.exp (t • Q) := by rw [Matrix.exp_mul_exp_neg, Matrix.one_mul]
end GeneralGenerator

/-! ### 3. Brémaud's theorem, Kolmogorov equations, and stochastic-group embedding -/

section BremaudTheorem
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For every Markov generator `Q`, the exponential curve `t ↦ NormedSpace.exp (t • Q)` is a
standard stochastic semigroup. -/
theorem isStandardStochasticSemigroup_exp_smul {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    IsStandardStochasticSemigroup (fun t : ℝ ↦ NormedSpace.exp (t • Q)) := by
  refine ⟨fun t ht ↦ Matrix.isStochasticMatrix_exp_smul hQ ht, by simp,
    fun s t _ _ ↦ Matrix.exp_add_smul Q s t, ?_⟩
  exact ((by simpa using (Matrix.continuous_exp_smul Q).tendsto 0 :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Q)) (𝓝 0) (𝓝 1))).mono_left nhdsWithin_le_nhds

/-- **Brémaud's Theorem (existence and uniqueness):** every finite-state standard stochastic
semigroup $P$ admits a unique Markov generator $Q$ such that $P(t) = \exp(t Q)$ for all
$t \ge 0$. -/
theorem existsUnique_isMarkovGenerator_of_isStandardStochasticSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) :
    ∃! Q : Matrix S S ℝ, Q.IsMarkovGenerator ∧ ∀ t : ℝ, 0 ≤ t → P t = NormedSpace.exp (t • Q) := by
  obtain ⟨Q, hQ, huniq⟩ := existsUnique_generator_of_standard_matrix_semigroup hP.zero
    (fun s t hs ht ↦ hP.add hs ht) hP.tendsto_nhdsWithin_zero
  have hMetzler : Q.IsMetzler := (Matrix.isMetzler_iff_forall_exp_nonneg Q).mpr fun t ht i j ↦
    hQ t ht ▸ (hP.isStochasticMatrix ht).nonneg i j
  have hrow : ∀ i : S, ∑ j : S, Q i j = 0 := by
    rw [← Matrix.forall_exp_smul_mem_stochasticGroup_iff]; intro t
    by_cases ht : 0 ≤ t
    · refine ⟨(Matrix.isUnit_exp (t • Q)).unit, ?_, IsUnit.unit_spec _⟩
      rw [Matrix.mem_stochasticGroup_iff]; intro i
      change ∑ j : S, (Matrix.isUnit_exp (t • Q)).unit.val i j = 1
      rw [IsUnit.unit_spec, ← hQ t ht]; exact (hP.isStochasticMatrix ht).row_sum i
    · have hnt : 0 ≤ -t := by linarith
      let gpos : GL S ℝ := (Matrix.isUnit_exp ((-t) • Q)).unit
      have hgpos : gpos ∈ Matrix.stochasticGroup S := by
        rw [Matrix.mem_stochasticGroup_iff]; intro i
        rw [IsUnit.unit_spec, ← hQ (-t) hnt]; exact (hP.isStochasticMatrix hnt).row_sum i
      refine ⟨gpos⁻¹, (Matrix.stochasticGroup S).inv_mem hgpos, ?_⟩
      have hinv : gpos⁻¹ = (Matrix.isUnit_exp (t • Q)).unit :=
        inv_eq_of_mul_eq_one_right (Units.ext (by
          rw [Units.val_mul, Units.val_one, IsUnit.unit_spec, IsUnit.unit_spec, neg_smul]
          open scoped Matrix.Norms.Operator in exact Matrix.exp_neg_mul_exp (t • Q)))
      rw [hinv, IsUnit.unit_spec]
  exact ⟨Q, ⟨⟨hMetzler, hrow⟩, hQ⟩, fun Q' hQ' ↦ huniq Q' hQ'.2⟩

/-- **Brémaud's Theorem (characterization):** $P : \mathbb{R} \to M_S(\mathbb{R})$ is a standard
stochastic semigroup if and only if there exists a Markov generator $Q$ such that
$P(t) = \exp(t Q)$ for all $t \ge 0$. -/
theorem isStandardStochasticSemigroup_iff_exists_generator (P : ℝ → Matrix S S ℝ) :
    IsStandardStochasticSemigroup P ↔
      ∃ Q : Matrix S S ℝ, Q.IsMarkovGenerator ∧ ∀ t : ℝ, 0 ≤ t → P t = NormedSpace.exp (t • Q) := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := existsUnique_isMarkovGenerator_of_isStandardStochasticSemigroup hP
    exact ⟨Q, hQ⟩
  · rintro ⟨Q, hQ, hP⟩
    have hexp := isStandardStochasticSemigroup_exp_smul hQ
    refine ⟨fun t ht ↦ hP t ht ▸ hexp.isStochasticMatrix ht, (hP 0 le_rfl).trans hexp.zero,
      fun s t hs ht ↦ by rw [hP (s + t) (add_nonneg hs ht), hP s hs, hP t ht,
        Matrix.exp_add_smul],
      hexp.tendsto_nhdsWithin_zero.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t); exact (hP t ht).symm

/-- The unique infinitesimal Markov generator $Q \in M_S(\mathbb{R})$ of a standard stochastic
semigroup `hP : IsStandardStochasticSemigroup P`. -/
noncomputable def standardSemigroupGenerator {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) : Matrix S S ℝ :=
  (existsUnique_isMarkovGenerator_of_isStandardStochasticSemigroup hP).choose

/-- `standardSemigroupGenerator hP` is a Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_standardSemigroupGenerator {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) :
    (standardSemigroupGenerator hP).IsMarkovGenerator :=
  (existsUnique_isMarkovGenerator_of_isStandardStochasticSemigroup hP).choose_spec.1.1

/-- Exponential representation `P t = NormedSpace.exp (t • standardSemigroupGenerator hP)` for
all `t ≥ 0`. -/
theorem apply_eq_exp_smul_standardSemigroupGenerator {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 ≤ t) :
    P t = NormedSpace.exp (t • standardSemigroupGenerator hP) :=
  (existsUnique_isMarkovGenerator_of_isStandardStochasticSemigroup hP).choose_spec.1.2 t ht

/-- Uniqueness of `standardSemigroupGenerator hP`: any matrix `Q` satisfying
`∀ t ≥ 0, P t = NormedSpace.exp (t • Q)` coincides with `standardSemigroupGenerator hP`. -/
theorem eq_standardSemigroupGenerator_of_forall_exp_smul {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {Q : Matrix S S ℝ}
    (hQ : ∀ t : ℝ, 0 ≤ t → P t = NormedSpace.exp (t • Q)) :
    Q = standardSemigroupGenerator hP :=
  (existsUnique_generator_of_standard_matrix_semigroup hP.zero
    (fun _ _ hs ht ↦ hP.add hs ht) hP.tendsto_nhdsWithin_zero).unique hQ
    fun _ ht ↦ apply_eq_exp_smul_standardSemigroupGenerator hP ht

/-- The infinitesimal generator extracted from `t ↦ NormedSpace.exp (t • Q)` recovers `Q`. -/
theorem standardSemigroupGenerator_exp_smul {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) :
    standardSemigroupGenerator (isStandardStochasticSemigroup_exp_smul hQ) = Q :=
  (eq_standardSemigroupGenerator_of_forall_exp_smul
    (isStandardStochasticSemigroup_exp_smul hQ) fun _ _ ↦ rfl).symm

/-- **Forward Kolmogorov differential equation on `[0, ∞)`:** for every `t ≥ 0`, `P` has
within-set derivative `P t * standardSemigroupGenerator hP` along `Set.Ici 0`. -/
theorem hasDerivWithinAt_forward_of_isStandardStochasticSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt P (P t * standardSemigroupGenerator hP) (Set.Ici 0) t := by
  open scoped Matrix.Norms.Operator in
  let Q := standardSemigroupGenerator hP
  have hd : HasDerivWithinAt (fun u : ℝ ↦ NormedSpace.exp (u • Q))
      (NormedSpace.exp (t • Q) * Q) (Set.Ici 0) t :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q t).hasDerivWithinAt
  rw [← apply_eq_exp_smul_standardSemigroupGenerator hP ht] at hd
  exact hd.congr (fun _ hu ↦ apply_eq_exp_smul_standardSemigroupGenerator hP hu)
    (apply_eq_exp_smul_standardSemigroupGenerator hP ht)

/-- **Backward Kolmogorov differential equation on `[0, ∞)`:** for every `t ≥ 0`, `P` has
within-set derivative `standardSemigroupGenerator hP * P t` along `Set.Ici 0`. -/
theorem hasDerivWithinAt_backward_of_isStandardStochasticSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt P (standardSemigroupGenerator hP * P t) (Set.Ici 0) t := by
  open scoped Matrix.Norms.Operator in
  let Q := standardSemigroupGenerator hP
  have hd : HasDerivWithinAt (fun u : ℝ ↦ NormedSpace.exp (u • Q))
      (Q * NormedSpace.exp (t • Q)) (Set.Ici 0) t :=
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q t).hasDerivWithinAt
  rw [← apply_eq_exp_smul_standardSemigroupGenerator hP ht] at hd
  exact hd.congr (fun _ hu ↦ apply_eq_exp_smul_standardSemigroupGenerator hP hu)
    (apply_eq_exp_smul_standardSemigroupGenerator hP ht)

/-- Right-hand derivative of a standard stochastic semigroup at `t = 0` equals
`standardSemigroupGenerator hP`. -/
theorem hasDerivWithinAt_zero_of_isStandardStochasticSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) :
    HasDerivWithinAt P (standardSemigroupGenerator hP) (Set.Ici 0) 0 := by
  simpa [hP.zero] using hasDerivWithinAt_forward_of_isStandardStochasticSemigroup hP le_rfl

/-- Two-sided Forward Kolmogorov ODE `HasDerivAt P (P t * Q) t` at interior times `t > 0`. -/
theorem hasDerivAt_forward_of_isStandardStochasticSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt P (P t * standardSemigroupGenerator hP) t := by
  have hd := hasDerivWithinAt_forward_of_isStandardStochasticSemigroup hP ht.le
  rwa [HasDerivWithinAt, nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht)] at hd

/-- Two-sided Backward Kolmogorov ODE `HasDerivAt P (Q * P t) t` at interior times `t > 0`. -/
theorem hasDerivAt_backward_of_isStandardStochasticSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 < t) :
    HasDerivAt P (standardSemigroupGenerator hP * P t) t := by
  have hd := hasDerivWithinAt_backward_of_isStandardStochasticSemigroup hP ht.le
  rwa [HasDerivWithinAt, nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht)] at hd

/-- **Jacobi's determinant formula** for a standard stochastic semigroup:
`det (P t) = Real.exp (t * (standardSemigroupGenerator hP).trace)` for every `t ≥ 0`. -/
theorem det_of_isStandardStochasticSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 ≤ t) :
    (P t).det = Real.exp (t * (standardSemigroupGenerator hP).trace) := by
  rw [apply_eq_exp_smul_standardSemigroupGenerator hP ht]
  open scoped Matrix.Norms.Operator in
  rw [Matrix.det_exp, Matrix.trace_smul, smul_eq_mul, Real.exp_eq_exp_ℝ]

/-- Every transition matrix `P t` (`t ≥ 0`) of a standard stochastic semigroup has strictly
positive determinant. -/
theorem det_pos_of_isStandardStochasticSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 ≤ t) : 0 < (P t).det := by
  rw [det_of_isStandardStochasticSemigroup hP ht]; exact Real.exp_pos _

/-- Every transition matrix `P t` (`t ≥ 0`) of a standard stochastic semigroup has determinant at
most `1`. -/
theorem det_le_one_of_isStandardStochasticSemigroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 ≤ t) : (P t).det ≤ 1 := by
  rw [det_of_isStandardStochasticSemigroup hP ht, Real.exp_le_one_iff]
  refine mul_nonpos_of_nonneg_of_nonpos ht ?_
  rw [Matrix.trace]
  exact Finset.sum_nonpos fun i _ ↦
    (isMarkovGenerator_standardSemigroupGenerator hP).diag_nonpos i

/-- Continuous one-parameter subgroup `t ↦ exp (t • Q)` in `Matrix.stochasticGroup S` extending a
standard stochastic semigroup `hP` to all `t : ℝ`. -/
noncomputable def standardSemigroupOneParameterSubgroup {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) :
    ContinuousMonoidHom (Multiplicative ℝ) (Matrix.stochasticGroup S) where
  toFun x := ⟨(Matrix.isUnit_exp (Multiplicative.toAdd x • standardSemigroupGenerator hP)).unit,
    Matrix.isUnit_exp_smul_mem_stochasticGroup_of_row_sum_eq_zero
      (isMarkovGenerator_standardSemigroupGenerator hP).row_sum (Multiplicative.toAdd x)⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' x y := Subtype.ext (Units.ext (by
    rw [Subgroup.coe_mul, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec]
    exact Matrix.exp_add_smul (standardSemigroupGenerator hP) _ _))
  continuous_toFun := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
    · have hfn : (Units.val ∘ fun x : Multiplicative ℝ ↦
          (Matrix.isUnit_exp (Multiplicative.toAdd x • standardSemigroupGenerator hP)).unit) =
          fun x ↦ NormedSpace.exp (Multiplicative.toAdd x • standardSemigroupGenerator hP) :=
        funext fun _ ↦ IsUnit.unit_spec _
      rw [hfn]
      exact (Matrix.continuous_exp_smul (standardSemigroupGenerator hP)).comp continuous_toAdd
    · refine Continuous.congr
        ((Matrix.continuous_exp_smul (standardSemigroupGenerator hP)).comp
          (continuous_neg.comp continuous_toAdd)) fun x ↦ ?_
      dsimp only [Function.comp_apply]
      have hinv : (Matrix.isUnit_exp
          (Multiplicative.toAdd x • standardSemigroupGenerator hP)).unit⁻¹ =
          (Matrix.isUnit_exp
            ((-Multiplicative.toAdd x) • standardSemigroupGenerator hP)).unit :=
        inv_eq_of_mul_eq_one_right (Units.ext (by
          rw [Units.val_mul, Units.val_one, IsUnit.unit_spec, IsUnit.unit_spec, neg_smul]
          open scoped Matrix.Norms.Operator in
          exact Matrix.exp_mul_exp_neg (Multiplicative.toAdd x • standardSemigroupGenerator hP)))
      exact (IsUnit.unit_spec _).symm.trans (congrArg Units.val hinv.symm)

@[simp] theorem coe_standardSemigroupOneParameterSubgroup_apply {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) (t : ℝ) :
    (((standardSemigroupOneParameterSubgroup hP (Multiplicative.ofAdd t) :
        Matrix.stochasticGroup S) : GL S ℝ) : Matrix S S ℝ) =
      NormedSpace.exp (t • standardSemigroupGenerator hP) := IsUnit.unit_spec _

/-- For `t ≥ 0`, `standardSemigroupOneParameterSubgroup hP` evaluates to `P t`. -/
theorem coe_standardSemigroupOneParameterSubgroup_of_nonneg {P : ℝ → Matrix S S ℝ}
    (hP : IsStandardStochasticSemigroup P) {t : ℝ} (ht : 0 ≤ t) :
    (((standardSemigroupOneParameterSubgroup hP (Multiplicative.ofAdd t) :
        Matrix.stochasticGroup S) : GL S ℝ) : Matrix S S ℝ) = P t := by
  rw [coe_standardSemigroupOneParameterSubgroup_apply,
    ← apply_eq_exp_smul_standardSemigroupGenerator hP ht]

/-- Induced continuous one-parameter subgroup in `Matrix.realAffineSubgroup n` associated to a
standard stochastic semigroup on `Fin (n + 1)` via Poole's isomorphism. -/
noncomputable def standardSemigroupAffineOneParameterSubgroup {n : ℕ}
    {P : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hP : IsStandardStochasticSemigroup P) :
    ContinuousMonoidHom (Multiplicative ℝ) (Matrix.realAffineSubgroup n) :=
  ContinuousMonoidHom.comp
    ⟨(Matrix.stochasticGroupContinuousMulEquivAffine n).toMulEquiv.toMonoidHom,
      (Matrix.stochasticGroupContinuousMulEquivAffine n).continuous⟩
    (standardSemigroupOneParameterSubgroup hP)

@[simp] theorem standardSemigroupAffineOneParameterSubgroup_apply {n : ℕ}
    {P : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hP : IsStandardStochasticSemigroup P) (t : ℝ) :
    standardSemigroupAffineOneParameterSubgroup hP (Multiplicative.ofAdd t) =
      Matrix.stochasticGroupContinuousMulEquivAffine n
        (standardSemigroupOneParameterSubgroup hP (Multiplicative.ofAdd t)) := (rfl)
end BremaudTheorem

/-! ### 4. Sharpness of right-continuity at zero -/

section RightContinuitySharpness
/-- Discontinuous transition semigroup on `Fin 2`: equal to `1` for `t ≤ 0` and equal to the
idempotent uniform matrix with all entries `1 / 2` for `t > 0`. -/
noncomputable def discontinuousUniformSemigroupFinTwo (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if t ≤ 0 then 1 else Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.discontinuousUniformSemigroupFinTwo`. -/
theorem discontinuousUniformSemigroupFinTwo_def (t : ℝ) :
    discontinuousUniformSemigroupFinTwo t =
      if t ≤ 0 then 1 else Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := (rfl)

/-- **Sharpness of right-continuity at `0`:** `discontinuousUniformSemigroupFinTwo` is a
row-stochastic matrix transition semigroup on `ℝ≥0`, yet fails right-continuity at `0` (hence is
not a standard stochastic semigroup) and is singular for all `t > 0`. -/
theorem not_isStandardStochasticSemigroup_discontinuousUniformSemigroupFinTwo :
    IsMatrixTransitionSemigroup (fun t : NNReal ↦ discontinuousUniformSemigroupFinTwo t) ∧
      ¬ IsStandardStochasticSemigroup discontinuousUniformSemigroupFinTwo ∧
      ∀ t : ℝ, 0 < t → ¬ IsUnit (discontinuousUniformSemigroupFinTwo t) := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  have hU_stoch : IsStochasticMatrix U :=
    ⟨fun _ _ ↦ by norm_num [U], fun i ↦ by fin_cases i <;> norm_num [U, Fin.sum_univ_two]⟩
  have hU_idem : U * U = U := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hsemi : IsMatrixTransitionSemigroup
      (fun t : NNReal ↦ discontinuousUniformSemigroupFinTwo t) := by
    refine ⟨by simp [discontinuousUniformSemigroupFinTwo], fun s t ↦ ?_, fun t ↦ ?_⟩
    · by_cases hs : (s : ℝ) ≤ 0 <;> by_cases ht : (t : ℝ) ≤ 0
      · simp [discontinuousUniformSemigroupFinTwo, le_antisymm hs s.coe_nonneg,
          le_antisymm ht t.coe_nonneg]
      · simp [discontinuousUniformSemigroupFinTwo, le_antisymm hs s.coe_nonneg, ht]
      · simp [discontinuousUniformSemigroupFinTwo, le_antisymm ht t.coe_nonneg, hs]
      · have hst : ¬ ((s : ℝ) + (t : ℝ)) ≤ 0 :=
          not_le.mpr (add_pos (lt_of_not_ge hs) (lt_of_not_ge ht))
        simpa [discontinuousUniformSemigroupFinTwo, hs, ht, hst, NNReal.coe_add, U] using
          hU_idem.symm
    · by_cases ht : (t : ℝ) ≤ 0
      · simp only [discontinuousUniformSemigroupFinTwo, ht, ↓reduceIte]
        exact isStochasticMatrix_one
      · simp only [discontinuousUniformSemigroupFinTwo, ht, ↓reduceIte]
        exact hU_stoch
  have hsing : ∀ t : ℝ, 0 < t → ¬ IsUnit (discontinuousUniformSemigroupFinTwo t) := by
    intro t ht hunit
    have hval : discontinuousUniformSemigroupFinTwo t = U := by
      simp [discontinuousUniformSemigroupFinTwo, not_le.mpr ht, U]
    rw [hval, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hunit
    exact hunit (by norm_num [U, Matrix.det_fin_two])
  exact ⟨hsemi, fun hstd ↦ hsing 1 zero_lt_one
    (isUnit_of_standard_matrix_semigroup hstd.zero (fun _ _ hs ht ↦ hstd.add hs ht)
      hstd.tendsto_nhdsWithin_zero zero_le_one), hsing⟩
end RightContinuitySharpness

/-! ### 5. Time-reversed Markov generators and detailed balance -/

section TimeReversal
variable {S : Type*}

/-- The $\pi$-time-reversed matrix $Q^*$ of $Q \in M_S(\mathbb{R})$ with respect to a weight vector
$\pi : S \to \mathbb{R}$, defined entrywise by $Q^*_{ij} = (\pi_j / \pi_i) Q_{ji}$. -/
noncomputable def timeReversedGenerator (π : S → ℝ) (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ (π j / π i) * Q j i

/-- Definitional unfolding of `ProbabilityTheory.timeReversedGenerator`. -/
theorem timeReversedGenerator_def (π : S → ℝ) (Q : Matrix S S ℝ) :
    timeReversedGenerator π Q = Matrix.of fun i j ↦ (π j / π i) * Q j i := (rfl)

@[simp, grind =] theorem timeReversedGenerator_apply (π : S → ℝ) (Q : Matrix S S ℝ) (i j : S) :
    timeReversedGenerator π Q i j = (π j / π i) * Q j i := (rfl)

/-- Time reversal with respect to a strictly positive vector `π` is an involution:
`timeReversedGenerator π (timeReversedGenerator π Q) = Q`. -/
theorem timeReversedGenerator_involutive {π : S → ℝ} (hπ : ∀ i : S, 0 < π i) (Q : Matrix S S ℝ) :
    timeReversedGenerator π (timeReversedGenerator π Q) = Q := by
  ext i j; rw [timeReversedGenerator_apply, timeReversedGenerator_apply]
  have hi : π i ≠ 0 := (hπ i).ne'; have hj : π j ≠ 0 := (hπ j).ne'; field_simp [hi, hj]

/-- Detailed-balance characterization: for a strictly positive vector `π`,
`timeReversedGenerator π Q = Q` holds if and only if `π i * Q i j = π j * Q j i` for all `i, j`. -/
theorem timeReversedGenerator_eq_self_iff {π : S → ℝ} (hπ : ∀ i : S, 0 < π i) (Q : Matrix S S ℝ) :
    timeReversedGenerator π Q = Q ↔ ∀ i j : S, π i * Q i j = π j * Q j i := by
  rw [← Matrix.ext_iff]; refine forall₂_congr fun i j ↦ ?_; rw [timeReversedGenerator_apply]
  have hi : π i ≠ 0 := (hπ i).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc π i * Q i j = π i * ((π j / π i) * Q j i) := by rw [h]
      _ = π j * Q j i := by field_simp [hi]
  · calc (π j / π i) * Q j i = (π j * Q j i) / π i := by ring
      _ = (π i * Q i j) / π i := by rw [h]
      _ = Q i j := mul_div_cancel_left₀ (Q i j) hi

section FiniteState
variable [Fintype S]
/-- If `Q` is a Markov generator and `π` is a strictly positive stationary vector (`π ᵥ* Q = 0`),
then `timeReversedGenerator π Q` is a Markov generator. -/
theorem isMarkovGenerator_timeReversedGenerator {π : S → ℝ} (hπ_pos : ∀ i : S, 0 < π i)
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (hπ_stat : π ᵥ* Q = 0) :
    (timeReversedGenerator π Q).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ mul_nonneg (div_nonneg (hπ_pos j).le (hπ_pos i).le) (hQ.offDiag hij.symm),
    fun i ↦ ?_⟩
  have hstat_i : ∑ j : S, π j * Q j i = 0 := congr_fun hπ_stat i
  calc
    ∑ j : S, timeReversedGenerator π Q i j = (π i)⁻¹ * ∑ j : S, π j * Q j i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [timeReversedGenerator_apply]; ring
    _ = 0 := by rw [hstat_i, mul_zero]

/-- If every row of `Q` sums to `0` and `∀ i, 0 < π i`, then `π` is stationary for
`timeReversedGenerator π Q` (`π ᵥ* timeReversedGenerator π Q = 0`). -/
theorem vecMul_timeReversedGenerator_eq_zero {π : S → ℝ} (hπ_pos : ∀ i : S, 0 < π i)
    {Q : Matrix S S ℝ} (hrow : ∀ i : S, ∑ j : S, Q i j = 0) :
    π ᵥ* timeReversedGenerator π Q = 0 := by
  ext j; rw [Pi.zero_apply, vecMul, dotProduct]
  calc
    ∑ i : S, π i * timeReversedGenerator π Q i j = ∑ i : S, π j * Q j i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [timeReversedGenerator_apply]; have hi : π i ≠ 0 := (hπ_pos i).ne'; field_simp [hi]
    _ = π j * ∑ i : S, Q j i := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hrow j, mul_zero]

section Decidable
variable [DecidableEq S]
/-- Diagonal similarity identity `Diag(π) * Q* = Qᵀ * Diag(π)` when `∀ i, 0 < π i`. -/
theorem diagonal_mul_timeReversedGenerator {π : S → ℝ} (hπ : ∀ i : S, 0 < π i)
    (Q : Matrix S S ℝ) :
    Matrix.diagonal π * timeReversedGenerator π Q = Qᵀ * Matrix.diagonal π := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, timeReversedGenerator_apply, transpose_apply]
  have hne : π i ≠ 0 := (hπ i).ne'; field_simp [hne]

/-- **Semigroup adjointness of `timeReversedGenerator`:** for every strictly positive `π` and every
`t : ℝ`, `π i * exp (t • timeReversedGenerator π Q) i j = π j * exp (t • Q) j i`. -/
theorem mul_exp_smul_timeReversedGenerator {π : S → ℝ} (hπ_pos : ∀ i : S, 0 < π i)
    (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    π i * NormedSpace.exp (t • timeReversedGenerator π Q) i j =
      π j * NormedSpace.exp (t • Q) j i := by
  let D : GL S ℝ :=
    { val := Matrix.diagonal π
      inv := Matrix.diagonal fun k ↦ (π k)⁻¹
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one (n := S) (α := ℝ) with k; exact mul_inv_cancel₀ (hπ_pos k).ne'
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one (n := S) (α := ℝ) with k; exact inv_mul_cancel₀ (hπ_pos k).ne' }
  have hconj : t • timeReversedGenerator π Q = (D⁻¹).val * (t • Q)ᵀ * D.val := by
    ext a b
    have h1 : (t • timeReversedGenerator π Q) a b = t * ((π b / π a) * Q b a) := rfl
    have h2 : ((D⁻¹).val * (t • Q)ᵀ * D.val) a b = (π a)⁻¹ * (t * Q b a) * π b := by
      change (Matrix.diagonal (fun k ↦ (π k)⁻¹) * (t • Q)ᵀ * Matrix.diagonal π) a b = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h1, h2]; ring
  have hexp : NormedSpace.exp (t • timeReversedGenerator π Q) =
      (D⁻¹).val * (NormedSpace.exp (t • Q))ᵀ * D.val := by
    rw [hconj, Matrix.exp_units_conj' D (t • Q)ᵀ, Matrix.exp_transpose]
  have hmul : D.val * NormedSpace.exp (t • timeReversedGenerator π Q) =
      (NormedSpace.exp (t • Q))ᵀ * D.val := by
    rw [hexp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul]
  have hij := congr_fun (congr_fun hmul i) j
  change (Matrix.diagonal π * NormedSpace.exp (t • timeReversedGenerator π Q)) i j =
    ((NormedSpace.exp (t • Q))ᵀ * Matrix.diagonal π) i j at hij
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, transpose_apply] at hij
  linarith

/-- If `Q` is a Markov generator and `π` is a strictly positive stationary vector (`π ᵥ* Q = 0`),
then `t ↦ NormedSpace.exp (t • timeReversedGenerator π Q)` is a standard stochastic semigroup. -/
theorem isStandardStochasticSemigroup_exp_smul_timeReversedGenerator {π : S → ℝ}
    (hπ_pos : ∀ i : S, 0 < π i) {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (hπ_stat : π ᵥ* Q = 0) :
    IsStandardStochasticSemigroup (fun t : ℝ ↦ NormedSpace.exp (t • timeReversedGenerator π Q)) :=
  isStandardStochasticSemigroup_exp_smul (isMarkovGenerator_timeReversedGenerator hπ_pos hQ hπ_stat)

/-- **Semigroup detailed-balance equivalence:** for a strictly positive vector `π`, the exponential
semigroup `exp (t • Q)` satisfies detailed balance for all `t ≥ 0` if and only if `Q` satisfies
detailed balance `π i * Q i j = π j * Q j i` for all `i, j`. -/
theorem forall_exp_smul_detailedBalance_iff {π : S → ℝ} (hπ_pos : ∀ i : S, 0 < π i)
    (Q : Matrix S S ℝ) :
    (∀ t : ℝ, 0 ≤ t → ∀ i j : S,
      π i * NormedSpace.exp (t • Q) i j = π j * NormedSpace.exp (t • Q) j i) ↔
      ∀ i j : S, π i * Q i j = π j * Q j i := by
  rw [← timeReversedGenerator_eq_self_iff hπ_pos Q]
  refine ⟨fun h ↦ ?_, fun hQ t _ i j ↦ ?_⟩
  · have hexp_eq : ∀ t : ℝ, 0 ≤ t →
        NormedSpace.exp (t • timeReversedGenerator π Q) = NormedSpace.exp (t • Q) := fun t ht ↦
      Matrix.ext fun i j ↦ mul_left_cancel₀ (hπ_pos i).ne'
        ((mul_exp_smul_timeReversedGenerator hπ_pos Q t i j).trans (h t ht i j).symm)
    exact (existsUnique_generator_of_standard_matrix_semigroup
      (P := fun t : ℝ ↦ NormedSpace.exp (t • Q))
      (by simp) (fun s t _ _ ↦ Matrix.exp_add_smul Q s t)
      (((by simpa using (Matrix.continuous_exp_smul Q).tendsto 0 :
        Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Q)) (𝓝 0) (𝓝 1))).mono_left
        nhdsWithin_le_nhds)).unique (fun t ht ↦ (hexp_eq t ht).symm) (fun _ _ ↦ rfl)
  · have hrev := mul_exp_smul_timeReversedGenerator hπ_pos Q t i j
    rwa [hQ] at hrev
end Decidable
end FiniteState
end TimeReversal

/-! ### 6. Non-reversible three-cycle witness on `Fin 3` -/

section CycleWitness
/-- Directed unit-rate three-cycle Markov generator $0 \to 1 \to 2 \to 0$ on `Fin 3`, with diagonal
`-1` and unit rate along `(i + 1) mod 3`. -/
def cycleGeneratorFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else if j = i + 1 then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.cycleGeneratorFinThree`. -/
theorem cycleGeneratorFinThree_def :
    cycleGeneratorFinThree =
      Matrix.of fun i j : Fin 3 ↦ if i = j then -1 else if j = i + 1 then 1 else 0 := (rfl)

@[simp, grind =] theorem cycleGeneratorFinThree_apply (i j : Fin 3) :
    cycleGeneratorFinThree i j = if i = j then -1 else if j = i + 1 then 1 else 0 := (rfl)

/-- `ProbabilityTheory.cycleGeneratorFinThree` is a Markov generator with uniform stationary vector
`(1 / 3, 1 / 3, 1 / 3)` whose time reversal is a Markov generator strictly distinct from itself. -/
theorem timeReversedGenerator_cycleGeneratorFinThree_ne :
    let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
    cycleGeneratorFinThree.IsMarkovGenerator ∧
      π ᵥ* cycleGeneratorFinThree = 0 ∧
      (timeReversedGenerator π cycleGeneratorFinThree).IsMarkovGenerator ∧
      timeReversedGenerator π cycleGeneratorFinThree ≠ cycleGeneratorFinThree := by
  intro π
  have hQ : cycleGeneratorFinThree.IsMarkovGenerator := by
    rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [cycleGeneratorFinThree_apply]
      split_ifs with h1 <;> [exact absurd h1 hij; norm_num; norm_num]
    · fin_cases i <;> norm_num [cycleGeneratorFinThree_apply, Fin.sum_univ_three]
  have hstat : π ᵥ* cycleGeneratorFinThree = 0 := by
    ext j; fin_cases j <;>
      norm_num [π, vecMul, dotProduct, cycleGeneratorFinThree_apply, Fin.sum_univ_three]
  have hpos : ∀ i : Fin 3, 0 < π i := fun _ ↦ by norm_num [π]
  refine ⟨hQ, hstat, isMarkovGenerator_timeReversedGenerator hpos hQ hstat, fun heq ↦ ?_⟩
  have h01 := congr_fun (congr_fun heq 0) 1
  norm_num [π, timeReversedGenerator_apply, cycleGeneratorFinThree_apply] at h01
end CycleWitness

end ProbabilityTheory
