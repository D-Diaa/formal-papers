module

public import PaperLib.InformationTheory.KullbackLeibler.SigmaFiniteGibbs.Defs
public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy

import Mathlib.Analysis.PSeries
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Variational Theory of Gibbs Measures over σ-Finite Reference Measures

This module develops the ERM-RER variational principle, the converse exhaustion theorem for
bounded-below losses, the KL-ball constrained empirical risk minimization theorem, and the
finite-reference automatic regularity theorem together with a heavy-tailed $\sigma$-finite
counterexample.

## Main results

- `PaperLib.InformationTheory.sigmaFiniteKL_gibbsMeasure_ne_top`,
  `PaperLib.InformationTheory.integrable_loss_of_sigmaFiniteKL_gibbsMeasure_ne_top`: equivalence
  between finite $\sigma$-finite KL divergence $D(\gamma_{Q,\lambda^{-1},L} \Vert Q)$ and loss
  integrability $L \in L^1(\gamma_{Q,\lambda^{-1},L})$.
- `PaperLib.InformationTheory.ermRerObj_eq_neg_mul_logPartition_add_klDiv`,
  `PaperLib.InformationTheory.neg_mul_logPartition_le_ermRerObj`,
  `PaperLib.InformationTheory.ermRerObj_gibbsMeasure`,
  `PaperLib.InformationTheory.isErmRerMinimizer_gibbsMeasure`,
  `PaperLib.InformationTheory.isErmRerMinimizer_iff_eq_gibbsMeasure`: exact free-energy KL gap
  identity, global lower bound, attainment, and unique optimality of `MeasureTheory.gibbsMeasure`.
- `PaperLib.InformationTheory.integrable_exp_and_eq_gibbsMeasure_of_isErmRerMinimizer`: converse
  ERM-RER characterization via finite exhaustions $Q|_{E_N}$ for bounded-below losses.
- `PaperLib.InformationTheory.isKLBallMinimizer_iff_eq_gibbsMeasure`: unique optimality of the
  Gibbs measure for the KL-ball constrained ERM problem.
- `PaperLib.InformationTheory.integrable_exp_and_loss_of_isFiniteMeasure`,
  `PaperLib.InformationTheory.isErmRerMinimizer_of_isFiniteMeasure`,
  `PaperLib.InformationTheory.isErmRerMinimizer_iff_eq_gibbsMeasure_of_isFiniteMeasure`,
  `PaperLib.InformationTheory.exists_sigmaFinite_integrable_exp_not_integrable_loss`: automatic
  integrability and unique minimization for finite references, contrasted with a heavy-tailed
  $\sigma$-finite counterexample having no unconstrained ERM-RER minimizer.

## References

- Monroe D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, II*, Comm. Pure Appl. Math. 28 (1975), 279–301,
  doi:10.1002/cpa.3160280206.
- Imre Csiszár, *I-Divergence Geometry of Probability Distributions and Minimization Problems*,
  Ann. Probab. 3 (1975), no. 1, 146–158, doi:10.1214/aop/1176996454.
- Paul Dupuis and Richard S. Ellis, *A Weak Convergence Approach to the Theory of Large
  Deviations*, Wiley, 1997, doi:10.1002/9781118165904.
- Dénes Petz, G. A. Raggio, and André F. Verbeure, *Asymptotics of Varadhan-type and the Gibbs
  variational principle*, Comm. Math. Phys. (1989), doi:10.1007/bf01217806.
-/

public section

open MeasureTheory
open _root_.InformationTheory
open scoped ENNReal

namespace PaperLib.InformationTheory

section Helpers

variable {α : Type*} [MeasurableSpace α]

private lemma llr_gibbsMeasure_ae {Q : Measure α} {lam : ℝ} {L : α → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q) :
    MeasureTheory.llr (MeasureTheory.gibbsMeasure Q lam⁻¹ L) Q =ᵐ[
        MeasureTheory.gibbsMeasure Q lam⁻¹ L]
      fun x ↦ -(lam⁻¹ * L x) - MeasureTheory.logPartition Q lam⁻¹ L := by
  rw [MeasureTheory.llr_def]
  exact (MeasureTheory.gibbsMeasure_absolutelyContinuous Q lam⁻¹ L).ae_eq
    (MeasureTheory.log_rnDeriv_gibbsMeasure_self hZ)

private lemma integrable_exp_and_loss_of_isFiniteMeasure_aux {Q : Measure α} [IsFiniteMeasure Q]
    {lam c : ℝ} {L : α → ℝ} (hlam : 0 < lam) (hLm : AEMeasurable L Q)
    (hLc : ∀ᵐ x ∂Q, c ≤ L x) :
    Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q ∧
      Integrable L (MeasureTheory.gibbsMeasure Q lam⁻¹ L) := by
  have hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q := by
    refine Integrable.of_bound ((hLm.const_mul lam⁻¹).neg.exp.aestronglyMeasurable)
      (Real.exp (-(lam⁻¹ * c))) ?_
    filter_upwards [hLc] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hlam.le)))
  refine ⟨hZ, (MeasureTheory.integrable_gibbsMeasure_iff hZ L).mpr ?_⟩
  have hdiff : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x)) * (L x - c)) Q := by
    refine Integrable.of_bound
      ((hZ.1.mul (hLm.sub aemeasurable_const).aestronglyMeasurable))
      (lam * Real.exp (-(lam⁻¹ * c))) ?_
    filter_upwards [hLc] with x hx
    have hsub : 0 ≤ L x - c := sub_nonneg.mpr hx
    have hexp_u : lam⁻¹ * (L x - c) ≤ Real.exp (lam⁻¹ * (L x - c)) :=
      le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
    have hmul_u : lam⁻¹ * (L x - c) * Real.exp (-(lam⁻¹ * (L x - c))) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_one_of_le₀ hexp_u (Real.exp_pos _).le
    have hprod_nonneg : 0 ≤ Real.exp (-(lam⁻¹ * L x)) * (L x - c) :=
      mul_nonneg (Real.exp_pos _).le hsub
    rw [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg]
    have hdecomp : Real.exp (-(lam⁻¹ * L x)) * (L x - c) =
        lam * Real.exp (-(lam⁻¹ * c)) * (lam⁻¹ * (L x - c) * Real.exp (-(lam⁻¹ * (L x - c)))) := by
      have hexp_split : Real.exp (-(lam⁻¹ * L x)) =
          Real.exp (-(lam⁻¹ * c)) * Real.exp (-(lam⁻¹ * (L x - c))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_split]
      have hlam0 : lam ≠ 0 := hlam.ne'
      field_simp
    rw [hdecomp]
    exact mul_le_of_le_one_right (mul_nonneg hlam.le (Real.exp_pos _).le) hmul_u
  have hc_int : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x)) * c) Q := hZ.mul_const c
  refine (hdiff.add hc_int).congr (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, smul_eq_mul]
  ring

end Helpers

section GapAndOptimality

variable {α : Type*} [MeasurableSpace α]

/-- Evaluation of the ERM-RER objective at the Gibbs measure $\gamma_{Q,\lambda^{-1},L}$ when
$L \in L^1(\gamma_{Q,\lambda^{-1},L})$ and $\lambda \neq 0$. -/
theorem ermRerObj_gibbsMeasure {Q : Measure α} [NeZero Q] {lam : ℝ} {L : α → ℝ} (hlam : lam ≠ 0)
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q)
    (hLg : Integrable L (MeasureTheory.gibbsMeasure Q lam⁻¹ L)) :
    ermRerObj Q lam L (MeasureTheory.gibbsMeasure Q lam⁻¹ L) =
      ((-lam * MeasureTheory.logPartition Q lam⁻¹ L : ℝ) : WithTop ℝ) := by
  have hprobG : IsProbabilityMeasure (MeasureTheory.gibbsMeasure Q lam⁻¹ L) :=
    MeasureTheory.isProbabilityMeasure_gibbsMeasure hZ
  have hGQ : MeasureTheory.gibbsMeasure Q lam⁻¹ L ≪ Q :=
    MeasureTheory.gibbsMeasure_absolutelyContinuous Q lam⁻¹ L
  have hllrG : Integrable (MeasureTheory.llr (MeasureTheory.gibbsMeasure Q lam⁻¹ L) Q)
      (MeasureTheory.gibbsMeasure Q lam⁻¹ L) :=
    (integrable_congr (llr_gibbsMeasure_ae hZ).symm).mp
      (((hLg.const_mul lam⁻¹).neg).sub (integrable_const _))
  rw [ermRerObj_of_integrable hLg hGQ hllrG, WithTop.coe_eq_coe,
    integral_congr_ae (llr_gibbsMeasure_ae hZ),
    integral_sub (f := fun x ↦ -(lam⁻¹ * L x))
      (g := fun _ ↦ MeasureTheory.logPartition Q lam⁻¹ L)
      (hLg.const_mul lam⁻¹).neg (integrable_const _),
    integral_neg, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- If the loss $L$ is integrable against the Gibbs measure $\gamma_{Q,\lambda^{-1},L}$ and
$\lambda \neq 0$, then the $\sigma$-finite relative entropy $D(\gamma_{Q,\lambda^{-1},L} \Vert Q)$
is finite. -/
theorem sigmaFiniteKL_gibbsMeasure_ne_top {Q : Measure α} [NeZero Q] {lam : ℝ} {L : α → ℝ}
    (hlam : lam ≠ 0) (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q)
    (hLg : Integrable L (MeasureTheory.gibbsMeasure Q lam⁻¹ L)) :
    sigmaFiniteKL (MeasureTheory.gibbsMeasure Q lam⁻¹ L) Q ≠ ⊤ := by
  have hne : ermRerObj Q lam L (MeasureTheory.gibbsMeasure Q lam⁻¹ L) ≠ ⊤ := by
    rw [ermRerObj_gibbsMeasure hlam hZ hLg]
    exact WithTop.coe_ne_top
  exact (ermRerObj_ne_top_iff_sigmaFiniteKL.mp hne).2

/-- Conversely, if $D(\gamma_{Q,\lambda^{-1},L} \Vert Q)$ is finite and $\lambda \neq 0$, then
the loss $L$ is integrable against the Gibbs measure $\gamma_{Q,\lambda^{-1},L}$. -/
theorem integrable_loss_of_sigmaFiniteKL_gibbsMeasure_ne_top {Q : Measure α} {lam : ℝ}
    {L : α → ℝ} (hlam : lam ≠ 0) (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q)
    (hkl : sigmaFiniteKL (MeasureTheory.gibbsMeasure Q lam⁻¹ L) Q ≠ ⊤) :
    Integrable L (MeasureTheory.gibbsMeasure Q lam⁻¹ L) := by
  have hllr := (sigmaFiniteKL_ne_top_iff.mp hkl).2
  have hsub : Integrable
      (fun x ↦ -(lam⁻¹ * L x) - MeasureTheory.logPartition Q lam⁻¹ L)
      (MeasureTheory.gibbsMeasure Q lam⁻¹ L) :=
    (integrable_congr (llr_gibbsMeasure_ae hZ)).mp hllr
  have hneg : Integrable (fun x ↦ -(lam⁻¹ * L x)) (MeasureTheory.gibbsMeasure Q lam⁻¹ L) :=
    (hsub.add (integrable_const (MeasureTheory.logPartition Q lam⁻¹ L))).congr
      (.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)
  refine (hneg.neg.const_mul lam).congr (.of_forall fun x ↦ ?_)
  simp only [Pi.neg_apply, neg_neg]
  rw [← mul_assoc, mul_inv_cancel₀ hlam, one_mul]

/-- **Free-energy KL gap identity**: whenever `ermRerObj Q lam L P ≠ ⊤`, the KL divergence
`klDiv P (gibbsMeasure Q lam⁻¹ L)` is finite and `ermRerObj Q lam L P` equals
`-\lambda \log Z_Q(\lambda^{-1}, L) + \lambda D_{\mathrm{KL}}(P \Vert \gamma_{Q,\lambda^{-1},L})`.
-/
theorem ermRerObj_eq_neg_mul_logPartition_add_klDiv {Q : Measure α} [NeZero Q] {P : Measure α}
    [IsProbabilityMeasure P] {lam : ℝ} {L : α → ℝ} (hlam : 0 < lam)
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q)
    (hP : ermRerObj Q lam L P ≠ ⊤) :
    klDiv P (MeasureTheory.gibbsMeasure Q lam⁻¹ L) ≠ ⊤ ∧
      ermRerObj Q lam L P =
        ((-lam * MeasureTheory.logPartition Q lam⁻¹ L +
          lam * (klDiv P (MeasureTheory.gibbsMeasure Q lam⁻¹ L)).toReal : ℝ) : WithTop ℝ) := by
  obtain ⟨hLP, hPQ, hllrPQ⟩ := ermRerObj_ne_top_iff.mp hP
  have hsigQ : SigmaFinite Q := MeasureTheory.sigmaFinite_of_integrable_exp hZ
  have hprobG : IsProbabilityMeasure (MeasureTheory.gibbsMeasure Q lam⁻¹ L) :=
    MeasureTheory.isProbabilityMeasure_gibbsMeasure hZ
  have hPG : P ≪ MeasureTheory.gibbsMeasure Q lam⁻¹ L :=
    hPQ.trans (MeasureTheory.absolutelyContinuous_gibbsMeasure hZ)
  have hllr_eq : MeasureTheory.llr P (MeasureTheory.gibbsMeasure Q lam⁻¹ L) =ᵐ[P]
      fun x ↦ lam⁻¹ * L x + MeasureTheory.logPartition Q lam⁻¹ L + MeasureTheory.llr P Q x := by
    have htilt := MeasureTheory.llr_tilted_right (μ := P) (ν := Q) hPQ hZ
    rw [← MeasureTheory.gibbsMeasure_def, ← MeasureTheory.gibbsPartition_def,
      ← MeasureTheory.logPartition_def] at htilt
    filter_upwards [htilt] with x hx
    simpa [neg_neg] using hx
  have hllrPG : Integrable (MeasureTheory.llr P (MeasureTheory.gibbsMeasure Q lam⁻¹ L)) P :=
    (integrable_congr hllr_eq.symm).mp
      (((hLP.const_mul lam⁻¹).add (integrable_const _)).add hllrPQ)
  have hkl_ne : klDiv P (MeasureTheory.gibbsMeasure Q lam⁻¹ L) ≠ ⊤ :=
    klDiv_ne_top hPG hllrPG
  refine ⟨hkl_ne, ?_⟩
  have hkl_toReal :
      (klDiv P (MeasureTheory.gibbsMeasure Q lam⁻¹ L)).toReal =
        lam⁻¹ * ∫ x, L x ∂P + MeasureTheory.logPartition Q lam⁻¹ L +
          ∫ x, MeasureTheory.llr P Q x ∂P := by
    rw [toReal_klDiv_of_measure_eq hPG (by simp), integral_congr_ae hllr_eq,
      integral_add (f := fun x ↦ lam⁻¹ * L x + MeasureTheory.logPartition Q lam⁻¹ L)
        ((hLP.const_mul lam⁻¹).add (integrable_const _)) hllrPQ,
      integral_add (f := fun x ↦ lam⁻¹ * L x) (hLP.const_mul lam⁻¹) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [ermRerObj_of_integrable hLP hPQ hllrPQ, hkl_toReal, WithTop.coe_eq_coe]
  have hlam0 : lam ≠ 0 := hlam.ne'
  field_simp
  ring

/-- **Global lower bound**: for any probability measure $P$, the ERM-RER objective is bounded
below by $-\lambda \log Z_Q(\lambda^{-1}, L)$. -/
theorem neg_mul_logPartition_le_ermRerObj {Q : Measure α} [NeZero Q] {P : Measure α}
    [IsProbabilityMeasure P] {lam : ℝ} {L : α → ℝ} (hlam : 0 < lam)
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q) :
    ((-lam * MeasureTheory.logPartition Q lam⁻¹ L : ℝ) : WithTop ℝ) ≤ ermRerObj Q lam L P := by
  by_cases hP : ermRerObj Q lam L P = ⊤
  · rw [hP]
    exact le_top
  · obtain ⟨_, heq⟩ := ermRerObj_eq_neg_mul_logPartition_add_klDiv hlam hZ hP
    rw [heq, WithTop.coe_le_coe]
    exact le_add_of_nonneg_right (mul_nonneg hlam.le ENNReal.toReal_nonneg)

/-- When $L \in L^1(\gamma_{Q,\lambda^{-1},L})$ and $\lambda > 0$, the Gibbs measure
$\gamma_{Q,\lambda^{-1},L}$ is an unconstrained ERM-RER minimizer. -/
theorem isErmRerMinimizer_gibbsMeasure {Q : Measure α} [NeZero Q] {lam : ℝ} {L : α → ℝ}
    (hlam : 0 < lam) (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q)
    (hLg : Integrable L (MeasureTheory.gibbsMeasure Q lam⁻¹ L)) :
    IsErmRerMinimizer Q lam L (MeasureTheory.gibbsMeasure Q lam⁻¹ L) := by
  refine isErmRerMinimizer_iff.mpr ⟨MeasureTheory.isProbabilityMeasure_gibbsMeasure hZ, ?_, ?_⟩
  · rw [ermRerObj_gibbsMeasure hlam.ne' hZ hLg]
    exact WithTop.coe_ne_top
  · intro R hR
    have : IsProbabilityMeasure R := hR
    rw [ermRerObj_gibbsMeasure hlam.ne' hZ hLg]
    exact neg_mul_logPartition_le_ermRerObj hlam hZ

/-- **Characterization and uniqueness of unconstrained ERM-RER minimizers**: under
$e^{-\lambda^{-1} L} \in L^1(Q)$, $L \in L^1(\gamma_{Q,\lambda^{-1},L})$, and $\lambda > 0$, a
measure $P$ is an ERM-RER minimizer if and only if $P = \gamma_{Q,\lambda^{-1},L}$. -/
theorem isErmRerMinimizer_iff_eq_gibbsMeasure {Q : Measure α} [NeZero Q] {lam : ℝ} {L : α → ℝ}
    (hlam : 0 < lam) (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q)
    (hLg : Integrable L (MeasureTheory.gibbsMeasure Q lam⁻¹ L)) {P : Measure α} :
    IsErmRerMinimizer Q lam L P ↔ P = MeasureTheory.gibbsMeasure Q lam⁻¹ L := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isErmRerMinimizer_gibbsMeasure hlam hZ hLg⟩
  have hprobP : IsProbabilityMeasure P := hmin.isProbabilityMeasure
  have hprobG : IsProbabilityMeasure (MeasureTheory.gibbsMeasure Q lam⁻¹ L) :=
    MeasureTheory.isProbabilityMeasure_gibbsMeasure hZ
  have hle := hmin.le hprobG
  obtain ⟨hkl_ne, hP_eq⟩ := ermRerObj_eq_neg_mul_logPartition_add_klDiv hlam hZ hmin.2.1
  rw [hP_eq, ermRerObj_gibbsMeasure hlam.ne' hZ hLg, WithTop.coe_le_coe] at hle
  have htoReal_zero : (klDiv P (MeasureTheory.gibbsMeasure Q lam⁻¹ L)).toReal = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hlam) ENNReal.toReal_nonneg
  have hkl_zero : klDiv P (MeasureTheory.gibbsMeasure Q lam⁻¹ L) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp htoReal_zero).resolve_right hkl_ne
  exact klDiv_eq_zero_iff.mp hkl_zero

end GapAndOptimality

section ConverseAndConstrained

variable {α : Type*} [MeasurableSpace α]

/-- **Converse ERM-RER theorem**: for a $\sigma$-finite reference measure $Q$, $\lambda > 0$, and
an a.e.-measurable loss $L$ bounded below $Q$-a.e., any unconstrained ERM-RER minimizer $P$ forces
$Q \neq 0$, $e^{-\lambda^{-1} L} \in L^1(Q)$, and $P = \gamma_{Q,\lambda^{-1},L}$. -/
theorem integrable_exp_and_eq_gibbsMeasure_of_isErmRerMinimizer {Q P : Measure α} [SigmaFinite Q]
    {lam c : ℝ} {L : α → ℝ} (hlam : 0 < lam) (hLm : AEMeasurable L Q)
    (hLc : ∀ᵐ x ∂Q, c ≤ L x) (hmin : IsErmRerMinimizer Q lam L P) :
    Q ≠ 0 ∧ Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q ∧
      P = MeasureTheory.gibbsMeasure Q lam⁻¹ L := by
  have hprobP : IsProbabilityMeasure P := hmin.isProbabilityMeasure
  obtain ⟨hLP, hPQ, hllrPQ⟩ := ermRerObj_ne_top_iff.mp hmin.2.1
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hP_univ : P Set.univ = 0 := hPQ (by simp [hQ0])
    simp at hP_univ
  have hneQ : NeZero Q := ⟨hQ_ne⟩
  set M : ℝ := ∫ x, L x ∂P + lam * ∫ x, MeasureTheory.llr P Q x ∂P
  have hP_val : ermRerObj Q lam L P = (M : WithTop ℝ) :=
    ermRerObj_of_integrable hLP hPQ hllrPQ
  have hbound : ∀ N : ℕ,
      ∫⁻ x in MeasureTheory.spanningSets Q N, ENNReal.ofReal (Real.exp (-(lam⁻¹ * L x))) ∂Q ≤
        ENNReal.ofReal (Real.exp (-(lam⁻¹ * M))) := by
    intro N
    set E := MeasureTheory.spanningSets Q N
    set QN := Q.restrict E
    set GN := MeasureTheory.gibbsMeasure QN lam⁻¹ L
    have hE_meas : MeasurableSet E := MeasureTheory.measurableSet_spanningSets Q N
    have hQN_fin : IsFiniteMeasure QN :=
      ⟨by simpa only [QN, Measure.restrict_apply_univ] using
        MeasureTheory.measure_spanningSets_lt_top Q N⟩
    by_cases hQN0 : QN = 0
    · have h_zero : ∫⁻ x in E, ENNReal.ofReal (Real.exp (-(lam⁻¹ * L x))) ∂Q = 0 := by
        change ∫⁻ x, ENNReal.ofReal (Real.exp (-(lam⁻¹ * L x))) ∂QN = 0
        rw [hQN0, lintegral_zero_measure]
      rw [h_zero]
      exact bot_le
    · have hneQN : NeZero QN := ⟨hQN0⟩
      obtain ⟨hZN, hLGN⟩ := integrable_exp_and_loss_of_isFiniteMeasure_aux (Q := QN) hlam
        (hLm.mono_measure Measure.restrict_le_self) (ae_restrict_of_ae hLc)
      have hprobGN : IsProbabilityMeasure GN := MeasureTheory.isProbabilityMeasure_gibbsMeasure hZN
      have hGN_ac_QN : GN ≪ QN := MeasureTheory.gibbsMeasure_absolutelyContinuous QN lam⁻¹ L
      have hQN_ac_Q : QN ≪ Q := Measure.restrict_le_self.absolutelyContinuous
      have hGN_ac_Q : GN ≪ Q := hGN_ac_QN.trans hQN_ac_Q
      have hllr_QN_Q : MeasureTheory.llr QN Q =ᵐ[GN] 0 := by
        have hrn := hGN_ac_Q.ae_eq (Measure.rnDeriv_restrict_self Q hE_meas)
        have hQN_compl : QN Eᶜ = 0 := by
          rw [show QN = Q.restrict E from rfl, Measure.restrict_apply hE_meas.compl,
            Set.compl_inter_self, measure_empty]
        have hmem : ∀ᵐ x ∂GN, x ∈ E := ae_iff.mpr (hGN_ac_QN hQN_compl)
        filter_upwards [hrn, hmem] with x hx hxE
        rw [MeasureTheory.llr_def, Pi.zero_apply, show QN = Q.restrict E from rfl]
        dsimp only
        rw [hx, Set.indicator_of_mem hxE, Pi.one_apply, ENNReal.toReal_one, Real.log_one]
      have hllr_chain : MeasureTheory.llr GN Q =ᵐ[GN] MeasureTheory.llr GN QN := by
        filter_upwards [TauCeti.llr_add_llr hGN_ac_QN hGN_ac_Q, hllr_QN_Q] with x hadd hz
        simpa [Pi.add_apply, hz] using hadd.symm
      have hllr_GN_QN : Integrable (MeasureTheory.llr GN QN) GN :=
        (sigmaFiniteKL_ne_top_iff.mp
          (sigmaFiniteKL_gibbsMeasure_ne_top hlam.ne' hZN hLGN)).2
      have hllr_GN_Q : Integrable (MeasureTheory.llr GN Q) GN :=
        (integrable_congr hllr_chain.symm).mp hllr_GN_QN
      have hobj_GN : ermRerObj Q lam L GN =
          ((-lam * MeasureTheory.logPartition QN lam⁻¹ L : ℝ) : WithTop ℝ) := by
        rw [ermRerObj_of_integrable hLGN hGN_ac_Q hllr_GN_Q, integral_congr_ae hllr_chain,
          ← ermRerObj_of_integrable hLGN hGN_ac_QN hllr_GN_QN,
          ermRerObj_gibbsMeasure hlam.ne' hZN hLGN]
      have hle := hmin.le hprobGN
      rw [hP_val, hobj_GN, WithTop.coe_le_coe] at hle
      have hlog_le : MeasureTheory.logPartition QN lam⁻¹ L ≤ -(lam⁻¹ * M) := by
        have hmul : lam * MeasureTheory.logPartition QN lam⁻¹ L ≤ -M := by linarith
        have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hlam.le)
        rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at this
        linarith
      have hpart_le : MeasureTheory.gibbsPartition QN lam⁻¹ L ≤ Real.exp (-(lam⁻¹ * M)) := by
        rw [← MeasureTheory.exp_logPartition hZN]
        exact Real.exp_le_exp.mpr hlog_le
      change ∫⁻ x, ENNReal.ofReal (Real.exp (-(lam⁻¹ * L x))) ∂QN ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal hZN (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (by rwa [← MeasureTheory.gibbsPartition_def])
  have hlintegral_le :
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(lam⁻¹ * L x))) ∂Q ≤
        ENNReal.ofReal (Real.exp (-(lam⁻¹ * M))) := by
    rw [← setLIntegral_univ, ← MeasureTheory.iUnion_spanningSets Q,
      setLIntegral_iUnion_of_directed _ (MeasureTheory.monotone_spanningSets Q).directed_le]
    exact iSup_le hbound
  have hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((hLm.const_mul lam⁻¹).neg.exp.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Real.exp_pos _).le)).mp ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlintegral_le
  refine ⟨hQ_ne, hZ, ?_⟩
  have hpart_le : MeasureTheory.gibbsPartition Q lam⁻¹ L ≤ Real.exp (-(lam⁻¹ * M)) := by
    rw [MeasureTheory.gibbsPartition_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hZ (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      at hlintegral_le
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlintegral_le
  have hlog_le : MeasureTheory.logPartition Q lam⁻¹ L ≤ -(lam⁻¹ * M) := by
    rw [MeasureTheory.logPartition_def]
    have hlog := Real.log_le_log (MeasureTheory.gibbsPartition_pos hZ) hpart_le
    rwa [Real.log_exp] at hlog
  have hM_le : M ≤ -lam * MeasureTheory.logPartition Q lam⁻¹ L := by
    have := mul_le_mul_of_nonneg_left hlog_le hlam.le
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    linarith
  obtain ⟨hkl_ne, hP_eq⟩ := ermRerObj_eq_neg_mul_logPartition_add_klDiv hlam hZ hmin.2.1
  rw [hP_val, WithTop.coe_eq_coe] at hP_eq
  have htoReal_zero : (klDiv P (MeasureTheory.gibbsMeasure Q lam⁻¹ L)).toReal = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hlam) ENNReal.toReal_nonneg
  have hkl_zero : klDiv P (MeasureTheory.gibbsMeasure Q lam⁻¹ L) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp htoReal_zero).resolve_right hkl_ne
  exact klDiv_eq_zero_iff.mp hkl_zero

/-- **KL-ball constrained empirical risk minimization**: if $\lambda > 0$,
$e^{-\lambda^{-1} L} \in L^1(Q)$, and $D(\gamma_{Q,\lambda^{-1},L} \Vert Q) = \gamma$, then a
measure $P$ is a KL-ball minimizer of expected loss on $\{P : D(P \Vert Q) \le \gamma\}$ if and
only if $P = \gamma_{Q,\lambda^{-1},L}$. -/
theorem isKLBallMinimizer_iff_eq_gibbsMeasure {Q P : Measure α} [NeZero Q] {lam γ : ℝ}
    {L : α → ℝ} (hlam : 0 < lam)
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q)
    (hγ : sigmaFiniteKL (MeasureTheory.gibbsMeasure Q lam⁻¹ L) Q = (γ : WithTop ℝ)) :
    IsKLBallMinimizer Q γ L P ↔ P = MeasureTheory.gibbsMeasure Q lam⁻¹ L := by
  have hklG_ne : sigmaFiniteKL (MeasureTheory.gibbsMeasure Q lam⁻¹ L) Q ≠ ⊤ := by
    rw [hγ]
    exact WithTop.coe_ne_top
  have hLG : Integrable L (MeasureTheory.gibbsMeasure Q lam⁻¹ L) :=
    integrable_loss_of_sigmaFiniteKL_gibbsMeasure_ne_top hlam.ne' hZ hklG_ne
  have hprobG : IsProbabilityMeasure (MeasureTheory.gibbsMeasure Q lam⁻¹ L) :=
    MeasureTheory.isProbabilityMeasure_gibbsMeasure hZ
  obtain ⟨hGQ, hllrG, hint_llrG⟩ := sigmaFiniteKL_eq_coe_iff.mp hγ
  have hG_obj_real :
      ∫ x, L x ∂MeasureTheory.gibbsMeasure Q lam⁻¹ L + lam * γ =
        -lam * MeasureTheory.logPartition Q lam⁻¹ L := by
    have h1 := ermRerObj_of_integrable (lam := lam) hLG hGQ hllrG
    rw [hint_llrG, ermRerObj_gibbsMeasure hlam.ne' hZ hLG, WithTop.coe_eq_coe] at h1
    exact h1.symm
  constructor
  · intro hmin
    have hprobP : IsProbabilityMeasure P := hmin.isProbabilityMeasure
    have hLP : Integrable L P := hmin.integrable_loss
    obtain ⟨hPQ, hllrP, h_int_llrP⟩ := sigmaFiniteKL_le_coe_iff.mp hmin.sigmaFiniteKL_le
    have hle_L : ∫ x, L x ∂P ≤ ∫ x, L x ∂MeasureTheory.gibbsMeasure Q lam⁻¹ L :=
      hmin.le hprobG hLG (le_of_eq hγ)
    have hP_erm : IsErmRerMinimizer Q lam L P := by
      refine isErmRerMinimizer_iff.mpr ⟨hprobP, ermRerObj_ne_top_iff.mpr ⟨hLP, hPQ, hllrP⟩, ?_⟩
      intro R hR
      have : IsProbabilityMeasure R := hR
      refine le_trans ?_ (neg_mul_logPartition_le_ermRerObj hlam hZ)
      rw [ermRerObj_of_integrable hLP hPQ hllrP, WithTop.coe_le_coe, ← hG_obj_real]
      exact add_le_add hle_L (mul_le_mul_of_nonneg_left h_int_llrP hlam.le)
    exact (isErmRerMinimizer_iff_eq_gibbsMeasure hlam hZ hLG).mp hP_erm
  · rintro rfl
    refine isKLBallMinimizer_iff.mpr ⟨hprobG, hLG, le_of_eq hγ, fun R hR hLR hKLR ↦ ?_⟩
    have : IsProbabilityMeasure R := hR
    obtain ⟨hRQ, hllrR, h_int_llrR⟩ := sigmaFiniteKL_le_coe_iff.mp hKLR
    have hle := neg_mul_logPartition_le_ermRerObj hlam hZ (P := R) (L := L)
    rw [ermRerObj_of_integrable hLR hRQ hllrR, WithTop.coe_le_coe, ← hG_obj_real] at hle
    have hmul : lam * ∫ x, MeasureTheory.llr R Q x ∂R ≤ lam * γ :=
      mul_le_mul_of_nonneg_left h_int_llrR hlam.le
    linarith

end ConverseAndConstrained

section FiniteReferenceAndCounterexample

variable {α : Type*} [MeasurableSpace α]

/-- **Automatic regularity for finite references**: when $Q$ is a finite measure,
$\lambda > 0$, and $L$ is a.e.-measurable and bounded below $Q$-a.e., both
$e^{-\lambda^{-1} L} \in L^1(Q)$ and $L \in L^1(\gamma_{Q,\lambda^{-1},L})$ hold
automatically. -/
theorem integrable_exp_and_loss_of_isFiniteMeasure {Q : Measure α} [IsFiniteMeasure Q]
    {lam c : ℝ} {L : α → ℝ} (hlam : 0 < lam) (hLm : AEMeasurable L Q)
    (hLc : ∀ᵐ x ∂Q, c ≤ L x) :
    Integrable (fun x ↦ Real.exp (-(lam⁻¹ * L x))) Q ∧
      Integrable L (MeasureTheory.gibbsMeasure Q lam⁻¹ L) :=
  integrable_exp_and_loss_of_isFiniteMeasure_aux hlam hLm hLc

/-- For a nonzero finite reference measure $Q$, $\lambda > 0$, and an a.e.-measurable loss $L$
bounded below $Q$-a.e., the Gibbs measure $\gamma_{Q,\lambda^{-1},L}$ is an unconstrained
ERM-RER minimizer. -/
theorem isErmRerMinimizer_of_isFiniteMeasure {Q : Measure α} [IsFiniteMeasure Q] [NeZero Q]
    {lam c : ℝ} {L : α → ℝ} (hlam : 0 < lam) (hLm : AEMeasurable L Q)
    (hLc : ∀ᵐ x ∂Q, c ≤ L x) :
    IsErmRerMinimizer Q lam L (MeasureTheory.gibbsMeasure Q lam⁻¹ L) := by
  obtain ⟨hZ, hLg⟩ := integrable_exp_and_loss_of_isFiniteMeasure hlam hLm hLc
  exact isErmRerMinimizer_gibbsMeasure hlam hZ hLg

/-- For a nonzero finite reference measure $Q$, $\lambda > 0$, and an a.e.-measurable loss $L$
bounded below $Q$-a.e., a measure $P$ is an unconstrained ERM-RER minimizer if and only if
$P = \gamma_{Q,\lambda^{-1},L}$. -/
theorem isErmRerMinimizer_iff_eq_gibbsMeasure_of_isFiniteMeasure {Q : Measure α}
    [IsFiniteMeasure Q] [NeZero Q] {lam c : ℝ} {L : α → ℝ} (hlam : 0 < lam)
    (hLm : AEMeasurable L Q) (hLc : ∀ᵐ x ∂Q, c ≤ L x) {P : Measure α} :
    IsErmRerMinimizer Q lam L P ↔ P = MeasureTheory.gibbsMeasure Q lam⁻¹ L := by
  obtain ⟨hZ, hLg⟩ := integrable_exp_and_loss_of_isFiniteMeasure hlam hLm hLc
  exact isErmRerMinimizer_iff_eq_gibbsMeasure hlam hZ hLg

/-- **Heavy-tailed $\sigma$-finite counterexample**: there exist a nonzero $\sigma$-finite Borel
measure $Q$ on $\mathbb{R}$ and a nonnegative measurable loss $L : \mathbb{R} \to \mathbb{R}$ such
that $e^{-L} \in L^1(Q)$, yet $L \notin L^1(\gamma_{Q,1,L})$ and the ERM-RER problem for
$(Q, 1, L)$ admits no unconstrained minimizer. -/
theorem exists_sigmaFinite_integrable_exp_not_integrable_loss :
    ∃ (Q : Measure ℝ) (L : ℝ → ℝ),
      SigmaFinite Q ∧ NeZero Q ∧ Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧
        Integrable (fun θ ↦ Real.exp (-L θ)) Q ∧
        ¬ Integrable L (MeasureTheory.gibbsMeasure Q 1 L) ∧
        ∀ P : Measure ℝ, ¬ IsErmRerMinimizer Q 1 L P := by
  let Q : Measure ℝ :=
    Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (n : ℝ)) • Measure.dirac (n : ℝ))
  let L : ℝ → ℝ := fun θ ↦ max θ 0 + 2 * Real.log (1 + max θ 0)
  have hLmeas : Measurable L := by
    refine (measurable_id.max measurable_const).add ?_
    exact ((measurable_const.add (measurable_id.max measurable_const)).log).const_mul 2
  have hLnonneg : ∀ θ, 0 ≤ L θ := fun θ ↦ by
    have hm : 0 ≤ max θ 0 := le_max_right θ 0
    have hlog : 0 ≤ Real.log (1 + max θ 0) := Real.log_nonneg (by linarith)
    dsimp only [L]
    linarith
  have hL_nat : ∀ n : ℕ, L (n : ℝ) = (n : ℝ) + 2 * Real.log (1 + (n : ℝ)) := fun n ↦ by
    simp only [L, max_eq_left (Nat.cast_nonneg n)]
  have hexp_nat : ∀ n : ℕ,
      Real.exp (n : ℝ) * Real.exp (-L (n : ℝ)) = 1 / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    rw [hL_nat n, neg_add, Real.exp_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul, two_mul, neg_add, Real.exp_add, Real.exp_neg,
      Real.exp_log (by positivity : 0 < 1 + (n : ℝ)), ← mul_inv, ← sq]
    ring
  have hc : ∀ n : ℕ, ENNReal.ofReal (Real.exp (n : ℝ)) ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  have hZ : Integrable (fun θ ↦ Real.exp (-L θ)) Q := by
    rw [integrable_sum_dirac_iff hc]
    have hterm : (fun n : ℕ ↦
        (ENNReal.ofReal (Real.exp (n : ℝ))).toReal * ‖Real.exp (-L (n : ℝ))‖) =
        fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      ext n
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        hexp_nat n, one_div]
      push_cast
      rfl
    rw [hterm]
    exact (_root_.summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  have hZ1 : Integrable (fun θ ↦ Real.exp (-(1⁻¹ * L θ))) Q := by
    simpa [inv_one, one_mul] using hZ
  have hsig : SigmaFinite Q := MeasureTheory.sigmaFinite_of_integrable_exp hZ
  have hne : NeZero Q := by
    refine ⟨fun hQ0 ↦ ?_⟩
    have h0le : (ENNReal.ofReal (Real.exp ((0 : ℕ) : ℝ)) • Measure.dirac ((0 : ℕ) : ℝ)) Set.univ ≤
        Q Set.univ :=
      Measure.le_sum (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (n : ℝ)) • Measure.dirac (n : ℝ)) 0
        Set.univ
    simp [hQ0] at h0le
  have hnot_int : ¬ Integrable L (MeasureTheory.gibbsMeasure Q 1 L) := by
    intro hLg
    have hLg' : Integrable L (MeasureTheory.gibbsMeasure Q 1⁻¹ L) := by simpa [inv_one] using hLg
    have hprod := (MeasureTheory.integrable_gibbsMeasure_iff hZ1 L).mp hLg'
    have hsum := (integrable_sum_dirac_iff hc).mp hprod
    have hsum_shift : Summable (fun n : ℕ ↦
        (ENNReal.ofReal (Real.exp ((n + 1 : ℕ) : ℝ))).toReal *
          ‖Real.exp (-(1⁻¹ * L ((n + 1 : ℕ) : ℝ))) • L ((n + 1 : ℕ) : ℝ)‖) :=
      (_root_.summable_nat_add_iff 1).mpr hsum
    have hle_harm : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) * (1 / ((n + 2 : ℕ) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_shift
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs, smul_eq_mul,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hLnonneg _)), inv_one, one_mul, ← mul_assoc,
        hexp_nat (n + 1)]
      have hlog_nn : 0 ≤ Real.log (1 + ((n + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have hL_ge : ((n + 1 : ℕ) : ℝ) ≤ L ((n + 1 : ℕ) : ℝ) := by
        rw [hL_nat (n + 1)]
        linarith
      have hle_step : (2⁻¹ : ℝ) * (1 / ((n + 2 : ℕ) : ℝ)) ≤
          1 / ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) := by
        have hm : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
          norm_cast
          exact Nat.succ_le_succ (Nat.zero_le n)
        have hm2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        have h_lhs : (2⁻¹ : ℝ) * (1 / ((n + 2 : ℕ) : ℝ)) =
            1 / (2 * (((n + 1 : ℕ) : ℝ) + 1)) := by
          rw [hm2]
          field_simp
        have h_rhs : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          ring
        rw [h_lhs, h_rhs, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hle_step.trans (mul_le_mul_of_nonneg_left hL_ge (by positivity))
    have hharm : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ)) := by
      simpa using hle_harm.mul_left 2
    exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff 2).mp hharm)
  refine ⟨Q, L, hsig, hne, hLmeas, hLnonneg, hZ, hnot_int, fun P hmin ↦ ?_⟩
  obtain ⟨_, _, hP_eq⟩ := integrable_exp_and_eq_gibbsMeasure_of_isErmRerMinimizer zero_lt_one
    hLmeas.aemeasurable (.of_forall hLnonneg) hmin
  rw [inv_one] at hP_eq
  exact hnot_int (hP_eq ▸ hmin.integrable_loss)

end FiniteReferenceAndCounterexample

end PaperLib.InformationTheory
