module

public import PaperLib.InformationTheory.Renyi.LogHellingerCGF
public import PaperLib.InformationTheory.Quantum.Measurement.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Quantum Positive Operator-Valued Measures (POVMs) and Born-Rule CGFs

Finite-outcome POVMs `PaperLib.Matrix.POVM d Y 𝕜` (`[RCLike 𝕜]`) on `Matrix d d 𝕜`: trace bounds,
entrywise bounds, convex mixtures `POVM.mix`, compact Hausdorff topology, Born-rule outcome
measures (`outcomeMeasure`), positive-definite spectral trace inequalities and uniform
likelihood-ratio bounds (`exists_likelihoodRatio_bounds`), and discrete log-Hellinger CGFs
(`povmLogHellingerCGF`, measure bridges, `ContDiff ℝ ⊤`, joint continuity of CGF, derivatives,
and KL divergence, uniform curvature bound `exists_secondDeriv_povmLogHellingerCGF_le`).

## Main declarations

* `Matrix.POVM.nonempty`, `Matrix.POVM.re_trace_nonneg`, `Matrix.POVM.sum_re_trace_eq_card`,
  `Matrix.POVM.re_trace_le_card`, `Matrix.POVM.re_trace_pos_of_ne_zero`:
  basic trace bounds for finite-outcome POVMs.
* `Matrix.PosSemidef.norm_apply_sq_le`, `Matrix.POVM.re_diag_le_one`,
  `Matrix.POVM.norm_apply_le_one`, `Matrix.POVM.mix`, `Matrix.POVM.mix_def`,
  `Matrix.POVM.mix_apply`, `Matrix.POVM.convex_range_coe`, `Matrix.POVM.instTopologicalSpace`,
  `Matrix.POVM.instT2Space`, `Matrix.POVM.instCompactSpace`:
  entrywise bounds, convex combinations, and compact Hausdorff topology on
  `PaperLib.Matrix.POVM d Y 𝕜`.
* `Matrix.POVM.prob_zero_of_eq_zero`, `Matrix.POVM.prob_mix`, `Matrix.POVM.prob_le_one`,
  `Matrix.continuous_prob_prod`, `Matrix.continuous_prob`, `Matrix.POVM.outcomeMeasure`,
  `Matrix.POVM.outcomeMeasure_def`, `Matrix.POVM.instIsProbabilityMeasureOutcomeMeasure`,
  `Matrix.POVM.outcomeMeasure_singleton`, `Matrix.POVM.outcomeMeasure_real_singleton`:
  Born-rule probabilities and outcome measures.
* `Matrix.PosDef.mul_re_trace_le_prob`, `Matrix.PosDef.prob_le_mul_re_trace`,
  `Matrix.POVM.prob_eq_zero_iff`, `Matrix.POVM.prob_pos_of_ne_zero`,
  `Matrix.exists_likelihoodRatio_bounds`: spectral trace bounds and uniform likelihood ratios.
* `Matrix.povmLogHellingerCGF`, `Matrix.povmLogHellingerCGF_def`,
  `Matrix.povmLogHellingerCGF_apply`, `Matrix.povmLogHellingerCGF_eq_logHellingerCGF`,
  `Matrix.povmLogHellingerCGF_eq_log_hellingerIntegral`,
  `Matrix.POVM.klDiv_outcomeMeasure_ne_top`,
  `Matrix.POVM.klDiv_outcomeMeasure_eq`, `Matrix.contDiff_povmLogHellingerCGF`,
  `Matrix.continuous_povmLogHellingerCGF`, `Matrix.continuous_deriv_povmLogHellingerCGF`,
  `Matrix.continuous_klDiv_outcomeMeasure`, `Matrix.continuous_secondDeriv_povmLogHellingerCGF`,
  `Matrix.exists_secondDeriv_povmLogHellingerCGF_le`: discrete log-Hellinger CGF, regularity,
  KL divergence formula, and uniform curvature bound.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory InformationTheory PaperLib.InformationTheory
open scoped ComplexOrder ContDiff ENNReal Matrix MatrixOrder NNReal Topology

namespace Matrix

/-! ### Section 1: Basic Trace Properties of Quantum POVMs -/

section POVMBasic

variable {d Y 𝕜 : Type*} [Fintype d] [DecidableEq d] [Fintype Y] [RCLike 𝕜]

/-- The outcome alphabet `Y` of a POVM on a nonempty index type `d` is nonempty. -/
theorem POVM.nonempty [Nonempty d] (M : PaperLib.Matrix.POVM d Y 𝕜) : Nonempty Y := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsum := M.sum_coe_eq_one
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact zero_ne_one hsum

/-- Every POVM element `M y` has nonnegative real trace. -/
theorem POVM.re_trace_nonneg (M : PaperLib.Matrix.POVM d Y 𝕜) (y : Y) :
    0 ≤ RCLike.re (M y).trace :=
  (RCLike.nonneg_iff.mp (M.posSemidef y).trace_nonneg).1

/-- The real traces of all elements of a POVM sum to `Fintype.card d`. -/
theorem POVM.sum_re_trace_eq_card (M : PaperLib.Matrix.POVM d Y 𝕜) :
    ∑ y, RCLike.re (M y).trace = Fintype.card d := by
  rw [← map_sum, ← Matrix.trace_sum, M.sum_coe_eq_one, trace_one, RCLike.natCast_re]

/-- Each POVM element has real trace at most `Fintype.card d`. -/
theorem POVM.re_trace_le_card (M : PaperLib.Matrix.POVM d Y 𝕜) (y : Y) :
    RCLike.re (M y).trace ≤ Fintype.card d := by
  rw [← POVM.sum_re_trace_eq_card M]
  exact Finset.single_le_sum (fun z _ ↦ POVM.re_trace_nonneg M z) (Finset.mem_univ y)

/-- A nonzero POVM element has strictly positive real trace. -/
theorem POVM.re_trace_pos_of_ne_zero (M : PaperLib.Matrix.POVM d Y 𝕜) {y : Y}
    (hy : M y ≠ 0) : 0 < RCLike.re (M y).trace :=
  (M.posSemidef y : (M y).PosSemidef).re_trace_pos_of_ne_zero hy

end POVMBasic

/-! ### Section 2: Convexity, Entrywise Bounds, and Compactness -/

section POVMTopology

/-- Entrywise Cauchy–Schwarz inequality for positive semidefinite matrices:
`‖A i j‖ ^ 2 ≤ re (A i i) * re (A j j)`. -/
theorem PosSemidef.norm_apply_sq_le {d 𝕜 : Type*} [RCLike 𝕜] {A : Matrix d d 𝕜}
    (hA : A.PosSemidef) (i j : d) :
    ‖A i j‖ ^ 2 ≤ RCLike.re (A i i) * RCLike.re (A j j) := by
  classical
  have hii_nn := RCLike.nonneg_iff.mp (hA.diag_nonneg (i := i))
  have hjj_nn := RCLike.nonneg_iff.mp (hA.diag_nonneg (i := j))
  have hii_eq : A i i = (RCLike.re (A i i) : 𝕜) :=
    (RCLike.re_add_im (A i i)).symm.trans (by simp [hii_nn.2])
  have hjj_eq : A j j = (RCLike.re (A j j) : 𝕜) :=
    (RCLike.re_add_im (A j j)).symm.trans (by simp [hjj_nn.2])
  rcases eq_or_ne i j with rfl | hij
  · rw [hii_eq, RCLike.norm_ofReal, abs_of_nonneg hii_nn.1, sq, RCLike.ofReal_re]
  · have hji : A j i = star (A i j) := (congr_fun (congr_fun hA.1.eq j) i).symm
    have hnorm : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
      simpa using RCLike.conj_mul (A i j)
    have hquad : ∀ t : ℝ, 0 ≤ RCLike.re (A i i) * t ^ 2 - 2 * ‖A i j‖ ^ 2 * t +
        RCLike.re (A j j) * ‖A i j‖ ^ 2 := fun t ↦ by
      let x : d →₀ 𝕜 := Finsupp.single i (t : 𝕜) + Finsupp.single j (-star (A i j))
      have hx := (RCLike.nonneg_iff.mp (hA.2 x)).1
      have hinner : ∀ a : d, ∀ u : 𝕜, (x.sum fun b xb ↦ star u * A a b * xb) =
          star u * A a i * (t : 𝕜) + star u * A a j * (-star (A i j)) := fun a u ↦ by
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
        simp only [Finsupp.sum_single_index, mul_zero]
      have hcalc : (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * A a b * xb) =
          ((RCLike.re (A i i) * t ^ 2 - 2 * ‖A i j‖ ^ 2 * t +
            RCLike.re (A j j) * ‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
        simp_rw [hinner]
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp only [star_add]; ring)]
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        have hst : star (t : 𝕜) = (t : 𝕜) := RCLike.conj_ofReal t
        have hnorm' : A i j * star (A i j) = ((‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
          simpa using RCLike.mul_conj (A i j)
        have hii' : (t : 𝕜) * A i i * (t : 𝕜) = ((RCLike.re (A i i) * t ^ 2 : ℝ) : 𝕜) := by
          rw [hii_eq]; push_cast; ring
        have hjj' : A i j * A j j * star (A i j) =
            ((RCLike.re (A j j) * ‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
          calc
            A i j * A j j * star (A i j) = A i j * (RCLike.re (A j j) : 𝕜) * star (A i j) := by
              nth_rw 1 [hjj_eq]
            _ = (RCLike.re (A j j) : 𝕜) * (A i j * star (A i j)) := by ring
            _ = (RCLike.re (A j j) : 𝕜) * ((‖A i j‖ ^ 2 : ℝ) : 𝕜) := by rw [hnorm']
            _ = ((RCLike.re (A j j) * ‖A i j‖ ^ 2 : ℝ) : 𝕜) := by push_cast; ring
        simp only [star_neg, neg_mul, mul_neg, neg_neg, hji, star_star, hst, hii', hjj',
          mul_assoc, hnorm']
        push_cast; ring
      rwa [hcalc, RCLike.ofReal_re] at hx
    by_cases hii0 : RCLike.re (A i i) = 0
    · have hq := hquad (RCLike.re (A j j) + 1)
      rw [hii0, zero_mul, zero_sub] at hq
      rw [hii0, zero_mul, le_antisymm (by nlinarith [hjj_nn.1]) (sq_nonneg _)]
    · have hii_pos : 0 < RCLike.re (A i i) := lt_of_le_of_ne hii_nn.1 (Ne.symm hii0)
      have hq := hquad (‖A i j‖ ^ 2 / RCLike.re (A i i))
      have hsimp : RCLike.re (A i i) * (‖A i j‖ ^ 2 / RCLike.re (A i i)) ^ 2 -
          2 * ‖A i j‖ ^ 2 * (‖A i j‖ ^ 2 / RCLike.re (A i i)) +
          RCLike.re (A j j) * ‖A i j‖ ^ 2 =
          ‖A i j‖ ^ 2 * (RCLike.re (A j j) - ‖A i j‖ ^ 2 / RCLike.re (A i i)) := by
        field_simp [hii_pos.ne']; ring
      rw [hsimp] at hq
      by_cases h0 : ‖A i j‖ ^ 2 = 0
      · rw [h0]; exact mul_nonneg hii_nn.1 hjj_nn.1
      · have hpos : 0 < ‖A i j‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
        rw [mul_comm]
        exact (div_le_iff₀ hii_pos).mp (by linarith [nonneg_of_mul_nonneg_right hq hpos])

variable {d Y 𝕜 : Type*} [Fintype d] [DecidableEq d] [Fintype Y] [RCLike 𝕜]

/-- Every diagonal entry of a POVM element has real part at most `1`. -/
theorem POVM.re_diag_le_one (M : PaperLib.Matrix.POVM d Y 𝕜) (y : Y) (i : d) :
    RCLike.re (M y i i) ≤ 1 := by
  have hsum : ∑ z : Y, RCLike.re (M z i i) = 1 := by
    have h1 := congr_fun (congr_fun M.sum_coe_eq_one i) i
    simp only [Matrix.sum_apply, Matrix.one_apply_eq] at h1
    rw [← map_sum, h1, RCLike.one_re]
  rw [← hsum]
  exact Finset.single_le_sum
    (fun z _ ↦ (RCLike.nonneg_iff.mp ((M.posSemidef z).diag_nonneg (i := i))).1)
    (Finset.mem_univ y)

/-- Every matrix entry of a POVM element has norm at most `1`. -/
theorem POVM.norm_apply_le_one (M : PaperLib.Matrix.POVM d Y 𝕜) (y : Y) (i j : d) :
    ‖M y i j‖ ≤ 1 := by
  have hjj_nn := (RCLike.nonneg_iff.mp ((M.posSemidef y).diag_nonneg (i := j))).1
  have hsq : ‖M y i j‖ ^ 2 ≤ 1 ^ 2 := calc
    ‖M y i j‖ ^ 2 ≤ RCLike.re (M y i i) * RCLike.re (M y j j) :=
      (M.posSemidef y).norm_apply_sq_le i j
    _ ≤ 1 * 1 :=
      mul_le_mul (POVM.re_diag_le_one M y i) (POVM.re_diag_le_one M y j) hjj_nn zero_le_one
    _ = 1 ^ 2 := by norm_num
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Convex combination `(1 - t) • M₁ + t • M₂` of two POVMs for `t ∈ Set.Icc (0 : ℝ) 1`. -/
@[expose]
def POVM.mix (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PaperLib.Matrix.POVM d Y 𝕜 where
  op y := (1 - t) • M₁ y + t • M₂ y
  posSemidef y :=
    ((M₁.posSemidef y).smul (sub_nonneg.mpr ht.2)).add ((M₂.posSemidef y).smul ht.1)
  sum_eq_one := by
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum, M₁.sum_coe_eq_one,
      M₂.sum_coe_eq_one, ← add_smul, sub_add_cancel, one_smul]

/-- Definitional unfolding of `POVM.mix`. -/
theorem POVM.mix_def (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    POVM.mix M₁ M₂ ht = ⟨fun y ↦ (1 - t) • M₁ y + t • M₂ y,
      fun y ↦ ((M₁.posSemidef y).smul (sub_nonneg.mpr ht.2)).add ((M₂.posSemidef y).smul ht.1),
      by simp only [Finset.sum_add_distrib, ← Finset.smul_sum, M₁.sum_coe_eq_one,
        M₂.sum_coe_eq_one, ← add_smul, sub_add_cancel, one_smul]⟩ := rfl

@[simp, grind =]
theorem POVM.mix_apply (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Y) :
    (POVM.mix M₁ M₂ ht) y = (1 - t) • M₁ y + t • M₂ y := rfl

/-- The image of `DFunLike.coe : PaperLib.Matrix.POVM d Y 𝕜 → (Y → Matrix d d 𝕜)` is convex
over `ℝ`. -/
theorem POVM.convex_range_coe :
    Convex ℝ (Set.range (DFunLike.coe : PaperLib.Matrix.POVM d Y 𝕜 → (Y → Matrix d d 𝕜))) := by
  rintro _ ⟨M₁, rfl⟩ _ ⟨M₂, rfl⟩ a b ha hb hab
  have ha_eq : a = 1 - b := by linarith
  subst a
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  refine ⟨POVM.mix M₁ M₂ hb_mem, funext fun y ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, POVM.mix_apply]

instance POVM.instTopologicalSpace : TopologicalSpace (PaperLib.Matrix.POVM d Y 𝕜) :=
  TopologicalSpace.induced
    (DFunLike.coe : PaperLib.Matrix.POVM d Y 𝕜 → Y → Matrix d d 𝕜) inferInstance

instance POVM.instT2Space : T2Space (PaperLib.Matrix.POVM d Y 𝕜) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, DFunLike.coe_injective⟩

instance POVM.instCompactSpace : CompactSpace (PaperLib.Matrix.POVM d Y 𝕜) := by
  have hrange :
      Set.range (DFunLike.coe : PaperLib.Matrix.POVM d Y 𝕜 → (Y → Matrix d d 𝕜)) =
      {E : Y → Matrix d d 𝕜 | (∀ y, (E y).PosSemidef) ∧ ∑ y, E y = 1} :=
    Set.ext fun E ↦ ⟨fun ⟨M, hM⟩ ↦ hM ▸ ⟨M.posSemidef, M.sum_coe_eq_one⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨E, h1, h2⟩, rfl⟩⟩
  rw [← isCompact_univ_iff,
    Topology.IsInducing.isCompact_iff
      (f := (DFunLike.coe : PaperLib.Matrix.POVM d Y 𝕜 → Y → Matrix d d 𝕜)) ⟨rfl⟩,
    Set.image_univ, hrange]
  open scoped Matrix.Norms.Elementwise in
  have hclosed :
      IsClosed {E : Y → Matrix d d 𝕜 | (∀ y, (E y).PosSemidef) ∧ ∑ y, E y = 1} := by
    rw [show {E : Y → Matrix d d 𝕜 | (∀ y, (E y).PosSemidef) ∧ ∑ y, E y = 1} =
        (⋂ y : Y, (fun E : Y → Matrix d d 𝕜 ↦ E y) ⁻¹' {A : Matrix d d 𝕜 | A.PosSemidef}) ∩
          (fun E : Y → Matrix d d 𝕜 ↦ ∑ y, E y) ⁻¹' {1} by ext E; simp]
    exact (isClosed_iInter fun y ↦
      isClosed_setOfPred_posSemidef.preimage (continuous_apply y)).inter
      (isClosed_singleton.preimage (by fun_prop))
  open scoped Matrix.Norms.Elementwise in
  have hbound : Bornology.IsBounded
      {E : Y → Matrix d d 𝕜 | (∀ y, (E y).PosSemidef) ∧ ∑ y, E y = 1} := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun E ⟨h1, h2⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro y; rw [Matrix.norm_le_iff zero_le_one]
    exact fun i j ↦ POVM.norm_apply_le_one (⟨E, h1, h2⟩ : PaperLib.Matrix.POVM d Y 𝕜) y i j
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbound⟩

end POVMTopology

/-! ### Section 3: Born-Rule Outcome Distributions -/

section BornRule

private lemma posSemidef_re_trace_mul_nonneg {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d]
    {A B : Matrix d d 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  let S : Matrix d d 𝕜 := CFC.sqrt B
  have hS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  rw [show (A * B).trace = (S * A * Sᴴ).trace by
    rw [← hS, hSh, ← Matrix.mul_assoc, trace_mul_cycle]]
  exact (RCLike.nonneg_iff.mp (hA.mul_mul_conjTranspose_same S).trace_nonneg).1

variable {d Y 𝕜 : Type*} [Fintype d] [DecidableEq d] [Fintype Y] [RCLike 𝕜]

/-- If `M y = 0`, then `M.prob ρ y = 0`. -/
theorem POVM.prob_zero_of_eq_zero (M : PaperLib.Matrix.POVM d Y 𝕜) (ρ : Matrix d d 𝕜)
    {y : Y} (hy : M y = 0) : M.prob ρ y = 0 := by
  simp [PaperLib.Matrix.POVM.prob_def, hy]

/-- Born-rule probabilities are affine under convex combinations of POVMs. -/
theorem POVM.prob_mix (M₁ M₂ : PaperLib.Matrix.POVM d Y 𝕜) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ρ : Matrix d d 𝕜) (y : Y) :
    (POVM.mix M₁ M₂ ht).prob ρ y =
      (1 - t) * M₁.prob ρ y + t * M₂.prob ρ y := by
  simp [PaperLib.Matrix.POVM.prob_def, POVM.mix_apply, add_mul, RCLike.real_smul_eq_coe_mul]

/-- Each Born-rule probability is at most `1` for any density matrix `ρ`. -/
theorem POVM.prob_le_one (M : PaperLib.Matrix.POVM d Y 𝕜) {ρ : Matrix d d 𝕜}
    (hρ : ρ.IsDensityMatrix) (y : Y) : M.prob ρ y ≤ 1 := by
  rw [← M.sum_prob_eq_one hρ]
  exact Finset.single_le_sum (fun z _ ↦ M.prob_nonneg hρ.posSemidef z) (Finset.mem_univ y)

/-- Joint continuity of `(M, ρ) ↦ M.prob ρ y`. -/
@[continuity, fun_prop]
theorem continuous_prob_prod (y : Y) :
    Continuous (fun p : PaperLib.Matrix.POVM d Y 𝕜 × Matrix d d 𝕜 ↦ p.1.prob p.2 y) := by
  have h1 : Continuous (fun p : PaperLib.Matrix.POVM d Y 𝕜 × Matrix d d 𝕜 ↦ p.1 y) :=
    (continuous_apply y).comp (continuous_induced_dom.comp continuous_fst)
  simp_rw [PaperLib.Matrix.POVM.prob_def]
  exact RCLike.continuous_re.comp (Continuous.matrix_trace (h1.mul continuous_snd))

/-- Continuity of `M ↦ M.prob ρ y`. -/
@[continuity, fun_prop]
theorem continuous_prob (ρ : Matrix d d 𝕜) (y : Y) :
    Continuous (fun M : PaperLib.Matrix.POVM d Y 𝕜 ↦ M.prob ρ y) :=
  (continuous_prob_prod (d := d) (𝕜 := 𝕜) y).comp (continuous_id.prodMk continuous_const)

/-- The Born-rule probability measure on `Y` induced by measuring `ρ` with `M`. -/
@[expose]
def POVM.outcomeMeasure [MeasurableSpace Y] (M : PaperLib.Matrix.POVM d Y 𝕜) (ρ : Matrix d d 𝕜)
    (hρ : ρ.IsDensityMatrix) : Measure Y :=
  (M.pmf hρ).toMeasure

/-- Definitional unfolding of `POVM.outcomeMeasure`. -/
theorem POVM.outcomeMeasure_def [MeasurableSpace Y] (M : PaperLib.Matrix.POVM d Y 𝕜)
    (ρ : Matrix d d 𝕜) (hρ : ρ.IsDensityMatrix) :
    POVM.outcomeMeasure M ρ hρ = (M.pmf hρ).toMeasure := rfl

instance POVM.instIsProbabilityMeasureOutcomeMeasure [MeasurableSpace Y]
    (M : PaperLib.Matrix.POVM d Y 𝕜) (ρ : Matrix d d 𝕜) (hρ : ρ.IsDensityMatrix) :
    IsProbabilityMeasure (POVM.outcomeMeasure M ρ hρ) :=
  PMF.toMeasure.isProbabilityMeasure _

@[simp, grind =]
theorem POVM.outcomeMeasure_singleton [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (M : PaperLib.Matrix.POVM d Y 𝕜) (ρ : Matrix d d 𝕜) (hρ : ρ.IsDensityMatrix) (y : Y) :
    POVM.outcomeMeasure M ρ hρ {y} = ENNReal.ofReal (M.prob ρ y) := by
  rw [outcomeMeasure, PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
    M.pmf_apply hρ y]

@[simp, grind =]
theorem POVM.outcomeMeasure_real_singleton [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (M : PaperLib.Matrix.POVM d Y 𝕜) (ρ : Matrix d d 𝕜) (hρ : ρ.IsDensityMatrix) (y : Y) :
    (POVM.outcomeMeasure M ρ hρ).real {y} = M.prob ρ y := by
  rw [Measure.real, outcomeMeasure_singleton, ← M.pmf_apply hρ y, M.toReal_pmf_apply hρ y]

end BornRule

/-! ### Section 4: Positive-Definite Spectral Bounds and Uniform Likelihood Ratios -/

section SpectralLikelihood

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

private lemma posSemidef_diagonal_spectral {ρ : Matrix d d 𝕜} (hρ : ρ.IsHermitian)
    (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (Unitary.conjStarAlgAut 𝕜 _ hρ.eigenvectorUnitary
      (diagonal fun i : d ↦ (f i : 𝕜))).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply]
  exact (posSemidef_diagonal_iff.mpr fun i ↦
    RCLike.ofReal_nonneg.mpr (hf i)).mul_mul_conjTranspose_same
      (hρ.eigenvectorUnitary : Matrix d d 𝕜)

/-- Spectral lower bound: `λ_min(ρ) * re Tr(E) ≤ re Tr(E ρ)` for `ρ.PosDef`, `E.PosSemidef`. -/
theorem PosDef.mul_re_trace_le_prob [Nonempty d] {ρ E : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hE : E.PosSemidef) :
    Finset.univ.inf' Finset.univ_nonempty hρ.isHermitian.eigenvalues * RCLike.re E.trace ≤
      RCLike.re (E * ρ).trace := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty hρ.isHermitian.eigenvalues
  have hdiff : (ρ - (m : 𝕜) • (1 : Matrix d d 𝕜)).PosSemidef := by
    have hsplit : (diagonal fun i : d ↦ ((hρ.isHermitian.eigenvalues i - m : ℝ) : 𝕜)) =
        diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) - (m : 𝕜) • (1 : Matrix d d 𝕜) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one, map_sub]
    rw [show ρ - (m : 𝕜) • (1 : Matrix d d 𝕜) =
        Unitary.conjStarAlgAut 𝕜 _ hρ.isHermitian.eigenvectorUnitary
          (diagonal fun i : d ↦ ((hρ.isHermitian.eigenvalues i - m : ℝ) : 𝕜)) by
      rw [hsplit, map_sub, map_smul, map_one, ← hρ.isHermitian.spectral_theorem]]
    exact posSemidef_diagonal_spectral hρ.isHermitian _
      (fun i ↦ sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)))
  have hre := posSemidef_re_trace_mul_nonneg hE hdiff
  rw [mul_sub, mul_smul_comm, mul_one, trace_sub, trace_smul, smul_eq_mul, map_sub,
    RCLike.re_ofReal_mul, sub_nonneg] at hre
  exact hre

/-- Spectral upper bound: `re Tr(E ρ) ≤ λ_max(ρ) * re Tr(E)` for `ρ.PosDef`, `E.PosSemidef`. -/
theorem PosDef.prob_le_mul_re_trace [Nonempty d] {ρ E : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hE : E.PosSemidef) :
    RCLike.re (E * ρ).trace ≤
      Finset.univ.sup' Finset.univ_nonempty hρ.isHermitian.eigenvalues * RCLike.re E.trace := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty hρ.isHermitian.eigenvalues
  have hdiff : ((M : 𝕜) • (1 : Matrix d d 𝕜) - ρ).PosSemidef := by
    have hsplit : (diagonal fun i : d ↦ ((M - hρ.isHermitian.eigenvalues i : ℝ) : 𝕜)) =
        (M : 𝕜) • (1 : Matrix d d 𝕜) - diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one, map_sub]
    rw [show (M : 𝕜) • (1 : Matrix d d 𝕜) - ρ =
        Unitary.conjStarAlgAut 𝕜 _ hρ.isHermitian.eigenvectorUnitary
          (diagonal fun i : d ↦ ((M - hρ.isHermitian.eigenvalues i : ℝ) : 𝕜)) by
      rw [hsplit, map_sub, map_smul, map_one, ← hρ.isHermitian.spectral_theorem]]
    exact posSemidef_diagonal_spectral hρ.isHermitian _
      (fun i ↦ sub_nonneg.mpr (Finset.le_sup' _ (Finset.mem_univ i)))
  have hre := posSemidef_re_trace_mul_nonneg hE hdiff
  rw [mul_sub, mul_smul_comm, mul_one, trace_sub, trace_smul, smul_eq_mul, map_sub,
    RCLike.re_ofReal_mul, sub_nonneg] at hre
  exact hre

private lemma inf'_eigenvalues_pos [Nonempty d] {ρ : Matrix d d 𝕜} (hρ : ρ.PosDef) :
    0 < Finset.univ.inf' Finset.univ_nonempty hρ.isHermitian.eigenvalues := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hρ.isHermitian.eigenvalues
  exact hi ▸ hρ.eigenvalues_pos i

private lemma sup'_eigenvalues_pos [Nonempty d] {ρ : Matrix d d 𝕜} (hρ : ρ.PosDef) :
    0 < Finset.univ.sup' Finset.univ_nonempty hρ.isHermitian.eigenvalues := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hρ.isHermitian.eigenvalues
  exact hi ▸ hρ.eigenvalues_pos i

/-- For a positive definite state `ρ`, `M.prob ρ y = 0` iff `M y = 0`. -/
theorem POVM.prob_eq_zero_iff {Y : Type*} [Fintype Y] (M : PaperLib.Matrix.POVM d Y 𝕜)
    {ρ : Matrix d d 𝕜} (hρ : ρ.PosDef) (y : Y) :
    M.prob ρ y = 0 ↔ M y = 0 := by
  refine ⟨fun hp0 ↦ ?_, fun he0 ↦ POVM.prob_zero_of_eq_zero M ρ he0⟩
  rcases isEmpty_or_nonempty d with hd | hd
  · exact Subsingleton.elim _ _
  · have hle : Finset.univ.inf' Finset.univ_nonempty hρ.isHermitian.eigenvalues *
        RCLike.re (M y).trace ≤ M.prob ρ y := by
      rw [PaperLib.Matrix.POVM.prob_def]
      exact hρ.mul_re_trace_le_prob (M.posSemidef y)
    rw [hp0] at hle
    exact (M.posSemidef y : (M y).PosSemidef).re_trace_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle (inf'_eigenvalues_pos hρ))
        (POVM.re_trace_nonneg M y))

/-- For a positive definite state `ρ`, every nonzero POVM element has strictly positive
probability. -/
theorem POVM.prob_pos_of_ne_zero {Y : Type*} [Fintype Y] (M : PaperLib.Matrix.POVM d Y 𝕜)
    {ρ : Matrix d d 𝕜} (hρ : ρ.PosDef) {y : Y} (hy : M y ≠ 0) :
    0 < M.prob ρ y :=
  lt_of_le_of_ne (M.prob_nonneg hρ.posSemidef y)
    (Ne.symm (mt (POVM.prob_eq_zero_iff M hρ y).mp hy))

private lemma prob_pos_pair {Y : Type*} [Fintype Y] {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (M : PaperLib.Matrix.POVM d Y 𝕜) {y : Y}
    (hp0 : M.prob ρ y ≠ 0) : 0 < M.prob ρ y ∧ 0 < M.prob σ y :=
  ⟨lt_of_le_of_ne (M.prob_nonneg hρ.posSemidef y) (Ne.symm hp0),
    POVM.prob_pos_of_ne_zero M hσ (mt (POVM.prob_eq_zero_iff M hρ y).mpr hp0)⟩

/-- **Uniform likelihood-ratio sandwich** independent of the outcome alphabet `Y`. -/
theorem exists_likelihoodRatio_bounds {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧
      ∀ (Y : Type) [Fintype Y] (M : PaperLib.Matrix.POVM d Y 𝕜) (y : Y),
        M y ≠ 0 →
        0 < M.prob ρ y ∧ 0 < M.prob σ y ∧
          M.prob σ y / M.prob ρ y ∈ Set.Icc c_lo c_hi := by
  rcases isEmpty_or_nonempty d with hd | hd
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun Y _ M y hy ↦ False.elim (hy (Subsingleton.elim _ _))⟩
  · let mρ := Finset.univ.inf' Finset.univ_nonempty hρ.isHermitian.eigenvalues
    let Mρ := Finset.univ.sup' Finset.univ_nonempty hρ.isHermitian.eigenvalues
    let mσ := Finset.univ.inf' Finset.univ_nonempty hσ.isHermitian.eigenvalues
    let Mσ := Finset.univ.sup' Finset.univ_nonempty hσ.isHermitian.eigenvalues
    have hmρ := inf'_eigenvalues_pos hρ
    have hMρ := sup'_eigenvalues_pos hρ
    have hmσ := inf'_eigenvalues_pos hσ
    have hMσ := sup'_eigenvalues_pos hσ
    have hmMσ : mσ ≤ Mσ := (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary d))).trans
      (Finset.le_sup' _ (Finset.mem_univ (Classical.arbitrary d)))
    have hmMρ : mρ ≤ Mρ := (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary d))).trans
      (Finset.le_sup' _ (Finset.mem_univ (Classical.arbitrary d)))
    refine ⟨mσ / Mρ, Mσ / mρ, div_pos hmσ hMρ,
      div_le_div₀ hMσ.le hmMσ hmρ hmMρ, fun Y _ M y hy ↦ ?_⟩
    have hp := POVM.prob_pos_of_ne_zero M hρ hy
    have hq := POVM.prob_pos_of_ne_zero M hσ hy
    have htr := POVM.re_trace_pos_of_ne_zero M hy
    refine ⟨hp, hq, ?_, ?_⟩
    · rw [show mσ / Mρ = (mσ * RCLike.re (M y).trace) / (Mρ * RCLike.re (M y).trace)
        by field_simp [htr.ne'], PaperLib.Matrix.POVM.prob_def, PaperLib.Matrix.POVM.prob_def]
      exact div_le_div₀ (PaperLib.Matrix.POVM.prob_def M σ y ▸ hq).le
        (hσ.mul_re_trace_le_prob (M.posSemidef y))
        (PaperLib.Matrix.POVM.prob_def M ρ y ▸ hp)
        (hρ.prob_le_mul_re_trace (M.posSemidef y))
    · rw [show Mσ / mρ = (Mσ * RCLike.re (M y).trace) / (mρ * RCLike.re (M y).trace)
        by field_simp [htr.ne'], PaperLib.Matrix.POVM.prob_def, PaperLib.Matrix.POVM.prob_def]
      exact div_le_div₀ (mul_pos hMσ htr).le (hσ.prob_le_mul_re_trace (M.posSemidef y))
        (mul_pos hmρ htr) (hρ.mul_re_trace_le_prob (M.posSemidef y))

end SpectralLikelihood

/-! ### Section 5: Discrete Log-Hellinger CGF, Regularity, KL Divergence, and Curvature -/

section LogHellingerCGF

variable {d Y 𝕜 : Type*} [Fintype d] [DecidableEq d] [Fintype Y] [RCLike 𝕜]

/-- Discrete log-Hellinger cumulant-generating function of `(ρ, σ)` at exponent `s` under `M`. -/
@[expose]
def povmLogHellingerCGF (ρ σ : Matrix d d 𝕜) (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜) : ℝ :=
  Real.log (∑ y : Y,
    if M.prob ρ y = 0 then 0
    else M.prob ρ y ^ (1 - s) * M.prob σ y ^ s)

/-- Definitional unfolding of `povmLogHellingerCGF`. -/
theorem povmLogHellingerCGF_def (ρ σ : Matrix d d 𝕜) (s : ℝ)
    (M : PaperLib.Matrix.POVM d Y 𝕜) :
    povmLogHellingerCGF ρ σ s M = Real.log (∑ y : Y,
      if M.prob ρ y = 0 then 0
      else M.prob ρ y ^ (1 - s) * M.prob σ y ^ s) := rfl

@[simp, grind =]
theorem povmLogHellingerCGF_apply (ρ σ : Matrix d d 𝕜) (s : ℝ)
    (M : PaperLib.Matrix.POVM d Y 𝕜) :
    povmLogHellingerCGF ρ σ s M = Real.log (∑ y : Y,
      if M.prob ρ y = 0 then 0
      else M.prob ρ y ^ (1 - s) * M.prob σ y ^ s) := rfl

private lemma povmLogHellingerCGF_eq_zero_of_isEmpty [IsEmpty d]
    (ρ σ : Matrix d d 𝕜) (M : PaperLib.Matrix.POVM d Y 𝕜) :
    (fun s ↦ povmLogHellingerCGF ρ σ s M) = fun _ ↦ 0 := by
  ext s; simp [povmLogHellingerCGF, PaperLib.Matrix.POVM.prob_def, Subsingleton.elim (M _) 0]

private lemma prob_rpow_eq_mul_exp {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    p ^ (1 - s) * q ^ s = p * Real.exp (s * Real.log (q / p)) := by
  rw [mul_comm s (Real.log (q / p)), ← Real.rpow_def_of_pos (div_pos hq hp),
    Real.div_rpow hq.le hp.le, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one,
    Real.rpow_neg hp.le]; ring

private lemma outcomeMeasure_ac [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ σ : Matrix d d 𝕜} (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix) (M : PaperLib.Matrix.POVM d Y 𝕜) :
    POVM.outcomeMeasure M ρ hρ_dm ≪ POVM.outcomeMeasure M σ hσ_dm := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hσA ↦ ?_
  rw [← Set.Finite.coe_toFinset (Set.toFinite A), ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hσy : POVM.outcomeMeasure M σ hσ_dm {y} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite A).mem_toFinset.mp hy)) hσA
  have hqy0 : M.prob σ y = 0 := le_antisymm
    (by simpa [POVM.outcomeMeasure_singleton M] using hσy) (M.prob_nonneg hσ.posSemidef y)
  rw [POVM.outcomeMeasure_singleton M,
    POVM.prob_zero_of_eq_zero M ρ ((POVM.prob_eq_zero_iff M hσ y).mp hqy0), ENNReal.ofReal_zero]

/-- Bridge between `povmLogHellingerCGF` and measure-theoretic
`PaperLib.InformationTheory.logHellingerCGF`. -/
theorem povmLogHellingerCGF_eq_logHellingerCGF [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix)
    (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜) :
    povmLogHellingerCGF ρ σ s M =
      logHellingerCGF s (POVM.outcomeMeasure M ρ hρ_dm) (POVM.outcomeMeasure M σ hσ_dm) := by
  let μ := POVM.outcomeMeasure M ρ hρ_dm
  let ν := POVM.outcomeMeasure M σ hσ_dm
  rw [logHellingerCGF_def, hellingerMGF_fintype μ ν
    (outcomeMeasure_ac hσ hρ_dm hσ_dm M) (outcomeMeasure_ac hρ hσ_dm hρ_dm M) s,
    povmLogHellingerCGF_def]
  have hterm : ∀ y : Y, μ {y} ^ (1 - s) * ν {y} ^ s = ENNReal.ofReal
      (if M.prob ρ y = 0 then 0
        else M.prob ρ y ^ (1 - s) * M.prob σ y ^ s) := fun y ↦ by
    by_cases hp0 : M.prob ρ y = 0
    · have hq0 : M.prob σ y = 0 :=
        POVM.prob_zero_of_eq_zero M σ ((POVM.prob_eq_zero_iff M hρ y).mp hp0)
      rw [ite_eq_left hp0, ENNReal.ofReal_zero]
      simp only [μ, ν, POVM.outcomeMeasure_singleton M, hp0, hq0, ENNReal.ofReal_zero]
      rcases lt_or_ge s 1 with hs1 | hs1
      · rw [ENNReal.zero_rpow_of_pos (sub_pos.mpr hs1), zero_mul]
      · rw [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hs1), mul_zero]
    · obtain ⟨hp, hq⟩ := prob_pos_pair hρ hσ M hp0
      rw [ite_eq_right hp0]; simp only [μ, ν, POVM.outcomeMeasure_singleton M]
      rw [ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_rpow_of_pos hq,
        ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hp _).le]
  have hnn : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ if M.prob ρ y = 0 then (0 : ℝ)
      else M.prob ρ y ^ (1 - s) * M.prob σ y ^ s := fun y _ ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (M.prob_nonneg hρ.posSemidef y) _)
        (Real.rpow_nonneg (M.prob_nonneg hσ.posSemidef y) _)
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

/-- Bridge between `povmLogHellingerCGF` and `InformationTheory.hellingerIntegral` for `s < 1`. -/
theorem povmLogHellingerCGF_eq_log_hellingerIntegral [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix)
    {s : ℝ} (hs : s < 1) (M : PaperLib.Matrix.POVM d Y 𝕜) :
    povmLogHellingerCGF ρ σ s M =
      Real.log (InformationTheory.hellingerIntegral (1 - s)
        (POVM.outcomeMeasure M ρ hρ_dm) (POVM.outcomeMeasure M σ hσ_dm)).toReal := by
  rw [povmLogHellingerCGF_eq_logHellingerCGF hρ hσ hρ_dm hσ_dm s M, logHellingerCGF_def]
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [hellingerMGF_zero, sub_zero,
      hellingerIntegral_one_of_ac (outcomeMeasure_ac hσ hρ_dm hσ_dm M)]
  · rw [hellingerMGF_of_lt_one hs0 hs]

/-- For positive definite states `ρ` and `σ`, the Kullback–Leibler divergence between the Born-rule
outcome measures of any POVM `M` is finite. -/
theorem POVM.klDiv_outcomeMeasure_ne_top [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ρ σ : Matrix d d 𝕜} (_hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix) (M : PaperLib.Matrix.POVM d Y 𝕜) :
    klDiv (POVM.outcomeMeasure M ρ hρ_dm) (POVM.outcomeMeasure M σ hσ_dm) ≠ ⊤ :=
  klDiv_ne_top (outcomeMeasure_ac hσ hρ_dm hσ_dm M) Integrable.of_finite

/-- Finite-sum formula for the Kullback–Leibler divergence between Born-rule outcome measures of
positive definite states `ρ` and `σ` under a POVM `M`. -/
theorem POVM.klDiv_outcomeMeasure_eq [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix) (M : PaperLib.Matrix.POVM d Y 𝕜) :
    (klDiv (POVM.outcomeMeasure M ρ hρ_dm) (POVM.outcomeMeasure M σ hσ_dm)).toReal =
      ∑ y : Y, if M.prob ρ y = 0 then 0
        else M.prob ρ y * Real.log (M.prob ρ y / M.prob σ y) := by
  let μ := POVM.outcomeMeasure M ρ hρ_dm
  let ν := POVM.outcomeMeasure M σ hσ_dm
  rw [toReal_klDiv (outcomeMeasure_ac hσ hρ_dm hσ_dm M) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hp0 : M.prob ρ y = 0
  · rw [smul_eq_mul, POVM.outcomeMeasure_real_singleton M, ite_eq_left hp0, hp0, zero_mul]
  · obtain ⟨_, hq⟩ := prob_pos_pair hρ hσ M hp0
    rw [smul_eq_mul, POVM.outcomeMeasure_real_singleton M, ite_eq_right hp0]
    have hν0 : ν {y} ≠ 0 := by
      rw [POVM.outcomeMeasure_singleton M]
      exact ENNReal.ofReal_ne_zero_iff.mpr hq
    have hllr : MeasureTheory.llr μ ν y = Real.log (M.prob ρ y / M.prob σ y) := by
      rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton μ ν y hν0
          (measure_ne_top ν _),
        POVM.outcomeMeasure_real_singleton M, POVM.outcomeMeasure_real_singleton M]
    rw [hllr]

private def povmCGFTerm (ρ σ : Matrix d d 𝕜) (k : ℕ) (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜)
    (y : Y) : ℝ :=
  if M.prob ρ y = 0 then 0
  else M.prob ρ y * Real.exp (s * Real.log (M.prob σ y / M.prob ρ y)) *
    (Real.log (M.prob σ y / M.prob ρ y)) ^ k

private lemma povmCGFTerm_zero_nonneg {ρ : Matrix d d 𝕜} (hρ : ρ.PosDef) (σ : Matrix d d 𝕜)
    (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜) (y : Y) : 0 ≤ povmCGFTerm ρ σ 0 s M y := by
  by_cases hp0 : M.prob ρ y = 0
  · rw [povmCGFTerm, ite_eq_left hp0]
  · rw [povmCGFTerm, ite_eq_right hp0, pow_zero, mul_one]
    exact mul_nonneg (M.prob_nonneg hρ.posSemidef y) (Real.exp_pos _).le

private lemma povmCGFTerm_zero_eq {ρ σ : Matrix d d 𝕜} (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜)
    {y : Y} (hp : 0 < M.prob ρ y) (hq : 0 < M.prob σ y) :
    povmCGFTerm ρ σ 0 s M y = M.prob ρ y ^ (1 - s) * M.prob σ y ^ s := by
  rw [povmCGFTerm, ite_eq_right hp.ne', pow_zero, mul_one, prob_rpow_eq_mul_exp hp hq s]

private lemma povmLogHellingerCGF_eq_log_sum (ρ σ : Matrix d d 𝕜) (hρ : ρ.PosDef)
    (hσ : σ.PosDef) (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜) :
    povmLogHellingerCGF ρ σ s M = Real.log (∑ y : Y, povmCGFTerm ρ σ 0 s M y) := by
  rw [povmLogHellingerCGF_def]; congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hp0 : M.prob ρ y = 0
  · rw [ite_eq_left hp0, povmCGFTerm, ite_eq_left hp0]
  · obtain ⟨hp, hq⟩ := prob_pos_pair hρ hσ M hp0
    rw [ite_eq_right hp0, povmCGFTerm_zero_eq s M hp hq]

private lemma hasDerivAt_povmCGFTerm (ρ σ : Matrix d d 𝕜) (k : ℕ) (s : ℝ)
    (M : PaperLib.Matrix.POVM d Y 𝕜) (y : Y) :
    HasDerivAt (fun t : ℝ ↦ povmCGFTerm ρ σ k t M y) (povmCGFTerm ρ σ (k + 1) s M y) s := by
  by_cases hp0 : M.prob ρ y = 0
  · simp only [povmCGFTerm, hp0, ↓reduceIte]; exact hasDerivAt_const s 0
  · simp only [povmCGFTerm, hp0, ↓reduceIte]
    set p := M.prob ρ y
    set l := Real.log (M.prob σ y / p)
    have hd := (((hasDerivAt_id s).mul_const l).exp.const_mul p).mul_const (l ^ k)
    have hval : p * (Real.exp (id s * l) * (1 * l)) * l ^ k =
        p * Real.exp (s * l) * l ^ (k + 1) := by
      dsimp; rw [pow_succ']; ring
    exact hd.congr_deriv hval

private lemma povmCGFSum_pos [Nonempty d] {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef)
    (s : ℝ) (M : PaperLib.Matrix.POVM d Y 𝕜) : 0 < ∑ y : Y, povmCGFTerm ρ σ 0 s M y := by
  have htr : 0 < RCLike.re ρ.trace := by
    obtain ⟨i⟩ := ‹Nonempty d›
    exact (RCLike.nonneg_iff.mp hρ.posSemidef.trace_nonneg).1.lt_of_ne'
      (hρ.posSemidef.re_trace_eq_zero_iff.not.mpr fun h0 ↦ by
        have hpos := hρ.dotProduct_mulVec_pos (x := Pi.single i 1) (by simp)
        simp [h0] at hpos)
  have hsum_p : ∑ y : Y, M.prob ρ y = RCLike.re ρ.trace := by
    simp only [PaperLib.Matrix.POVM.prob_def, ← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      M.sum_coe_eq_one, one_mul]
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, 0 < M.prob ρ y₀ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) ↦ hall y]
  refine Finset.sum_pos' (fun y _ ↦ povmCGFTerm_zero_nonneg hρ σ s M y)
    ⟨y₀, Finset.mem_univ y₀, ?_⟩
  rw [povmCGFTerm, ite_eq_right hy₀.ne', pow_zero, mul_one]; exact mul_pos hy₀ (Real.exp_pos _)

/-- Smoothness (`ContDiff ℝ ⊤`) of `s ↦ povmLogHellingerCGF ρ σ s M` for positive definite
states. -/
theorem contDiff_povmLogHellingerCGF {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (M : PaperLib.Matrix.POVM d Y 𝕜) :
    ContDiff ℝ ⊤ (fun s ↦ povmLogHellingerCGF ρ σ s M) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · rw [povmLogHellingerCGF_eq_zero_of_isEmpty]; exact contDiff_const
  · simp_rw [povmLogHellingerCGF_eq_log_sum ρ σ hρ hσ _ M]
    refine ContDiff.log (ContDiff.sum fun y _ ↦ ?_) fun s ↦ (povmCGFSum_pos hρ s M).ne'
    by_cases hp0 : M.prob ρ y = 0
    · simp only [povmCGFTerm, hp0, ↓reduceIte]; exact contDiff_const
    · simp only [povmCGFTerm, hp0, ↓reduceIte, pow_zero, mul_one]
      exact contDiff_const.mul (ContDiff.exp (contDiff_id.mul contDiff_const))

private lemma continuous_povmCGFTerm {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (k : ℕ) (y : Y) :
    Continuous (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ povmCGFTerm ρ σ k p.1 p.2 y) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · have h0 : (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ povmCGFTerm ρ σ k p.1 p.2 y) =
        fun _ ↦ 0 := by
      ext p; simp [povmCGFTerm, PaperLib.Matrix.POVM.prob_def, Subsingleton.elim (p.2 y) 0]
    rw [h0]; exact continuous_const
  · obtain ⟨c_lo, c_hi, hc_lo, hc_lohi, hbounds⟩ := exists_likelihoodRatio_bounds hρ hσ
    rw [continuous_iff_continuousAt]; rintro ⟨s₀, M₀⟩
    by_cases hp0 : M₀.prob ρ y = 0
    · rw [ContinuousAt, show povmCGFTerm ρ σ k s₀ M₀ y = 0 by rw [povmCGFTerm, ite_eq_left hp0]]
      let K : Set (ℝ × ℝ) := Set.Icc c_lo c_hi ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)
      have hg_cont : ContinuousOn
          (fun q : ℝ × ℝ ↦ Real.exp (q.2 * Real.log q.1) * (Real.log q.1) ^ k) K := fun q hq ↦
        ContinuousAt.continuousWithinAt
          (by fun_prop (disch := exact (hc_lo.trans_le hq.1.1).ne'))
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_cont
      have hB0 : 0 ≤ B := (norm_nonneg _).trans
        (hB (c_lo, s₀) ⟨⟨le_rfl, hc_lohi⟩, ⟨by linarith, by linarith⟩⟩)
      have hev_s : ∀ᶠ p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 in 𝓝 (s₀, M₀),
          p.1 ∈ Set.Icc (s₀ - 1) (s₀ + 1) :=
        continuous_fst.continuousAt.eventually (Icc_mem_nhds (by linarith) (by linarith))
      let e := Fintype.equivFin Y
      have hle_ev : ∀ᶠ p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 in 𝓝 (s₀, M₀),
          ‖povmCGFTerm ρ σ k p.1 p.2 y‖ ≤ B * p.2.prob ρ y := by
        filter_upwards [hev_s] with p hp_s
        by_cases hpy : p.2.prob ρ y = 0
        · rw [povmCGFTerm, ite_eq_left hpy, norm_zero]
          exact mul_nonneg hB0 (p.2.prob_nonneg hρ.posSemidef y)
        · let M_fin : PaperLib.Matrix.POVM d (Fin (Fintype.card Y)) 𝕜 :=
            { op := fun i ↦ p.2 (e.symm i)
              posSemidef := fun i ↦ p.2.posSemidef _
              sum_eq_one := by
                rw [Fintype.sum_equiv e.symm _ (fun z ↦ p.2 z) (fun _ ↦ rfl),
                  p.2.sum_coe_eq_one] }
          have hne_fin : M_fin (e y) ≠ 0 := by
            simpa [M_fin] using mt (POVM.prob_eq_zero_iff p.2 hρ y).mpr hpy
          obtain ⟨hp_pos, _, hr_mem⟩ := hbounds (Fin (Fintype.card Y)) M_fin (e y) hne_fin
          have hp_eq : M_fin.prob ρ (e y) = p.2.prob ρ y := by
            simp [PaperLib.Matrix.POVM.prob_def, M_fin]
          have hq_eq : M_fin.prob σ (e y) = p.2.prob σ y := by
            simp [PaperLib.Matrix.POVM.prob_def, M_fin]
          rw [hp_eq] at hp_pos
          rw [hp_eq, hq_eq] at hr_mem
          have hgb := hB (p.2.prob σ y / p.2.prob ρ y, p.1) ⟨hr_mem, hp_s⟩
          rw [Real.norm_eq_abs] at hgb
          simp only [povmCGFTerm, hpy, ↓reduceIte, Real.norm_eq_abs, mul_assoc]
          rw [abs_mul, abs_of_pos hp_pos, mul_comm B]
          exact mul_le_mul_of_nonneg_left hgb hp_pos.le
      have htend : Tendsto (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ B * p.2.prob ρ y)
          (𝓝 (s₀, M₀)) (𝓝 0) := by
        have hcont : Continuous (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ B * p.2.prob ρ y) :=
          continuous_const.mul ((continuous_prob ρ y).comp continuous_snd)
        have hzero : B * M₀.prob ρ y = 0 := by rw [hp0, mul_zero]
        exact hzero ▸ hcont.continuousAt
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle_ev htend)
    · let U : Set (ℝ × PaperLib.Matrix.POVM d Y 𝕜) := {p | p.2.prob ρ y ≠ 0}
      have hU_open : IsOpen U :=
        isOpen_ne.preimage ((continuous_prob ρ y).comp continuous_snd)
      have hcongr : (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ povmCGFTerm ρ σ k p.1 p.2 y)
          =ᶠ[𝓝 (s₀, M₀)]
          fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ p.2.prob ρ y *
            Real.exp (p.1 * Real.log (p.2.prob σ y / p.2.prob ρ y)) *
            (Real.log (p.2.prob σ y / p.2.prob ρ y)) ^ k := by
        filter_upwards [hU_open.mem_nhds hp0] with p hp
        have hpy : p.2.prob ρ y ≠ 0 := hp
        rw [povmCGFTerm, ite_eq_right hpy]
      have hp_c : Continuous (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ p.2.prob ρ y) :=
        (continuous_prob ρ y).comp continuous_snd
      have hq_c : Continuous (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ p.2.prob σ y) :=
        (continuous_prob σ y).comp continuous_snd
      have hlog_c : ContinuousOn
          (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ Real.log (p.2.prob σ y / p.2.prob ρ y))
          U := (hq_c.continuousOn.div hp_c.continuousOn fun _ hp ↦ hp).log fun p hp ↦
        (div_pos (POVM.prob_pos_of_ne_zero p.2 hσ (mt (POVM.prob_eq_zero_iff p.2 hρ y).mpr hp))
          (lt_of_le_of_ne (p.2.prob_nonneg hρ.posSemidef y) (Ne.symm hp))).ne'
      have h_at : ContinuousAt (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ p.2.prob ρ y *
          Real.exp (p.1 * Real.log (p.2.prob σ y / p.2.prob ρ y)) *
          (Real.log (p.2.prob σ y / p.2.prob ρ y)) ^ k) (s₀, M₀) :=
        ((hp_c.continuousOn.mul
          (Real.continuous_exp.comp_continuousOn (continuous_fst.continuousOn.mul hlog_c))).mul
          (hlog_c.pow k)).continuousAt (hU_open.mem_nhds hp0)
      exact h_at.congr hcongr.symm

/-- Joint continuity of `(s, M) ↦ povmLogHellingerCGF ρ σ s M`. -/
@[continuity, fun_prop]
theorem continuous_povmLogHellingerCGF {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Continuous (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ povmLogHellingerCGF ρ σ p.1 p.2) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · have h0 : (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦ povmLogHellingerCGF ρ σ p.1 p.2) =
        fun _ ↦ 0 :=
      funext fun p ↦ congrFun (povmLogHellingerCGF_eq_zero_of_isEmpty ρ σ p.2) p.1
    rw [h0]; exact continuous_const
  · simp_rw [povmLogHellingerCGF_eq_log_sum ρ σ hρ hσ]
    exact Continuous.log
      (continuous_finsetSum (Finset.univ : Finset Y) fun y _ ↦ continuous_povmCGFTerm hρ hσ 0 y)
      fun p ↦ (povmCGFSum_pos hρ p.1 p.2).ne'

private lemma deriv_povmLogHellingerCGF_eq [Nonempty d] {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (M : PaperLib.Matrix.POVM d Y 𝕜) (s : ℝ) :
    deriv (fun t ↦ povmLogHellingerCGF ρ σ t M) s =
      (∑ y : Y, povmCGFTerm ρ σ 1 s M y) / (∑ y : Y, povmCGFTerm ρ σ 0 s M y) := by
  have hZ₀ : HasDerivAt (fun t ↦ ∑ y : Y, povmCGFTerm ρ σ 0 t M y)
      (∑ y : Y, povmCGFTerm ρ σ 1 s M y) s :=
    HasDerivAt.fun_sum fun y _ ↦ hasDerivAt_povmCGFTerm ρ σ 0 s M y
  simp_rw [povmLogHellingerCGF_eq_log_sum ρ σ hρ hσ _ M]
  exact (hZ₀.log (povmCGFSum_pos hρ s M).ne').deriv

/-- Joint continuity of the first derivative
`(s, M) ↦ deriv (t ↦ povmLogHellingerCGF ρ σ t M) s`. -/
@[continuity, fun_prop]
theorem continuous_deriv_povmLogHellingerCGF {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Continuous (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦
      deriv (fun t ↦ povmLogHellingerCGF ρ σ t p.2) p.1) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · have h0 : (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦
        deriv (fun t ↦ povmLogHellingerCGF ρ σ t p.2) p.1) = fun _ ↦ 0 :=
      funext fun p ↦ by rw [povmLogHellingerCGF_eq_zero_of_isEmpty]; simp
    rw [h0]; exact continuous_const
  · simp_rw [deriv_povmLogHellingerCGF_eq hρ hσ]
    exact (continuous_finsetSum (Finset.univ : Finset Y) fun y _ ↦
        continuous_povmCGFTerm hρ hσ 1 y).div
      (continuous_finsetSum (Finset.univ : Finset Y) fun y _ ↦ continuous_povmCGFTerm hρ hσ 0 y)
      fun p ↦ (povmCGFSum_pos hρ p.1 p.2).ne'

/-- Continuity of `M ↦ (klDiv (POVM.outcomeMeasure M ρ hρ_dm)
(POVM.outcomeMeasure M σ hσ_dm)).toReal`. -/
@[continuity, fun_prop]
theorem continuous_klDiv_outcomeMeasure [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ρ σ : Matrix d d 𝕜} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_dm : ρ.IsDensityMatrix) (hσ_dm : σ.IsDensityMatrix) :
    Continuous (fun M : PaperLib.Matrix.POVM d Y 𝕜 ↦
      (klDiv (POVM.outcomeMeasure M ρ hρ_dm) (POVM.outcomeMeasure M σ hσ_dm)).toReal) := by
  have heq : ∀ M : PaperLib.Matrix.POVM d Y 𝕜,
      (klDiv (POVM.outcomeMeasure M ρ hρ_dm) (POVM.outcomeMeasure M σ hσ_dm)).toReal =
      ∑ y : Y, povmCGFTerm σ ρ 1 1 M y := fun M ↦ by
    rw [POVM.klDiv_outcomeMeasure_eq hρ hσ hρ_dm hσ_dm M]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hp0 : M.prob ρ y = 0
    · have hq0 : M.prob σ y = 0 :=
        POVM.prob_zero_of_eq_zero M σ ((POVM.prob_eq_zero_iff M hρ y).mp hp0)
      rw [ite_eq_left hp0, povmCGFTerm, ite_eq_left hq0]
    · obtain ⟨hp, hq⟩ := prob_pos_pair hρ hσ M hp0
      rw [ite_eq_right hp0, povmCGFTerm, ite_eq_right hq.ne', one_mul, pow_one,
        Real.exp_log (div_pos hp hq), mul_div_cancel₀ _ hq.ne']
  exact (continuous_finsetSum (Finset.univ : Finset Y) fun y _ ↦
    (continuous_povmCGFTerm hσ hρ 1 y).comp (continuous_const.prodMk continuous_id)).congr
    (fun M ↦ (heq M).symm)

private lemma secondDeriv_povmLogHellingerCGF_eq [Nonempty d] {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (M : PaperLib.Matrix.POVM d Y 𝕜) (s : ℝ) :
    deriv^[2] (fun t ↦ povmLogHellingerCGF ρ σ t M) s =
      ((∑ y : Y, povmCGFTerm ρ σ 2 s M y) * (∑ y : Y, povmCGFTerm ρ σ 0 s M y) -
        (∑ y : Y, povmCGFTerm ρ σ 1 s M y) ^ 2) /
        (∑ y : Y, povmCGFTerm ρ σ 0 s M y) ^ 2 := by
  let Z₀ : ℝ → ℝ := fun t ↦ ∑ y : Y, povmCGFTerm ρ σ 0 t M y
  let Z₁ : ℝ → ℝ := fun t ↦ ∑ y : Y, povmCGFTerm ρ σ 1 t M y
  let Z₂ : ℝ → ℝ := fun t ↦ ∑ y : Y, povmCGFTerm ρ σ 2 t M y
  have hZ₀_deriv : HasDerivAt Z₀ (Z₁ s) s :=
    HasDerivAt.fun_sum fun y _ ↦ hasDerivAt_povmCGFTerm ρ σ 0 s M y
  have hZ₁_deriv : HasDerivAt Z₁ (Z₂ s) s :=
    HasDerivAt.fun_sum fun y _ ↦ hasDerivAt_povmCGFTerm ρ σ 1 s M y
  have hderiv1 : deriv (fun t ↦ povmLogHellingerCGF ρ σ t M) = fun t ↦ Z₁ t / Z₀ t :=
    funext fun t ↦ deriv_povmLogHellingerCGF_eq hρ hσ M t
  have hdiv := hZ₁_deriv.fun_div hZ₀_deriv (povmCGFSum_pos hρ s M).ne'
  rw [Function.iterate_succ_apply', Function.iterate_one, hderiv1, hdiv.deriv, sq, sq]

/-- Joint continuity of the second derivative
`(s, M) ↦ deriv^[2] (t ↦ povmLogHellingerCGF ρ σ t M) s`. -/
@[continuity, fun_prop]
theorem continuous_secondDeriv_povmLogHellingerCGF {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Continuous (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦
      deriv^[2] (fun t ↦ povmLogHellingerCGF ρ σ t p.2) p.1) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · have h0 : (fun p : ℝ × PaperLib.Matrix.POVM d Y 𝕜 ↦
        deriv^[2] (fun t ↦ povmLogHellingerCGF ρ σ t p.2) p.1) = fun _ ↦ 0 :=
      funext fun p ↦ by rw [povmLogHellingerCGF_eq_zero_of_isEmpty]; simp
    rw [h0]; exact continuous_const
  · simp_rw [secondDeriv_povmLogHellingerCGF_eq hρ hσ]
    have h0 := continuous_finsetSum (Finset.univ : Finset Y) fun y _ ↦
      continuous_povmCGFTerm hρ hσ 0 y
    have h1 := continuous_finsetSum (Finset.univ : Finset Y) fun y _ ↦
      continuous_povmCGFTerm hρ hσ 1 y
    have h2 := continuous_finsetSum (Finset.univ : Finset Y) fun y _ ↦
      continuous_povmCGFTerm hρ hσ 2 y
    exact ((h2.mul h0).sub (h1.pow 2)).div (h0.pow 2)
      fun p ↦ pow_ne_zero 2 (povmCGFSum_pos hρ p.1 p.2).ne'

end LogHellingerCGF

section UniformSecondDerivBound

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- **Uniform curvature bound for discrete log-Hellinger CGFs** independent of `Y`, `M`, `s`. -/
theorem exists_secondDeriv_povmLogHellingerCGF_le {ρ σ : Matrix d d 𝕜}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    ∃ C ≥ 0, ∀ (Y : Type) [Fintype Y] (M : PaperLib.Matrix.POVM d Y 𝕜) (s : ℝ),
      deriv^[2] (fun t ↦ povmLogHellingerCGF ρ σ t M) s ≤ C := by
  rcases isEmpty_or_nonempty d with hd | hd
  · exact ⟨0, le_rfl, fun Y _ M s ↦ by rw [povmLogHellingerCGF_eq_zero_of_isEmpty]; simp⟩
  · obtain ⟨c_lo, c_hi, hc_lo, _, hbounds⟩ := exists_likelihoodRatio_bounds hρ hσ
    let C : ℝ := (Real.log c_lo) ^ 2 + (Real.log c_hi) ^ 2
    refine ⟨C, add_nonneg (sq_nonneg _) (sq_nonneg _), fun Y _ M s ↦ ?_⟩
    rw [secondDeriv_povmLogHellingerCGF_eq hρ hσ M s]
    set Z₀ := ∑ y : Y, povmCGFTerm ρ σ 0 s M y
    set Z₁ := ∑ y : Y, povmCGFTerm ρ σ 1 s M y
    set Z₂ := ∑ y : Y, povmCGFTerm ρ σ 2 s M y
    have hZ₀ : 0 < Z₀ := povmCGFSum_pos hρ s M
    have hZ₂_le : Z₂ ≤ C * Z₀ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hp0 : M.prob ρ y = 0
      · rw [povmCGFTerm, ite_eq_left hp0, povmCGFTerm, ite_eq_left hp0, mul_zero]
      · obtain ⟨hp_pos, _, hr_mem⟩ :=
          hbounds Y M y (mt (POVM.prob_eq_zero_iff M hρ y).mpr hp0)
        set r := M.prob σ y / M.prob ρ y
        have hlo := Real.log_le_log hc_lo hr_mem.1
        have hhi := Real.log_le_log (hc_lo.trans_le hr_mem.1) hr_mem.2
        have hlog_sq : (Real.log r) ^ 2 ≤ C := by
          by_cases hnonneg : 0 ≤ Real.log r <;>
            nlinarith [sq_nonneg (Real.log c_lo), sq_nonneg (Real.log c_hi)]
        simp only [povmCGFTerm, hp0, ↓reduceIte, pow_zero, mul_one]
        calc M.prob ρ y * Real.exp (s * Real.log r) * (Real.log r) ^ 2
            ≤ M.prob ρ y * Real.exp (s * Real.log r) * C :=
              mul_le_mul_of_nonneg_left hlog_sq (mul_nonneg hp_pos.le (Real.exp_pos _).le)
          _ = C * (M.prob ρ y * Real.exp (s * Real.log r)) := by ring
    have hnum_le : Z₂ * Z₀ - Z₁ ^ 2 ≤ C * Z₀ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hZ₂_le hZ₀.le, sq_nonneg Z₁]
    calc (Z₂ * Z₀ - Z₁ ^ 2) / Z₀ ^ 2 ≤ (C * Z₀ ^ 2) / Z₀ ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (sq_nonneg Z₀)
      _ = C := by field_simp [hZ₀.ne']

end UniformSecondDerivBound

end Matrix
