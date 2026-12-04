/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TransientGrowth.PseudospectralRadius
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Laurent.Basic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed

/-!
# Discrete Kreiss Constant and the Discrete Kreiss Matrix Theorem

For square complex matrices $A \in M_{I \times I}(\mathbb{C})$ equipped with the Euclidean $\ell^2$
operator norm $\|\cdot\|_{2 \to 2}$, this module develops:

- The **discrete-time Kreiss constant** `Matrix.discreteKreissConst`
  ($\mathcal{K}_{\mathrm{d}}(A) = \sup_{\varepsilon > 0} (\rho_\varepsilon(A) - 1) /
  \varepsilon$), vanishing on empty index sets, nonnegative in general, invariant under unitary
  conjugation, and satisfying $1 \le \mathcal{K}_{\mathrm{d}}(A)$ on nonempty index sets whenever
  the Kreiss ratio set is bounded above.
- The **dual resolvent equivalence** `Matrix.forall_pseudospectralRadius_sub_one_div_le_iff` and
  `Matrix.discreteKreissConst_eq_sSup_norm_sub_one_mul_l2_opNorm_inv`: boundedness of the
  pseudospectral ratios agrees with $\sigma(A) \subseteq \{|\mu| \le 1\}$ together with the
  exterior resolvent bound $\sup_{|z| > 1} (|z| - 1)\|(z I - A)^{-1}\|_{2 \to 2} < \infty$, and
  the two suprema agree.
- The **discrete Kreiss lower bound** `Matrix.discreteKreissConst_le_of_forall_pow_le` and
  `Matrix.discreteKreissConst_le_sSup_range_l2_opNorm_pow` via the exterior Neumann series of
  $(z I - A)^{-1}$.
- **Spijker's sharp discrete Kreiss Matrix Theorem**
  `Matrix.l2_opNorm_pow_le_discreteKreiss_bound` and
  `Matrix.l2_opNorm_pow_le_discreteKreiss_bound_of_lt_one`:
  $$\|A^t\|_{2 \to 2} \le e\, |I|\, \mathcal{K}_{\mathrm{d}}(A) \qquad \forall t \in \mathbb{N},$$
  proved via the Cauchy-Laurent integral formula for the resolvent derivative, rational
  representation via Cramer's rule and `Matrix.charmatrix.adjugate`, and Spijker's elementary
  variation bound for rational functions of bounded degree on the unit circle.

## Main declarations

- `Matrix.discreteKreissConst`, `Matrix.discreteKreissConst_def`,
  `Matrix.discreteKreissConst_of_isEmpty`, `Matrix.discreteKreissConst_nonneg`,
  `Matrix.discreteKreissConst_conj_unitary`, `Matrix.one_le_discreteKreissConst_of_bddAbove`.
- `Matrix.forall_pseudospectralRadius_sub_one_div_le_iff`,
  `Matrix.bddAbove_pseudospectralRadius_sub_one_div_iff`,
  `Matrix.discreteKreissConst_eq_sSup_norm_sub_one_mul_l2_opNorm_inv`.
- `Matrix.discreteKreissConst_le_of_forall_pow_le`,
  `Matrix.discreteKreissConst_le_sSup_range_l2_opNorm_pow`.
- `Matrix.l2_opNorm_pow_le_discreteKreiss_bound`,
  `Matrix.l2_opNorm_pow_le_discreteKreiss_bound_of_lt_one`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric NormedSpace Polynomial Set
open scoped InnerProductSpace Interval Matrix.Norms.L2Operator NNReal Real Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Discrete-Time Kreiss Constant and Dual Resolvent Equivalence -/

section DiscreteKreissConst

/-- The **discrete-time Kreiss constant**
$\mathcal{K}_{\mathrm{d}}(A) = \sup_{\varepsilon > 0} (\rho_\varepsilon(A) - 1) / \varepsilon$ of
a complex square matrix `A : Matrix ι ι ℂ` (evaluating to `0` on an empty index type or when the
ratio set is unbounded above). -/
def discreteKreissConst (A : Matrix ι ι ℂ) : ℝ :=
  sSup ((fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0)

/-- Definitional expansion of `Matrix.discreteKreissConst`. -/
theorem discreteKreissConst_def (A : Matrix ι ι ℂ) :
    A.discreteKreissConst =
      sSup ((fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0) := by rfl

/-- On an empty index type, `Matrix.discreteKreissConst` vanishes. -/
@[simp]
theorem discreteKreissConst_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) :
    A.discreteKreissConst = 0 := by
  rw [discreteKreissConst_def]
  have heq : (fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0 =
      (fun ε : ℝ ↦ -1 / ε) '' Set.Ioi 0 := by
    ext x
    simp [pseudospectralRadius_of_isEmpty]
  rw [heq]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨-1, 1, zero_lt_one, by norm_num⟩ ?_
    rintro _ ⟨ε, hε, rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le
  · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have hbdd : BddAbove ((fun ε : ℝ ↦ -1 / ε) '' Set.Ioi 0) :=
      ⟨0, by rintro _ ⟨ε, hε, rfl⟩; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le⟩
    let ε : ℝ := 2 / δ
    have hε : 0 < ε := by positivity
    have hmem : -1 / ε ∈ (fun ε : ℝ ↦ -1 / ε) '' Set.Ioi 0 := ⟨ε, hε, rfl⟩
    have hval : -1 / ε = -(δ / 2) := by dsimp [ε]; field_simp [hδ.ne']
    have hle := le_csSup hbdd hmem
    rw [hval] at hle
    linarith

/-- `Matrix.discreteKreissConst` is always nonnegative. -/
theorem discreteKreissConst_nonneg (A : Matrix ι ι ℂ) : 0 ≤ A.discreteKreissConst := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · simp
  · by_cases hbdd : BddAbove ((fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0)
    · let ε₀ : ℝ := max (1 - A.discreteSpectralRadius) 0 + 1
      have hε₀ : 0 < ε₀ := by positivity
      have hge0 : 0 ≤ (A.pseudospectralRadius ε₀ - 1) / ε₀ := by
        refine div_nonneg ?_ hε₀.le
        have hsr := discreteSpectralRadius_add_le_pseudospectralRadius A hε₀
        linarith [le_max_left (1 - A.discreteSpectralRadius) 0]
      exact hge0.trans (le_csSup hbdd ⟨ε₀, hε₀, rfl⟩)
    · rw [discreteKreissConst_def, Real.sSup_of_not_bddAbove hbdd]

/-- Unitary conjugation preserves `Matrix.discreteKreissConst`. -/
@[simp]
theorem discreteKreissConst_conj_unitary (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ).discreteKreissConst =
      A.discreteKreissConst := by
  simp only [discreteKreissConst_def, pseudospectralRadius_conj_unitary]

/-- On a nonempty index type with bounded discrete Kreiss ratios, `1 ≤ A.discreteKreissConst`. -/
theorem one_le_discreteKreissConst_of_bddAbove [Nonempty ι] (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0)) :
    1 ≤ A.discreteKreissConst := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let ε : ℝ := max 1 ((1 - A.discreteSpectralRadius) / (δ / 2) + 1)
  have hε_pos : 0 < ε := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hε_ge : (1 - A.discreteSpectralRadius) / (δ / 2) + 1 ≤ ε := le_max_right _ _
  have hle_K : (A.pseudospectralRadius ε - 1) / ε ≤ A.discreteKreissConst :=
    le_csSup hbdd ⟨ε, hε_pos, rfl⟩
  have hsr : A.discreteSpectralRadius + ε ≤ A.pseudospectralRadius ε :=
    discreteSpectralRadius_add_le_pseudospectralRadius A hε_pos
  have hlow : 1 - δ / 2 ≤ (A.discreteSpectralRadius + ε - 1) / ε := by
    rw [le_div_iff₀ hε_pos]
    have hmul : 1 - A.discreteSpectralRadius ≤ (δ / 2) * ε := by
      have hm := mul_le_mul_of_nonneg_left hε_ge (by positivity : 0 ≤ δ / 2)
      field_simp [hδ.ne'] at hm
      linarith
    nlinarith
  have hstep : (A.discreteSpectralRadius + ε - 1) / ε ≤ (A.pseudospectralRadius ε - 1) / ε :=
    div_le_div_of_nonneg_right (by linarith) hε_pos.le
  linarith

/-- **Dual resolvent equivalence for the discrete Kreiss constant**: for `0 ≤ K`,
`∀ ε > 0, (A.pseudospectralRadius ε - 1) / ε ≤ K` holds iff every eigenvalue `μ ∈ spectrum ℂ A`
lies in the closed unit disk `‖μ‖ ≤ 1` and `∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖ ≤ K`. -/
theorem forall_pseudospectralRadius_sub_one_div_le_iff (A : Matrix ι ι ℂ) {K : ℝ} (hK : 0 ≤ K) :
    (∀ ε > 0, (A.pseudospectralRadius ε - 1) / ε ≤ K) ↔
      (∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1) ∧
        ∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖ ≤ K := by
  constructor
  · intro h
    have hspec : ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1 := fun μ hμ ↦ by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      let ε : ℝ := (δ / 2) / max K 1
      have hε : 0 < ε := by positivity
      have h1 : ‖μ‖ ≤ A.pseudospectralRadius ε :=
        norm_le_pseudospectralRadius (spectrum_subset_pseudospectrum A hε hμ)
      have h2 : A.pseudospectralRadius ε - 1 ≤ K * ε := (div_le_iff₀ hε).mp (h ε hε)
      have h3 : K * ε ≤ δ / 2 := by
        dsimp [ε]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [le_max_left K 1, le_max_right K 1]
      linarith
    refine ⟨hspec, fun z hz_gt ↦ ?_⟩
    set Rnorm : ℝ := ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖
    rcases eq_or_lt_of_le (norm_nonneg (z • (1 : Matrix ι ι ℂ) - A)⁻¹) with hR0 | hRpos
    · rw [show Rnorm = 0 from hR0.symm, mul_zero]; exact hK
    · have hle : ∀ δ > 0, ‖z‖ - 1 ≤ K * (Rnorm⁻¹ + δ) := fun δ hδ ↦ by
        let ε : ℝ := Rnorm⁻¹ + δ
        have hε : 0 < ε := by positivity
        have hmem : z ∈ A.pseudospectrum ε := mem_pseudospectrum_iff.mpr ⟨hε, Or.inr <| by
          refine (inv_lt_iff_one_lt_mul₀ hε).mpr ?_
          rw [mul_comm]
          change 1 < (Rnorm⁻¹ + δ) * Rnorm
          rw [add_mul, inv_mul_cancel₀ hRpos.ne']
          linarith [mul_pos hδ hRpos]⟩
        have hnorm_le := norm_le_pseudospectralRadius hmem
        have hK_le : A.pseudospectralRadius ε - 1 ≤ K * ε := (div_le_iff₀ hε).mp (h ε hε)
        linarith
      have hzR : ‖z‖ - 1 ≤ K * Rnorm⁻¹ := by
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        have h' := hle ((η / 2) / max K 1) (by positivity)
        have hm : K * ((η / 2) / max K 1) ≤ η / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [le_max_left K 1, le_max_right K 1]
        linarith
      exact (le_mul_inv_iff₀ hRpos).mp hzR
  · rintro ⟨hspec, hres⟩ ε hε
    refine (div_le_iff₀ hε).mpr ?_
    have hle_one : A.pseudospectralRadius ε ≤ 1 + K * ε := by
      rw [pseudospectralRadius_def]
      rcases (A.pseudospectrum ε).eq_empty_or_nonempty with h_empty | h_ne
      · simp only [h_empty, image_empty, Real.sSup_empty]
        linarith [mul_nonneg hK hε.le]
      · refine csSup_le (h_ne.image norm) ?_
        rintro _ ⟨z, hz, rfl⟩
        rcases mem_pseudospectrum_iff.mp hz with ⟨_, hμ | hlt⟩
        · exact (hspec z hμ).trans (by linarith [mul_nonneg hK hε.le])
        · rcases le_or_gt ‖z‖ 1 with hz1 | hz1
          · exact hz1.trans (by linarith [mul_nonneg hK hε.le])
          · have hzK := hres z hz1
            have hmul : (‖z‖ - 1) * ε⁻¹ ≤ K :=
              (mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.mpr hz1.le)).trans hzK
            have hmul2 := mul_le_mul_of_nonneg_right hmul hε.le
            rw [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at hmul2
            linarith
    linarith

/-- Characterization of when the discrete Kreiss ratio set is bounded above. -/
theorem bddAbove_pseudospectralRadius_sub_one_div_iff (A : Matrix ι ι ℂ) :
    BddAbove ((fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0) ↔
      ∃ K : ℝ, 0 ≤ K ∧ (∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1) ∧
        ∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖ ≤ K := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨max K 0, le_max_right _ _, ?_⟩
    exact (forall_pseudospectralRadius_sub_one_div_le_iff A (le_max_right K 0)).mp fun ε hε ↦
      (hK ⟨ε, hε, rfl⟩).trans (le_max_left K 0)
  · rintro ⟨K, hK, hspec, hres⟩
    refine ⟨K, ?_⟩
    rintro _ ⟨ε, hε, rfl⟩
    exact (forall_pseudospectralRadius_sub_one_div_le_iff A hK).mpr ⟨hspec, hres⟩ ε hε

/-- Under bounded discrete Kreiss ratios (`BddAbove`), `A.discreteKreissConst` equals the
exterior resolvent supremum
`sSup ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖})`. -/
theorem discreteKreissConst_eq_sSup_norm_sub_one_mul_l2_opNorm_inv (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0)) :
    A.discreteKreissConst =
      sSup ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}) := by
  obtain ⟨K, _, hspec, hres⟩ := (bddAbove_pseudospectralRadius_sub_one_div_iff A).mp hbdd
  have hbdd_R : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}) :=
    ⟨K, by rintro _ ⟨z, hz, rfl⟩; exact hres z hz⟩
  have hne_R :
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}).Nonempty :=
    ⟨((2 : ℝ) - 1) * ‖((2 : ℂ) • 1 - A)⁻¹‖, 2, by norm_num, by simp⟩
  have hne_eps :
      ((fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0).Nonempty :=
    ⟨(A.pseudospectralRadius 1 - 1) / 1, 1, zero_lt_one, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_eps ?_
    rintro _ ⟨ε, hε, rfl⟩
    have hK_pos : 0 ≤ sSup ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}) :=
      Real.sSup_nonneg fun _ ⟨z, hz, hw⟩ ↦
        hw ▸ mul_nonneg (sub_nonneg.mpr hz.le) (norm_nonneg _)
    exact (forall_pseudospectralRadius_sub_one_div_le_iff A hK_pos).mpr
      ⟨hspec, fun z hz ↦ le_csSup hbdd_R ⟨z, hz, rfl⟩⟩ ε hε
  · refine csSup_le hne_R ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ((forall_pseudospectralRadius_sub_one_div_le_iff A A.discreteKreissConst_nonneg).mp
      fun ε hε ↦ le_csSup hbdd ⟨ε, hε, rfl⟩).2 z hz

end DiscreteKreissConst

/-! ### Discrete Kreiss Lower Bound via Exterior Neumann Series -/

section DiscreteKreissLowerBound

private lemma l2_opNorm_pow_le (A : Matrix ι ι ℂ) (t : ℕ) : ‖A ^ t‖ ≤ ‖A‖ ^ t := by
  induction t with
  | zero => simpa using l2_opNorm_one_le
  | succ t ih =>
      rw [pow_succ, pow_succ]
      exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

private lemma norm_pow_le_l2_opNorm_pow_of_mem_spectrum {A : Matrix ι ι ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ A) (t : ℕ) : ‖μ‖ ^ t ≤ ‖A ^ t‖ := by
  have hdet : (μ • (1 : Matrix ι ι ℂ) - A).det = 0 := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero] using hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = μ • v := by
    have hsub : (μ • (1 : Matrix ι ι ℂ)) *ᵥ v - A *ᵥ v = 0 := by simpa [sub_mulVec] using hv
    rw [smul_mulVec, one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  have hAtv : ∀ k : ℕ, (A ^ k) *ᵥ v = μ ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, ← pow_succ]
  let x₀ : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hx₀ : x₀ ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let x : EuclideanSpace ℂ ι := (‖x₀‖ : ℂ)⁻¹ • x₀
  have hx1 : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le,
      inv_mul_cancel₀ hx₀_pos.ne']
  have hAx : (A ^ t).toEuclideanLin x = μ ^ t • x := by
    apply WithLp.ofLp_injective 2
    have hx₀_act : (A ^ t).toEuclideanLin x₀ = μ ^ t • x₀ := by
      apply WithLp.ofLp_injective 2
      exact hAtv t
    have hx_act : (A ^ t).toEuclideanLin x = (‖x₀‖ : ℂ)⁻¹ • (μ ^ t • x₀) := by
      rw [map_smul, hx₀_act]
    exact congrArg WithLp.ofLp (hx_act.trans (smul_comm _ (μ ^ t) x₀))
  have hle_op : ‖(A ^ t).toEuclideanLin x‖ ≤ ‖A ^ t‖ := by
    have h := (toEuclideanCLM (n := ι) (𝕜 := ℂ) (A ^ t)).le_opNorm x
    rwa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM, hx1, mul_one] at h
  calc ‖μ‖ ^ t
    _ = ‖μ ^ t‖ := (norm_pow μ t).symm
    _ = ‖μ ^ t • x‖ := by rw [norm_smul, hx1, mul_one]
    _ = ‖(A ^ t).toEuclideanLin x‖ := by rw [← hAx]
    _ ≤ ‖A ^ t‖ := hle_op

private lemma norm_le_one_of_mem_spectrum_of_forall_pow_le {A : Matrix ι ι ℂ} {M : ℝ}
    (hM : ∀ t : ℕ, ‖A ^ t‖ ≤ M) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) : ‖μ‖ ≤ 1 := by
  by_contra! hgt
  obtain ⟨t, ht⟩ := (tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop M |>.exists
  have hle := (norm_pow_le_l2_opNorm_pow_of_mem_spectrum hμ t).trans (hM t)
  linarith

private lemma partial_neumann_mul_sub {A : Matrix ι ι ℂ} {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    (z • (1 : Matrix ι ι ℂ) - A) * (∑ t ∈ Finset.range N, z ^ (-(t + 1 : ℤ)) • A ^ t) =
      1 - z ^ (-(N : ℤ)) • A ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih]
      have hstep : (z • (1 : Matrix ι ι ℂ) - A) * (z ^ (-((N + 1 : ℕ) : ℤ)) • A ^ N) =
          z ^ (-(N : ℤ)) • A ^ N - z ^ (-((N + 1 : ℕ) : ℤ)) • A ^ (N + 1) := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul,
          ← pow_succ']
        have hpow : z * z ^ (-((N + 1 : ℕ) : ℤ)) = z ^ (-(N : ℤ)) := by
          calc z * z ^ (-((N + 1 : ℕ) : ℤ))
            _ = z ^ (1 : ℤ) * z ^ (-((N + 1 : ℕ) : ℤ)) := by rw [zpow_one]
            _ = z ^ (1 + -((N + 1 : ℕ) : ℤ)) := (zpow_add₀ hz _ _).symm
            _ = z ^ (-(N : ℤ)) := by congr 1; omega
        rw [hpow]
      have hcast : (-((N + 1 : ℕ) : ℤ)) = -(↑N + 1 : ℤ) := by omega
      rw [hcast] at hstep
      rw [hstep]
      simp [sub_eq_add_neg, add_assoc, add_left_comm]

private lemma hasSum_neumann_inv_sub {A : Matrix ι ι ℂ} {z : ℂ} {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρz : ρ < ‖z‖)
    (hAt : ∀ t : ℕ, ‖A ^ t‖ ≤ C * ρ ^ t) :
    HasSum (fun t : ℕ ↦ z ^ (-(t + 1 : ℤ)) • A ^ t) (z • 1 - A)⁻¹ ∧
      ‖(z • 1 - A)⁻¹‖ ≤ C / (‖z‖ - ρ) := by
  have hz_norm_pos : 0 < ‖z‖ := hρ0.trans_lt hρz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_norm_pos
  have hr_nonneg : 0 ≤ ρ * ‖z‖⁻¹ := mul_nonneg hρ0 (inv_nonneg.mpr hz_norm_pos.le)
  have hr_lt : ρ * ‖z‖⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hz_norm_pos]
  have hgeom : Summable (fun t : ℕ ↦ (C * ‖z‖⁻¹) * (ρ * ‖z‖⁻¹) ^ t) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (C * ‖z‖⁻¹)
  let f : ℕ → Matrix ι ι ℂ := fun t ↦ z ^ (-(t + 1 : ℤ)) • A ^ t
  have hbound : ∀ t : ℕ, ‖f t‖ ≤ (C * ‖z‖⁻¹) * (ρ * ‖z‖⁻¹) ^ t := fun t ↦ by
    dsimp [f]
    rw [norm_smul, norm_zpow, show -(t + 1 : ℤ) = -((t + 1 : ℕ) : ℤ) by omega,
      _root_.zpow_neg, zpow_natCast]
    calc (‖z‖ ^ (t + 1))⁻¹ * ‖A ^ t‖
      _ = (‖z‖⁻¹ * (‖z‖ ^ t)⁻¹) * ‖A ^ t‖ := by rw [pow_succ', mul_inv]
      _ ≤ (‖z‖⁻¹ * (‖z‖ ^ t)⁻¹) * (C * ρ ^ t) :=
          mul_le_mul_of_nonneg_left (hAt t) (by positivity)
      _ = (C * ‖z‖⁻¹) * (ρ * ‖z‖⁻¹) ^ t := by rw [mul_pow, inv_pow]; ring
  have hsumm : Summable f := Summable.of_norm_bounded hgeom hbound
  have hmul_tend : Tendsto
      (fun N : ℕ ↦ (z • (1 : Matrix ι ι ℂ) - A) * ∑ t ∈ Finset.range N, f t)
      atTop (𝓝 ((z • (1 : Matrix ι ι ℂ) - A) * ∑' t : ℕ, f t)) :=
    tendsto_const_nhds.mul hsumm.hasSum.tendsto_sum_nat
  have hrhs_tend : Tendsto (fun N : ℕ ↦ (1 : Matrix ι ι ℂ) - z ^ (-(N : ℤ)) • A ^ N)
      atTop (𝓝 1) := by
    have htail : Tendsto (fun N : ℕ ↦ z ^ (-(N : ℤ)) • A ^ N) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hlim : Tendsto (fun N : ℕ ↦ C * (ρ * ‖z‖⁻¹) ^ N) atTop (𝓝 0) := by
        simpa [mul_zero] using
          tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun N ↦ ?_)
      rw [norm_smul, norm_zpow, _root_.zpow_neg, zpow_natCast]
      calc (‖z‖ ^ N)⁻¹ * ‖A ^ N‖
        _ ≤ (‖z‖ ^ N)⁻¹ * (C * ρ ^ N) :=
            mul_le_mul_of_nonneg_left (hAt N) (inv_nonneg.mpr (pow_nonneg hz_norm_pos.le N))
        _ = C * (ρ * ‖z‖⁻¹) ^ N := by rw [mul_pow, inv_pow]; ring
    simpa [sub_zero] using tendsto_const_nhds.sub htail
  have heq_tend : (fun N : ℕ ↦ (z • (1 : Matrix ι ι ℂ) - A) * ∑ t ∈ Finset.range N, f t) =
      fun N : ℕ ↦ (1 : Matrix ι ι ℂ) - z ^ (-(N : ℤ)) • A ^ N :=
    funext (partial_neumann_mul_sub hz0)
  rw [heq_tend] at hmul_tend
  have hprod : (z • (1 : Matrix ι ι ℂ) - A) * (∑' t : ℕ, f t) = 1 :=
    tendsto_nhds_unique hmul_tend hrhs_tend
  have hinv_eq : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = ∑' t : ℕ, f t :=
    Matrix.inv_eq_right_inv hprod
  refine ⟨hinv_eq ▸ hsumm.hasSum, ?_⟩
  have hnorm_sum : ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤
      ∑' t : ℕ, (C * ‖z‖⁻¹) * (ρ * ‖z‖⁻¹) ^ t := by
    rw [hinv_eq]
    exact (norm_tsum_le_tsum_norm hsumm.norm).trans (hsumm.norm.tsum_le_tsum hbound hgeom)
  have htsum_eq : ∑' t : ℕ, (C * ‖z‖⁻¹) * (ρ * ‖z‖⁻¹) ^ t = C / (‖z‖ - ρ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt]
    have hz1 : ‖z‖ - ρ ≠ 0 := (sub_pos.mpr hρz).ne'
    have hz2 : 1 - ρ * ‖z‖⁻¹ ≠ 0 := (sub_pos.mpr hr_lt).ne'
    field_simp [hz_norm_pos.ne', hz1, hz2]
  exact htsum_eq ▸ hnorm_sum

private lemma neumann_inv_sub_of_norm_gt {A : Matrix ι ι ℂ} {z : ℂ} {M : ℝ}
    (hM : ∀ t : ℕ, ‖A ^ t‖ ≤ M) (hz_gt : 1 < ‖z‖) :
    HasSum (fun t : ℕ ↦ z ^ (-(t + 1 : ℤ)) • A ^ t) (z • 1 - A)⁻¹ ∧
      (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖ ≤ M := by
  obtain ⟨hs, hle⟩ := hasSum_neumann_inv_sub zero_le_one hz_gt (fun t ↦ by simpa using hM t)
  refine ⟨hs, ?_⟩
  have hsub_pos : 0 < ‖z‖ - 1 := sub_pos.mpr hz_gt
  have hm := mul_le_mul_of_nonneg_left hle hsub_pos.le
  rwa [mul_div_cancel₀ M hsub_pos.ne'] at hm

/-- **Discrete Kreiss matrix lower bound**: if `∀ t : ℕ, ‖A ^ t‖ ≤ M`, then
`A.discreteKreissConst ≤ M`. -/
theorem discreteKreissConst_le_of_forall_pow_le (A : Matrix ι ι ℂ) {M : ℝ}
    (hM : ∀ t : ℕ, ‖A ^ t‖ ≤ M) :
    A.discreteKreissConst ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using hM0
  have hspec : ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1 := fun _ hμ ↦
    norm_le_one_of_mem_spectrum_of_forall_pow_le hM hμ
  have hres : ∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖ ≤ M := fun _ hz ↦
    (neumann_inv_sub_of_norm_gt hM hz).2
  have heps := (forall_pseudospectralRadius_sub_one_div_le_iff A hM0).mpr ⟨hspec, hres⟩
  refine csSup_le ⟨(A.pseudospectralRadius 1 - 1) / 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨ε, hε, rfl⟩
  exact heps ε hε

/-- Whenever `A.discreteSpectralRadius < 1`, the power norms `{‖A ^ t‖ : t : ℕ}` are bounded above
and satisfy `A.discreteKreissConst ≤ sSup (Set.range fun t : ℕ ↦ ‖A ^ t‖)`. -/
theorem discreteKreissConst_le_sSup_range_l2_opNorm_pow (A : Matrix ι ι ℂ)
    (hρ : A.discreteSpectralRadius < 1) :
    BddAbove (Set.range fun t : ℕ ↦ ‖A ^ t‖) ∧
      A.discreteKreissConst ≤ sSup (Set.range fun t : ℕ ↦ ‖A ^ t‖) := by
  have hbdd := bddAbove_range_l2_opNorm_pow_of_discreteSpectralRadius_lt_one A hρ
  exact ⟨hbdd,
    discreteKreissConst_le_of_forall_pow_le A fun t ↦ le_csSup hbdd (Set.mem_range_self t)⟩

end DiscreteKreissLowerBound

/-! ### Spijker's Rational Variation Bound and Discrete Kreiss Matrix Theorem -/

section SpijkerUpperBound

private lemma intervalIntegral_abs_cos_eq_four :
    ∫ x in (0 : ℝ)..(2 * π), |Real.cos x| = 4 := by
  have hcont : Continuous fun x : ℝ ↦ |Real.cos x| := continuous_abs.comp Real.continuous_cos
  have hi1 := hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (π / 2)
  have hi2 := hcont.intervalIntegrable (μ := MeasureTheory.volume) (π / 2) (3 * π / 2)
  have hi3 := hcont.intervalIntegrable (μ := MeasureTheory.volume) (3 * π / 2) (2 * π)
  have hi12 := hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (3 * π / 2)
  have hsplit : ∫ x in (0 : ℝ)..(2 * π), |Real.cos x| =
      (∫ x in (0 : ℝ)..(π / 2), |Real.cos x|) +
        (∫ x in (π / 2)..(3 * π / 2), |Real.cos x|) +
        (∫ x in (3 * π / 2)..(2 * π), |Real.cos x|) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi12 hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hp1 : ∫ x in (0 : ℝ)..(π / 2), |Real.cos x| = 1 := by
    have hcongr : ∫ x in (0 : ℝ)..(π / 2), |Real.cos x| = ∫ x in (0 : ℝ)..(π / 2), Real.cos x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by positivity)] at hx
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hp2 : ∫ x in (π / 2)..(3 * π / 2), |Real.cos x| = 2 := by
    have hcongr : ∫ x in (π / 2)..(3 * π / 2), |Real.cos x| =
        ∫ x in (π / 2)..(3 * π / 2), -Real.cos x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      have hnonneg : 0 ≤ Real.cos (x - π) := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, hx.1], by linarith [Real.pi_pos, hx.2]⟩
      have hnonpos : Real.cos x ≤ 0 := by
        have hsub : Real.cos (x - π) = -Real.cos x := Real.cos_sub_pi x
        linarith
      exact abs_of_nonpos hnonpos
    rw [hcongr, intervalIntegral.integral_neg, integral_cos,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  have hp3 : ∫ x in (3 * π / 2)..(2 * π), |Real.cos x| = 1 := by
    have hcongr : ∫ x in (3 * π / 2)..(2 * π), |Real.cos x| =
        ∫ x in (3 * π / 2)..(2 * π), Real.cos x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
      have hnonneg : 0 ≤ Real.cos (x - 2 * π) := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, hx.1], by linarith [Real.pi_pos, hx.2]⟩
      rw [Real.cos_sub_two_pi] at hnonneg
      exact abs_of_nonneg hnonneg
    rw [hcongr, integral_cos, Real.sin_two_pi,
      show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  rw [hsplit, hp1, hp2, hp3]
  norm_num

private lemma intervalIntegral_abs_re_exp_neg_mul (c : ℂ) :
    ∫ φ in (0 : ℝ)..(2 * π), |(Complex.exp (-(φ : ℂ) * Complex.I) * c).re| = 4 * ‖c‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hrep : (‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I) = c :=
    Complex.norm_mul_exp_arg_mul_I c
  have hfun : ∀ φ : ℝ,
      |(Complex.exp (-(φ : ℂ) * Complex.I) * c).re| = ‖c‖ * |Real.cos (φ - Complex.arg c)| := by
    intro φ
    have h1 : Complex.exp (-(φ : ℂ) * Complex.I) * c =
        (‖c‖ : ℂ) * Complex.exp (((Complex.arg c - φ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← hrep]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h1]
    have hre : ((‖c‖ : ℂ) * Complex.exp (((Complex.arg c - φ : ℝ) : ℂ) * Complex.I)).re =
        ‖c‖ * Real.cos (Complex.arg c - φ) := by
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [hre, Real.cos_sub, abs_mul, abs_of_nonneg (norm_nonneg c)]
    congr 1
    rw [Real.cos_sub]
    ring_nf
  simp_rw [hfun, intervalIntegral.integral_const_mul]
  rw [mul_comm 4 ‖c‖]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ|) (2 * π) := fun θ ↦ by
    simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun θ : ℝ ↦ |Real.cos θ|) (Complex.arg c)]
  have hshift := hper.intervalIntegral_add_eq (0 - Complex.arg c) 0
  rw [show 0 - Complex.arg c + 2 * π = 2 * π - Complex.arg c by ring, zero_add] at hshift
  rw [hshift, intervalIntegral_abs_cos_eq_four]

private def starMirror (n : ℕ) (F : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (star (F.coeff j)) * X ^ (n - j)

private lemma natDegree_starMirror_le (n : ℕ) (F : ℂ[X]) :
    (starMirror n F).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (n + 1)) _ fun j _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_X_pow_le (n - j)).trans (Nat.sub_le n j)

private lemma pow_mul_star_eval_eq_starMirror_eval {n : ℕ} {F : ℂ[X]} (hF : F.natDegree ≤ n)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    w ^ n * star (F.eval w) = (starMirror n F).eval w := by
  have hw1 : ‖w‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hstar_w : star w = w⁻¹ := by
    have hmul : w * star w = 1 := by
      have hsq := Complex.mul_conj w
      rw [Complex.normSq_eq_norm_sq, hw1, one_pow, Complex.ofReal_one] at hsq
      simpa using hsq
    exact eq_inv_of_mul_eq_one_right hmul
  have heval : F.eval w = ∑ j ∈ Finset.range (n + 1), F.coeff j * w ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hF) w
  rw [heval, star_sum, Finset.mul_sum, starMirror, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [star_mul, star_pow, hstar_w, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, inv_pow]
  have hpow_eq : w ^ n * (w ^ j)⁻¹ = w ^ (n - j) := by
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero j hw0), ← pow_add, Nat.sub_add_cancel hj_le]
  calc w ^ n * ((w ^ j)⁻¹ * star (F.coeff j))
    _ = star (F.coeff j) * (w ^ n * (w ^ j)⁻¹) := by ring
    _ = star (F.coeff j) * w ^ (n - j) := by rw [hpow_eq]

private lemma variation_partition_le_of_card_preimage_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {u : ℝ → ℝ} (hcont : Continuous u) (hbdd : ∀ θ, |u θ| ≤ M)
    (hroots : ∀ y : ℝ, ∃ F : Finset ℝ,
      (∀ θ ∈ Set.Ico 0 (2 * π), u θ = y → θ ∈ F) ∧ F.card ≤ 2 * n)
    {m : ℕ} (hm : 0 < m) :
    let h : ℝ := (2 * π) / m
    ∑ j ∈ Finset.range m, |u (((j + 1 : ℕ) : ℝ) * h) - u ((j : ℝ) * h)| ≤ 4 * (n : ℝ) * M := by
  intro h
  have hh_pos : 0 < h := div_pos Real.two_pi_pos (Nat.cast_pos.mpr hm)
  let θ : ℕ → ℝ := fun j ↦ (j : ℝ) * h
  let J : ℕ → Set ℝ := fun j ↦
    Set.Ioo (min (u (θ j)) (u (θ (j + 1)))) (max (u (θ j)) (u (θ (j + 1))))
  have hJ_meas : ∀ j : ℕ, MeasurableSet (J j) := fun _ ↦ measurableSet_Ioo
  have hJ_int : ∀ j : ℕ, Integrable ((J j).indicator (fun _ ↦ (1 : ℝ))) := fun j ↦ by
    rw [integrable_indicator_iff (hJ_meas j)]
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hJ_vol : ∀ j : ℕ,
      ∫ y : ℝ, (J j).indicator (fun _ ↦ (1 : ℝ)) y = |u (θ (j + 1)) - u (θ j)| := fun j ↦ by
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) (hJ_meas j), smul_eq_mul, mul_one,
      Measure.real_def]
    dsimp only [J]
    rw [Real.volume_Ioo]
    have hle : min (u (θ j)) (u (θ (j + 1))) ≤ max (u (θ j)) (u (θ (j + 1))) := min_le_max
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    rcases le_total (u (θ j)) (u (θ (j + 1))) with h1 | h1
    · rw [min_eq_left h1, max_eq_right h1, abs_of_nonneg (sub_nonneg.mpr h1)]
    · rw [min_eq_right h1, max_eq_left h1, abs_of_nonpos (sub_nonpos.mpr h1)]; ring
  have hpointwise : ∀ y : ℝ,
      (∑ j ∈ Finset.range m, (J j).indicator (fun _ ↦ (1 : ℝ)) y) ≤
        (Set.Icc (-M) M).indicator (fun _ ↦ (2 * (n : ℝ))) y := fun y ↦ by
    by_cases hyM : y ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem hyM]
      let S : Finset ℕ := (Finset.range m).filter (fun j ↦ y ∈ J j)
      have hsum_card : (∑ j ∈ Finset.range m, (J j).indicator (fun _ ↦ (1 : ℝ)) y) =
          (S.card : ℝ) := by
        simp_rw [Set.indicator_apply]
        rw [← Finset.sum_filter (p := fun j ↦ y ∈ J j), Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_card]
      obtain ⟨F, hF_mem, hF_card⟩ := hroots y
      have hex_t : ∀ j : ℕ, j ∈ S → ∃ t ∈ Set.Ioo (θ j) (θ (j + 1)), u t = y := fun j hj ↦ by
        have hyJ : y ∈ J j := (Finset.mem_filter.mp hj).2
        have hle : θ j ≤ θ (j + 1) := by dsimp [θ]; push_cast; nlinarith [hh_pos]
        dsimp only [J] at hyJ
        rcases le_total (u (θ j)) (u (θ (j + 1))) with hu | hu
        · rw [min_eq_left hu, max_eq_right hu] at hyJ
          exact intermediate_value_Ioo hle hcont.continuousOn hyJ
        · rw [min_eq_right hu, max_eq_left hu] at hyJ
          exact intermediate_value_Ioo' hle hcont.continuousOn hyJ
      classical
      let pick : ℕ → ℝ := fun j ↦
        if hj : j ∈ S then Classical.choose (hex_t j hj) else 0
      have hpick_spec : ∀ j (hj : j ∈ S),
          pick j ∈ Set.Ioo (θ j) (θ (j + 1)) ∧ u (pick j) = y := fun j hj ↦ by
        simpa [pick, hj] using Classical.choose_spec (hex_t j hj)
      have hmap : ∀ j ∈ S, pick j ∈ F := fun j hj ↦ by
        have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        obtain ⟨ht_oo, huty⟩ := hpick_spec j hj
        have ht0 : 0 ≤ pick j := by
          have h0 : 0 ≤ θ j := mul_nonneg (Nat.cast_nonneg j) hh_pos.le
          exact h0.trans ht_oo.1.le
        have htm : pick j < 2 * π := by
          have h1 : θ (j + 1) ≤ θ m := by
            dsimp [θ]
            refine mul_le_mul_of_nonneg_right ?_ hh_pos.le
            exact_mod_cast hj_lt
          have h2 : θ m = 2 * π := by
            dsimp [θ, h]
            field_simp [(Nat.cast_ne_zero.mpr hm.ne')]
          exact ht_oo.2.trans_le (h1.trans_eq h2)
        exact hF_mem (pick j) ⟨ht0, htm⟩ huty
      have hinj : Set.InjOn pick S := fun j₁ hj₁ j₂ hj₂ hpeq ↦ by
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exfalso
          have h1 := (hpick_spec j₁ hj₁).1.2
          have h2 := (hpick_spec j₂ hj₂).1.1
          have hle : θ (j₁ + 1) ≤ θ j₂ := by
            dsimp [θ]
            refine mul_le_mul_of_nonneg_right ?_ hh_pos.le
            exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · rfl
        · exfalso
          have h1 := (hpick_spec j₂ hj₂).1.2
          have h2 := (hpick_spec j₁ hj₁).1.1
          have hle : θ (j₂ + 1) ≤ θ j₁ := by
            dsimp [θ]
            refine mul_le_mul_of_nonneg_right ?_ hh_pos.le
            exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      have hcard_le : S.card ≤ 2 * n :=
        (Finset.card_le_card_of_injOn pick hmap hinj).trans hF_card
      exact_mod_cast hcard_le
    · rw [Set.indicator_of_notMem hyM]
      refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
      apply Set.indicator_of_notMem
      intro hyJ
      apply hyM
      have ha : u (θ j) ∈ Set.Icc (-M) M := abs_le.mp (hbdd _)
      have hb : u (θ (j + 1)) ∈ Set.Icc (-M) M := abs_le.mp (hbdd _)
      exact ⟨(le_min ha.1 hb.1).trans hyJ.1.le, hyJ.2.le.trans (max_le ha.2 hb.2)⟩
  have hRHS_int : Integrable ((Set.Icc (-M) M).indicator (fun _ ↦ (2 * (n : ℝ)))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hint_le := MeasureTheory.integral_mono
    (MeasureTheory.integrable_finsetSum _ fun j _ ↦ hJ_int j) hRHS_int hpointwise
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hJ_int j] at hint_le
  simp_rw [hJ_vol] at hint_le
  have hRHS_val : ∫ y : ℝ, (Set.Icc (-M) M).indicator (fun _ ↦ (2 * (n : ℝ))) y =
      4 * (n : ℝ) * M := by
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  dsimp only [θ] at hint_le
  linarith

private lemma intervalIntegral_abs_deriv_le_of_variation_bound {C : ℝ}
    {u u' : ℝ → ℝ}
    (hderiv : ∀ θ ∈ Set.Icc 0 (2 * π), HasDerivAt u (u' θ) θ)
    (hcont' : ContinuousOn u' (Set.Icc 0 (2 * π)))
    (hvar : ∀ m : ℕ, 0 < m →
      ∑ j ∈ Finset.range m,
        |u (((j + 1 : ℕ) : ℝ) * (2 * π / m)) - u ((j : ℝ) * (2 * π / m))| ≤ C) :
    ∫ θ in (0 : ℝ)..(2 * π), |u' θ| ≤ C := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let ε' : ℝ := ε / (8 * π)
  have hε' : 0 < ε' := by positivity
  have hunif : UniformContinuousOn u' (Set.Icc 0 (2 * π)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont'
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif ε' hε'
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / (2 * π))
  let m : ℕ := m₀ + 1
  have hm_pos : 0 < m := Nat.succ_pos m₀
  let h : ℝ := (2 * π) / m
  have hh_pos : 0 < h := div_pos Real.two_pi_pos (Nat.cast_pos.mpr hm_pos)
  have hh_lt : h < δ := by
    have hm1 : (1 : ℝ) / ((m₀ : ℝ) + 1) < δ / (2 * π) := by simpa using hm₀
    calc h = (2 * π) * (1 / ((m₀ : ℝ) + 1)) := by dsimp [h, m]; push_cast; ring
      _ < (2 * π) * (δ / (2 * π)) := mul_lt_mul_of_pos_left hm1 Real.two_pi_pos
      _ = δ := mul_div_cancel₀ δ Real.two_pi_pos.ne'
  let θ : ℕ → ℝ := fun j ↦ (j : ℝ) * h
  have hθ_mem : ∀ j ≤ m, θ j ∈ Set.Icc 0 (2 * π) := fun j hj ↦ by
    refine ⟨mul_nonneg (Nat.cast_nonneg j) hh_pos.le, ?_⟩
    have hm_eq : θ m = 2 * π := by
      dsimp [θ, h]; field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']
    rw [← hm_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh_pos.le
  have hpiece : ∀ j < m,
      ∫ t in θ j..θ (j + 1), |u' t| ≤ |u (θ (j + 1)) - u (θ j)| + 2 * h * ε' := fun j hj ↦ by
    have hθ_le : θ j ≤ θ (j + 1) := by dsimp [θ]; push_cast; nlinarith [hh_pos]
    have hsub : Set.Icc (θ j) (θ (j + 1)) ⊆ Set.Icc 0 (2 * π) := fun t ht ↦
      ⟨(hθ_mem j hj.le).1.trans ht.1, ht.2.trans (hθ_mem (j + 1) hj).2⟩
    have hcont_j : ContinuousOn u' (Set.Icc (θ j) (θ (j + 1))) := hcont'.mono hsub
    have hint_u' : IntervalIntegrable u' MeasureTheory.volume (θ j) (θ (j + 1)) :=
      hcont_j.intervalIntegrable_of_Icc hθ_le
    have hint_abs : IntervalIntegrable (fun t ↦ |u' t|) MeasureTheory.volume (θ j) (θ (j + 1)) :=
      (continuous_abs.comp_continuousOn hcont_j).intervalIntegrable_of_Icc hθ_le
    have hint_const : IntervalIntegrable (fun _ : ℝ ↦ ε') MeasureTheory.volume (θ j) (θ (j + 1)) :=
      intervalIntegrable_const
    have hftc : u (θ (j + 1)) - u (θ j) = ∫ t in θ j..θ (j + 1), u' t := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) hint_u').symm
      rw [Set.uIcc_of_le hθ_le] at ht
      exact hderiv t (hsub ht)
    have hclose : ∀ t ∈ Set.Icc (θ j) (θ (j + 1)), |u' t - u' (θ j)| ≤ ε' := fun t ht ↦ by
      have hdist : dist t (θ j) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hdiff : θ (j + 1) - θ j = h := by dsimp [θ]; push_cast; ring
        linarith [ht.2]
      exact (hδ t (hsub ht) (θ j) (hθ_mem j hj.le) hdist).le
    have hint1 : ∫ t in θ j..θ (j + 1), |u' t| ≤
        ∫ t in θ j..θ (j + 1), (|u' (θ j)| + ε') := by
      refine intervalIntegral.integral_mono_on hθ_le hint_abs intervalIntegrable_const fun t ht ↦ ?_
      have htri : |u' t| ≤ |u' (θ j)| + |u' t - u' (θ j)| := by
        calc |u' t| = |u' (θ j) + (u' t - u' (θ j))| := by ring_nf
          _ ≤ |u' (θ j)| + |u' t - u' (θ j)| := abs_add_le _ _
      exact htri.trans (add_le_add le_rfl (hclose t ht))
    have hconst1 : ∫ _ in θ j..θ (j + 1), (|u' (θ j)| + ε') = h * (|u' (θ j)| + ε') := by
      rw [intervalIntegral.integral_const, show θ (j + 1) - θ j = h by dsimp [θ]; push_cast; ring,
        smul_eq_mul]
    have hint2 : h * |u' (θ j)| - h * ε' ≤ |∫ t in θ j..θ (j + 1), u' t| := by
      have hdiff_int : |∫ t in θ j..θ (j + 1), (u' (θ j) - u' t)| ≤ h * ε' := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le hθ_le
          (.of_forall fun t ht ↦ ?_) hint_const).trans_eq ?_
        · rw [Real.norm_eq_abs, abs_sub_comm]
          exact hclose t ⟨ht.1.le, ht.2⟩
        · rw [intervalIntegral.integral_const,
            show θ (j + 1) - θ j = h by dsimp [θ]; push_cast; ring, smul_eq_mul]
      have hc2 : ∫ _ in θ j..θ (j + 1), u' (θ j) = h * u' (θ j) := by
        rw [intervalIntegral.integral_const, show θ (j + 1) - θ j = h by dsimp [θ]; push_cast; ring,
          smul_eq_mul]
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_u', hc2] at hdiff_int
      have htri : |h * u' (θ j)| ≤ |h * u' (θ j) - ∫ t in θ j..θ (j + 1), u' t| +
          |∫ t in θ j..θ (j + 1), u' t| := by
        calc |h * u' (θ j)|
          _ = |(h * u' (θ j) - ∫ t in θ j..θ (j + 1), u' t) + ∫ t in θ j..θ (j + 1), u' t| := by
              ring_nf
          _ ≤ |h * u' (θ j) - ∫ t in θ j..θ (j + 1), u' t| + |∫ t in θ j..θ (j + 1), u' t| :=
              abs_add_le _ _
      rw [abs_mul, abs_of_pos hh_pos] at htri
      linarith
    rw [hconst1] at hint1
    rw [← hftc] at hint2
    linarith
  have hsum_int : ∑ j ∈ Finset.range m, ∫ t in θ j..θ (j + 1), |u' t| =
      ∫ t in (0 : ℝ)..(2 * π), |u' t| := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := θ) (n := m) (f := fun t ↦ |u' t|) fun k hk ↦ by
      have hθ_le : θ k ≤ θ (k + 1) := by dsimp [θ]; push_cast; nlinarith [hh_pos]
      have hsub : Set.Icc (θ k) (θ (k + 1)) ⊆ Set.Icc 0 (2 * π) := fun t ht ↦
        ⟨(hθ_mem k hk.le).1.trans ht.1, ht.2.trans (hθ_mem (k + 1) hk).2⟩
      exact (continuous_abs.comp_continuousOn (hcont'.mono hsub)).intervalIntegrable_of_Icc hθ_le
    have hθ0 : θ 0 = 0 := by simp [θ]
    have hθm : θ m = 2 * π := by
      dsimp [θ, h]
      field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']
    rw [hθ0, hθm] at hsum
    exact hsum
  have hbound : ∫ t in (0 : ℝ)..(2 * π), |u' t| ≤
      (∑ j ∈ Finset.range m, |u (θ (j + 1)) - u (θ j)|) + (m : ℝ) * (2 * h * ε') := by
    rw [← hsum_int]
    calc ∑ j ∈ Finset.range m, ∫ t in θ j..θ (j + 1), |u' t|
      _ ≤ ∑ j ∈ Finset.range m, (|u (θ (j + 1)) - u (θ j)| + 2 * h * ε') :=
          Finset.sum_le_sum fun j hj ↦ hpiece j (Finset.mem_range.mp hj)
      _ = (∑ j ∈ Finset.range m, |u (θ (j + 1)) - u (θ j)|) + (m : ℝ) * (2 * h * ε') := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_eps : (m : ℝ) * (2 * h * ε') = ε / 2 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hpi_ne : π ≠ 0 := Real.pi_ne_zero
    dsimp [h, ε']
    field_simp [hm_ne, hpi_ne]
    ring
  have hv := hvar m hm_pos
  dsimp only [θ, h] at hbound
  rw [hm_eps] at hbound
  linarith

private lemma spijker_rational_arc_length {n : ℕ} {P Q : ℂ[X]}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (hQ0 : ∀ w ∈ sphere (0 : ℂ) 1, Q.eval w ≠ 0) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ sphere (0 : ℂ) 1, ‖P.eval w / Q.eval w‖ ≤ M) :
    ∫ θ in (0 : ℝ)..(2 * π),
      ‖(P.derivative.eval (circleMap 0 1 θ) * Q.eval (circleMap 0 1 θ) -
          P.eval (circleMap 0 1 θ) * Q.derivative.eval (circleMap 0 1 θ)) /
        (Q.eval (circleMap 0 1 θ)) ^ 2‖ ≤ 2 * π * (n : ℝ) * M := by
  let q : ℂ → ℂ := fun w ↦ P.eval w / Q.eval w
  let q' : ℂ → ℂ := fun w ↦
    (P.derivative.eval w * Q.eval w - P.eval w * Q.derivative.eval w) / (Q.eval w) ^ 2
  have hq_deriv : ∀ w ∈ sphere (0 : ℂ) 1, HasDerivAt q (q' w) w := fun w hw ↦
    (P.hasDerivAt w).div (Q.hasDerivAt w) (hQ0 w hw)
  have hc_cont : Continuous fun θ : ℝ ↦ q' (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I) := by
    have hQ_ne : ∀ θ : ℝ, Q.eval (circleMap 0 1 θ) ≠ 0 := fun θ ↦
      hQ0 _ (circleMap_mem_sphere 0 zero_le_one θ)
    have hq'_cont : Continuous fun θ : ℝ ↦ q' (circleMap 0 1 θ) := by
      dsimp [q']
      refine Continuous.div ?_ ?_ (fun θ ↦ pow_ne_zero 2 (hQ_ne θ))
      · exact ((P.derivative.continuous.comp (continuous_circleMap 0 1)).mul
          (Q.continuous.comp (continuous_circleMap 0 1))).sub
          ((P.continuous.comp (continuous_circleMap 0 1)).mul
            (Q.derivative.continuous.comp (continuous_circleMap 0 1)))
      · exact (Q.continuous.comp (continuous_circleMap 0 1)).pow 2
    exact hq'_cont.mul ((continuous_circleMap 0 1).mul continuous_const)
  let c : ℝ → ℂ := fun θ ↦ q' (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I)
  have hnorm_c : ∀ θ : ℝ, ‖c θ‖ = ‖q' (circleMap 0 1 θ)‖ := fun θ ↦ by
    dsimp [c]
    rw [norm_mul, norm_mul, norm_circleMap_zero, abs_one, Complex.norm_I, mul_one, mul_one]
  let F : ℝ × ℝ → ℝ := fun p ↦ |(Complex.exp (-(p.1 : ℂ) * Complex.I) * c p.2).re|
  have hF_cont : Continuous F :=
    continuous_abs.comp (Complex.continuous_re.comp
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).mul
          (hc_cont.comp continuous_snd)))
  have hinner_const : ∀ θ : ℝ, ∫ φ in (0 : ℝ)..(2 * π), F (φ, θ) = 4 * ‖c θ‖ := fun θ ↦
    intervalIntegral_abs_re_exp_neg_mul (c θ)
  have hF_on_Icc :
      IntegrableOn F (Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (0 : ℝ) (2 * π)) volume :=
    hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hF_on_uIoc :
      IntegrableOn F (Set.uIoc (0 : ℝ) (2 * π) ×ˢ Set.uIoc (0 : ℝ) (2 * π)) volume := by
    refine hF_on_Icc.mono_set (Set.prod_mono ?_ ?_) <;>
      · rw [Set.uIoc_of_le Real.two_pi_pos.le]
        exact Set.Ioc_subset_Icc_self
  have hF_prod :
      Integrable F
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))) := by
    have h1 := hF_on_uIoc
    rwa [Set.uIoc_of_le Real.two_pi_pos.le, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict] at h1
  have hswap :
      (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..(2 * π), F (φ, θ)) =
        ∫ θ in (0 : ℝ)..(2 * π), ∫ φ in (0 : ℝ)..(2 * π), F (φ, θ) :=
    MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun φ θ ↦ F (φ, θ)) hF_on_uIoc
  have hphi_bound : ∀ φ : ℝ, ∫ θ in (0 : ℝ)..(2 * π), F (φ, θ) ≤ 4 * (n : ℝ) * M := by
    intro φ
    let α : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)
    have hα_norm : ‖α‖ = 1 := by
      simpa [α, neg_mul] using Complex.norm_exp_ofReal_mul_I (-φ)
    let gφ : ℝ → ℂ := fun θ ↦ α * q (circleMap 0 1 θ)
    let u : ℝ → ℝ := fun θ ↦ (gφ θ).re
    let u' : ℝ → ℝ := fun θ ↦ (α * c θ).re
    have hu_cont : Continuous u := by
      refine Complex.continuous_re.comp (continuous_const.mul ?_)
      have hQ_ne : ∀ θ : ℝ, Q.eval (circleMap 0 1 θ) ≠ 0 := fun θ ↦
        hQ0 _ (circleMap_mem_sphere 0 zero_le_one θ)
      exact (P.continuous.comp (continuous_circleMap 0 1)).div
        (Q.continuous.comp (continuous_circleMap 0 1)) hQ_ne
    have hu'_cont : ContinuousOn u' (Set.Icc 0 (2 * π)) :=
      (Complex.continuous_re.comp (continuous_const.mul hc_cont)).continuousOn
    have hu_deriv : ∀ θ : ℝ, HasDerivAt u (u' θ) θ := fun θ ↦ by
      have hw : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
      have hcm : HasDerivAt (circleMap 0 1) (circleMap 0 1 θ * Complex.I) θ := by
        simpa [circleMap] using hasDerivAt_circleMap 0 1 θ
      have hqc : HasDerivAt (fun t : ℝ ↦ q (circleMap 0 1 t)) (c θ) θ := by
        simpa [Function.comp_def, c, smul_eq_mul, mul_comm] using (hq_deriv _ hw).scomp θ hcm
      have hgc : HasDerivAt gφ (α * c θ) θ := hqc.const_mul α
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hgc).congr_deriv rfl
    have hF_eq : ∀ θ : ℝ, F (φ, θ) = |u' θ| := fun θ ↦ rfl
    simp_rw [hF_eq]
    have hubdd : ∀ θ : ℝ, |u θ| ≤ M := fun θ ↦ by
      have h1 : |u θ| ≤ ‖gφ θ‖ := Complex.abs_re_le_norm (gφ θ)
      have h2 : ‖gφ θ‖ ≤ M := by
        dsimp [gφ]
        rw [norm_mul, hα_norm, one_mul]
        exact hM _ (circleMap_mem_sphere 0 zero_le_one θ)
      exact h1.trans h2
    let H : ℝ → ℂ[X] := fun y ↦
      C α * P * starMirror n Q + C (star α) * starMirror n P * Q -
        C (2 * (y : ℂ)) * (Q * starMirror n Q)
    have hH_deg : ∀ y : ℝ, (H y).natDegree ≤ 2 * n := fun y ↦ by
      have h1 : (C α * P * starMirror n Q).natDegree ≤ 2 * n := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1a : (C α * P).natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hP
        have h1b : (starMirror n Q).natDegree ≤ n := natDegree_starMirror_le n Q
        omega
      have h2 : (C (star α) * starMirror n P * Q).natDegree ≤ 2 * n := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h2a : (C (star α) * starMirror n P).natDegree ≤ n :=
          (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_starMirror_le n P)
        omega
      have h3 : (C (2 * (y : ℂ)) * (Q * starMirror n Q)).natDegree ≤ 2 * n := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h3b : (starMirror n Q).natDegree ≤ n := natDegree_starMirror_le n Q
        omega
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)) h3)
    have hH_eval : ∀ (y : ℝ) (θ : ℝ),
        (H y).eval (circleMap 0 1 θ) = 0 ↔ u θ = y := by
      intro y θ
      let w : ℂ := circleMap 0 1 θ
      have hw : w ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
      have hw0 : w ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hw
        exact norm_pos_iff.mp (by linarith)
      have hQw0 : Q.eval w ≠ 0 := hQ0 w hw
      have hPQ_star : (starMirror n P).eval w = w ^ n * star (P.eval w) :=
        (pow_mul_star_eval_eq_starMirror_eval hP hw).symm
      have hQQ_star : (starMirror n Q).eval w = w ^ n * star (Q.eval w) :=
        (pow_mul_star_eval_eq_starMirror_eval hQ hw).symm
      have hsq_ne : Q.eval w * star (Q.eval w) ≠ 0 :=
        mul_ne_zero hQw0 (star_ne_zero.mpr hQw0)
      have hfac : (H y).eval w =
          2 * w ^ n * (Q.eval w * star (Q.eval w)) * ((u θ - y : ℝ) : ℂ) := by
        have hre2 : (2 : ℂ) * (u θ : ℂ) =
            α * (P.eval w / Q.eval w) + star α * (star (P.eval w) / star (Q.eval w)) := by
          have hz : gφ θ + star (gφ θ) = 2 * ((gφ θ).re : ℂ) := by
            apply Complex.ext <;> simp; ring
          dsimp [u, gφ, q] at hz ⊢
          simpa [map_mul, map_div₀] using hz.symm
        simp only [H, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, hPQ_star, hQQ_star]
        have hfrac : α * P.eval w * (w ^ n * star (Q.eval w)) +
            star α * (w ^ n * star (P.eval w)) * Q.eval w =
            w ^ n * (Q.eval w * star (Q.eval w)) *
              (α * (P.eval w / Q.eval w) + star α * (star (P.eval w) / star (Q.eval w))) := by
          field_simp [hQw0, star_ne_zero.mpr hQw0]
        rw [hfrac, ← hre2, Complex.ofReal_sub]
        ring
      rw [hfac]
      have hnz : 2 * w ^ n * (Q.eval w * star (Q.eval w)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero n hw0)) hsq_ne
      rw [mul_eq_zero, or_iff_right_of_imp (fun h ↦ False.elim (hnz h)), Complex.ofReal_eq_zero,
        sub_eq_zero]
    by_cases hzero : ∃ y₀ : ℝ, H y₀ = 0
    · obtain ⟨y₀, hy₀⟩ := hzero
      have hu_const : ∀ θ : ℝ, u θ = y₀ := fun θ ↦ by
        rw [← hH_eval y₀ θ, hy₀, Polynomial.eval_zero]
      have hu'_zero : ∀ θ : ℝ, u' θ = 0 := fun θ ↦ by
        have hc0 : HasDerivAt u 0 θ :=
          (hasDerivAt_const θ y₀).congr_of_eventuallyEq (.of_forall hu_const)
        exact (hu_deriv θ).unique hc0
      have hint0 : ∫ θ in (0 : ℝ)..(2 * π), |u' θ| = 0 := by simp [hu'_zero]
      rw [hint0]
      positivity
    · push Not at hzero
      have hroots : ∀ y : ℝ, ∃ Ffin : Finset ℝ,
          (∀ θ ∈ Set.Ico (0 : ℝ) (2 * π), u θ = y → θ ∈ Ffin) ∧ Ffin.card ≤ 2 * n := by
        intro y
        classical
        let R : Finset ℂ := (H y).roots.toFinset
        let R' : Finset ℂ := R.filter fun z ↦
          ∃ θ ∈ Set.Ico (0 : ℝ) (2 * π), circleMap 0 1 θ = z
        let Ffin : Finset ℝ := R'.image fun z ↦
          if hz : ∃ θ ∈ Set.Ico (0 : ℝ) (2 * π), circleMap 0 1 θ = z then hz.choose else 0
        refine ⟨Ffin, fun θ hθ huty ↦ ?_, ?_⟩
        · have hev : (H y).eval (circleMap 0 1 θ) = 0 := (hH_eval y θ).mpr huty
          have hmem_roots : circleMap 0 1 θ ∈ (H y).roots :=
            (Polynomial.mem_roots (hzero y)).mpr hev
          have hmem_R' : circleMap 0 1 θ ∈ R' :=
            Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem_roots, ⟨θ, hθ, rfl⟩⟩
          refine Finset.mem_image.mpr ⟨circleMap 0 1 θ, hmem_R', ?_⟩
          split_ifs with hz
          · have hinj : (Set.Ico (0 : ℝ) (2 * π)).InjOn (circleMap 0 1) :=
              injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)
            exact hinj hz.choose_spec.1 hθ hz.choose_spec.2
          · exact absurd ⟨θ, hθ, rfl⟩ hz
        · calc Ffin.card
            _ ≤ R'.card := Finset.card_image_le
            _ ≤ R.card := Finset.card_filter_le _ _
            _ ≤ (H y).roots.card := Multiset.toFinset_card_le _
            _ ≤ (H y).natDegree := Polynomial.card_roots' (H y)
            _ ≤ 2 * n := hH_deg y
      exact intervalIntegral_abs_deriv_le_of_variation_bound
        (fun θ _ ↦ hu_deriv θ) hu'_cont
        fun m hm ↦ variation_partition_le_of_card_preimage_le hM0 hu_cont hubdd hroots hm
  have hint_outer :
      IntervalIntegrable (fun φ ↦ ∫ θ in (0 : ℝ)..(2 * π), F (φ, θ))
        MeasureTheory.volume 0 (2 * π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    have hprod_left := hF_prod.integral_prod_left
    simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hprod_left
    exact hprod_left
  have houter_le :
      (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..(2 * π), F (φ, θ)) ≤
        ∫ _ in (0 : ℝ)..(2 * π), 4 * (n : ℝ) * M :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_outer intervalIntegrable_const
      fun φ _ ↦ hphi_bound φ
  have hlhs_eq :
      (∫ θ in (0 : ℝ)..(2 * π), ∫ φ in (0 : ℝ)..(2 * π), F (φ, θ)) =
        4 * ∫ θ in (0 : ℝ)..(2 * π), ‖c θ‖ := by
    simp_rw [hinner_const, intervalIntegral.integral_const_mul]
  rw [hswap, hlhs_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at houter_le
  have hdiv : ∫ θ in (0 : ℝ)..(2 * π), ‖c θ‖ ≤ 2 * π * (n : ℝ) * M := by linarith
  simpa only [hnorm_c] using hdiv

private lemma charmatrix_adjugate_natDegree_le (A : Matrix ι ι ℂ) (i j : ι) :
    (A.charmatrix.adjugate i j).natDegree ≤ Fintype.card ι := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le (Equiv.Perm.sign σ) _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hsum : ∑ k : ι, ((A.charmatrix.updateRow j (Pi.single i 1)) (σ k) k).natDegree ≤
      ∑ _k : ι, (1 : ℕ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hσj : σ k = j
    · rw [hσj, Matrix.updateRow_self]
      by_cases hki : k = i
      · simp [hki]
      · simp [hki]
    · rw [Matrix.updateRow_ne hσj]
      exact (Matrix.charmatrix_apply_natDegree_le (M := A) (σ k) k).trans (by split_ifs <;> omega)
  simpa using hsum

private lemma circleMap_zero_mul (r θ : ℝ) :
    circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by
  simp [circleMap]

/-- **Spijker's sharp discrete Kreiss Matrix Theorem**: if the Kreiss ratio set
`{(A.pseudospectralRadius ε - 1) / ε : ε > 0}` is bounded above, then for every `t : ℕ`,
`‖A ^ t‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.discreteKreissConst`. -/
theorem l2_opNorm_pow_le_discreteKreiss_bound (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0))
    (t : ℕ) :
    ‖A ^ t‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.discreteKreissConst := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Subsingleton.elim (A ^ t) 0]
  set K : ℝ := A.discreteKreissConst
  set n : ℕ := Fintype.card ι
  have hK_ge_one : 1 ≤ K := one_le_discreteKreissConst_of_bddAbove A hbdd
  have hK_nonneg : 0 ≤ K := zero_le_one.trans hK_ge_one
  have hfor := (forall_pseudospectralRadius_sub_one_div_le_iff A hK_nonneg).mp fun ε hε ↦
    le_csSup hbdd ⟨ε, hε, rfl⟩
  have hspec : ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1 := hfor.1
  have hres : ∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖ ≤ K := hfor.2
  have hQ0_ne : ∀ z : ℂ, 1 < ‖z‖ → A.charpoly.eval z ≠ 0 := fun z hz heval ↦
    hz.not_ge (hspec z ((A.mem_spectrum_iff_charpoly_eval_eq_zero z).mpr heval))
  have hquad_bound : ∀ u v : EuclideanSpace ℂ ι, ‖u‖ = 1 → ‖v‖ = 1 →
      ‖⟪u, (A ^ t).toEuclideanLin v⟫_ℂ‖ ≤ Real.exp 1 * (n : ℝ) * K := by
    intro u v hu1 hv1
    let P₀ : ℂ[X] :=
      ∑ i : ι, ∑ j : ι, C (star (u.ofLp i) * v.ofLp j) * A.charmatrix.adjugate i j
    let Q₀ : ℂ[X] := A.charpoly
    have hP₀_deg : P₀.natDegree ≤ n := by
      refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦ ?_
      refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans (charmatrix_adjugate_natDegree_le A i j)
    have hQ₀_deg : Q₀.natDegree ≤ n := (Matrix.charpoly_natDegree_eq_dim A).le
    let f : ℂ → ℂ := fun z ↦ P₀.eval z / Q₀.eval z
    have hf_eq : ∀ z : ℂ, 1 < ‖z‖ → f z = ⟪u, (z • 1 - A)⁻¹.toEuclideanLin v⟫_ℂ := by
      intro z hz
      have hdet_eq : (z • (1 : Matrix ι ι ℂ) - A).det = Q₀.eval z := by
        dsimp only [Q₀]
        rw [Matrix.eval_charpoly]
        congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
      have hadj_map : (A.charmatrix.adjugate.map (Polynomial.evalRingHom z)) =
          (z • (1 : Matrix ι ι ℂ) - A).adjugate := by
        change (Polynomial.evalRingHom z).mapMatrix A.charmatrix.adjugate = _
        rw [RingHom.map_adjugate]
        congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
      have hinv_eq : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ =
          (Q₀.eval z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - A).adjugate := by
        rw [Matrix.inv_def, hdet_eq, Ring.inverse_eq_inv]
      have hinner_expand : ∀ M : Matrix ι ι ℂ,
          ⟪u, M.toEuclideanLin v⟫_ℂ = ∑ i : ι, ∑ j : ι, star (u.ofLp i) * v.ofLp j * M i j := by
        intro M
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, toEuclideanLin, toLpLin_apply, mulVec, Pi.star_apply,
          Complex.star_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hinner_expand, hinv_eq]
      have hP₀_eval : P₀.eval z =
          ∑ i : ι, ∑ j : ι, star (u.ofLp i) * v.ofLp j *
            (z • (1 : Matrix ι ι ℂ) - A).adjugate i j := by
        simp only [P₀, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have h_eval_eq : (A.charmatrix.adjugate i j).eval z =
            (A.charmatrix.adjugate.map (Polynomial.evalRingHom z)) i j := by
          simp [Matrix.map_apply]
        rw [h_eval_eq, hadj_map]
      dsimp [f]
      rw [hP₀_eval, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (Q₀.eval z)⁻¹ * (star (u.ofLp i) * v.ofLp j * (z • 1 - A).adjugate i j) =
        star (u.ofLp i) * v.ofLp j * ((Q₀.eval z)⁻¹ * (z • 1 - A).adjugate i j)
      ring
    let r : ℝ := 1 + ((t : ℝ) + 1)⁻¹
    have hr_gt : 1 < r := by
      have : (0 : ℝ) < ((t : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt
    let R : ℝ := max ‖A‖ 1 + 2
    have hr_le_R : r ≤ R := by
      have hinv1 : ((t : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) t])
      linarith [le_max_right ‖A‖ 1]
    have hcoeff_R : TauCeti.circleLaurentCoeff f 0 R (-((t : ℤ) + 1)) =
        ⟪u, (A ^ t).toEuclideanLin v⟫_ℂ := by
      let a : ℤ → ℂ := fun m ↦
        if hm : m < 0 then ⟪u, (A ^ (-m - 1).toNat).toEuclideanLin v⟫_ℂ else 0
      have ha_neg : ∀ m : ℕ, a (-((m : ℤ) + 1)) = ⟪u, (A ^ m).toEuclideanLin v⟫_ℂ := fun m ↦ by
        dsimp only [a]
        split_ifs with hm
        · rw [show (- -((m : ℤ) + 1) - 1).toNat = m by omega]
        · omega
      have ha_nonneg : ∀ m : ℕ, a (m : ℤ) = 0 := fun m ↦ by
        dsimp only [a]
        split_ifs with hm
        · omega
        · rfl
      have hA_lt_R : ‖A‖ < R := by linarith [le_max_left ‖A‖ 1]
      have hR_pos : 0 < R := (norm_nonneg A).trans_lt hA_lt_R
      have hq_norm : ‖A‖ * R⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hR_pos]
      have hinner_le : ∀ M : Matrix ι ι ℂ, ‖⟪u, M.toEuclideanLin v⟫_ℂ‖ ≤ ‖M‖ := fun M ↦
        calc ‖⟪u, M.toEuclideanLin v⟫_ℂ‖
          _ ≤ ‖u‖ * ‖M.toEuclideanLin v‖ := norm_inner_le_norm _ _
          _ = ‖M.toEuclideanLin v‖ := by rw [hu1, one_mul]
          _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖ * ‖v‖ := by
              simpa [toEuclideanCLM_apply] using (toEuclideanCLM (n := ι) (𝕜 := ℂ) M).le_opNorm v
          _ = ‖M‖ := by rw [l2_opNorm_toEuclideanCLM, hv1, mul_one]
      let φlin : Matrix ι ι ℂ →L[ℂ] ℂ := LinearMap.mkContinuous
        { toFun := fun M ↦ ⟪u, M.toEuclideanLin v⟫_ℂ
          map_add' := fun M N ↦ by simp [map_add, inner_add_right]
          map_smul' := fun c M ↦ by simp [map_smul, inner_smul_right] }
        1 fun M ↦ by simpa using hinner_le M
      have hhasSum : ∀ z ∈ sphere (0 : ℂ) R,
          HasSum (fun m : ℤ ↦ (z - 0) ^ m • a m) (f z) := by
        intro z hz
        have hz_norm : ‖z‖ = R := by simpa [mem_sphere_zero_iff_norm] using hz
        have hz_gt : 1 < ‖z‖ := by rw [hz_norm]; linarith [le_max_right ‖A‖ 1]
        have hsum_nat : HasSum (fun m : ℕ ↦ z ^ (-(m + 1 : ℤ)) • A ^ m) (z • 1 - A)⁻¹ :=
          (hasSum_neumann_inv_sub (C := 1) (norm_nonneg A) (hz_norm ▸ hA_lt_R)
            fun m ↦ by simpa using l2_opNorm_pow_le A m).1
        have hsum_scalar : HasSum
            (fun m : ℕ ↦ z ^ (-(m + 1 : ℤ)) * ⟪u, (A ^ m).toEuclideanLin v⟫_ℂ) (f z) := by
          rw [hf_eq z hz_gt]
          simpa [φlin] using φlin.hasSum hsum_nat
        have hp : HasSum (fun m : ℕ ↦ (z - 0) ^ (m : ℤ) • a (m : ℤ)) 0 := by
          simp [ha_nonneg, hasSum_zero]
        have hn : HasSum
            (fun m : ℕ ↦ (z - 0) ^ (-((m : ℤ) + 1)) • a (-((m : ℤ) + 1))) (f z) := by
          refine hsum_scalar.congr_fun fun m ↦ ?_
          simp only [sub_zero, smul_eq_mul, ha_neg]
        have htot := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ ↦ (z - 0) ^ m • a m) hp hn
        rwa [zero_add] at htot
      have hnorm_sum : Summable (fun m : ℤ ↦ ‖a m‖ * R ^ m) := by
        have hsumm_neg : Summable (fun m : ℕ ↦ ‖a (-((m : ℤ) + 1))‖ * R ^ (-((m : ℤ) + 1))) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
            ((summable_geometric_of_lt_one (by positivity) hq_norm).mul_left R⁻¹)
          have hR_zpow : R ^ (-((m : ℤ) + 1)) = (R ^ (m + 1))⁻¹ := by
            rw [show (-((m : ℤ) + 1)) = -((m + 1 : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
          rw [ha_neg, hR_zpow]
          calc ‖⟪u, (A ^ m).toEuclideanLin v⟫_ℂ‖ * (R ^ (m + 1))⁻¹
            _ ≤ ‖A ^ m‖ * (R ^ (m + 1))⁻¹ :=
                mul_le_mul_of_nonneg_right (hinner_le (A ^ m))
                  (inv_nonneg.mpr (pow_nonneg hR_pos.le _))
            _ ≤ ‖A‖ ^ m * (R ^ (m + 1))⁻¹ :=
                mul_le_mul_of_nonneg_right (l2_opNorm_pow_le A m)
                  (inv_nonneg.mpr (pow_nonneg hR_pos.le _))
            _ = R⁻¹ * (‖A‖ * R⁻¹) ^ m := by rw [pow_succ', mul_inv, mul_pow, inv_pow]; ring
        obtain ⟨L, hL⟩ := hsumm_neg
        have hp : HasSum (fun m : ℕ ↦ ‖a (m : ℤ)‖ * R ^ (m : ℤ)) 0 := by
          simp [ha_nonneg, hasSum_zero]
        exact (HasSum.of_nat_of_neg_add_one (f := fun m : ℤ ↦ ‖a m‖ * R ^ m) hp hL).summable
      have hc :=
        TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere hR_pos hhasSum hnorm_sum (-((t : ℤ) + 1))
      rwa [ha_neg t] at hc
    have hf_diff : ∀ z : ℂ, 1 < ‖z‖ → DifferentiableAt ℂ f z := fun z hz ↦
      P₀.differentiableAt.div Q₀.differentiableAt (hQ0_ne z hz)
    have hcoeff_r : TauCeti.circleLaurentCoeff f 0 r (-((t : ℤ) + 1)) =
        ⟪u, (A ^ t).toEuclideanLin v⟫_ℂ := by
      rw [← hcoeff_R]
      refine (TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable hr_pos
        hr_le_R Set.countable_empty ?_ (fun z hz ↦ hf_diff z ?_) (-((t : ℤ) + 1))).symm
      · refine ContinuousOn.div P₀.continuous.continuousOn Q₀.continuous.continuousOn fun z hz ↦ ?_
        have hz_ge : r ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz.2
        exact hQ0_ne z (hr_gt.trans_le hz_ge)
      · have hz_ge : r ≤ ‖z‖ := (not_le.mp (by simpa [mem_closedBall_zero_iff] using hz.1.2)).le
        exact hr_gt.trans_le hz_ge
    have hderiv_r : TauCeti.circleLaurentCoeff (deriv f) 0 r (-((t : ℤ) + 2)) =
        ((-((t : ℝ) + 1) : ℝ) : ℂ) • ⟪u, (A ^ t).toEuclideanLin v⟫_ℂ := by
      have hdiff_s : ∀ z ∈ sphere (0 : ℂ) r, DifferentiableAt ℂ f z := fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz
        exact hf_diff z (hz ▸ hr_gt)
      have hcont_deriv : ContinuousOn (deriv f) (sphere (0 : ℂ) r) := by
        let q₀' : ℂ → ℂ := fun z ↦
          (P₀.derivative.eval z * Q₀.eval z - P₀.eval z * Q₀.derivative.eval z) / (Q₀.eval z) ^ 2
        have hcongr : Set.EqOn (deriv f) q₀' (sphere (0 : ℂ) r) := fun z hz ↦ by
          rw [mem_sphere_zero_iff_norm] at hz
          exact ((P₀.hasDerivAt z).div (Q₀.hasDerivAt z) (hQ0_ne z (hz ▸ hr_gt))).deriv
        refine ContinuousOn.congr ?_ hcongr
        refine ContinuousOn.div ?_ ?_ fun z hz ↦ ?_
        · exact ((P₀.derivative.continuous.mul Q₀.continuous).sub
            (P₀.continuous.mul Q₀.derivative.continuous)).continuousOn
        · exact (Q₀.continuous.pow 2).continuousOn
        · rw [mem_sphere_zero_iff_norm] at hz
          exact pow_ne_zero 2 (hQ0_ne z (hz ▸ hr_gt))
      have hci : CircleIntegrable (deriv f) 0 r := hcont_deriv.circleIntegrable hr_pos.le
      have hcd := TauCeti.circleLaurentCoeff_deriv_of_differentiableAt hr_pos hdiff_s hci
        (-((t : ℤ) + 2))
      have hexp : (-((t : ℤ) + 2) + 1 : ℤ) = -((t : ℤ) + 1) := by omega
      rw [hexp, hcoeff_r] at hcd
      convert hcd using 2
      push_cast
      ring
    let P : ℂ[X] := P₀.comp (C (r : ℂ) * X)
    let Q : ℂ[X] := Q₀.comp (C (r : ℂ) * X)
    have hP_deg : P.natDegree ≤ n := by
      refine (Polynomial.natDegree_comp_le).trans ?_
      have hlin : (C (r : ℂ) * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      nlinarith
    have hQ_deg : Q.natDegree ≤ n := by
      refine (Polynomial.natDegree_comp_le).trans ?_
      have hlin : (C (r : ℂ) * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      nlinarith
    have hQ_ne : ∀ w ∈ sphere (0 : ℂ) 1, Q.eval w ≠ 0 := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      have hrw_gt : 1 < ‖(r : ℂ) * w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw, mul_one]
        exact hr_gt
      simpa [Q, Polynomial.eval_comp] using hQ0_ne ((r : ℂ) * w) hrw_gt
    let M : ℝ := ((t : ℝ) + 1) * K
    have hM0 : 0 ≤ M := by positivity
    have hM_bound : ∀ w ∈ sphere (0 : ℂ) 1, ‖P.eval w / Q.eval w‖ ≤ M := by
      intro w hw
      have hw1 : ‖w‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hw
      have hrw_norm : ‖(r : ℂ) * w‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw1, mul_one]
      have hrw_gt : 1 < ‖(r : ℂ) * w‖ := by rw [hrw_norm]; exact hr_gt
      have hfeq : P.eval w / Q.eval w = f ((r : ℂ) * w) := by
        simp [P, Q, f, Polynomial.eval_comp]
      rw [hfeq, hf_eq _ hrw_gt]
      have hinner_le : ‖⟪u, ((r * w) • 1 - A)⁻¹.toEuclideanLin v⟫_ℂ‖ ≤
          ‖((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
        calc ‖⟪u, ((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin v⟫_ℂ‖
          _ ≤ ‖u‖ * ‖((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin v‖ :=
              norm_inner_le_norm _ _
          _ = ‖((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin v‖ := by rw [hu1, one_mul]
          _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) ((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ * ‖v‖ := by
              simpa [toEuclideanCLM_apply] using
                (toEuclideanCLM (n := ι) (𝕜 := ℂ) ((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹).le_opNorm v
          _ = ‖((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
              rw [l2_opNorm_toEuclideanCLM, hv1, mul_one]
      have hres_rw := hres ((r : ℂ) * w) hrw_gt
      rw [hrw_norm] at hres_rw
      have hr_sub : r - 1 = ((t : ℝ) + 1)⁻¹ := by dsimp [r]; ring
      rw [hr_sub] at hres_rw
      have hres_inv : ‖((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ M := by
        have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        calc ‖((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹‖
          _ = ((t : ℝ) + 1) * (((t : ℝ) + 1)⁻¹ * ‖((r * w) • (1 : Matrix ι ι ℂ) - A)⁻¹‖) := by
              rw [← mul_assoc, mul_inv_cancel₀ ht1_pos.ne', one_mul]
          _ ≤ ((t : ℝ) + 1) * K := mul_le_mul_of_nonneg_left hres_rw ht1_pos.le
      exact hinner_le.trans hres_inv
    have harc := spijker_rational_arc_length hP_deg hQ_deg hQ_ne hM0 hM_bound
    have hq'_rel : ∀ θ : ℝ,
        ((P.derivative.eval (circleMap 0 1 θ) * Q.eval (circleMap 0 1 θ) -
            P.eval (circleMap 0 1 θ) * Q.derivative.eval (circleMap 0 1 θ)) /
          (Q.eval (circleMap 0 1 θ)) ^ 2) =
          (r : ℂ) * deriv f (circleMap 0 r θ) := by
      intro θ
      let w : ℂ := circleMap 0 1 θ
      have hw : w ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
      have hq1 : HasDerivAt (fun z : ℂ ↦ P.eval z / Q.eval z)
          ((P.derivative.eval w * Q.eval w - P.eval w * Q.derivative.eval w) / (Q.eval w) ^ 2) w :=
        (P.hasDerivAt w).div (Q.hasDerivAt w) (hQ_ne w hw)
      have hw_norm : ‖w‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hw
      have hrw_gt : 1 < ‖(r : ℂ) * w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hw_norm, mul_one]
        exact hr_gt
      have hmul_deriv : HasDerivAt (fun z : ℂ ↦ f ((r : ℂ) * z))
          (deriv f ((r : ℂ) * w) * (r : ℂ)) w := by
        have hmul_z : HasDerivAt (fun z : ℂ ↦ (r : ℂ) * z) (r : ℂ) w := by
          simpa using (hasDerivAt_id w).const_mul (r : ℂ)
        exact (hf_diff ((r : ℂ) * w) hrw_gt).hasDerivAt.comp w hmul_z
      have hfun_eq : (fun z : ℂ ↦ P.eval z / Q.eval z) = fun z : ℂ ↦ f ((r : ℂ) * z) := by
        ext z; simp [P, Q, f, Polynomial.eval_comp]
      rw [hfun_eq] at hq1
      rw [hq1.unique hmul_deriv, circleMap_zero_mul, mul_comm]
    have hnorm_deriv :
        ((t : ℝ) + 1) * ‖⟪u, (A ^ t).toEuclideanLin v⟫_ℂ‖ =
          ‖TauCeti.circleLaurentCoeff (deriv f) 0 r (-((t : ℤ) + 2))‖ := by
      rw [hderiv_r, smul_eq_mul, norm_mul, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg (by positivity)]
    have hcoeff_le :
        ‖TauCeti.circleLaurentCoeff (deriv f) 0 r (-((t : ℤ) + 2))‖ ≤
          (2 * π)⁻¹ * r ^ (t + 1) *
            ∫ θ in (0 : ℝ)..(2 * π), ‖(r : ℂ) * deriv f (circleMap 0 r θ)‖ := by
      rw [TauCeti.circleLaurentCoeff_def, circleIntegral, smul_eq_mul, norm_mul, norm_inv,
        norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hhexp : -(-((t : ℤ) + 2)) - 1 = ((t + 1 : ℕ) : ℤ) := by omega
      simp_rw [sub_zero, hhexp, zpow_natCast, smul_eq_mul, deriv_circleMap]
      have hint_le := intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * π)
        (f := fun θ : ℝ ↦ (circleMap 0 r θ * Complex.I) •
          ((circleMap 0 r θ) ^ (t + 1) * deriv f (circleMap 0 r θ))) Real.two_pi_pos.le
      have hnorm_fn :
          (fun θ : ℝ ↦ ‖(circleMap 0 r θ * Complex.I) •
            ((circleMap 0 r θ) ^ (t + 1) * deriv f (circleMap 0 r θ))‖) =
            fun θ : ℝ ↦ r ^ (t + 1) * ‖(r : ℂ) * deriv f (circleMap 0 r θ)‖ := by
        ext θ
        rw [norm_smul, norm_mul, norm_mul, norm_circleMap_zero, abs_of_pos hr_pos, Complex.norm_I,
          mul_one, norm_pow, norm_circleMap_zero, abs_of_pos hr_pos, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le]
        ring
      rw [hnorm_fn, intervalIntegral.integral_const_mul] at hint_le
      calc (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * π), (circleMap 0 r θ * Complex.I) •
            ((circleMap 0 r θ) ^ (t + 1) * deriv f (circleMap 0 r θ))‖
        _ ≤ (2 * π)⁻¹ * (r ^ (t + 1) *
              ∫ θ in (0 : ℝ)..(2 * π), ‖(r : ℂ) * deriv f (circleMap 0 r θ)‖) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (2 * π)⁻¹ * r ^ (t + 1) *
              ∫ θ in (0 : ℝ)..(2 * π), ‖(r : ℂ) * deriv f (circleMap 0 r θ)‖ := by ring
    simp_rw [hq'_rel] at harc
    have hstep1 : ((t : ℝ) + 1) * ‖⟪u, (A ^ t).toEuclideanLin v⟫_ℂ‖ ≤
        r ^ (t + 1) * (n : ℝ) * (((t : ℝ) + 1) * K) := by
      have h2pi : (2 * π)⁻¹ * r ^ (t + 1) * (2 * π * (n : ℝ) * M) =
          r ^ (t + 1) * (n : ℝ) * (((t : ℝ) + 1) * K) := by
        have hpi : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
        dsimp [M]
        field_simp [hpi]
      calc ((t : ℝ) + 1) * ‖⟪u, (A ^ t).toEuclideanLin v⟫_ℂ‖
        _ = ‖TauCeti.circleLaurentCoeff (deriv f) 0 r (-((t : ℤ) + 2))‖ := hnorm_deriv
        _ ≤ (2 * π)⁻¹ * r ^ (t + 1) *
              ∫ θ in (0 : ℝ)..(2 * π), ‖(r : ℂ) * deriv f (circleMap 0 r θ)‖ := hcoeff_le
        _ ≤ (2 * π)⁻¹ * r ^ (t + 1) * (2 * π * (n : ℝ) * M) :=
            mul_le_mul_of_nonneg_left harc (by positivity)
        _ = r ^ (t + 1) * (n : ℝ) * (((t : ℝ) + 1) * K) := h2pi
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hstep2 : ‖⟪u, (A ^ t).toEuclideanLin v⟫_ℂ‖ ≤ r ^ (t + 1) * (n : ℝ) * K := by
      nlinarith [mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr ht1_pos.le)]
    have hr_exp : r ^ (t + 1) ≤ Real.exp 1 := by
      have h1 : r ≤ Real.exp ((t : ℝ) + 1)⁻¹ := by
        simpa [r, add_comm] using Real.add_one_le_exp ((t : ℝ) + 1)⁻¹
      calc r ^ (t + 1)
        _ ≤ (Real.exp ((t : ℝ) + 1)⁻¹) ^ (t + 1) := pow_le_pow_left₀ hr_pos.le h1 (t + 1)
        _ = Real.exp (((t + 1 : ℕ) : ℝ) * ((t : ℝ) + 1)⁻¹) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by congr 1; push_cast; exact mul_inv_cancel₀ ht1_pos.ne'
    exact hstep2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr_exp (Nat.cast_nonneg n)) hK_nonneg)
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [toEuclideanCLM_apply]
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let v : EuclideanSpace ℂ ι := (‖x‖ : ℂ)⁻¹ • x
  have hv1 : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
      inv_mul_cancel₀ hx_pos.ne']
  let y : EuclideanSpace ℂ ι := (A ^ t).toEuclideanLin v
  have hy_le : ‖y‖ ≤ Real.exp 1 * (n : ℝ) * K := by
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; positivity
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : EuclideanSpace ℂ ι := (‖y‖ : ℂ)⁻¹ • y
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy_pos.le,
        inv_mul_cancel₀ hy_pos.ne']
    have hinner_eq : ‖⟪u, y⟫_ℂ‖ = ‖y‖ := by
      have heq : ⟪u, y⟫_ℂ = (‖y‖ : ℂ) := by
        have hu_def : u = (‖y‖ : ℂ)⁻¹ • y := rfl
        rw [hu_def, inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
        have hy_c : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
        simp only [Complex.coe_algebraMap, sq]
        rw [inv_mul_cancel_left₀ hy_c]
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
    simpa only [y, hinner_eq] using hquad_bound u v hu1 hv1
  have hxy : (A ^ t).toEuclideanLin x = (‖x‖ : ℂ) • y := by
    have hv_def : v = (‖x‖ : ℂ)⁻¹ • x := rfl
    have hy_def : y = (A ^ t).toEuclideanLin v := rfl
    have hx_eq : (‖x‖ : ℂ) • v = x := by
      rw [hv_def, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne'), one_smul]
    rw [hy_def, ← LinearMap.map_smul, hx_eq]
  rw [hxy, norm_smul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  calc ‖x‖ * ‖y‖
    _ ≤ ‖x‖ * (Real.exp 1 * (n : ℝ) * K) := mul_le_mul_of_nonneg_left hy_le hx_pos.le
    _ = Real.exp 1 * (n : ℝ) * K * ‖x‖ := by ring

/-- **Spijker's sharp discrete Kreiss Matrix Theorem (sub-unit spectral radius form)**: whenever
`A.discreteSpectralRadius < 1`, for every `t : ℕ`,
`‖A ^ t‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.discreteKreissConst`. -/
theorem l2_opNorm_pow_le_discreteKreiss_bound_of_lt_one (A : Matrix ι ι ℂ)
    (hρ : A.discreteSpectralRadius < 1) (t : ℕ) :
    ‖A ^ t‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.discreteKreissConst := by
  have hpow_bdd := bddAbove_range_l2_opNorm_pow_of_discreteSpectralRadius_lt_one A hρ
  obtain ⟨M, hM⟩ := hpow_bdd
  have hM' : ∀ k : ℕ, ‖A ^ k‖ ≤ M := fun k ↦ hM (Set.mem_range_self k)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  have hspec : ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1 := fun μ hμ ↦
    norm_le_one_of_mem_spectrum_of_forall_pow_le hM' hμ
  have hres : ∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • 1 - A)⁻¹‖ ≤ M := fun _ hz ↦
    (neumann_inv_sub_of_norm_gt hM' hz).2
  have hbdd : BddAbove ((fun ε : ℝ ↦ (A.pseudospectralRadius ε - 1) / ε) '' Set.Ioi 0) :=
    (bddAbove_pseudospectralRadius_sub_one_div_iff A).mpr ⟨M, hM0, hspec, hres⟩
  exact l2_opNorm_pow_le_discreteKreiss_bound A hbdd t

end SpijkerUpperBound

end Matrix
