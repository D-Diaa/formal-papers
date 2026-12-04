/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.Propagator

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Countable Operator-Norm-Summable GKSL Jump Dissipator Series

This module constructs countable Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) jump dissipator
superoperators `PaperLib.QuantumDynamics.jumpDissipatorSeriesCLM` on
`PaperLib.OperatorIdeal.TraceClassEnd H` over an arbitrary complete complex Hilbert space `H`
whenever `∑_{j=0}^{N-1} W_j† W_j` converges in operator norm on `H →L[ℂ] H`.

Using Hilbert–Schmidt factorization of trace-class operators, finite sums of jump dissipators
satisfy `‖∑ j ∈ F, jumpDissipatorCLM (W j) ρ‖ ≤ 2 * ‖∑ j ∈ F, adjoint (W j) * W j‖ * ‖ρ‖`,
yielding unconditional superoperator-norm summability, trace annihilation, and commutation with
the trace-class adjoint involution.

## Main declarations

- `PaperLib.QuantumDynamics.norm_sum_jumpDissipatorCLM_le`: Hilbert–Schmidt finite-sum trace-norm
  estimate.
- `PaperLib.QuantumDynamics.summable_jumpDissipatorCLM`: unconditional superoperator-norm
  summability.
- `PaperLib.QuantumDynamics.jumpDissipatorSeriesCLM`,
  `PaperLib.QuantumDynamics.jumpDissipatorSeriesCLM_def`,
  `PaperLib.QuantumDynamics.hasSum_jumpDissipatorCLM`,
  `PaperLib.QuantumDynamics.jumpDissipatorSeriesCLM_apply`,
  `PaperLib.QuantumDynamics.tendsto_sum_jumpDissipatorCLM`: countable GKSL jump dissipator
  superoperator.
- `PaperLib.QuantumDynamics.norm_jumpDissipatorSeriesCLM_le`: superoperator norm bound `≤ 2 * ‖S‖`.
- `PaperLib.QuantumDynamics.traceClassTraceCLM_jumpDissipatorSeriesCLM`: trace annihilation.
- `PaperLib.QuantumDynamics.jumpDissipatorSeriesCLM_adjoint`: commutation with
  `traceClassAdjointLIE`.

## References

* G. Lindblad, "On the generators of quantum dynamical semigroups", *Comm. Math. Phys.* **48**
  (1976), 119–130.
* E. B. Davies, *Quantum Theory of Open Systems*, Academic Press, 1976.
* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., AMS, 2005.
-/

public section
noncomputable section

open ContinuousLinearMap (adjoint)
open Filter Finset InnerProductSpace MeasureTheory PaperLib.OperatorIdeal Set TauCeti
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.QuantumDynamics

universe u

section JumpDissipatorSeries

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isPositive_adjoint_mul_self (A : H →L[ℂ] H) : (0 : H →L[ℂ] H) ≤ adjoint A * A := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact star_mul_self_nonneg A

private lemma nuclearENorm_toContinuousLinearMap_eq_norm (ρ : TraceClassEnd H) :
    ρ.toContinuousLinearMap.nuclearENorm.toReal = ‖ρ‖ := by
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.gauge_traceClass]

private lemma sum_hilbertSchmidtNorm_sq_comp_adjoint_le
    (W : ℕ → H →L[ℂ] H) (F : Finset ℕ) {S : H →L[ℂ] H} (hS : S.IsHilbertSchmidt) :
    ∑ j ∈ F, (W j ∘L adjoint S).hilbertSchmidtNorm ^ 2 ≤
      ‖∑ j ∈ F, adjoint (W j) * W j‖ * S.hilbertSchmidtNorm ^ 2 := by
  classical
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hT (j : ℕ) : (W j ∘L adjoint S).IsHilbertSchmidt := hS.adjoint.comp_left (W j)
  have hsum_j (j : ℕ) :
      (W j ∘L adjoint S).hilbertSchmidtNorm ^ 2 = ∑' i, ‖W j (adjoint S (b i))‖ ^ 2 := by
    simpa only [ContinuousLinearMap.comp_apply] using ((hT j).tsum_norm_sq_apply b).symm
  simp_rw [hsum_j]
  rw [← Summable.tsum_finsetSum fun j _ ↦ by
    simpa only [ContinuousLinearMap.comp_apply] using (hT j).summable_norm_sq_apply b]
  have hterm (i : _) : ∑ j ∈ F, ‖W j (adjoint S (b i))‖ ^ 2 ≤
      ‖∑ j ∈ F, adjoint (W j) * W j‖ * ‖adjoint S (b i)‖ ^ 2 := by
    set v : H := adjoint S (b i)
    have h1 (j : ℕ) : (‖W j v‖ ^ 2 : ℝ) = RCLike.re ⟪v, (adjoint (W j) * W j) v⟫_ℂ := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hid :
        (∑ j ∈ F, ‖W j v‖ ^ 2 : ℝ) = RCLike.re ⟪v, (∑ j ∈ F, adjoint (W j) * W j) v⟫_ℂ := by
      simp_rw [h1, ← map_sum, ← inner_sum, ← sum_apply]
    rw [hid]
    calc RCLike.re ⟪v, (∑ j ∈ F, adjoint (W j) * W j) v⟫_ℂ
        ≤ ‖⟪v, (∑ j ∈ F, adjoint (W j) * W j) v⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖v‖ * ‖(∑ j ∈ F, adjoint (W j) * W j) v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖∑ j ∈ F, adjoint (W j) * W j‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((∑ j ∈ F, adjoint (W j) * W j).le_opNorm v) (norm_nonneg v)
      _ = ‖∑ j ∈ F, adjoint (W j) * W j‖ * ‖v‖ ^ 2 := by ring
  calc ∑' i, ∑ j ∈ F, ‖W j (adjoint S (b i))‖ ^ 2
      ≤ ∑' i, ‖∑ j ∈ F, adjoint (W j) * W j‖ * ‖adjoint S (b i)‖ ^ 2 :=
        (summable_sum fun j _ ↦ by
          simpa only [ContinuousLinearMap.comp_apply] using
            (hT j).summable_norm_sq_apply b).tsum_le_tsum hterm
          ((hS.adjoint.summable_norm_sq_apply b).mul_left _)
    _ = ‖∑ j ∈ F, adjoint (W j) * W j‖ * S.hilbertSchmidtNorm ^ 2 := by
        rw [tsum_mul_left, hS.adjoint.tsum_norm_sq_apply b,
          ContinuousLinearMap.hilbertSchmidtNorm_adjoint]

/-- **Hilbert–Schmidt finite-sum trace-norm estimate for jump dissipators.** -/
theorem norm_sum_jumpDissipatorCLM_le (W : ℕ → H →L[ℂ] H) (F : Finset ℕ) (ρ : TraceClassEnd H) :
    ‖∑ j ∈ F, jumpDissipatorCLM (W j) ρ‖ ≤ 2 * ‖∑ j ∈ F, adjoint (W j) * W j‖ * ‖ρ‖ := by
  set A : H →L[ℂ] H := ∑ j ∈ F, adjoint (W j) * W j
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, hS₁_sq, hS₂_sq, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass ρ.mem_finiteSubmodule
  rw [nuclearENorm_toContinuousLinearMap_eq_norm] at hS₁_sq hS₂_sq
  have hun_term (j : ℕ) : ‖unitaryConjCLM (W j) ρ‖ ≤
      (W j ∘L adjoint S₂).hilbertSchmidtNorm * (W j ∘L adjoint S₁).hilbertSchmidtNorm := by
    have heq : (unitaryConjCLM (W j) ρ).toContinuousLinearMap =
        adjoint (S₂ ∘L adjoint (W j)) ∘L (S₁ ∘L adjoint (W j)) := by
      rw [toContinuousLinearMap_unitaryConjCLM, hfac, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_assoc (W j),
        ← ContinuousLinearMap.comp_assoc (W j) (adjoint S₂),
        ContinuousLinearMap.comp_assoc (W j ∘L adjoint S₂) S₁]
    rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.gauge_traceClass, heq]
    have hle := (hS₂.comp_right (adjoint (W j))).nuclearENorm_adjoint_comp_le_ofReal
      (hS₁.comp_right (adjoint (W j)))
    have hn (S : H →L[ℂ] H) :
        (S ∘L adjoint (W j)).hilbertSchmidtNorm = (W j ∘L adjoint S).hilbertSchmidtNorm := by
      rw [← ContinuousLinearMap.hilbertSchmidtNorm_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
    rw [hn S₂, hn S₁] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal
      (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)))
  have hcs :
      ∑ j ∈ F, (W j ∘L adjoint S₂).hilbertSchmidtNorm * (W j ∘L adjoint S₁).hilbertSchmidtNorm ≤
        ‖A‖ * ‖ρ‖ := by
    have h2 : ∑ j ∈ F, (W j ∘L adjoint S₂).hilbertSchmidtNorm ^ 2 ≤ ‖A‖ * ‖ρ‖ := by
      simpa [A, hS₂_sq] using sum_hilbertSchmidtNorm_sq_comp_adjoint_le W F hS₂
    have h1 : ∑ j ∈ F, (W j ∘L adjoint S₁).hilbertSchmidtNorm ^ 2 ≤ ‖A‖ * ‖ρ‖ := by
      simpa [A, hS₁_sq] using sum_hilbertSchmidtNorm_sq_comp_adjoint_le W F hS₁
    refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
      (mul_nonneg (norm_nonneg A) (norm_nonneg ρ)) two_ne_zero).1 ?_
    exact (Finset.sum_mul_sq_le_sq_mul_sq F _ _).trans ((mul_le_mul h2 h1
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (norm_nonneg A) (norm_nonneg ρ))).trans_eq (by ring))
  have hun : ‖∑ j ∈ F, unitaryConjCLM (W j) ρ‖ ≤ ‖A‖ * ‖ρ‖ :=
    (norm_sum_le F fun j ↦ unitaryConjCLM (W j) ρ).trans
      ((Finset.sum_le_sum fun j _ ↦ hun_term j).trans hcs)
  have hdecomp : (∑ j ∈ F, jumpDissipatorCLM (W j) ρ) =
      (∑ j ∈ F, unitaryConjCLM (W j) ρ) - (2⁻¹ : ℂ) • (mulLeftCLM A ρ + mulRightCLM A ρ) := by
    apply OperatorGauge.Carrier.ext
    let toCLM := OperatorGauge.Carrier.toContinuousLinearMapL
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H)
    have hsum1 : (∑ j ∈ F, jumpDissipatorCLM (W j) ρ).toContinuousLinearMap =
        ∑ j ∈ F, (jumpDissipatorCLM (W j) ρ).toContinuousLinearMap := by
      simpa only [toCLM, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
        map_sum toCLM (fun j ↦ jumpDissipatorCLM (W j) ρ) F
    have hsum2 : (∑ j ∈ F, unitaryConjCLM (W j) ρ).toContinuousLinearMap =
        ∑ j ∈ F, (unitaryConjCLM (W j) ρ).toContinuousLinearMap := by
      simpa only [toCLM, OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
        map_sum toCLM (fun j ↦ unitaryConjCLM (W j) ρ) F
    rw [hsum1, OperatorGauge.Carrier.toContinuousLinearMap_sub,
      OperatorGauge.Carrier.toContinuousLinearMap_smul,
      OperatorGauge.Carrier.toContinuousLinearMap_add, hsum2]
    ext x
    simp only [toContinuousLinearMap_jumpDissipatorCLM, toContinuousLinearMap_unitaryConjCLM,
      toContinuousLinearMap_mulLeftCLM, toContinuousLinearMap_mulRightCLM, A, FunLike.coe_sum,
      Finset.sum_apply, sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply, map_sum]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_add_distrib]
  have hlr : ‖(2⁻¹ : ℂ) • (mulLeftCLM A ρ + mulRightCLM A ρ)‖ ≤ ‖A‖ * ‖ρ‖ := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    have hadd : ‖mulLeftCLM A ρ + mulRightCLM A ρ‖ ≤ 2 * (‖A‖ * ‖ρ‖) := (norm_add_le _ _).trans <|
      (add_le_add ((mulLeftCLM A).le_opNorm ρ |>.trans (mul_le_mul_of_nonneg_right
        (norm_mulLeftCLM_le A) (norm_nonneg ρ))) ((mulRightCLM A).le_opNorm ρ |>.trans
        (mul_le_mul_of_nonneg_right (norm_mulRightCLM_le A) (norm_nonneg ρ)))).trans_eq (by ring)
    linarith
  rw [hdecomp]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Operator-norm summability of countable GKSL jump dissipators.** -/
theorem summable_jumpDissipatorCLM (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    Summable (fun j : ℕ ↦ jumpDissipatorCLM (W j)) := by
  obtain ⟨S, hS⟩ := hW
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hS.cauchySeq (ε / 3) (by positivity)
  refine ⟨Finset.range N, fun F hF ↦ ?_⟩
  let M : ℕ := max N (F.sup id + 1)
  have hNM : N ≤ M := le_max_left N _
  have hsub : F ⊆ Finset.range M \ Finset.range N := fun j hj ↦
    Finset.mem_sdiff.2
      ⟨Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
        (le_max_right N _)), fun hjN ↦ Finset.disjoint_left.1 hF hj hjN⟩
  have hpos_diff : (0 : H →L[ℂ] H) ≤
      (∑ j ∈ Finset.range M \ Finset.range N, adjoint (W j) * W j) -
        (∑ j ∈ F, adjoint (W j) * W j) := by
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    exact ContinuousLinearMap.nonneg_iff_isPositive.2 (ContinuousLinearMap.isPositive_sum _ fun j _
      ↦ ContinuousLinearMap.nonneg_iff_isPositive.1 (isPositive_adjoint_mul_self (W j)))
  have hpos_F : (0 : H →L[ℂ] H) ≤ ∑ j ∈ F, adjoint (W j) * W j :=
    ContinuousLinearMap.nonneg_iff_isPositive.2 (ContinuousLinearMap.isPositive_sum F fun j _ ↦
      ContinuousLinearMap.nonneg_iff_isPositive.1 (isPositive_adjoint_mul_self (W j)))
  have hsdiff_eq : (∑ j ∈ Finset.range M \ Finset.range N, adjoint (W j) * W j) =
      (∑ j ∈ Finset.range M, adjoint (W j) * W j) -
        (∑ j ∈ Finset.range N, adjoint (W j) * W j) := by
    rw [← Finset.sum_sdiff (Finset.range_mono hNM), add_sub_cancel_right]
  have hnorm_A : ‖∑ j ∈ F, adjoint (W j) * W j‖ < ε / 3 := by
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (ContinuousLinearMap.le_def.2 (ContinuousLinearMap.nonneg_iff_isPositive.1 hpos_diff))
      hpos_F).trans_lt ?_
    rw [hsdiff_eq, ← dist_eq_norm]
    exact hN M hNM N le_rfl
  have hop_le : ‖∑ j ∈ F, jumpDissipatorCLM (W j)‖ ≤ 2 * (ε / 3) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ρ ↦ ?_
    rw [sum_apply]
    exact (norm_sum_jumpDissipatorCLM_le W F ρ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_A.le zero_le_two)
        (norm_nonneg ρ))
  linarith

/-- Countable GKSL jump dissipator superoperator `ρ ↦ ∑' j, jumpDissipatorCLM (W j) ρ`. -/
def jumpDissipatorSeriesCLM (W : ℕ → H →L[ℂ] H)
    (_hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  ∑' j : ℕ, jumpDissipatorCLM (W j)

/-- Definitional series expansion of `PaperLib.QuantumDynamics.jumpDissipatorSeriesCLM`. -/
theorem jumpDissipatorSeriesCLM_def (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    jumpDissipatorSeriesCLM W hW = ∑' j : ℕ, jumpDissipatorCLM (W j) := (rfl)

/-- Unconditional `HasSum` witness for `PaperLib.QuantumDynamics.jumpDissipatorSeriesCLM`. -/
theorem hasSum_jumpDissipatorCLM (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    HasSum (fun j : ℕ ↦ jumpDissipatorCLM (W j)) (jumpDissipatorSeriesCLM W hW) :=
  (summable_jumpDissipatorCLM W hW).hasSum

private lemma hasSum_jumpDissipatorCLM_apply (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (ρ : TraceClassEnd H) :
    HasSum (fun j : ℕ ↦ jumpDissipatorCLM (W j) ρ) (jumpDissipatorSeriesCLM W hW ρ) :=
  (hasSum_jumpDissipatorCLM W hW).map
    (ContinuousLinearMap.apply ℂ (TraceClassEnd H) ρ).toLinearMap.toAddMonoidHom
    (ContinuousLinearMap.apply ℂ (TraceClassEnd H) ρ).continuous

/-- Pointwise evaluation of `PaperLib.QuantumDynamics.jumpDissipatorSeriesCLM` as a trace-norm
`tsum`. -/
theorem jumpDissipatorSeriesCLM_apply (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (ρ : TraceClassEnd H) :
    jumpDissipatorSeriesCLM W hW ρ = ∑' j : ℕ, jumpDissipatorCLM (W j) ρ :=
  (hasSum_jumpDissipatorCLM_apply W hW ρ).tsum_eq.symm

/-- Finite-range partial sums converge in superoperator norm to `jumpDissipatorSeriesCLM W hW`. -/
theorem tendsto_sum_jumpDissipatorCLM (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, jumpDissipatorCLM (W j))
      atTop (𝓝 (jumpDissipatorSeriesCLM W hW)) :=
  (hasSum_jumpDissipatorCLM W hW).tendsto_sum_nat

/-- Superoperator norm bound `‖jumpDissipatorSeriesCLM W ⟨S, hS⟩‖ ≤ 2 * ‖S‖`. -/
theorem norm_jumpDissipatorSeriesCLM_le (W : ℕ → H →L[ℂ] H) {S : H →L[ℂ] H}
    (hS : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S)) :
    ‖jumpDissipatorSeriesCLM W ⟨S, hS⟩‖ ≤ 2 * ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ρ ↦ ?_
  have h1 : Tendsto (fun N ↦ ‖∑ j ∈ Finset.range N, jumpDissipatorCLM (W j) ρ‖)
      atTop (𝓝 ‖jumpDissipatorSeriesCLM W ⟨S, hS⟩ ρ‖) := by
    have happly := ((ContinuousLinearMap.apply ℂ (TraceClassEnd H) ρ).continuous.tendsto _).comp
      (tendsto_sum_jumpDissipatorCLM W ⟨S, hS⟩)
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, sum_apply] using happly.norm
  exact le_of_tendsto_of_tendsto h1 ((tendsto_const_nhds.mul hS.norm).mul_const ‖ρ‖)
    (Eventually.of_forall fun N ↦ norm_sum_jumpDissipatorCLM_le W (Finset.range N) ρ)

/-- The countable GKSL jump dissipator annihilates the canonical trace on `TraceClassEnd H`. -/
theorem traceClassTraceCLM_jumpDissipatorSeriesCLM (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (ρ : TraceClassEnd H) :
    traceClassTraceCLM ℂ H (jumpDissipatorSeriesCLM W hW ρ) = 0 :=
  (((hasSum_jumpDissipatorCLM_apply W hW ρ).map
    (traceClassTraceCLM ℂ H).toLinearMap.toAddMonoidHom
    (traceClassTraceCLM ℂ H).continuous).congr_fun fun j ↦
      (traceClassTraceCLM_jumpDissipatorCLM (W j) ρ).symm).unique hasSum_zero

/-- The countable GKSL jump dissipator commutes with `traceClassAdjointLIE`. -/
theorem jumpDissipatorSeriesCLM_adjoint (W : ℕ → H →L[ℂ] H)
    (hW : ∃ S : H →L[ℂ] H,
      Tendsto (fun N ↦ ∑ j ∈ Finset.range N, adjoint (W j) * W j) atTop (𝓝 S))
    (ρ : TraceClassEnd H) :
    traceClassAdjointLIE (jumpDissipatorSeriesCLM W hW ρ) =
      jumpDissipatorSeriesCLM W hW (traceClassAdjointLIE ρ) :=
  ((hasSum_jumpDissipatorCLM_apply W hW ρ).map traceClassAdjointLIE.toLinearMap.toAddMonoidHom
    traceClassAdjointLIE.continuous).unique
    ((hasSum_jumpDissipatorCLM_apply W hW (traceClassAdjointLIE ρ)).congr_fun
      fun j ↦ jumpDissipatorCLM_adjoint (W j) ρ)

end JumpDissipatorSeries

end PaperLib.QuantumDynamics
