/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Basic
public import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Relation
public import PaperLib.Analysis.Semigroups.WeightedEvolution.MultOp
public import PaperLib.Analysis.Semigroups.WeightedEvolution.TimeDeriv

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Commutators with $\partial_0$, Cores of $\partial_0 M_0$, and Adjoints

This module develops bounded-commutator calculus between closed/m-accretive operators and bounded
multipliers, together with concrete realizations for Lipschitz time-dependent multiplication
operators `multOp ρ M₀`, proved under standard Lean axioms:

1. **Abstract m-accretive bounded commutator calculus**: if `S : E →ₗ.[ℝ] E` is m-accretive and
   `B, B' : E →L[ℝ] E` satisfy `B S ≤ S B - B'`, then for all `ε > 0`
   (`L_ε := PaperLib.LinearPMap.invAddSmul S ε`):
   - `L_ε ∘ B = B ∘ L_ε - ε • (L_ε ∘ B' ∘ L_ε)` (`invAddSmul_comp_of_pcomp_sub_le`);
   - `L_ε ∘ (S B) ≤ (S B) ∘ L_ε - (I - L_ε) ∘ B' ∘ L_ε`
     (`invAddSmul_pcomp_comp_le_of_pcomp_sub_le`);
   - `(I - L_ε) ∘ B' ∘ L_ε → 0` strongly as `ε → 0⁺`
     (`tendsto_sub_invAddSmul_comp_invAddSmul_apply`);
   - `S.domain` is a core for `S B` (`hasCore_domain_pcomp_of_pcomp_sub_le`).
2. **Time-derivative commutator consequences (`timeDeriv ρ H`)**: for arbitrary `ρ : ℝ`, if
   `B ∂₀ ≤ ∂₀ B - B'` and `IsSelfAdjoint B`, then `B'` is automatically self-adjoint
   (`isSelfAdjoint_of_pcomp_timeDeriv_sub_le`), `(timeDeriv ρ H).domain` is a core for
   `timeDeriv ρ H ∘ B` (`hasCore_timeDerivDomain_pcomp_of_comm`), and
   `((timeDeriv ρ H) B)† = (timeDeriv ρ H)† B + B'` (`adjoint_timeDeriv_pcomp_eq_of_comm`),
   together with quadratic-form identities for `∂₀ B` and `∂₀† B + B'`.
3. **Lipschitz multiplication operators**: when `M₀ : ℝ → (H →L[ℝ] H)` is bounded and globally
   Lipschitz with strong a.e. derivative `M₀'`, `multOp ρ M₀` maps `timeDerivDomain ρ H` into
   itself with `∂₀ (M₀(m₀) u) = M₀(m₀) ∂₀ u + M₀'(m₀) u`, yielding all resolvent, core, and
   adjoint formulas.

## Main results

* `PaperLib.WeightedEvolution.invAddSmul_comp_of_pcomp_sub_le`,
  `PaperLib.WeightedEvolution.invAddSmul_pcomp_comp_le_of_pcomp_sub_le`,
  `PaperLib.WeightedEvolution.tendsto_sub_invAddSmul_comp_invAddSmul_apply`,
  `PaperLib.WeightedEvolution.hasCore_domain_pcomp_of_pcomp_sub_le`.
* `PaperLib.WeightedEvolution.isSelfAdjoint_of_pcomp_timeDeriv_sub_le`,
  `PaperLib.WeightedEvolution.hasCore_timeDerivDomain_pcomp_of_comm`,
  `PaperLib.WeightedEvolution.adjoint_timeDeriv_pcomp_eq_of_comm`,
  `PaperLib.WeightedEvolution.inner_timeDeriv_pcomp_self`,
  `PaperLib.WeightedEvolution.inner_adjoint_timeDeriv_pcomp_add_self`.
* `PaperLib.WeightedEvolution.aestronglyMeasurable_of_lipschitz`,
  `PaperLib.WeightedEvolution.multOp_mem_timeDeriv_domain`,
  `PaperLib.WeightedEvolution.timeDeriv_multOp_apply`,
  `PaperLib.WeightedEvolution.multOp_pcomp_timeDeriv_le`,
  `PaperLib.WeightedEvolution.invAddSmul_multOp_eq_of_lipschitz`,
  `PaperLib.WeightedEvolution.invAddSmul_pcomp_timeDeriv_multOp_le_of_lipschitz`,
  `PaperLib.WeightedEvolution.hasCore_timeDerivDomain_pcomp_multOp_of_lipschitz`,
  `PaperLib.WeightedEvolution.adjoint_timeDeriv_pcomp_multOp_eq_of_lipschitz`.

## References

* R. Picard, *A structural observation for linear material laws in classical mathematical physics*,
  Math. Methods Appl. Sci. **32** (2009), no. 14, 1768–1803, `doi:10.1002/mma.1110`.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer, 2000, `doi:10.1007/b97696`.
* K.-J. Engel and R. Nagel, *One-parameter semigroups for linear evolution equations*,
  Semigroup Forum **63** (2001), 278–280, `doi:10.1007/s002330010042`.
* T. Kato, *Nonlinear semigroups and evolution equations*,
  J. Math. Soc. Japan **19** (1967), no. 4, 508–520, `doi:10.2969/jmsj/01940508`.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, `doi:10.1007/978-1-4612-5561-1`.
* J. Prüss, *Evolutionary Integral Equations and Applications*, Birkhäuser, 1993,
  `doi:10.1007/978-3-0348-8570-6`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open PaperLib.LinearPMap (pcomp)
open scoped ContDiff ENNReal InnerProductSpace LinearPMap Topology

namespace PaperLib.WeightedEvolution

section AbstractBoundedCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma pcomp_sub_eval {S : E →ₗ.[ℝ] E} {B B' : E →L[ℝ] E} {w : E}
    (hw : w ∈ (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤) - ((B' : E →ₗ[ℝ] E).toPMap ⊤)).domain)
    (hBw : B w ∈ S.domain) :
    (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤) - ((B' : E →ₗ[ℝ] E).toPMap ⊤)) ⟨w, hw⟩ =
      S ⟨B w, hBw⟩ - B' w := by
  change (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤))
      ⟨w, (Submodule.mem_inf.mp hw).1⟩ - B' w = _
  rw [PaperLib.LinearPMap.pcomp_continuousLinearMap_apply]

omit [CompleteSpace E] in
private lemma pcomp_add_eval {S : E →ₗ.[ℝ] E} {B B' : E →L[ℝ] E} {w : E}
    (hw : w ∈ (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤) + ((B' : E →ₗ[ℝ] E).toPMap ⊤)).domain)
    (hBw : B w ∈ S.domain) :
    (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤) + ((B' : E →ₗ[ℝ] E).toPMap ⊤)) ⟨w, hw⟩ =
      S ⟨B w, hBw⟩ + B' w := by
  change (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤))
      ⟨w, (Submodule.mem_inf.mp hw).1⟩ + B' w = _
  rw [PaperLib.LinearPMap.pcomp_continuousLinearMap_apply]

/-- If `S : E →ₗ.[ℝ] E` is m-accretive and bounded operators `B, B' : E →L[ℝ] E` satisfy the
commutator inclusion `B S ≤ S B - B'`, then for every `eps > 0`,
`(I + eps S)⁻¹ B = B (I + eps S)⁻¹ - eps (I + eps S)⁻¹ B' (I + eps S)⁻¹`. -/
theorem invAddSmul_comp_of_pcomp_sub_le {S : E →ₗ.[ℝ] E}
    (hS : PaperLib.LinearPMap.IsMAccretive S) (B B' : E →L[ℝ] E)
    (hcomm : pcomp ((B : E →ₗ[ℝ] E).toPMap ⊤) S ≤
      pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤) - ((B' : E →ₗ[ℝ] E).toPMap ⊤))
    {eps : ℝ} (heps : 0 < eps) :
    PaperLib.LinearPMap.invAddSmul S eps ∘L B = B ∘L PaperLib.LinearPMap.invAddSmul S eps -
      eps • (PaperLib.LinearPMap.invAddSmul S eps ∘L B' ∘L
        PaperLib.LinearPMap.invAddSmul S eps) := by
  ext v
  let w : E := PaperLib.LinearPMap.invAddSmul S eps v
  have hwS : w ∈ S.domain := PaperLib.LinearPMap.invAddSmul_mem_domain hS heps v
  have hwBS : w ∈ (pcomp ((B : E →ₗ[ℝ] E).toPMap ⊤) S).domain := by
    simpa only [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] using hwS
  have hwSB : w ∈ (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤)).domain :=
    (Submodule.mem_inf.mp (hcomm.1 hwBS)).1
  have hBwS : B w ∈ S.domain :=
    (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain S B w).mp hwSB
  have hEq : B (S ⟨w, hwS⟩) = S ⟨B w, hBwS⟩ - B' w := by
    have h := hcomm.2 (x := ⟨w, hwBS⟩) (y := ⟨w, Submodule.mem_inf.mpr ⟨hwSB, trivial⟩⟩) rfl
    rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply] at h
    exact h.trans (pcomp_sub_eval _ hBwS)
  have hadd_w : w + eps • S ⟨w, hwS⟩ = v :=
    PaperLib.LinearPMap.invAddSmul_add_smul_apply hS heps v
  have hadd_Bw : B w + eps • S ⟨B w, hBwS⟩ = B v + eps • B' w := by
    calc B w + eps • S ⟨B w, hBwS⟩
        = B w + eps • (B (S ⟨w, hwS⟩) + B' w) := by rw [hEq, sub_add_cancel]
      _ = B (w + eps • S ⟨w, hwS⟩) + eps • B' w := by rw [B.map_add, B.map_smul]; module
      _ = B v + eps • B' w := by rw [hadd_w]
  have hleft := PaperLib.LinearPMap.invAddSmul_apply_add_smul hS heps ⟨B w, hBwS⟩
  rw [hadd_Bw, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul] at hleft
  have hsub : PaperLib.LinearPMap.invAddSmul S eps (B v) =
      B w - eps • PaperLib.LinearPMap.invAddSmul S eps (B' w) :=
    eq_sub_of_add_eq hleft
  simpa only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] using hsub

/-- **Resolvent intertwining with `S ∘ B`**: under `B S ≤ S B - B'`,
`L_ε (S B) ≤ (S B) L_ε - (I - L_ε) B' L_ε` for
`L_ε := PaperLib.LinearPMap.invAddSmul S ε`. -/
theorem invAddSmul_pcomp_comp_le_of_pcomp_sub_le {S : E →ₗ.[ℝ] E}
    (hS : PaperLib.LinearPMap.IsMAccretive S) (B B' : E →L[ℝ] E)
    (hcomm : pcomp ((B : E →ₗ[ℝ] E).toPMap ⊤) S ≤
      pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤) - ((B' : E →ₗ[ℝ] E).toPMap ⊤))
    {eps : ℝ} (heps : 0 < eps) :
    pcomp ((PaperLib.LinearPMap.invAddSmul S eps : E →ₗ[ℝ] E).toPMap ⊤)
        (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤)) ≤
      pcomp (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤))
          ((PaperLib.LinearPMap.invAddSmul S eps : E →ₗ[ℝ] E).toPMap ⊤) +
        (((-((ContinuousLinearMap.id ℝ E - PaperLib.LinearPMap.invAddSmul S eps) ∘L B' ∘L
          PaperLib.LinearPMap.invAddSmul S eps) : E →L[ℝ] E) : E →ₗ[ℝ] E).toPMap ⊤) := by
  let L := PaperLib.LinearPMap.invAddSmul S eps
  let K : E →L[ℝ] E := -((ContinuousLinearMap.id ℝ E - L) ∘L B' ∘L L)
  let SB := pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤)
  have hLeq := invAddSmul_comp_of_pcomp_sub_le hS B B' hcomm heps
  refine ⟨fun w hw ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] at hw
    have hwS : L w ∈ S.domain := PaperLib.LinearPMap.invAddSmul_mem_domain hS heps w
    have hBS : L w ∈ (pcomp ((B : E →ₗ[ℝ] E).toPMap ⊤) S).domain := by
      simpa only [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] using hwS
    have hBLw : B (L w) ∈ S.domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain S B (L w)).mp
        ((Submodule.mem_inf.mp (hcomm.1 hBS)).1)
    exact ⟨(PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain SB L w).mpr
      ((PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain S B (L w)).mpr hBLw), trivial⟩
  · have hxSB : (x : E) ∈ SB.domain := by
      simpa only [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] using x.2
    have hBxS : B (x : E) ∈ S.domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain S B (x : E)).mp hxSB
    have hLBxS : L (B (x : E)) ∈ S.domain :=
      PaperLib.LinearPMap.invAddSmul_mem_domain hS heps (B (x : E))
    have hySB : (y : E) ∈ (pcomp SB ((L : E →ₗ[ℝ] E).toPMap ⊤)).domain :=
      (Submodule.mem_inf.mp y.2).1
    have hLySB : L (y : E) ∈ SB.domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain SB L (y : E)).mp hySB
    have hBLyS : B (L (y : E)) ∈ S.domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain S B (L (y : E))).mp hLySB
    have hB'S : L (B' (L (y : E))) ∈ S.domain :=
      PaperLib.LinearPMap.invAddSmul_mem_domain hS heps (B' (L (y : E)))
    have hL_comm : L (S ⟨B (x : E), hBxS⟩) = S ⟨L (B (x : E)), hLBxS⟩ :=
      PaperLib.LinearPMap.invAddSmul_comm_apply hS heps ⟨B (x : E), hBxS⟩
    have hL_sub : L (B (x : E)) = B (L (y : E)) - eps • L (B' (L (y : E))) := by
      have h1 := DFunLike.congr_fun hLeq (x : E)
      have hxy' : (x : E) = (y : E) := hxy
      simpa only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, hxy'] using h1
    have hS_split : S ⟨L (B (x : E)), hLBxS⟩ =
        S ⟨B (L (y : E)), hBLyS⟩ - eps • S ⟨L (B' (L (y : E))), hB'S⟩ := by
      have hmem : (⟨L (B (x : E)), hLBxS⟩ : S.domain) =
          ⟨B (L (y : E)), hBLyS⟩ - eps • ⟨L (B' (L (y : E))), hB'S⟩ := Subtype.ext hL_sub
      rw [hmem, S.map_sub, S.map_smul]
    have hepsS : eps • S ⟨L (B' (L (y : E))), hB'S⟩ =
        B' (L (y : E)) - L (B' (L (y : E))) := by
      rw [PaperLib.LinearPMap.apply_invAddSmul_eq hS heps (B' (L (y : E))), smul_smul,
        mul_inv_cancel₀ heps.ne', one_smul]
    have hKy : K (y : E) = -(B' (L (y : E)) - L (B' (L (y : E)))) := by
      simp only [K, neg_apply, ContinuousLinearMap.comp_apply,
        sub_apply, ContinuousLinearMap.coe_id', id_eq]
    rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply, pcomp_add_eval y.2 hLySB,
      PaperLib.LinearPMap.pcomp_continuousLinearMap_apply,
      PaperLib.LinearPMap.pcomp_continuousLinearMap_apply,
      hL_comm, hS_split, hepsS]
    change S ⟨B (L (y : E)), hBLyS⟩ - (B' (L (y : E)) - L (B' (L (y : E)))) =
      S ⟨B (L (y : E)), hBLyS⟩ + K (y : E)
    rw [hKy, sub_eq_add_neg]

/-- Strong convergence `((I - (I + eps S)⁻¹) ∘ B' ∘ (I + eps S)⁻¹) x → 0` as `eps → 0⁺`. -/
theorem tendsto_sub_invAddSmul_comp_invAddSmul_apply {S : E →ₗ.[ℝ] E}
    (hS : PaperLib.LinearPMap.IsMAccretive S) (B' : E →L[ℝ] E) (x : E) :
    Tendsto (fun eps : ℝ ↦
      ((ContinuousLinearMap.id ℝ E - PaperLib.LinearPMap.invAddSmul S eps) ∘L B' ∘L
        PaperLib.LinearPMap.invAddSmul S eps) x)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun eps : ℝ ↦ B' x - PaperLib.LinearPMap.invAddSmul S eps (B' x))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := B' x)).sub (hS.tendsto_invAddSmul_apply (B' x))
  have h2 : Tendsto (fun eps : ℝ ↦ ‖PaperLib.LinearPMap.invAddSmul S eps x - x‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((hS.tendsto_invAddSmul_apply x).sub (tendsto_const_nhds (x := x))).norm
  have hnorm_sum : Tendsto (fun eps : ℝ ↦
      ‖B' x - PaperLib.LinearPMap.invAddSmul S eps (B' x)‖ +
        2 * ‖B'‖ * ‖PaperLib.LinearPMap.invAddSmul S eps x - x‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [norm_zero, mul_zero, add_zero] using h1.norm.add (h2.const_mul (2 * ‖B'‖))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_sum
  filter_upwards [self_mem_nhdsWithin] with eps heps
  have hepspos : 0 < eps := heps
  let L := PaperLib.LinearPMap.invAddSmul S eps
  have hI_L : ‖ContinuousLinearMap.id ℝ E - L‖ ≤ 2 := by
    calc ‖ContinuousLinearMap.id ℝ E - L‖
        ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖L‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le
          (PaperLib.LinearPMap.norm_invAddSmul_le_one hS hepspos)
      _ = 2 := by norm_num
  have hsplit : ((ContinuousLinearMap.id ℝ E - L) ∘L B' ∘L L) x - 0 =
      (B' x - L (B' x)) + (ContinuousLinearMap.id ℝ E - L) (B' (L x - x)) := by
    simp only [sub_zero, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_id', id_eq, map_sub]
    module
  rw [hsplit]
  calc ‖(B' x - L (B' x)) + (ContinuousLinearMap.id ℝ E - L) (B' (L x - x))‖
      ≤ ‖B' x - L (B' x)‖ + ‖(ContinuousLinearMap.id ℝ E - L) (B' (L x - x))‖ :=
        norm_add_le _ _
    _ ≤ ‖B' x - L (B' x)‖ + 2 * ‖B'‖ * ‖L x - x‖ := by
        refine add_le_add le_rfl ?_
        calc ‖(ContinuousLinearMap.id ℝ E - L) (B' (L x - x))‖
            ≤ ‖ContinuousLinearMap.id ℝ E - L‖ * ‖B' (L x - x)‖ :=
              (ContinuousLinearMap.id ℝ E - L).le_opNorm _
          _ ≤ 2 * (‖B'‖ * ‖L x - x‖) :=
              mul_le_mul hI_L (B'.le_opNorm _) (norm_nonneg _) (by positivity)
          _ = 2 * ‖B'‖ * ‖L x - x‖ := by ring

/-- **Core property under bounded commutator inclusion**: if `S : E →ₗ.[ℝ] E` is m-accretive
and `B, B' : E →L[ℝ] E` satisfy `B S ≤ S B - B'`, then `S.domain` is a core for `S ∘ B`. -/
theorem hasCore_domain_pcomp_of_pcomp_sub_le {S : E →ₗ.[ℝ] E}
    (hS : PaperLib.LinearPMap.IsMAccretive S) (B B' : E →L[ℝ] E)
    (hcomm : pcomp ((B : E →ₗ[ℝ] E).toPMap ⊤) S ≤
      pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤) - ((B' : E →ₗ[ℝ] E).toPMap ⊤)) :
    (pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤)).HasCore S.domain := by
  let SB := pcomp S ((B : E →ₗ[ℝ] E).toPMap ⊤)
  have hSB_cl : SB.IsClosed :=
    PaperLib.LinearPMap.IsClosed.pcomp_continuousLinearMap hS.isClosed B
  have hS_sub : S.domain ≤ SB.domain := fun w hw ↦ by
    have hwBS : w ∈ (pcomp ((B : E →ₗ[ℝ] E).toPMap ⊤) S).domain := by
      simpa only [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] using hw
    exact (Submodule.mem_inf.mp (hcomm.1 hwBS)).1
  refine (hSB_cl.hasCore_iff_graph_subset_closure hS_sub).mpr ?_
  rintro ⟨a, b⟩ hab
  obtain ⟨u, rfl, rfl⟩ := SB.mem_graph_iff.mp hab
  let γ : ℝ → E × E := fun eps ↦
    (PaperLib.LinearPMap.invAddSmul S eps (u : E),
      PaperLib.LinearPMap.invAddSmul S eps (SB u) +
        ((ContinuousLinearMap.id ℝ E - PaperLib.LinearPMap.invAddSmul S eps) ∘L B' ∘L
          PaperLib.LinearPMap.invAddSmul S eps) (u : E))
  have hlim : Tendsto γ (𝓝[>] 0) (𝓝 ((u : E), SB u)) := by
    refine (hS.tendsto_invAddSmul_apply (u : E)).prodMk_nhds ?_
    simpa only [add_zero] using
      (hS.tendsto_invAddSmul_apply (SB u)).add
        (tendsto_sub_invAddSmul_comp_invAddSmul_apply hS B' (u : E))
  have hev : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      γ eps ∈ ((SB.domRestrict S.domain).graph : Set (E × E)) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have hepspos : 0 < eps := heps
    have hinter := invAddSmul_pcomp_comp_le_of_pcomp_sub_le hS B B' hcomm hepspos
    have huL : (u : E) ∈
        (pcomp ((PaperLib.LinearPMap.invAddSmul S eps : E →ₗ[ℝ] E).toPMap ⊤) SB).domain := by
      simpa only [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] using u.2
    have hy_mem := hinter.1 huL
    have hy₁ : (u : E) ∈
        (pcomp SB ((PaperLib.LinearPMap.invAddSmul S eps : E →ₗ[ℝ] E).toPMap ⊤)).domain :=
      (Submodule.mem_inf.mp hy_mem).1
    have hu_eps_SB : PaperLib.LinearPMap.invAddSmul S eps (u : E) ∈ SB.domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain SB
        (PaperLib.LinearPMap.invAddSmul S eps) (u : E)).mp hy₁
    have hu_eps_dom :
        PaperLib.LinearPMap.invAddSmul S eps (u : E) ∈ (SB.domRestrict S.domain).domain :=
      (LinearPMap.domRestrict_domain SB).symm ▸
        Submodule.mem_inf.mpr
          ⟨PaperLib.LinearPMap.invAddSmul_mem_domain hS hepspos (u : E), hu_eps_SB⟩
    have hval := hinter.2 (x := ⟨(u : E), huL⟩) (y := ⟨(u : E), hy_mem⟩) rfl
    have hr := pcomp_add_eval (S := SB) (B := PaperLib.LinearPMap.invAddSmul S eps)
      (B' := -((ContinuousLinearMap.id ℝ E - PaperLib.LinearPMap.invAddSmul S eps) ∘L B' ∘L
        PaperLib.LinearPMap.invAddSmul S eps))
      hy_mem hu_eps_SB
    rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply] at hval
    have hEq_SB : PaperLib.LinearPMap.invAddSmul S eps (SB u) +
        ((ContinuousLinearMap.id ℝ E - PaperLib.LinearPMap.invAddSmul S eps) ∘L B' ∘L
          PaperLib.LinearPMap.invAddSmul S eps) (u : E) =
        SB ⟨PaperLib.LinearPMap.invAddSmul S eps (u : E), hu_eps_SB⟩ := by
      have hsub := hval.trans hr
      rw [neg_apply] at hsub
      linear_combination (norm := module) hsub
    refine (SB.domRestrict S.domain).mem_graph_iff.mpr
      ⟨⟨PaperLib.LinearPMap.invAddSmul S eps (u : E), hu_eps_dom⟩, rfl, ?_⟩
    have hev_dr :
        (SB.domRestrict S.domain)
          ⟨PaperLib.LinearPMap.invAddSmul S eps (u : E), hu_eps_dom⟩ =
        SB ⟨PaperLib.LinearPMap.invAddSmul S eps (u : E), hu_eps_SB⟩ :=
      LinearPMap.domRestrict_apply rfl
    change (SB.domRestrict S.domain)
        ⟨PaperLib.LinearPMap.invAddSmul S eps (u : E), hu_eps_dom⟩ =
      PaperLib.LinearPMap.invAddSmul S eps (SB u) +
        ((ContinuousLinearMap.id ℝ E - PaperLib.LinearPMap.invAddSmul S eps) ∘L B' ∘L
          PaperLib.LinearPMap.invAddSmul S eps) (u : E)
    rw [hev_dr, hEq_SB]
  exact mem_closure_of_tendsto hlim hev

end AbstractBoundedCommutator

section TimeDerivAbstractCommutator

variable {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `B, B' : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H` satisfy `B ∂₀ ≤ ∂₀ B - B'` and `B` is
self-adjoint, then `B'` is automatically self-adjoint (`IsSelfAdjoint B'`). -/
theorem isSelfAdjoint_of_pcomp_timeDeriv_sub_le
    {B B' : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H} (hBsa : IsSelfAdjoint B)
    (hcomm : pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H) ≤
      pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) -
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)) :
    IsSelfAdjoint B' := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪B' x, y⟫_ℝ = ⟪x, B' y⟫_ℝ
  have hd : Dense ((timeDeriv ρ H).domain : Set (WeightedL2 ρ H)) := dense_domain_timeDeriv ρ H
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hBsa
  have hsym_dom : ∀ u v : (timeDeriv ρ H).domain,
      ⟪B' (u : WeightedL2 ρ H), (v : WeightedL2 ρ H)⟫_ℝ =
        ⟪(u : WeightedL2 ρ H), B' (v : WeightedL2 ρ H)⟫_ℝ := by
    intro u v
    have hBu_dom : B (u : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mp
        ((Submodule.mem_inf.mp (hcomm.1
          ((PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B
            (timeDeriv ρ H)).symm ▸ u.2))).1)
    have hBv_dom : B (v : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mp
        ((Submodule.mem_inf.mp (hcomm.1
          ((PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B
            (timeDeriv ρ H)).symm ▸ v.2))).1)
    have hEq_u : B (timeDeriv ρ H u) = timeDeriv ρ H ⟨B (u : WeightedL2 ρ H), hBu_dom⟩ -
        B' (u : WeightedL2 ρ H) := by
      have huBS : (u : WeightedL2 ρ H) ∈
          (pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H)).domain :=
        (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B (timeDeriv ρ H)).symm ▸ u.2
      have huSB : (u : WeightedL2 ρ H) ∈
          (pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).domain :=
        (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mpr hBu_dom
      have h := hcomm.2 (x := ⟨(u : WeightedL2 ρ H), huBS⟩)
        (y := ⟨(u : WeightedL2 ρ H), Submodule.mem_inf.mpr ⟨huSB, trivial⟩⟩) rfl
      rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply] at h
      exact h.trans (pcomp_sub_eval _ hBu_dom)
    have hEq_v : B (timeDeriv ρ H v) = timeDeriv ρ H ⟨B (v : WeightedL2 ρ H), hBv_dom⟩ -
        B' (v : WeightedL2 ρ H) := by
      have hvBS : (v : WeightedL2 ρ H) ∈
          (pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H)).domain :=
        (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B (timeDeriv ρ H)).symm ▸ v.2
      have hvSB : (v : WeightedL2 ρ H) ∈
          (pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).domain :=
        (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mpr hBv_dom
      have h := hcomm.2 (x := ⟨(v : WeightedL2 ρ H), hvBS⟩)
        (y := ⟨(v : WeightedL2 ρ H), Submodule.mem_inf.mpr ⟨hvSB, trivial⟩⟩) rfl
      rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply] at h
      exact h.trans (pcomp_sub_eval _ hBv_dom)
    have hB'u : B' (u : WeightedL2 ρ H) =
        timeDeriv ρ H ⟨B (u : WeightedL2 ρ H), hBu_dom⟩ - B (timeDeriv ρ H u) := by
      linear_combination (norm := module) hEq_u
    have hB'v : B' (v : WeightedL2 ρ H) =
        timeDeriv ρ H ⟨B (v : WeightedL2 ρ H), hBv_dom⟩ - B (timeDeriv ρ H v) := by
      linear_combination (norm := module) hEq_v
    have hibp1 := inner_timeDeriv_add_inner ⟨B (u : WeightedL2 ρ H), hBu_dom⟩ v
    have hibp2 := inner_timeDeriv_add_inner u ⟨B (v : WeightedL2 ρ H), hBv_dom⟩
    dsimp only at hibp1 hibp2
    have h1 : ⟪B (timeDeriv ρ H u), (v : WeightedL2 ρ H)⟫_ℝ =
        ⟪timeDeriv ρ H u, B (v : WeightedL2 ρ H)⟫_ℝ :=
      hsym (timeDeriv ρ H u) (v : WeightedL2 ρ H)
    have h2 : ⟪(u : WeightedL2 ρ H), B (timeDeriv ρ H v)⟫_ℝ =
        ⟪B (u : WeightedL2 ρ H), timeDeriv ρ H v⟫_ℝ :=
      (hsym (u : WeightedL2 ρ H) (timeDeriv ρ H v)).symm
    have h0 : ⟪B (u : WeightedL2 ρ H), (v : WeightedL2 ρ H)⟫_ℝ =
        ⟪(u : WeightedL2 ρ H), B (v : WeightedL2 ρ H)⟫_ℝ :=
      hsym (u : WeightedL2 ρ H) (v : WeightedL2 ρ H)
    rw [hB'u, hB'v, inner_sub_left, inner_sub_right, h1, h2]
    rw [h0] at hibp1
    linarith
  have hadj_on : ∀ u : (timeDeriv ρ H).domain, B'.adjoint (u : WeightedL2 ρ H) =
      B' (u : WeightedL2 ρ H) := fun u ↦ by
    refine hd.eq_of_inner_right ℝ fun v hv ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hsym_dom ⟨v, hv⟩ u
  have hadj_all : B'.adjoint x = B' x :=
    congrFun (Continuous.ext_on hd B'.adjoint.continuous B'.continuous
      (fun z hz ↦ hadj_on ⟨z, hz⟩)) x
  calc ⟪B' x, y⟫_ℝ = ⟪B'.adjoint x, y⟫_ℝ := by rw [hadj_all]
    _ = ⟪x, B' y⟫_ℝ := B'.adjoint_inner_left y x

/-- For every `ρ : ℝ` and bounded `B, B'` satisfying `B ∂₀ ≤ ∂₀ B - B'`, `(timeDeriv ρ H).domain`
is a core for `pcomp (timeDeriv ρ H) B`. -/
theorem hasCore_timeDerivDomain_pcomp_of_comm
    {B B' : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H}
    (hcomm : pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H) ≤
      pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) -
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)) :
    (pcomp (timeDeriv ρ H)
      ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).HasCore (timeDeriv ρ H).domain := by
  let S := (timeDeriv ρ H).subScalar ρ
  have hS_ma : PaperLib.LinearPMap.IsMAccretive S :=
    isMAccretive_timeDeriv_subScalar (H := H) le_rfl
  have hS_comm : pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) S ≤
      pcomp S ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) -
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) := by
    refine ⟨fun w hw ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B S,
        LinearPMap.subScalar_domain] at hw
      have hwBS : w ∈
          (pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H)).domain :=
        (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B (timeDeriv ρ H)).symm ▸ hw
      have hBw : B w ∈ (timeDeriv ρ H).domain :=
        (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B w).mp
          ((Submodule.mem_inf.mp (hcomm.1 hwBS)).1)
      exact ⟨(PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain S B w).mpr
        ((LinearPMap.subScalar_domain (timeDeriv ρ H) ρ).symm ▸ hBw), trivial⟩
    · have hxS : (x : WeightedL2 ρ H) ∈ S.domain :=
        (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B S) ▸ x.2
      have hxT : (x : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain :=
        (LinearPMap.subScalar_domain (timeDeriv ρ H) ρ) ▸ hxS
      have hySB : (y : WeightedL2 ρ H) ∈
          (pcomp S ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).domain :=
        (Submodule.mem_inf.mp y.2).1
      have hByS : B (y : WeightedL2 ρ H) ∈ S.domain :=
        (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain S B _).mp hySB
      have hByT : B (y : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain :=
        (LinearPMap.subScalar_domain (timeDeriv ρ H) ρ) ▸ hByS
      have hxy' : (x : WeightedL2 ρ H) = (y : WeightedL2 ρ H) := hxy
      have hyT : (y : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain := hxy' ▸ hxT
      have hxBS : (x : WeightedL2 ρ H) ∈
          (pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H)).domain :=
        (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B (timeDeriv ρ H)).symm ▸ hxT
      have hyTB : (y : WeightedL2 ρ H) ∈
          (pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).domain :=
        (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mpr hByT
      have h0 := hcomm.2 (x := ⟨(x : WeightedL2 ρ H), hxBS⟩)
        (y := ⟨(y : WeightedL2 ρ H), Submodule.mem_inf.mpr ⟨hyTB, trivial⟩⟩) hxy
      rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply] at h0
      have h0' := h0.trans (pcomp_sub_eval _ hByT)
      rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply, pcomp_sub_eval y.2 hByS,
        LinearPMap.subScalar_apply, LinearPMap.subScalar_apply, B.map_sub, B.map_smul]
      have hEq1 : B (timeDeriv ρ H ⟨(y : WeightedL2 ρ H), hyT⟩) =
          timeDeriv ρ H ⟨B (y : WeightedL2 ρ H), hByT⟩ - B' (y : WeightedL2 ρ H) := by
        have hsub0 : (⟨(x : WeightedL2 ρ H),
            (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B
              (timeDeriv ρ H)) ▸ hxBS⟩ : (timeDeriv ρ H).domain) =
            ⟨(y : WeightedL2 ρ H), hyT⟩ := Subtype.ext hxy'
        simpa only [hsub0, hxy'] using h0'
      have hsub1 : (⟨(x : WeightedL2 ρ H), (LinearPMap.subScalar_domain (timeDeriv ρ H) ρ) ▸
          ((PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B S) ▸ x.2)⟩ :
            (timeDeriv ρ H).domain) = ⟨(y : WeightedL2 ρ H), hyT⟩ := Subtype.ext hxy'
      have hsub2 : (⟨B (y : WeightedL2 ρ H),
          (LinearPMap.subScalar_domain (timeDeriv ρ H) ρ) ▸ hByS⟩ : (timeDeriv ρ H).domain) =
          ⟨B (y : WeightedL2 ρ H), hByT⟩ := rfl
      rw [hsub1, hsub2, hEq1, congrArg B hxy']
      module
  have hcoreS := hasCore_domain_pcomp_of_pcomp_sub_le hS_ma B B' hS_comm
  have hcore_add := PaperLib.LinearPMap.HasCore.add_continuousLinearMap hcoreS (ρ • B)
  have heq : pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) =
      pcomp S ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) +
        ((ρ • B : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H) :
          WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤ := by
    refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
    · ext w
      simp only [PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain, LinearPMap.add_domain,
        LinearMap.toPMap_domain, inf_top_eq, S, LinearPMap.subScalar_domain]
    · rw [PaperLib.LinearPMap.pcomp_continuousLinearMap_apply]
      have hBx : B (x : WeightedL2 ρ H) ∈ S.domain :=
        (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain S B _).mp
          (Submodule.mem_inf.mp hx₂).1
      rw [pcomp_add_eval hx₂ hBx, LinearPMap.subScalar_apply, smul_apply]
      have hsub : (⟨B (x : WeightedL2 ρ H),
          (LinearPMap.subScalar_domain (timeDeriv ρ H) ρ) ▸ hBx⟩ : (timeDeriv ρ H).domain) =
          ⟨B (x : WeightedL2 ρ H),
            (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mp hx₁⟩ := rfl
      rw [hsub]
      module
  rw [heq]
  simpa only [S, LinearPMap.subScalar_domain] using hcore_add

/-- **Adjoint of `∂₀ B`**: for every `ρ : ℝ`, if `B` is self-adjoint and
`B ∂₀ ≤ ∂₀ B - B'`, then `((timeDeriv ρ H) B)† = (timeDeriv ρ H)† B + B'`. -/
theorem adjoint_timeDeriv_pcomp_eq_of_comm
    {B B' : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H} (hBsa : IsSelfAdjoint B)
    (hcomm : pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H) ≤
      pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) -
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)) :
    (pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤))† =
      pcomp (timeDeriv ρ H)† ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) +
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) := by
  let TB := pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)
  let S₀ := pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H) +
    ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)
  have hcore := hasCore_timeDerivDomain_pcomp_of_comm hcomm
  have hrest : TB.domRestrict (timeDeriv ρ H).domain = S₀ := by
    refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
    · simp only [TB, S₀, LinearPMap.domRestrict_domain, LinearPMap.add_domain,
        PaperLib.LinearPMap.continuousLinearMap_pcomp_domain, LinearMap.toPMap_domain,
        inf_top_eq, inf_eq_left.mpr hcore.le_domain]
    · have hxBS : (x : WeightedL2 ρ H) ∈
          (pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H)).domain :=
        (Submodule.mem_inf.mp hx₂).1
      have hxTB : (x : WeightedL2 ρ H) ∈ TB.domain := (Submodule.mem_inf.mp hx₁).2
      have hBx : B (x : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain :=
        (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mp hxTB
      have h := hcomm.2 (x := ⟨(x : WeightedL2 ρ H), hxBS⟩)
        (y := ⟨(x : WeightedL2 ρ H), Submodule.mem_inf.mpr ⟨hxTB, trivial⟩⟩) rfl
      rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply] at h
      have h' := h.trans (pcomp_sub_eval _ hBx)
      have h1 : (TB.domRestrict (timeDeriv ρ H).domain) ⟨x, hx₁⟩ = TB ⟨x, hxTB⟩ :=
        LinearPMap.domRestrict_apply rfl
      have h2 : S₀ ⟨x, hx₂⟩ =
          (pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H))
            ⟨x, hxBS⟩ + B' x := rfl
      rw [h1, h2, PaperLib.LinearPMap.pcomp_continuousLinearMap_apply,
        PaperLib.LinearPMap.continuousLinearMap_pcomp_apply]
      have hsub : (⟨B x,
          (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain (timeDeriv ρ H) B x).mp
            hxTB⟩ : (timeDeriv ρ H).domain) = ⟨B x, hBx⟩ := rfl
      rw [hsub]
      linear_combination (norm := module) -h'
  have hS₀_dense : Dense (S₀.domain : Set (WeightedL2 ρ H)) := by
    have hdom : S₀.domain = (timeDeriv ρ H).domain := by
      simp only [S₀, LinearPMap.add_domain,
        PaperLib.LinearPMap.continuousLinearMap_pcomp_domain, LinearMap.toPMap_domain, inf_top_eq]
    rw [hdom]
    exact dense_domain_timeDeriv ρ H
  have hTB_cl : TB.IsClosed :=
    PaperLib.LinearPMap.IsClosed.pcomp_continuousLinearMap (isClosed_timeDeriv ρ H) B
  have hS₀_clos : S₀.IsClosable := hTB_cl.isClosable.leIsClosable (by
    rw [← hrest]; exact LinearPMap.domRestrict_le)
  have hclosure_eq : S₀.closure = TB := by
    rw [← hrest]
    exact hcore.closure_eq
  have hS₀_adj : S₀† = pcomp (timeDeriv ρ H)†
        ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) +
      ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) := by
    have hBT_dense : Dense
        ((pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)
          (timeDeriv ρ H)).domain : Set (WeightedL2 ρ H)) := by
      simpa only [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] using
        dense_domain_timeDeriv ρ H
    rw [PaperLib.LinearPMap.adjoint_add_continuousLinearMap hBT_dense B',
      PaperLib.LinearPMap.adjoint_continuousLinearMap_pcomp (dense_domain_timeDeriv ρ H) B,
      hBsa.adjoint_eq, (isSelfAdjoint_of_pcomp_timeDeriv_sub_le hBsa hcomm).adjoint_eq]
  change TB† = _
  rw [← hclosure_eq, hS₀_clos.adjoint_closure hS₀_dense, hS₀_adj]

/-- Core case of `inner_timeDeriv_pcomp_self` for `u ∈ (timeDeriv ρ H).domain`. -/
private lemma inner_timeDeriv_pcomp_self_of_mem_timeDeriv
    {B B' : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H}
    (hBsa : IsSelfAdjoint B)
    (hcomm : pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H) ≤
      pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) -
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤))
    (u : (timeDeriv ρ H).domain)
    (hu : (u : WeightedL2 ρ H) ∈
      (pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).domain) :
    ⟪pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) ⟨u, hu⟩,
        (u : WeightedL2 ρ H)⟫_ℝ =
      ρ * ⟪B (u : WeightedL2 ρ H), (u : WeightedL2 ρ H)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪B' (u : WeightedL2 ρ H), (u : WeightedL2 ρ H)⟫_ℝ := by
  have hBu : B (u : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain :=
    (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mp hu
  have huBS : (u : WeightedL2 ρ H) ∈
      (pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H)).domain :=
    (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain B (timeDeriv ρ H)).symm ▸ u.2
  have h := hcomm.2 (x := ⟨(u : WeightedL2 ρ H), huBS⟩)
    (y := ⟨(u : WeightedL2 ρ H), Submodule.mem_inf.mpr ⟨hu, trivial⟩⟩) rfl
  rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply] at h
  have h' := h.trans (pcomp_sub_eval _ hBu)
  have hibp := inner_timeDeriv_add_inner ⟨B (u : WeightedL2 ρ H), hBu⟩ u
  dsimp only at hibp
  have hEq : ⟪B (timeDeriv ρ H u), (u : WeightedL2 ρ H)⟫_ℝ =
      ⟪timeDeriv ρ H ⟨B (u : WeightedL2 ρ H), hBu⟩, (u : WeightedL2 ρ H)⟫_ℝ -
        ⟪B' (u : WeightedL2 ρ H), (u : WeightedL2 ρ H)⟫_ℝ := by
    rw [h', inner_sub_left]
  have h1 : ⟪B (timeDeriv ρ H u), (u : WeightedL2 ρ H)⟫_ℝ =
      ⟪timeDeriv ρ H u, B (u : WeightedL2 ρ H)⟫_ℝ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hBsa) (timeDeriv ρ H u)
      (u : WeightedL2 ρ H)
  rw [h1, real_inner_comm] at hEq
  rw [PaperLib.LinearPMap.pcomp_continuousLinearMap_apply]
  change ⟪timeDeriv ρ H ⟨B (u : WeightedL2 ρ H), hBu⟩, (u : WeightedL2 ρ H)⟫_ℝ = _
  linarith

/-- Quadratic-form identity for `∂₀ B` on all of `dom(∂₀ B)` when `IsSelfAdjoint B` and
`B ∂₀ ≤ ∂₀ B - B'`:
`⟪∂₀ (B u), u⟫ = ρ ⟪B u, u⟫ + (1 / 2) ⟪B' u, u⟫`. -/
theorem inner_timeDeriv_pcomp_self {B B' : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H}
    (hBsa : IsSelfAdjoint B)
    (hcomm : pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H) ≤
      pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) -
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤))
    (u : (pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).domain) :
    ⟪pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) u,
        (u : WeightedL2 ρ H)⟫_ℝ =
      ρ * ⟪B (u : WeightedL2 ρ H), (u : WeightedL2 ρ H)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪B' (u : WeightedL2 ρ H), (u : WeightedL2 ρ H)⟫_ℝ := by
  let TB := pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)
  have hcore := hasCore_timeDerivDomain_pcomp_of_comm hcomm
  let Φ : WeightedL2 ρ H × WeightedL2 ρ H → ℝ := fun p ↦
    ⟪p.2, p.1⟫_ℝ - (ρ * ⟪B p.1, p.1⟫_ℝ + (1 / 2 : ℝ) * ⟪B' p.1, p.1⟫_ℝ)
  have hΦ : Continuous Φ := by
    have h1 : Continuous fun p : WeightedL2 ρ H × WeightedL2 ρ H ↦ ⟪p.2, p.1⟫_ℝ :=
      continuous_snd.inner continuous_fst
    have h2 : Continuous fun p : WeightedL2 ρ H × WeightedL2 ρ H ↦
        ρ * ⟪B p.1, p.1⟫_ℝ :=
      continuous_const.mul ((B.continuous.comp continuous_fst).inner continuous_fst)
    have h3 : Continuous fun p : WeightedL2 ρ H × WeightedL2 ρ H ↦
        (1 / 2 : ℝ) * ⟪B' p.1, p.1⟫_ℝ :=
      continuous_const.mul ((B'.continuous.comp continuous_fst).inner continuous_fst)
    exact h1.sub (h2.add h3)
  have hclosed : _root_.IsClosed (Φ ⁻¹' {0}) := isClosed_singleton.preimage hΦ
  have hsub_core : ((TB.domRestrict (timeDeriv ρ H).domain).graph :
      Set (WeightedL2 ρ H × WeightedL2 ρ H)) ⊆ Φ ⁻¹' {0} := by
    rintro ⟨a, b⟩ hab
    obtain ⟨x, rfl, rfl⟩ := (TB.domRestrict (timeDeriv ρ H).domain).mem_graph_iff.mp hab
    have hxT : (x : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain := (Submodule.mem_inf.mp x.2).1
    have hxTB : (x : WeightedL2 ρ H) ∈ TB.domain := (Submodule.mem_inf.mp x.2).2
    have hval : (TB.domRestrict (timeDeriv ρ H).domain) x = TB ⟨(x : WeightedL2 ρ H), hxTB⟩ :=
      LinearPMap.domRestrict_apply rfl
    change Φ ((x : WeightedL2 ρ H), (TB.domRestrict (timeDeriv ρ H).domain) x) = 0
    rw [hval]
    exact sub_eq_zero.mpr (inner_timeDeriv_pcomp_self_of_mem_timeDeriv hBsa hcomm
      ⟨(x : WeightedL2 ρ H), hxT⟩ hxTB)
  have hclos : (TB.domRestrict (timeDeriv ρ H).domain).IsClosable :=
    (PaperLib.LinearPMap.IsClosed.pcomp_continuousLinearMap
      (isClosed_timeDeriv ρ H) B).isClosable.leIsClosable LinearPMap.domRestrict_le
  have hmem_graph : ((u : WeightedL2 ρ H), TB u) ∈
      (TB.graph : Set (WeightedL2 ρ H × WeightedL2 ρ H)) :=
    TB.mem_graph_iff.mpr ⟨u, rfl, rfl⟩
  have hmem_closure : ((u : WeightedL2 ρ H), TB u) ∈
      _root_.closure ((TB.domRestrict (timeDeriv ρ H).domain).graph :
        Set (WeightedL2 ρ H × WeightedL2 ρ H)) := by
    have h1 : ((u : WeightedL2 ρ H), TB u) ∈
        ((TB.domRestrict (timeDeriv ρ H).domain).closure.graph :
          Set (WeightedL2 ρ H × WeightedL2 ρ H)) := by
      rw [hcore.closure_eq]
      exact hmem_graph
    rw [← hclos.graph_closure_eq_closure_graph] at h1
    simpa only [Submodule.topologicalClosure_coe] using h1
  exact sub_eq_zero.mp (Set.mem_singleton_iff.mp (closure_minimal hsub_core hclosed hmem_closure))

/-- Quadratic-form identity for `∂₀† B + B'` on all of `dom(∂₀† B + B')` when `IsSelfAdjoint B` and
`B ∂₀ ≤ ∂₀ B - B'`: `⟪(∂₀† B + B') u, u⟫ = ρ ⟪B u, u⟫ + (1 / 2) ⟪B' u, u⟫`. -/
theorem inner_adjoint_timeDeriv_pcomp_add_self
    {B B' : WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H} (hBsa : IsSelfAdjoint B)
    (hcomm : pcomp ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) (timeDeriv ρ H) ≤
      pcomp (timeDeriv ρ H) ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) -
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤))
    (u : (pcomp (timeDeriv ρ H)† ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) +
      ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).domain) :
    ⟪(pcomp (timeDeriv ρ H)† ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) +
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)) u,
        (u : WeightedL2 ρ H)⟫_ℝ =
      ρ * ⟪B (u : WeightedL2 ρ H), (u : WeightedL2 ρ H)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪B' (u : WeightedL2 ρ H), (u : WeightedL2 ρ H)⟫_ℝ := by
  let w : WeightedL2 ρ H := u
  have hw_dom : w ∈ (pcomp (timeDeriv ρ H)† ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) +
      ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).domain := u.2
  have hu1 : w ∈
      (pcomp (timeDeriv ρ H)† ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).domain :=
    (Submodule.mem_inf.mp hw_dom).1
  have hBadj : B w ∈ (timeDeriv ρ H)†.domain :=
    (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mp hu1
  have hBdom : B w ∈ (timeDeriv ρ H).domain := by
    have h := hBadj
    rw [adjoint_timeDeriv_eq] at h
    exact (Submodule.mem_inf.mp h).1
  have hAdj_val : (timeDeriv ρ H)† ⟨B w, hBadj⟩ =
      -timeDeriv ρ H ⟨B w, hBdom⟩ + (2 * ρ) • B w :=
    (le_of_eq (adjoint_timeDeriv_eq ρ H)).2 (x := ⟨B w, hBadj⟩)
      (y := ⟨B w, Submodule.mem_inf.mpr ⟨hBdom, trivial⟩⟩) rfl
  have hTB := inner_timeDeriv_pcomp_self hBsa hcomm
    ⟨w, (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain _ B _).mpr hBdom⟩
  rw [PaperLib.LinearPMap.pcomp_continuousLinearMap_apply] at hTB
  change ⟪(pcomp (timeDeriv ρ H)† ((B : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) +
        ((B' : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)) ⟨w, hw_dom⟩, w⟫_ℝ = _
  rw [pcomp_add_eval hw_dom hBadj, hAdj_val, inner_add_left, inner_add_left, inner_neg_left,
    inner_smul_left]
  change -⟪timeDeriv ρ H ⟨B w, hBdom⟩, w⟫_ℝ +
      2 * ρ * ⟪B w, w⟫_ℝ +
      ⟪B' w, w⟫_ℝ = _
  linarith

end TimeDerivAbstractCommutator

section LipschitzMultOpCommutator

variable {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Strong measurability of a globally Lipschitz operator family `M₀ : ℝ → (H →L[ℝ] H)`. -/
theorem aestronglyMeasurable_of_lipschitz (M₀ : ℝ → (H →L[ℝ] H)) {L : ℝ}
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|) (x : H) :
    AEStronglyMeasurable (fun t ↦ M₀ t x) volume := by
  have hcont : Continuous M₀ :=
    (LipschitzWith.of_dist_le' fun t s ↦ by
      rw [dist_eq_norm]
      simpa only [Real.dist_eq] using hM₀_lip s t).continuous
  exact (hcont.clm_apply continuous_const).aestronglyMeasurable

/-- Domain invariance under bounded globally Lipschitz `M₀`: if `u ∈ (timeDeriv ρ H).domain`,
then `multOp ρ M₀ ... u ∈ (timeDeriv ρ H).domain`. -/
theorem multOp_mem_timeDeriv_domain (M₀ : ℝ → (H →L[ℝ] H)) {C₀ L : ℝ}
    (hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ C₀)
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    (M₀' : ℝ → (H →L[ℝ] H)) (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    {C₁ : ℝ} (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    (hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t)
    {hM₀_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀ t x) volume}
    (u : (timeDeriv ρ H).domain) :
    multOp ρ M₀ hM₀_meas hM₀_bdd (u : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain := by
  let v := timeDeriv ρ H u
  have hu_loc : LocallyIntegrable ((u : WeightedL2 ρ H) : ℝ → H) volume :=
    locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp _)
  have hv_loc : LocallyIntegrable (v : ℝ → H) volume :=
    locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp _)
  have hw := hasWeakLineDerivOn_multOp_of_lipschitz hu_loc hv_loc (hasWeakLineDerivOn_timeDeriv u)
    M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv
  let rhs : WeightedL2 ρ H := multOp ρ M₀ hM₀_meas hM₀_bdd v +
    multOp ρ M₀' hM₀'_meas hM₀'_bdd (u : WeightedL2 ρ H)
  refine (mem_timeDeriv_domain_iff _).mpr ⟨rhs, (hw.congr_ae ?_).congr_ae_deriv ?_⟩
  · exact ae_restrict_of_ae (coeFn_multOp_apply_volume ρ hM₀_meas hM₀_bdd (u : WeightedL2 ρ H)).symm
  · refine ae_restrict_of_ae ?_
    filter_upwards [(volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
        (Lp.coeFn_add (multOp ρ M₀ hM₀_meas hM₀_bdd v)
          (multOp ρ M₀' hM₀'_meas hM₀'_bdd (u : WeightedL2 ρ H))),
      coeFn_multOp_apply_volume ρ hM₀_meas hM₀_bdd v,
      coeFn_multOp_apply_volume ρ hM₀'_meas hM₀'_bdd (u : WeightedL2 ρ H)] with t hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]

/-- Product rule for `timeDeriv` on Lipschitz multiplication operators:
`∂₀ (M₀(m₀) u) = M₀(m₀) (∂₀ u) + M₀'(m₀) u`. -/
theorem timeDeriv_multOp_apply (M₀ : ℝ → (H →L[ℝ] H)) {C₀ L : ℝ}
    (hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ C₀)
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    (M₀' : ℝ → (H →L[ℝ] H)) (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    {C₁ : ℝ} (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    (hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t)
    {hM₀_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀ t x) volume}
    (u : (timeDeriv ρ H).domain)
    (hu : multOp ρ M₀ hM₀_meas hM₀_bdd (u : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain :=
      multOp_mem_timeDeriv_domain M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv u) :
    timeDeriv ρ H ⟨multOp ρ M₀ hM₀_meas hM₀_bdd (u : WeightedL2 ρ H), hu⟩ =
      multOp ρ M₀ hM₀_meas hM₀_bdd (timeDeriv ρ H u) +
        multOp ρ M₀' hM₀'_meas hM₀'_bdd (u : WeightedL2 ρ H) := by
  let v := timeDeriv ρ H u
  let rhs : WeightedL2 ρ H := multOp ρ M₀ hM₀_meas hM₀_bdd v +
    multOp ρ M₀' hM₀'_meas hM₀'_bdd (u : WeightedL2 ρ H)
  have hu_loc : LocallyIntegrable ((u : WeightedL2 ρ H) : ℝ → H) volume :=
    locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp _)
  have hv_loc : LocallyIntegrable (v : ℝ → H) volume :=
    locallyIntegrable_of_memLp_expWeightMeasure ρ (Lp.memLp _)
  have hw := hasWeakLineDerivOn_multOp_of_lipschitz hu_loc hv_loc (hasWeakLineDerivOn_timeDeriv u)
    M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv
  have hw' : TauCeti.HasWeakLineDerivOn volume ⊤
      ((multOp ρ M₀ hM₀_meas hM₀_bdd (u : WeightedL2 ρ H) : WeightedL2 ρ H) : ℝ → H)
      (rhs : ℝ → H) 1 := by
    refine (hw.congr_ae ?_).congr_ae_deriv ?_
    · exact ae_restrict_of_ae
        (coeFn_multOp_apply_volume ρ hM₀_meas hM₀_bdd (u : WeightedL2 ρ H)).symm
    · refine ae_restrict_of_ae ?_
      filter_upwards [(volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq
          (Lp.coeFn_add (multOp ρ M₀ hM₀_meas hM₀_bdd v)
            (multOp ρ M₀' hM₀'_meas hM₀'_bdd (u : WeightedL2 ρ H))),
        coeFn_multOp_apply_volume ρ hM₀_meas hM₀_bdd v,
        coeFn_multOp_apply_volume ρ hM₀'_meas hM₀'_bdd (u : WeightedL2 ρ H)] with t hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2]
  obtain ⟨_, heq⟩ := timeDeriv_eq_of_hasWeakLineDerivOn hw'
  exact heq

/-- **Operator commutator inclusion**: for bounded globally Lipschitz `M₀` with strong a.e.
derivative `M₀'`, `M₀(m₀) ∂₀ ≤ ∂₀ M₀(m₀) - M₀'(m₀)`. -/
theorem multOp_pcomp_timeDeriv_le (M₀ : ℝ → (H →L[ℝ] H)) {C₀ L : ℝ}
    (hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ C₀)
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    (M₀' : ℝ → (H →L[ℝ] H)) (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    {C₁ : ℝ} (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    (hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t)
    (hM₀_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀ t x) volume :=
      aestronglyMeasurable_of_lipschitz M₀ hM₀_lip) :
    pcomp ((multOp ρ M₀ hM₀_meas hM₀_bdd : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)
        (timeDeriv ρ H) ≤
      pcomp (timeDeriv ρ H)
          ((multOp ρ M₀ hM₀_meas hM₀_bdd : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) -
        ((multOp ρ M₀' hM₀'_meas hM₀'_bdd :
          WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) := by
  refine ⟨fun u hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_domain] at hu
    exact ⟨(PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain (timeDeriv ρ H)
      (multOp ρ M₀ hM₀_meas hM₀_bdd) u).mpr
      (multOp_mem_timeDeriv_domain M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv
        (hM₀_meas := hM₀_meas) ⟨u, hu⟩), trivial⟩
  · have hxT : (x : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain :=
      (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain (multOp ρ M₀ hM₀_meas hM₀_bdd)
        (timeDeriv ρ H)) ▸ x.2
    have hMy : multOp ρ M₀ hM₀_meas hM₀_bdd (y : WeightedL2 ρ H) ∈ (timeDeriv ρ H).domain :=
      (PaperLib.LinearPMap.mem_pcomp_continuousLinearMap_domain (timeDeriv ρ H)
        (multOp ρ M₀ hM₀_meas hM₀_bdd) (y : WeightedL2 ρ H)).mp (Submodule.mem_inf.mp y.2).1
    have hprod := timeDeriv_multOp_apply M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv
      (hM₀_meas := hM₀_meas) ⟨(x : WeightedL2 ρ H), hxT⟩
    rw [PaperLib.LinearPMap.continuousLinearMap_pcomp_apply, pcomp_sub_eval y.2 hMy]
    have hxy' : (x : WeightedL2 ρ H) = (y : WeightedL2 ρ H) := hxy
    have hsub : (⟨multOp ρ M₀ hM₀_meas hM₀_bdd (y : WeightedL2 ρ H), hMy⟩ :
        (timeDeriv ρ H).domain) =
        ⟨multOp ρ M₀ hM₀_meas hM₀_bdd (x : WeightedL2 ρ H),
          multOp_mem_timeDeriv_domain M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv
            (hM₀_meas := hM₀_meas) ⟨(x : WeightedL2 ρ H), hxT⟩⟩ :=
      Subtype.ext (congrArg (multOp ρ M₀ hM₀_meas hM₀_bdd) hxy'.symm)
    have hsubX : (⟨(x : WeightedL2 ρ H), (PaperLib.LinearPMap.continuousLinearMap_pcomp_domain
        (multOp ρ M₀ hM₀_meas hM₀_bdd) (timeDeriv ρ H)) ▸ x.2⟩ : (timeDeriv ρ H).domain) =
        ⟨(x : WeightedL2 ρ H), hxT⟩ := rfl
    rw [hsubX, hsub, hprod, congrArg (multOp ρ M₀' hM₀'_meas hM₀'_bdd) hxy']
    module

/-- **Resolvent commutator identity**: for `0 ≤ ρ` and `eps > 0`,
`L_ε M₀(m₀) = M₀(m₀) L_ε - ε L_ε M₀'(m₀) L_ε` where `L_ε = (I + ε ∂₀)⁻¹`. -/
theorem invAddSmul_multOp_eq_of_lipschitz (hρ : 0 ≤ ρ) {eps : ℝ} (heps : 0 < eps)
    (M₀ : ℝ → (H →L[ℝ] H)) {C₀ L : ℝ} (hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ C₀)
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    (M₀' : ℝ → (H →L[ℝ] H)) (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    {C₁ : ℝ} (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    (hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t)
    (hM₀_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀ t x) volume :=
      aestronglyMeasurable_of_lipschitz M₀ hM₀_lip) :
    PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps ∘L multOp ρ M₀ hM₀_meas hM₀_bdd =
      multOp ρ M₀ hM₀_meas hM₀_bdd ∘L PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps -
        eps • (PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps ∘L
          multOp ρ M₀' hM₀'_meas hM₀'_bdd ∘L
          PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps) :=
  invAddSmul_comp_of_pcomp_sub_le (isMAccretive_timeDeriv hρ)
    (multOp ρ M₀ hM₀_meas hM₀_bdd) (multOp ρ M₀' hM₀'_meas hM₀'_bdd)
    (multOp_pcomp_timeDeriv_le M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv
      hM₀_meas) heps

/-- **Resolvent intertwining with `∂₀ M₀(m₀)`**: for `0 ≤ ρ` and `eps > 0`,
`L_ε (∂₀ M₀) ≤ (∂₀ M₀) L_ε - (I - L_ε) M₀' L_ε`. -/
theorem invAddSmul_pcomp_timeDeriv_multOp_le_of_lipschitz (hρ : 0 ≤ ρ) {eps : ℝ} (heps : 0 < eps)
    (M₀ : ℝ → (H →L[ℝ] H)) {C₀ L : ℝ} (hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ C₀)
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    (M₀' : ℝ → (H →L[ℝ] H)) (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    {C₁ : ℝ} (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    (hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t)
    (hM₀_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀ t x) volume :=
      aestronglyMeasurable_of_lipschitz M₀ hM₀_lip) :
    pcomp ((PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps :
        WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)
        (pcomp (timeDeriv ρ H)
          ((multOp ρ M₀ hM₀_meas hM₀_bdd : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)) ≤
      pcomp (pcomp (timeDeriv ρ H)
          ((multOp ρ M₀ hM₀_meas hM₀_bdd : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤))
          ((PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps :
            WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) +
        (((-((ContinuousLinearMap.id ℝ (WeightedL2 ρ H) -
            PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps) ∘L
          multOp ρ M₀' hM₀'_meas hM₀'_bdd ∘L
            PaperLib.LinearPMap.invAddSmul (timeDeriv ρ H) eps) :
            WeightedL2 ρ H →L[ℝ] WeightedL2 ρ H) :
          WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) :=
  invAddSmul_pcomp_comp_le_of_pcomp_sub_le (isMAccretive_timeDeriv hρ)
    (multOp ρ M₀ hM₀_meas hM₀_bdd) (multOp ρ M₀' hM₀'_meas hM₀'_bdd)
    (multOp_pcomp_timeDeriv_le M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv
      hM₀_meas) heps

/-- For every `ρ : ℝ`, `(timeDeriv ρ H).domain` is a core for `∂₀ M₀(m₀)` when `M₀` is bounded and
globally Lipschitz. -/
theorem hasCore_timeDerivDomain_pcomp_multOp_of_lipschitz (M₀ : ℝ → (H →L[ℝ] H)) {C₀ L : ℝ}
    (hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ C₀)
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    (M₀' : ℝ → (H →L[ℝ] H)) (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    {C₁ : ℝ} (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    (hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t)
    (hM₀_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀ t x) volume :=
      aestronglyMeasurable_of_lipschitz M₀ hM₀_lip) :
    (pcomp (timeDeriv ρ H)
      ((multOp ρ M₀ hM₀_meas hM₀_bdd : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤)).HasCore
      (timeDeriv ρ H).domain :=
  hasCore_timeDerivDomain_pcomp_of_comm
    (multOp_pcomp_timeDeriv_le M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv
      hM₀_meas)

/-- Exact adjoint formula `(∂₀ M₀(m₀))† = ∂₀† M₀(m₀) + M₀'(m₀)` for self-adjoint bounded Lipschitz
operator families `M₀`. -/
theorem adjoint_timeDeriv_pcomp_multOp_eq_of_lipschitz (M₀ : ℝ → (H →L[ℝ] H)) {C₀ L : ℝ}
    (hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ C₀)
    (hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ L * |t - s|)
    (hM₀_sa : ∀ᵐ t ∂volume, IsSelfAdjoint (M₀ t))
    (M₀' : ℝ → (H →L[ℝ] H)) (hM₀'_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
    {C₁ : ℝ} (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ C₁)
    (hM₀_deriv : ∀ x : H, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t)
    (hM₀_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M₀ t x) volume :=
      aestronglyMeasurable_of_lipschitz M₀ hM₀_lip) :
    (pcomp (timeDeriv ρ H)
        ((multOp ρ M₀ hM₀_meas hM₀_bdd : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤))† =
      pcomp (timeDeriv ρ H)†
          ((multOp ρ M₀ hM₀_meas hM₀_bdd : WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) +
        ((multOp ρ M₀' hM₀'_meas hM₀'_bdd :
          WeightedL2 ρ H →ₗ[ℝ] WeightedL2 ρ H).toPMap ⊤) :=
  adjoint_timeDeriv_pcomp_eq_of_comm (isSelfAdjoint_multOp ρ hM₀_meas hM₀_bdd hM₀_sa)
    (multOp_pcomp_timeDeriv_le M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv
      hM₀_meas)

end LipschitzMultOpCommutator

section Witnesses

-- Intended-domain witness on `WeightedL2 1 ℝ`: `M₀ t = (2 + sin t) • id` is globally
-- `1`-Lipschitz with derivative `M₀' t = (cos t) • id`, `multOp 1 M₀` preserves
-- `dom(timeDeriv 1 ℝ)`, `(timeDeriv 1 ℝ).domain` is a core for `timeDeriv 1 ℝ ∘ multOp 1 M₀`,
-- and its exact adjoint is `(timeDeriv 1 ℝ)† ∘ multOp 1 M₀ + multOp 1 M₀'`.
example :
    ∃ (M₀ M₀' : ℝ → (ℝ →L[ℝ] ℝ))
      (hM₀_meas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ M₀ t x) volume)
      (hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ 3)
      (hM₀'_meas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ M₀' t x) volume)
      (hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ 1),
      pcomp ((multOp 1 M₀ hM₀_meas hM₀_bdd : WeightedL2 1 ℝ →ₗ[ℝ] WeightedL2 1 ℝ).toPMap ⊤)
          (timeDeriv 1 ℝ) ≤
        pcomp (timeDeriv 1 ℝ)
            ((multOp 1 M₀ hM₀_meas hM₀_bdd :
              WeightedL2 1 ℝ →ₗ[ℝ] WeightedL2 1 ℝ).toPMap ⊤) -
          ((multOp 1 M₀' hM₀'_meas hM₀'_bdd :
            WeightedL2 1 ℝ →ₗ[ℝ] WeightedL2 1 ℝ).toPMap ⊤) ∧
      (pcomp (timeDeriv 1 ℝ)
        ((multOp 1 M₀ hM₀_meas hM₀_bdd :
          WeightedL2 1 ℝ →ₗ[ℝ] WeightedL2 1 ℝ).toPMap ⊤)).HasCore
        (timeDeriv 1 ℝ).domain ∧
      (pcomp (timeDeriv 1 ℝ)
        ((multOp 1 M₀ hM₀_meas hM₀_bdd :
          WeightedL2 1 ℝ →ₗ[ℝ] WeightedL2 1 ℝ).toPMap ⊤))† =
        pcomp (timeDeriv 1 ℝ)†
            ((multOp 1 M₀ hM₀_meas hM₀_bdd :
              WeightedL2 1 ℝ →ₗ[ℝ] WeightedL2 1 ℝ).toPMap ⊤) +
          ((multOp 1 M₀' hM₀'_meas hM₀'_bdd :
            WeightedL2 1 ℝ →ₗ[ℝ] WeightedL2 1 ℝ).toPMap ⊤) := by
  let M₀ : ℝ → (ℝ →L[ℝ] ℝ) := fun t ↦ (2 + Real.sin t) • ContinuousLinearMap.id ℝ ℝ
  let M₀' : ℝ → (ℝ →L[ℝ] ℝ) := fun t ↦ (Real.cos t) • ContinuousLinearMap.id ℝ ℝ
  have hM₀_cont : Continuous M₀ := (continuous_const.add Real.continuous_sin).smul continuous_const
  have hM₀'_cont : Continuous M₀' := Real.continuous_cos.smul continuous_const
  have hM₀_meas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ M₀ t x) volume := fun x ↦
    (hM₀_cont.clm_apply continuous_const).aestronglyMeasurable
  have hM₀'_meas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ M₀' t x) volume := fun x ↦
    (hM₀'_cont.clm_apply continuous_const).aestronglyMeasurable
  have hM₀_bdd : ∀ᵐ t ∂volume, ‖M₀ t‖ ≤ 3 := Eventually.of_forall fun t ↦ by
    dsimp only [M₀]
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
      abs_of_nonneg (by linarith [Real.neg_one_le_sin t])]
    linarith [Real.sin_le_one t]
  have hM₀'_bdd : ∀ᵐ t ∂volume, ‖M₀' t‖ ≤ 1 := Eventually.of_forall fun t ↦ by
    dsimp only [M₀']
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]
    exact Real.abs_cos_le_one t
  have hM₀_sa : ∀ᵐ t ∂volume, IsSelfAdjoint (M₀ t) := Eventually.of_forall fun t ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪M₀ t x, y⟫_ℝ = ⟪x, M₀ t y⟫_ℝ
    simp only [M₀, smul_apply, ContinuousLinearMap.coe_id', id_eq,
      real_inner_smul_left, real_inner_smul_right]
  have hM₀_lip : ∀ s t : ℝ, ‖M₀ t - M₀ s‖ ≤ 1 * |t - s| := fun s t ↦ by
    have hsub : M₀ t - M₀ s = (Real.sin t - Real.sin s) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp only [M₀, sub_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
      ring
    rw [hsub, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one, one_mul]
    exact Real.abs_sin_sub_sin_le t s
  have hM₀_deriv : ∀ x : ℝ, ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ M₀ s x) (M₀' t x) t :=
    fun x ↦ Eventually.of_forall fun t ↦ by
    have hfun : (fun s : ℝ ↦ M₀ s x) = fun s : ℝ ↦ (2 + Real.sin s) * x := funext fun s ↦ by
      simp [M₀]
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ (2 + Real.sin s) * x) (Real.cos t * x) t := by
      simpa using ((hasDerivAt_const t (2 : ℝ)).add (Real.hasDerivAt_sin t)).mul_const x
    simpa [M₀'] using hd
  refine ⟨M₀, M₀', hM₀_meas, hM₀_bdd, hM₀'_meas, hM₀'_bdd,
    multOp_pcomp_timeDeriv_le M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd hM₀_deriv hM₀_meas,
    hasCore_timeDerivDomain_pcomp_multOp_of_lipschitz M₀ hM₀_bdd hM₀_lip M₀' hM₀'_meas hM₀'_bdd
      hM₀_deriv hM₀_meas,
    adjoint_timeDeriv_pcomp_multOp_eq_of_lipschitz M₀ hM₀_bdd hM₀_lip hM₀_sa M₀' hM₀'_meas
      hM₀'_bdd hM₀_deriv hM₀_meas⟩

end Witnesses

end PaperLib.WeightedEvolution
