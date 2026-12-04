/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Basic
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Relation
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining

/-!
# Commutant Transfer Through Continuous Functional Calculus for M-Accretive Operators

This module develops commutation between bounded self-adjoint operators `M : H →L[ℝ] H` and
m-accretive unbounded operators `A : H →ₗ.[ℝ] H` on arbitrary-dimension real Hilbert spaces:

1. **Resolvent intertwining**: if `M A ⊆ A M` and `A` is m-accretive, then `(1 + ε A)⁻¹` commutes
   with `M` for all `ε > 0`.
2. **Domain equality for invertible multipliers**: if `M A ⊆ A M` and `M` is a unit in
   `H →L[ℝ] H` (for example `d • 1 ≤ M` with `d > 0`), then `M A = A M` with identical domains.
3. **Continuous functional calculus transfer**: if `M` is self-adjoint and `M A ⊆ A M`, then
   `f(M) A ⊆ A f(M)` for every real function `f` continuous on `spectrum ℝ M`. Specializing to
   `CFC.sqrt` and `ContinuousLinearMap.invSqrt` yields `M^{1/2} A = A M^{1/2}` and
   `M^{-1/2} A = A M^{-1/2}` whenever `d • 1 ≤ M` with `d > 0`.

## Main results

* `PaperLib.LinearPMap.invAddSmul_commute_of_pcomp_le` and
  `PaperLib.LinearPMap.pcomp_le_of_invAddSmul_one_commute`: equivalence between `M A ⊆ A M` and
  bounded commutation with `(1 + ε A)⁻¹`.
* `PaperLib.LinearPMap.pcomp_eq_of_isMAccretive_of_isUnit`: domain equality `M A = A M` when `M`
  is invertible.
* `PaperLib.LinearPMap.cfc_pcomp_le_of_pcomp_le`,
  `PaperLib.LinearPMap.cfcSqrt_pcomp_le_of_pcomp_le`,
  `PaperLib.LinearPMap.cfcSqrt_pcomp_eq_of_pcomp_le`, and
  `PaperLib.LinearPMap.invSqrt_pcomp_eq_of_pcomp_le`: continuous functional calculus, square root,
  and inverse square root commutant transfer.

## References

* Tosio Kato, *Perturbation Theory for Linear Operators*, Springer, 1995.
  DOI: `10.1007/978-3-642-66282-9`.
* Joachim Weidmann, *Linear Operators in Hilbert Spaces*, Graduate Texts in Mathematics, vol. 68,
  Springer, 1980.
-/

public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace PaperLib.LinearPMap

open _root_.LinearPMap

section Commutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `A` is m-accretive and `M : H →L[ℝ] H` satisfies `M A ⊆ A M`, then `(1 + eps A)⁻¹`
commutes with `M` for every `eps > 0`. -/
theorem invAddSmul_commute_of_pcomp_le {A : H →ₗ.[ℝ] H} (hA : IsMAccretive A) (M : H →L[ℝ] H)
    (hMA : pcomp ((M : H →ₗ[ℝ] H).toPMap ⊤) A ≤ pcomp A ((M : H →ₗ[ℝ] H).toPMap ⊤))
    {eps : ℝ} (heps : 0 < eps) :
    invAddSmul A eps ∘L M = M ∘L invAddSmul A eps := by
  ext y
  let x : A.domain := ⟨invAddSmul A eps y, invAddSmul_mem_domain hA heps y⟩
  have hxMA : (x : H) ∈ (pcomp ((M : H →ₗ[ℝ] H).toPMap ⊤) A).domain := by
    simpa only [continuousLinearMap_pcomp_domain] using x.2
  have hxAM : M (x : H) ∈ A.domain :=
    (mem_pcomp_continuousLinearMap_domain A M (x : H)).mp (hMA.1 hxMA)
  have hMeq : M (A x) = A ⟨M (x : H), hxAM⟩ := by
    have h := hMA.2 (x := ⟨(x : H), hxMA⟩)
      (y := ⟨(x : H), (mem_pcomp_continuousLinearMap_domain A M (x : H)).mpr hxAM⟩) rfl
    simpa only [continuousLinearMap_pcomp_apply, pcomp_continuousLinearMap_apply] using h
  have happ : (x : H) + eps • A x = y := invAddSmul_add_smul_apply hA heps y
  have hMy : M (x : H) + eps • A ⟨M (x : H), hxAM⟩ = M y := by
    calc M (x : H) + eps • A ⟨M (x : H), hxAM⟩
        = M (x : H) + eps • M (A x) := by rw [hMeq]
      _ = M ((x : H) + eps • A x) := by rw [M.map_add, M.map_smul]
      _ = M y := by rw [happ]
  have hleft := invAddSmul_apply_add_smul hA heps ⟨M (x : H), hxAM⟩
  rw [hMy] at hleft
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact hleft

/-- Conversely, if `A` is m-accretive and `(1 + A)⁻¹` commutes with `B : H →L[ℝ] H`, then
`B A ⊆ A B`. -/
theorem pcomp_le_of_invAddSmul_one_commute {A : H →ₗ.[ℝ] H} (hA : IsMAccretive A) (B : H →L[ℝ] H)
    (hcomm : invAddSmul A 1 ∘L B = B ∘L invAddSmul A 1) :
    pcomp ((B : H →ₗ[ℝ] H).toPMap ⊤) A ≤ pcomp A ((B : H →ₗ[ℝ] H).toPMap ⊤) := by
  have hmem : ∀ x ∈ A.domain, B x ∈ A.domain := fun x hx ↦ by
    let x' : A.domain := ⟨x, hx⟩
    let y : H := (x' : H) + (1 : ℝ) • A x'
    have hxy : invAddSmul A 1 y = x := invAddSmul_apply_add_smul hA one_pos x'
    have hcy : invAddSmul A 1 (B y) = B (invAddSmul A 1 y) := DFunLike.congr_fun hcomm y
    rw [← hxy, ← hcy]
    exact invAddSmul_mem_domain hA one_pos _
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [continuousLinearMap_pcomp_domain] at hx
    rw [mem_pcomp_continuousLinearMap_domain]
    exact hmem x hx
  · rw [continuousLinearMap_pcomp_apply, pcomp_continuousLinearMap_apply]
    have hxA : (x : H) ∈ A.domain := (continuousLinearMap_pcomp_domain B A) ▸ x.2
    have hyA : B (y : H) ∈ A.domain := (mem_pcomp_continuousLinearMap_domain A B (y : H)).mp y.2
    let x' : A.domain := ⟨(x : H), hxA⟩
    let z : H := (x' : H) + (1 : ℝ) • A x'
    have hcz : invAddSmul A 1 (B z) = B (invAddSmul A 1 z) := DFunLike.congr_fun hcomm z
    have h1 : invAddSmul A 1 (B z) = B (x : H) := by
      rw [hcz, invAddSmul_apply_add_smul hA one_pos x']
    have hadd_eval : B (y : H) + A ⟨B (y : H), hyA⟩ = B z := by
      have happ := invAddSmul_add_smul_apply hA one_pos (B z)
      rw [one_smul] at happ
      have hsub : (⟨invAddSmul A 1 (B z), invAddSmul_mem_domain hA one_pos (B z)⟩ : A.domain) =
          ⟨B (y : H), hyA⟩ := Subtype.ext (h1.trans (congrArg B hxy))
      rw [hsub, h1, congrArg B hxy] at happ
      exact happ
    have hBz : B z = B (x : H) + B (A x') := by
      dsimp only [z]
      rw [one_smul, B.map_add]
    rw [hBz, hxy] at hadd_eval
    exact (add_left_cancel hadd_eval).symm

/-- **Domain equality for invertible multipliers.** If `A` is m-accretive, `M : H →L[ℝ] H` is
invertible (`IsUnit M`), and `M A ⊆ A M`, then `M A = A M` with equal domains. -/
theorem pcomp_eq_of_isMAccretive_of_isUnit {A : H →ₗ.[ℝ] H} (hA : IsMAccretive A)
    {M : H →L[ℝ] H} (hM : IsUnit M)
    (hMA : pcomp ((M : H →ₗ[ℝ] H).toPMap ⊤) A ≤ pcomp A ((M : H →ₗ[ℝ] H).toPMap ⊤)) :
    pcomp ((M : H →ₗ[ℝ] H).toPMap ⊤) A = pcomp A ((M : H →ₗ[ℝ] H).toPMap ⊤) := by
  refine le_antisymm hMA ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [mem_pcomp_continuousLinearMap_domain] at hx
    rw [continuousLinearMap_pcomp_domain]
    obtain ⟨u, rfl⟩ := hM
    let uinv : H →L[ℝ] H := (u⁻¹ : (H →L[ℝ] H)ˣ)
    have hLeft : ∀ v : H, uinv ((u : H →L[ℝ] H) v) = v := fun v ↦ by
      have := DFunLike.congr_fun u.inv_mul v
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id', id_eq] using this
    have hRight : ∀ v : H, (u : H →L[ℝ] H) (uinv v) = v := fun v ↦ by
      have := DFunLike.congr_fun u.mul_inv v
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id', id_eq] using this
    let w : H := (u : H →L[ℝ] H) x + A ⟨(u : H →L[ℝ] H) x, hx⟩
    let z : A.domain := ⟨invAddSmul A 1 (uinv w), invAddSmul_mem_domain hA one_pos (uinv w)⟩
    have hzMA : (z : H) ∈ (pcomp (((u : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) A).domain := by
      simpa only [continuousLinearMap_pcomp_domain] using z.2
    have hzuA : (u : H →L[ℝ] H) (z : H) ∈ A.domain :=
      (mem_pcomp_continuousLinearMap_domain A (u : H →L[ℝ] H) (z : H)).mp (hMA.1 hzMA)
    have huAz : (u : H →L[ℝ] H) (A z) = A ⟨(u : H →L[ℝ] H) (z : H), hzuA⟩ := by
      have h := hMA.2 (x := ⟨(z : H), hzMA⟩)
        (y := ⟨(z : H), (mem_pcomp_continuousLinearMap_domain A _ _).mpr hzuA⟩) rfl
      simpa only [continuousLinearMap_pcomp_apply, pcomp_continuousLinearMap_apply] using h
    have hz_eq : (z : H) + A z = uinv w := by
      simpa only [one_smul] using invAddSmul_add_smul_apply hA one_pos (uinv w)
    have huz_eq : (u : H →L[ℝ] H) (z : H) + A ⟨(u : H →L[ℝ] H) (z : H), hzuA⟩ =
        (u : H →L[ℝ] H) x + A ⟨(u : H →L[ℝ] H) x, hx⟩ := by
      calc (u : H →L[ℝ] H) (z : H) + A ⟨(u : H →L[ℝ] H) (z : H), hzuA⟩
          = (u : H →L[ℝ] H) ((z : H) + A z) := by
              rw [ContinuousLinearMap.map_add, huAz]
        _ = (u : H →L[ℝ] H) (uinv w) := by rw [hz_eq]
        _ = w := hRight w
    have h1 : invAddSmul A 1 ((u : H →L[ℝ] H) (z : H) + A ⟨(u : H →L[ℝ] H) (z : H), hzuA⟩) =
        (u : H →L[ℝ] H) (z : H) := by
      simpa only [one_smul] using invAddSmul_apply_add_smul hA one_pos ⟨_, hzuA⟩
    have h2 : invAddSmul A 1 ((u : H →L[ℝ] H) x + A ⟨(u : H →L[ℝ] H) x, hx⟩) =
        (u : H →L[ℝ] H) x := by
      simpa only [one_smul] using invAddSmul_apply_add_smul hA one_pos ⟨_, hx⟩
    have hu_eq : (u : H →L[ℝ] H) (z : H) = (u : H →L[ℝ] H) x := by
      rw [← h1, huz_eq, h2]
    have hzx : (z : H) = x := by
      have := congrArg uinv hu_eq
      rwa [hLeft, hLeft] at this
    rw [← hzx]
    exact z.2
  · have hxMA : M (x : H) ∈ A.domain := (mem_pcomp_continuousLinearMap_domain A M (x : H)).mp x.2
    have hyMA_mem : M (y : H) ∈ A.domain := by
      rw [← hxy]
      exact hxMA
    have h := hMA.2 (x := y)
      (y := ⟨(y : H), (mem_pcomp_continuousLinearMap_domain A M (y : H)).mpr hyMA_mem⟩) rfl
    rw [continuousLinearMap_pcomp_apply, pcomp_continuousLinearMap_apply] at h
    rw [pcomp_continuousLinearMap_apply, continuousLinearMap_pcomp_apply, h]
    exact congrArg A (Subtype.ext (congrArg M hxy))

/-- **Continuous functional calculus intertwining.** If `A` is m-accretive, `M : H →L[ℝ] H` is
self-adjoint with `M A ⊆ A M`, and `f : ℝ → ℝ` is continuous on `spectrum ℝ M`, then
`f(M) A ⊆ A f(M)`. -/
theorem cfc_pcomp_le_of_pcomp_le {A : H →ₗ.[ℝ] H} (hA : IsMAccretive A) {M : H →L[ℝ] H}
    (hM : IsSelfAdjoint M)
    (hMA : pcomp ((M : H →ₗ[ℝ] H).toPMap ⊤) A ≤ pcomp A ((M : H →ₗ[ℝ] H).toPMap ⊤))
    (f : ℝ → ℝ) (hf : ContinuousOn f (_root_.spectrum ℝ M) := by cfc_cont_tac) :
    pcomp (((cfc f M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) A ≤
      pcomp A (((cfc f M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) := by
  have hcomm1 : invAddSmul A 1 ∘L M = M ∘L invAddSmul A 1 :=
    invAddSmul_commute_of_pcomp_le hA M hMA one_pos
  have hcomm_star : invAddSmul A 1 ∘L star M = star M ∘L invAddSmul A 1 := by
    simpa only [hM.star_eq] using hcomm1
  have hcomm_cfc := ContinuousLinearMap.comp_cfc_eq_cfc_comp (invAddSmul A 1)
    hcomm1 hcomm_star f hf hf hM hM
  exact pcomp_le_of_invAddSmul_one_commute hA (cfc f M) hcomm_cfc

/-- If `A` is m-accretive and `0 ≤ M` satisfies `M A ⊆ A M`, then `CFC.sqrt M ∘ A ⊆ A ∘ CFC.sqrt M`.
-/
theorem cfcSqrt_pcomp_le_of_pcomp_le {A : H →ₗ.[ℝ] H} (hA : IsMAccretive A) {M : H →L[ℝ] H}
    (hM : 0 ≤ M)
    (hMA : pcomp ((M : H →ₗ[ℝ] H).toPMap ⊤) A ≤ pcomp A ((M : H →ₗ[ℝ] H).toPMap ⊤)) :
    pcomp (((CFC.sqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) A ≤
      pcomp A (((CFC.sqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) := by
  have hMsa : IsSelfAdjoint M := (ContinuousLinearMap.nonneg_iff_isPositive.mp hM).isSelfAdjoint
  rw [CFC.sqrt_eq_real_sqrt M hM, cfcₙ_eq_cfc]
  exact cfc_pcomp_le_of_pcomp_le hA hMsa hMA Real.sqrt Real.continuous_sqrt.continuousOn

/-- If `A` is m-accretive and `M` is strictly positive (`IsStrictlyPositive M`) with `M A ⊆ A M`,
then `CFC.sqrt M ∘ A = A ∘ CFC.sqrt M`. -/
theorem cfcSqrt_pcomp_eq_of_pcomp_le {A : H →ₗ.[ℝ] H} (hA : IsMAccretive A) {M : H →L[ℝ] H}
    (hM : IsStrictlyPositive M)
    (hMA : pcomp ((M : H →ₗ[ℝ] H).toPMap ⊤) A ≤ pcomp A ((M : H →ₗ[ℝ] H).toPMap ⊤)) :
    pcomp (((CFC.sqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) A =
      pcomp A (((CFC.sqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) :=
  pcomp_eq_of_isMAccretive_of_isUnit hA (ContinuousLinearMap.isUnit_cfcSqrt hM)
    (cfcSqrt_pcomp_le_of_pcomp_le hA hM.nonneg hMA)

/-- If `A` is m-accretive and `M` is strictly positive (`IsStrictlyPositive M`) with `M A ⊆ A M`,
then `invSqrt M ∘ A = A ∘ invSqrt M`. -/
theorem invSqrt_pcomp_eq_of_pcomp_le {A : H →ₗ.[ℝ] H} (hA : IsMAccretive A) {M : H →L[ℝ] H}
    (hM : IsStrictlyPositive M)
    (hMA : pcomp ((M : H →ₗ[ℝ] H).toPMap ⊤) A ≤ pcomp A ((M : H →ₗ[ℝ] H).toPMap ⊤)) :
    pcomp (((ContinuousLinearMap.invSqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) A =
      pcomp A (((ContinuousLinearMap.invSqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) := by
  have hMsa : IsSelfAdjoint M := hM.nonneg.isSelfAdjoint
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (_root_.spectrum ℝ M) := by
    refine Real.continuous_sqrt.continuousOn.inv₀ fun t ht ↦ ?_
    have htp := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos M hMsa).mp hM t ht
    exact (Real.sqrt_pos.mpr htp).ne'
  have hle : pcomp (((ContinuousLinearMap.invSqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) A ≤
      pcomp A (((ContinuousLinearMap.invSqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) := by
    rw [ContinuousLinearMap.invSqrt_def]
    exact cfc_pcomp_le_of_pcomp_le hA hMsa hMA (fun t : ℝ ↦ (Real.sqrt t)⁻¹) hcont
  exact pcomp_eq_of_isMAccretive_of_isUnit hA (ContinuousLinearMap.isUnit_invSqrt hM) hle

end Commutant

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `4 • 1` commutes with `rot2PMap`,
yielding `CFC.sqrt (4 • 1) ∘ rot2PMap = rot2PMap ∘ CFC.sqrt (4 • 1)` and exact square-root
intertwining on a non-zero operator. -/
example :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (A : H →ₗ.[ℝ] H) (M : H →L[ℝ] H),
      IsMAccretive A ∧ IsStrictlyPositive M ∧
        (pcomp ((M : H →ₗ[ℝ] H).toPMap ⊤) A ≤ pcomp A ((M : H →ₗ[ℝ] H).toPMap ⊤)) ∧
        pcomp (((CFC.sqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) A =
          pcomp A (((CFC.sqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) ∧
        pcomp (((ContinuousLinearMap.invSqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) A =
          pcomp A (((ContinuousLinearMap.invSqrt M : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let M : E →L[ℝ] E := (4 : ℝ) • ContinuousLinearMap.id ℝ E
  have hMsa : IsSelfAdjoint M := by
    dsimp only [M]
    change IsSelfAdjoint ((4 : ℝ) • (1 : E →L[ℝ] E))
    rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
  have hMsp : IsStrictlyPositive M := by
    refine ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn
      hMsa (by norm_num : (0 : ℝ) < 4) ?_
    rw [ContinuousLinearMap.lowerFormBoundOn_iff]
    intro x _
    dsimp only [M]
    rw [RCLike.re_to_real, _root_.smul_apply, ContinuousLinearMap.coe_id', id_eq,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hMA : pcomp ((M : E →ₗ[ℝ] E).toPMap ⊤) rot2PMap ≤
      pcomp rot2PMap ((M : E →ₗ[ℝ] E).toPMap ⊤) := by
    refine ⟨fun x _ ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [mem_pcomp_continuousLinearMap_domain]
      exact Submodule.mem_top
    · rw [continuousLinearMap_pcomp_apply, pcomp_continuousLinearMap_apply]
      have hxdom : (x : E) ∈ rot2PMap.domain := Submodule.mem_top
      change (4 : ℝ) • rot2PMap ⟨(x : E), hxdom⟩ = rot2PMap ⟨(4 : ℝ) • (y : E), Submodule.mem_top⟩
      have hsub : (⟨(4 : ℝ) • (y : E), Submodule.mem_top⟩ : rot2PMap.domain) =
          (4 : ℝ) • (⟨(x : E), hxdom⟩ : rot2PMap.domain) :=
        Subtype.ext (congrArg (fun z : E ↦ (4 : ℝ) • z) hxy.symm)
      rw [hsub, rot2PMap.map_smul]
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, rot2PMap, M,
    isMAccretive_rot2PMap, hMsp, hMA,
    cfcSqrt_pcomp_eq_of_pcomp_le isMAccretive_rot2PMap hMsp hMA,
    invSqrt_pcomp_eq_of_pcomp_le isMAccretive_rot2PMap hMsp hMA⟩

end Witnesses

end PaperLib.LinearPMap

end
