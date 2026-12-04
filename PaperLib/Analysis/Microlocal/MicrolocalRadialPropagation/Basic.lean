/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MicrolocalRadialPropagation.Defs
public import PaperLib.Analysis.MicrolocalRadialPropagation.FredholmResolvent

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bicharacteristic Reachability, Vasy Radial Estimates, and Principal-Type Propagation

This module defines backward bicharacteristic reachability (`ReachesBackwardAlong`) together with
abstract `Prop` interface typeclasses packaging Vasy's radial source/sink estimates and
real-principal-type propagation on `MelroseBCalculus` and `SemiclassicalBCalculus`:

- `PaperLib.Microlocal.ReachesBackwardAlong`: backward bicharacteristic reachability along a flow
  `Φ : ℝ → Phase → Phase`, with monotonicity, union decomposition, group-flow transitivity, and
  concrete flow examples on `ℝ`.
- `PaperLib.Microlocal.HasVasyBdryRadialEstimate`,
  `PaperLib.Microlocal.HasSemiclassicalRadialEstimate`: `Prop` interfaces axiomatizing boundary
  and semiclassical radial source/sink estimates (across `radialThreshold σ = 1 / 2 + σ.im` in the
  boundary case, and threshold `τ` in the semiclassical case), together with factorization-transfer
  and variable-order discharge lemmas.
- `PaperLib.Microlocal.HasPrincipalTypeBPropagation`,
  `PaperLib.Microlocal.HasSemiclassicalPrincipalTypePropagation`: `Prop` interfaces axiomatizing
  real-principal-type propagation, two-step chaining (`disjoint_of_two_step`), and consistency and
  non-tautology witnesses on a diagonal sequence model.

Note that the four `Has*` typeclasses package the microlocal radial and propagation estimates as
hypotheses rather than deriving them from a concrete pseudodifferential operator calculus; the
sequence-model witnesses verify only logical satisfiability and non-triviality of these interfaces.

## Main definitions

- `PaperLib.Microlocal.ReachesBackwardAlong`: backward bicharacteristic reachability relation.
- `PaperLib.Microlocal.HasVasyBdryRadialEstimate`: interface for boundary radial source and sink
  estimates on `MelroseBCalculus`.
- `PaperLib.Microlocal.HasSemiclassicalRadialEstimate`: interface for semiclassical radial source
  and sink estimates on `SemiclassicalBCalculus`.
- `PaperLib.Microlocal.HasPrincipalTypeBPropagation`: interface for real-principal-type
  $\mathrm{b}$-wavefront propagation on `MelroseBCalculus`.
- `PaperLib.Microlocal.HasSemiclassicalPrincipalTypePropagation`: interface for semiclassical
  principal-type propagation on `SemiclassicalBCalculus`.

## Main results

- `PaperLib.Microlocal.ReachesBackwardAlong.trans_of_flow_add`,
  `PaperLib.Microlocal.reachesBackwardAlong_exp_contraction`,
  `PaperLib.Microlocal.reachesBackwardAlong_translation`: group-flow transitivity and smooth flow
  realizations of backward reachability.
- `PaperLib.Microlocal.HasVasyBdryRadialEstimate.firstOrder_source_bound`,
  `PaperLib.Microlocal.HasVasyBdryRadialEstimate.firstOrder_sink_bound`,
  `PaperLib.Microlocal.HasVasyBdryRadialEstimate.source_bound_of_memBSobolev`: factorization
  transfer and variable-order discharge from `HasVasyBdryRadialEstimate`.
- `PaperLib.Microlocal.HasSemiclassicalRadialEstimate.source_bound_of_memBSobolev`:
  variable-order discharge from `HasSemiclassicalRadialEstimate`.
- `PaperLib.Microlocal.HasPrincipalTypeBPropagation.disjoint_of_two_step`: two-step
  bicharacteristic wavefront chaining without a group law.
- `PaperLib.Microlocal.exists_nontrivial_hasVasyBdryRadialEstimate`,
  `PaperLib.Microlocal.exists_not_hasVasyBdryRadialEstimate`,
  `PaperLib.Microlocal.exists_nontrivial_hasSemiclassicalRadialEstimate`,
  `PaperLib.Microlocal.exists_not_hasSemiclassicalRadialEstimate`,
  `PaperLib.Microlocal.exists_nontrivial_hasPrincipalTypeBPropagation`,
  `PaperLib.Microlocal.exists_not_hasPrincipalTypeBPropagation`,
  `PaperLib.Microlocal.exists_nontrivial_hasSemiclassicalPrincipalTypePropagation`,
  `PaperLib.Microlocal.exists_not_hasSemiclassicalPrincipalTypePropagation`: satisfiability and
  non-tautology witnesses on a diagonal sequence model.

## References

- A. Vasy, *Microlocal analysis of asymptotically hyperbolic and Kerr-de Sitter spaces (with an
  appendix by Semyon Dyatlov)*, Invent. Math. **194** (2013), 381-513,
  doi:10.1007/s00222-012-0446-8.
- A. Vasy, *Propagation of singularities for the wave equation on manifolds with corners*,
  Ann. of Math. **168** (2008), 749-812, doi:10.4007/annals.2008.168.749.
- R. Melrose and J. Wunsch, *Propagation of singularities for the wave equation on conic
  manifolds*, Invent. Math. **156** (2004), 235-299, doi:10.1007/s00222-003-0339-y.
- M. Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics, vol. 138, AMS (2012),
  doi:10.1090/gsm/138.

## Tags

b-calculus, semiclassical calculus, radial estimate, bicharacteristic flow, principal type
-/

public section

open _root_.Microlocal (MelroseBCalculus SemiclassicalBCalculus)
open PaperLib.Microlocal (radialThreshold)

namespace PaperLib.Microlocal

section BicharacteristicReachability

variable {Phase : Type*}

/-- Backward bicharacteristic reachability along a flow `Φ : ℝ → Phase → Phase`: every
`q ∈ W` reaches `U` at some backward time `-t ≤ 0` while remaining inside `E` on `[0, t]`. -/
@[expose] def ReachesBackwardAlong (Φ : ℝ → Phase → Phase) (W U E : Set Phase) : Prop :=
  ∀ q ∈ W, ∃ t : ℝ, 0 ≤ t ∧ Φ (-t) q ∈ U ∧
    ∀ τ ∈ Set.Icc (0 : ℝ) t, Φ (-τ) q ∈ E

/-- Unfolding characterization of `ReachesBackwardAlong`. -/
lemma reachesBackwardAlong_iff (Φ : ℝ → Phase → Phase) (W U E : Set Phase) :
    ReachesBackwardAlong Φ W U E ↔
      ∀ q ∈ W, ∃ t : ℝ, 0 ≤ t ∧ Φ (-t) q ∈ U ∧
        ∀ τ ∈ Set.Icc (0 : ℝ) t, Φ (-τ) q ∈ E :=
  Iff.rfl

/-- The empty set trivially reaches any target set along any flow. -/
@[simp] theorem reachesBackwardAlong_empty_left (Φ : ℝ → Phase → Phase) (U E : Set Phase) :
    ReachesBackwardAlong Φ ∅ U E := fun _ hq ↦ False.elim (Set.notMem_empty _ hq)

/-- Zero-time reflexivity of `ReachesBackwardAlong` when `Φ 0` fixes `W` and `W ⊆ U ∩ E`. -/
theorem reachesBackwardAlong_self {Φ : ℝ → Phase → Phase} {W U E : Set Phase}
    (h0 : ∀ q ∈ W, Φ 0 q = q) (hWU : W ⊆ U) (hWE : W ⊆ E) :
    ReachesBackwardAlong Φ W U E := fun q hq ↦
  ⟨0, le_rfl, by rw [neg_zero, h0 q hq]; exact hWU hq, fun τ hτ ↦ by
    obtain rfl : τ = 0 := le_antisymm hτ.2 hτ.1
    rw [neg_zero, h0 q hq]; exact hWE hq⟩

/-- Covariance in `(U, E)` and contravariance in `W` for `ReachesBackwardAlong`. -/
theorem ReachesBackwardAlong.mono {Φ : ℝ → Phase → Phase} {W W' U U' E E' : Set Phase}
    (hW : W' ⊆ W) (hU : U ⊆ U') (hE : E ⊆ E') (h : ReachesBackwardAlong Φ W U E) :
    ReachesBackwardAlong Φ W' U' E' := fun q hq ↦ by
  rcases h q (hW hq) with ⟨t, ht0, htU, hseg⟩
  exact ⟨t, ht0, hU htU, fun τ hτ ↦ hE (hseg τ hτ)⟩

/-- Union decomposition in the source locus of `ReachesBackwardAlong`. -/
@[simp]
theorem ReachesBackwardAlong.union_left (Φ : ℝ → Phase → Phase) (W₁ W₂ U E : Set Phase) :
    ReachesBackwardAlong Φ (W₁ ∪ W₂) U E ↔
      ReachesBackwardAlong Φ W₁ U E ∧ ReachesBackwardAlong Φ W₂ U E :=
  ⟨fun h ↦ ⟨h.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl,
      h.mono Set.subset_union_right Set.Subset.rfl Set.Subset.rfl⟩,
    fun ⟨h₁, h₂⟩ _ hq ↦ hq.elim (h₁ _) (h₂ _)⟩

/-- **One-Parameter Group Flow Transitivity of Backward Reachability.**
If `Φ` satisfies `Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q)`, and `W` reaches `V` within `E₁`
while `V` reaches `U` within `E₂`, then `W` reaches `U` within `E₁ ∪ E₂`. -/
theorem ReachesBackwardAlong.trans_of_flow_add {Φ : ℝ → Phase → Phase}
    (hflow : ∀ (t₁ t₂ : ℝ) (q : Phase), Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q))
    {W V U E₁ E₂ : Set Phase} (hWV : ReachesBackwardAlong Φ W V E₁)
    (hVU : ReachesBackwardAlong Φ V U E₂) :
    ReachesBackwardAlong Φ W U (E₁ ∪ E₂) := fun q hq ↦ by
  rcases hWV q hq with ⟨t₁, ht₁, hq₁, hseg₁⟩
  rcases hVU (Φ (-t₁) q) hq₁ with ⟨t₂, ht₂, hq₂, hseg₂⟩
  refine ⟨t₁ + t₂, add_nonneg ht₁ ht₂, ?_, fun τ hτ ↦ ?_⟩
  · rw [show -(t₁ + t₂) = -t₂ + -t₁ by ring, hflow]; exact hq₂
  · by_cases hle : τ ≤ t₁
    · exact Or.inl (hseg₁ τ ⟨hτ.1, hle⟩)
    · push Not at hle
      rw [show -τ = -(τ - t₁) + -t₁ by ring, hflow]
      exact Or.inr (hseg₂ (τ - t₁) ⟨by linarith, by linarith [hτ.2]⟩)

/-- Smooth exponential contraction flow witness `Φ t x = Real.exp t * x` on `ℝ`: satisfies the
exact group law and carries `[1, 2]` backward into `(-1 / 2, 1 / 2)` inside `(-1 / 2, 2]`. -/
theorem reachesBackwardAlong_exp_contraction :
    (∀ t₁ t₂ x : ℝ, Real.exp (t₁ + t₂) * x = Real.exp t₁ * (Real.exp t₂ * x)) ∧
    Disjoint (Set.Icc (1 : ℝ) 2) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
    ReachesBackwardAlong (fun t x : ℝ ↦ Real.exp t * x)
      (Set.Icc 1 2) (Set.Ioo (-1 / 2) (1 / 2)) (Set.Ioc (-1 / 2) 2) := by
  refine ⟨fun t₁ t₂ x ↦ by rw [Real.exp_add, mul_assoc],
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by linarith [hx₁.1, hx₂.2], fun x hx ↦ ?_⟩
  refine ⟨Real.log 8, Real.log_nonneg (by norm_num), ?_, fun τ hτ ↦ ?_⟩
  · dsimp only
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · dsimp only
    have hexp_pos : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
    have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
    exact ⟨by nlinarith [hx.1],
      (mul_le_mul_of_nonneg_right hexp_le (by linarith [hx.1])).trans (by linarith [hx.2])⟩

/-- Smooth unit-speed translation flow witness `Φ t x = x + t` on `ℝ`: satisfies the exact group
law and carries `[2, 3]` backward into `[0, 1]` inside `[0, 3]`. -/
theorem reachesBackwardAlong_translation :
    (∀ t₁ t₂ x : ℝ, x + (t₁ + t₂) = (x + t₂) + t₁) ∧
    Disjoint (Set.Icc (2 : ℝ) 3) (Set.Icc (0 : ℝ) 1) ∧
    ReachesBackwardAlong (fun t x : ℝ ↦ x + t) (Set.Icc 2 3) (Set.Icc 0 1) (Set.Icc 0 3) :=
  ⟨fun _ _ _ ↦ by ring,
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.1, hx₂.2],
    fun _ hx ↦ ⟨2, by norm_num, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun _ hτ ↦ ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.1]⟩⟩⟩

/-- Nontrivial existential witness for `ReachesBackwardAlong` on a non-empty subset disjoint from
its target. -/
theorem exists_nontrivial_reachesBackwardAlong :
    ∃ (Phase : Type) (_ : Nontrivial Phase) (Φ : ℝ → Phase → Phase) (W U E : Set Phase),
      W.Nonempty ∧ Disjoint W U ∧ ReachesBackwardAlong Φ W U E :=
  ⟨ℝ, inferInstance, fun t x ↦ x + t, Set.Icc 2 3, Set.Icc 0 1, Set.Icc 0 3,
    ⟨2, by norm_num⟩,
    reachesBackwardAlong_translation.2.1, reachesBackwardAlong_translation.2.2⟩

/-- Non-tautology witness: under unit translation `Φ t x = x + t`, `[0, 1]` never reaches `[2, 3]`
along backward times `-t ≤ 0`. -/
theorem exists_not_reachesBackwardAlong :
    ∃ (Φ : ℝ → ℝ → ℝ) (W U E : Set ℝ),
      W.Nonempty ∧ U.Nonempty ∧ ¬ ReachesBackwardAlong Φ W U E := by
  refine ⟨fun t x ↦ x + t, Set.Icc 0 1, Set.Icc 2 3, Set.univ,
    ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, fun hreach ↦ ?_⟩
  rcases hreach 0 (by norm_num) with ⟨t, ht0, htU, _⟩
  linarith [htU.1]

end BicharacteristicReachability

/-- `Prop` interface packaging Vasy's boundary radial source and sink estimates on a
`MelroseBCalculus` (at weight `0` with threshold `radialThreshold σ`): above threshold
(`radialThreshold σ < m ≤ s₀`) at `sourceSet` when backward bicharacteristics from `WF_b'(B)`
enter every open neighborhood of `sourceSet` within `ell_{b,0}(G)` (conditional on
`A u ∈ H_b^{m, 0}`), and below threshold (`s₀ < radialThreshold σ`) at `sinkSet` when backward
bicharacteristics from `WF_b'(B) \ sinkSet` enter `ell_{b,0}(A)` within `ell_{b,0}(G)`. -/
class HasVasyBdryRadialEstimate {X Phase Dist BdryDist : Type*} [TopologicalSpace Phase]
    [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) (sourceSet sinkSet : Set Phase)
    (Φ : ℝ → Phase → Phase) (P : ℂ → (Dist →ₗ[ℂ] Dist)) : Prop where
  /-- Above-threshold radial source estimate at `sourceSet`. -/
  source_bound :
    ∀ (σ : ℂ) (N m s₀ : ℝ), radialThreshold σ < m → m ≤ s₀ →
      ∀ ⦃A B G : Dist →ₗ[ℂ] Dist⦄,
        A ∈ M.psiBOp 0 → B ∈ M.psiBOp 0 → G ∈ M.psiBOp 0 →
        sourceSet ⊆ M.ellipticSet 0 A → sourceSet ⊆ M.ellipticSet 0 G →
        (∀ U : Set Phase, IsOpen U → sourceSet ⊆ U →
          ReachesBackwardAlong Φ (M.operatorMicrosupport B) U (M.ellipticSet 0 G)) →
        ∃ C : ℝ, 0 < C ∧ ∀ u : Dist, M.MemConstBSobolev m 0 (A u) →
          M.constBSobolevNorm s₀ 0 (B u) ≤
            C * (M.constBSobolevNorm (s₀ - 1) 0 (G (P σ u)) + M.constBSobolevNorm (-N) 0 u)
  /-- Below-threshold radial sink estimate at `sinkSet`. -/
  sink_bound :
    ∀ (σ : ℂ) (N s₀ : ℝ), s₀ < radialThreshold σ →
      ∀ ⦃A B G : Dist →ₗ[ℂ] Dist⦄,
        A ∈ M.psiBOp 0 → B ∈ M.psiBOp 0 → G ∈ M.psiBOp 0 →
        sinkSet ⊆ M.ellipticSet 0 B → sinkSet ⊆ M.ellipticSet 0 G →
        ReachesBackwardAlong Φ (M.operatorMicrosupport B \ sinkSet) (M.ellipticSet 0 A)
          (M.ellipticSet 0 G) →
        ∃ C : ℝ, 0 < C ∧ ∀ u : Dist,
          M.constBSobolevNorm s₀ 0 (B u) ≤
            C * (M.constBSobolevNorm (s₀ - 1) 0 (G (P σ u)) +
              M.constBSobolevNorm s₀ 0 (A u) + M.constBSobolevNorm (-N) 0 u)

/-- Unfolding characterization of `HasVasyBdryRadialEstimate`. -/
theorem hasVasyBdryRadialEstimate_iff {X Phase Dist BdryDist : Type*}
    [TopologicalSpace Phase] [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist]
    [Module ℂ BdryDist] (M : MelroseBCalculus X Phase Dist BdryDist)
    (sourceSet sinkSet : Set Phase) (Φ : ℝ → Phase → Phase)
    (P : ℂ → (Dist →ₗ[ℂ] Dist)) :
    HasVasyBdryRadialEstimate M sourceSet sinkSet Φ P ↔
      (∀ (σ : ℂ) (N m s₀ : ℝ), radialThreshold σ < m → m ≤ s₀ →
        ∀ ⦃A B G : Dist →ₗ[ℂ] Dist⦄,
          A ∈ M.psiBOp 0 → B ∈ M.psiBOp 0 → G ∈ M.psiBOp 0 →
          sourceSet ⊆ M.ellipticSet 0 A → sourceSet ⊆ M.ellipticSet 0 G →
          (∀ U : Set Phase, IsOpen U → sourceSet ⊆ U →
            ReachesBackwardAlong Φ (M.operatorMicrosupport B) U (M.ellipticSet 0 G)) →
          ∃ C : ℝ, 0 < C ∧ ∀ u : Dist, M.MemConstBSobolev m 0 (A u) →
            M.constBSobolevNorm s₀ 0 (B u) ≤
              C * (M.constBSobolevNorm (s₀ - 1) 0 (G (P σ u)) +
                M.constBSobolevNorm (-N) 0 u)) ∧
      (∀ (σ : ℂ) (N s₀ : ℝ), s₀ < radialThreshold σ →
        ∀ ⦃A B G : Dist →ₗ[ℂ] Dist⦄,
          A ∈ M.psiBOp 0 → B ∈ M.psiBOp 0 → G ∈ M.psiBOp 0 →
          sinkSet ⊆ M.ellipticSet 0 B → sinkSet ⊆ M.ellipticSet 0 G →
          ReachesBackwardAlong Φ (M.operatorMicrosupport B \ sinkSet) (M.ellipticSet 0 A)
            (M.ellipticSet 0 G) →
          ∃ C : ℝ, 0 < C ∧ ∀ u : Dist,
            M.constBSobolevNorm s₀ 0 (B u) ≤
              C * (M.constBSobolevNorm (s₀ - 1) 0 (G (P σ u)) +
                M.constBSobolevNorm s₀ 0 (A u) + M.constBSobolevNorm (-N) 0 u)) :=
  ⟨fun h ↦ ⟨h.source_bound, h.sink_bound⟩, fun ⟨hs, hk⟩ ↦ ⟨hs, hk⟩⟩

namespace HasVasyBdryRadialEstimate

variable {X Phase Dist BdryDist : Type*} [TopologicalSpace Phase] [AddCommGroup Dist]
  [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
  {M : MelroseBCalculus X Phase Dist BdryDist} {sourceSet sinkSet : Set Phase}
  {Φ : ℝ → Phase → Phase} {P : ℂ → (Dist →ₗ[ℂ] Dist)}

/-- First-order factorization transfer at the radial source. -/
theorem firstOrder_source_bound (hP : HasVasyBdryRadialEstimate M sourceSet sinkSet Φ P)
    {L : ℂ → (Dist →ₗ[ℂ] Dist)} {σ : ℂ} {N m s₀ : ℝ}
    (hm : radialThreshold σ < m) (hs₀ : m ≤ s₀) {A B G Gtilde : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.psiBOp 0) (hB : B ∈ M.psiBOp 0) (hG : G ∈ M.psiBOp 0)
    (hAs : sourceSet ⊆ M.ellipticSet 0 A) (hGs : sourceSet ⊆ M.ellipticSet 0 G)
    (htend : ∀ U : Set Phase, IsOpen U → sourceSet ⊆ U →
      ReachesBackwardAlong Φ (M.operatorMicrosupport B) U (M.ellipticSet 0 G))
    {K : ℝ} (hK : 0 < K)
    (hfac : ∀ u : Dist, M.constBSobolevNorm (s₀ - 1) 0 (G (P σ u)) ≤
      K * M.constBSobolevNorm s₀ 0 (Gtilde (L σ u)) + K * M.constBSobolevNorm (-N) 0 u) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ u : Dist, M.MemConstBSobolev m 0 (A u) →
      M.constBSobolevNorm s₀ 0 (B u) ≤
        C' * (M.constBSobolevNorm s₀ 0 (Gtilde (L σ u)) + M.constBSobolevNorm (-N) 0 u) := by
  rcases hP.source_bound σ N m s₀ hm hs₀ hA hB hG hAs hGs htend with ⟨C, hC, hrad⟩
  refine ⟨C * (K + 1), mul_pos hC (by linarith), fun u hAu ↦ ?_⟩
  have hGl_nn : 0 ≤ C * M.constBSobolevNorm s₀ 0 (Gtilde (L σ u)) :=
    mul_nonneg hC.le (apply_nonneg _ _)
  linarith [hrad u hAu, mul_le_mul_of_nonneg_left (hfac u) hC.le]

/-- First-order factorization transfer at the radial sink. -/
theorem firstOrder_sink_bound (hP : HasVasyBdryRadialEstimate M sourceSet sinkSet Φ P)
    {L : ℂ → (Dist →ₗ[ℂ] Dist)} {σ : ℂ} {N s₀ : ℝ}
    (hs₀ : s₀ < radialThreshold σ) {A B G Gtilde : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.psiBOp 0) (hB : B ∈ M.psiBOp 0) (hG : G ∈ M.psiBOp 0)
    (hBs : sinkSet ⊆ M.ellipticSet 0 B) (hGs : sinkSet ⊆ M.ellipticSet 0 G)
    (hreach : ReachesBackwardAlong Φ (M.operatorMicrosupport B \ sinkSet)
      (M.ellipticSet 0 A) (M.ellipticSet 0 G))
    {K : ℝ} (hK : 0 < K)
    (hfac : ∀ u : Dist, M.constBSobolevNorm (s₀ - 1) 0 (G (P σ u)) ≤
      K * M.constBSobolevNorm s₀ 0 (Gtilde (L σ u)) + K * M.constBSobolevNorm (-N) 0 u) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ u : Dist,
      M.constBSobolevNorm s₀ 0 (B u) ≤
        C' * (M.constBSobolevNorm s₀ 0 (Gtilde (L σ u)) +
          M.constBSobolevNorm s₀ 0 (A u) + M.constBSobolevNorm (-N) 0 u) := by
  rcases hP.sink_bound σ N s₀ hs₀ hA hB hG hBs hGs hreach with ⟨C, hC, hrad⟩
  refine ⟨C * (K + 1), mul_pos hC (by linarith), fun u ↦ ?_⟩
  have hGl_nn : 0 ≤ C * M.constBSobolevNorm s₀ 0 (Gtilde (L σ u)) :=
    mul_nonneg hC.le (apply_nonneg _ _)
  have hAu_nn : 0 ≤ C * K * M.constBSobolevNorm s₀ 0 (A u) :=
    mul_nonneg (mul_nonneg hC.le hK.le) (apply_nonneg _ _)
  linarith [hrad u, mul_le_mul_of_nonneg_left (hfac u) hC.le]

/-- Variable-order discharge of the boundary radial source threshold condition via
`M.memConstBSobolev_op_of_memBSobolev`. -/
theorem source_bound_of_memBSobolev (hP : HasVasyBdryRadialEstimate M sourceSet sinkSet Φ P)
    (σ : ℂ) (N m s₀ : ℝ) (hm : radialThreshold σ < m) (hs₀ : m ≤ s₀)
    {s : Phase → ℝ} {A B G : Dist →ₗ[ℂ] Dist}
    (hA : A ∈ M.psiBOp 0) (hB : B ∈ M.psiBOp 0) (hG : G ∈ M.psiBOp 0)
    (hAs : sourceSet ⊆ M.ellipticSet 0 A) (hGs : sourceSet ⊆ M.ellipticSet 0 G)
    (hms : ∀ q ∈ M.operatorMicrosupport A, m ≤ s q)
    (htend : ∀ U : Set Phase, IsOpen U → sourceSet ⊆ U →
      ReachesBackwardAlong Φ (M.operatorMicrosupport B) U (M.ellipticSet 0 G)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Dist, M.MemBSobolev s 0 u →
      M.constBSobolevNorm s₀ 0 (B u) ≤
        C * (M.constBSobolevNorm (s₀ - 1) 0 (G (P σ u)) + M.constBSobolevNorm (-N) 0 u) := by
  rcases hP.source_bound σ N m s₀ hm hs₀ hA hB hG hAs hGs htend with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun u hu ↦ hbound u (M.memConstBSobolev_op_of_memBSobolev hA hms hu)⟩

end HasVasyBdryRadialEstimate

/-- `Prop` interface packaging Vasy's semiclassical radial source and sink estimates on a
`SemiclassicalBCalculus` at variable order `s` and threshold `τ`, with `(C / h)` loss on
`G h (L h u)` and `O(h)` remainder, using open-neighborhood backward trapping at `sourceSet` and
`ellipticSet 0 A` incoming control at `sinkSet`. -/
class HasSemiclassicalRadialEstimate {X Phase Dist : Type*} [TopologicalSpace Phase]
    [AddCommGroup Dist] [Module ℂ Dist] (S : SemiclassicalBCalculus X Phase Dist)
    (sourceSet sinkSet : Set Phase) (Φ : ℝ → Phase → Phase)
    (L : ℝ → (Dist →ₗ[ℂ] Dist)) (s : Phase → ℝ) (τ : ℝ) : Prop where
  /-- Above-threshold semiclassical radial source estimate on `(0, S.hMax)`. -/
  source_bound :
    ∀ (N m : ℝ), τ < m → (∀ q ∈ sourceSet, m < s q) →
      ∀ ⦃A B G : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
        A ∈ S.psiBhOp 0 → B ∈ S.psiBhOp 0 → G ∈ S.psiBhOp 0 →
        sourceSet ⊆ S.ellipticSet 0 A → sourceSet ⊆ S.ellipticSet 0 G →
        (∀ U : Set Phase, IsOpen U → sourceSet ⊆ U →
          ReachesBackwardAlong Φ (S.operatorMicrosupport B) U (S.ellipticSet 0 G)) →
        ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
          S.MemConstBSobolev m (A h u) →
          S.graphNorm L h s (B h u) ≤
            (C / h) * S.bSobolevNorm h s (G h (L h u)) +
              C * h * S.bSobolevNorm h (fun _ ↦ -N) u
  /-- Below-threshold semiclassical radial sink estimate on `(0, S.hMax)`. -/
  sink_bound :
    ∀ (N : ℝ), (∀ q ∈ sinkSet, s q < τ) →
      ∀ ⦃A B G : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
        A ∈ S.psiBhOp 0 → B ∈ S.psiBhOp 0 → G ∈ S.psiBhOp 0 →
        sinkSet ⊆ S.ellipticSet 0 B → sinkSet ⊆ S.ellipticSet 0 G →
        ReachesBackwardAlong Φ (S.operatorMicrosupport B \ sinkSet) (S.ellipticSet 0 A)
          (S.ellipticSet 0 G) →
        ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
          S.graphNorm L h s (B h u) ≤
            (C / h) * S.bSobolevNorm h s (G h (L h u)) +
              C * S.graphNorm L h s (A h u) + C * h * S.bSobolevNorm h (fun _ ↦ -N) u

/-- Unfolding characterization of `HasSemiclassicalRadialEstimate`. -/
theorem hasSemiclassicalRadialEstimate_iff {X Phase Dist : Type*}
    [TopologicalSpace Phase] [AddCommGroup Dist] [Module ℂ Dist]
    (S : SemiclassicalBCalculus X Phase Dist) (sourceSet sinkSet : Set Phase)
    (Φ : ℝ → Phase → Phase) (L : ℝ → (Dist →ₗ[ℂ] Dist)) (s : Phase → ℝ) (τ : ℝ) :
    HasSemiclassicalRadialEstimate S sourceSet sinkSet Φ L s τ ↔
      (∀ (N m : ℝ), τ < m → (∀ q ∈ sourceSet, m < s q) →
        ∀ ⦃A B G : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
          A ∈ S.psiBhOp 0 → B ∈ S.psiBhOp 0 → G ∈ S.psiBhOp 0 →
          sourceSet ⊆ S.ellipticSet 0 A → sourceSet ⊆ S.ellipticSet 0 G →
          (∀ U : Set Phase, IsOpen U → sourceSet ⊆ U →
            ReachesBackwardAlong Φ (S.operatorMicrosupport B) U (S.ellipticSet 0 G)) →
          ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
            S.MemConstBSobolev m (A h u) →
            S.graphNorm L h s (B h u) ≤
              (C / h) * S.bSobolevNorm h s (G h (L h u)) +
                C * h * S.bSobolevNorm h (fun _ ↦ -N) u) ∧
      (∀ (N : ℝ), (∀ q ∈ sinkSet, s q < τ) →
        ∀ ⦃A B G : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
          A ∈ S.psiBhOp 0 → B ∈ S.psiBhOp 0 → G ∈ S.psiBhOp 0 →
          sinkSet ⊆ S.ellipticSet 0 B → sinkSet ⊆ S.ellipticSet 0 G →
          ReachesBackwardAlong Φ (S.operatorMicrosupport B \ sinkSet) (S.ellipticSet 0 A)
            (S.ellipticSet 0 G) →
          ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
            S.graphNorm L h s (B h u) ≤
              (C / h) * S.bSobolevNorm h s (G h (L h u)) +
                C * S.graphNorm L h s (A h u) + C * h * S.bSobolevNorm h (fun _ ↦ -N) u) :=
  ⟨fun h ↦ ⟨h.source_bound, h.sink_bound⟩, fun ⟨hs, hk⟩ ↦ ⟨hs, hk⟩⟩

/-- Variable-order discharge of the semiclassical radial source threshold condition via
`S.memConstBSobolev_op_of_memBSobolev`. -/
theorem HasSemiclassicalRadialEstimate.source_bound_of_memBSobolev {X Phase Dist : Type*}
    [TopologicalSpace Phase] [AddCommGroup Dist] [Module ℂ Dist]
    {S : SemiclassicalBCalculus X Phase Dist} {sourceSet sinkSet : Set Phase}
    {Φ : ℝ → Phase → Phase} {L : ℝ → (Dist →ₗ[ℂ] Dist)} {s : Phase → ℝ} {τ : ℝ}
    (hRad : HasSemiclassicalRadialEstimate S sourceSet sinkSet Φ L s τ)
    (N m : ℝ) (hm : τ < m) (hsrc : ∀ q ∈ sourceSet, m < s q)
    {A B G : ℝ → (Dist →ₗ[ℂ] Dist)}
    (hA : A ∈ S.psiBhOp 0) (hB : B ∈ S.psiBhOp 0) (hG : G ∈ S.psiBhOp 0)
    (hAs : sourceSet ⊆ S.ellipticSet 0 A) (hGs : sourceSet ⊆ S.ellipticSet 0 G)
    (hms : ∀ q ∈ S.operatorMicrosupport A, m ≤ s q)
    (htend : ∀ U : Set Phase, IsOpen U → sourceSet ⊆ U →
      ReachesBackwardAlong Φ (S.operatorMicrosupport B) U (S.ellipticSet 0 G)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist, S.MemBSobolev s u →
      S.graphNorm L h s (B h u) ≤
        (C / h) * S.bSobolevNorm h s (G h (L h u)) +
          C * h * S.bSobolevNorm h (fun _ ↦ -N) u := by
  rcases hRad.source_bound N m hm hsrc hA hB hG hAs hGs htend with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun h hh u hu ↦
    hbound h hh u (S.memConstBSobolev_op_of_memBSobolev hA hh hms hu)⟩

/-- `Prop` interface packaging Duistermaat–Hörmander / Vasy real-principal-type
$\mathrm{b}$-wavefront propagation: whenever `W` reaches `U` along the backward flow `Φ` within
`E`, absence of $\mathrm{b}$-wavefront of `L u` on `E` and of `u` on `U` implies absence of
$\mathrm{b}$-wavefront of `u` on `W`. -/
class HasPrincipalTypeBPropagation {X Phase Dist BdryDist : Type*} [AddCommGroup Dist]
    [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) (Φ : ℝ → Phase → Phase)
    (L : Dist →ₗ[ℂ] Dist) : Prop where
  /-- Wavefront propagation along backward bicharacteristics. -/
  disjoint_of_reachesBackwardAlong :
    ∀ ⦃W U E : Set Phase⦄, ReachesBackwardAlong Φ W U E →
      ∀ (m ℓ : ℝ) (u : Dist),
        Disjoint (M.constBWavefrontSet m ℓ (L u)) E →
        Disjoint (M.constBWavefrontSet m ℓ u) U →
        Disjoint (M.constBWavefrontSet m ℓ u) W

/-- Unfolding characterization of `HasPrincipalTypeBPropagation`. -/
theorem hasPrincipalTypeBPropagation_iff {X Phase Dist BdryDist : Type*}
    [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    (M : MelroseBCalculus X Phase Dist BdryDist) (Φ : ℝ → Phase → Phase)
    (L : Dist →ₗ[ℂ] Dist) :
    HasPrincipalTypeBPropagation M Φ L ↔
      ∀ ⦃W U E : Set Phase⦄, ReachesBackwardAlong Φ W U E →
        ∀ (m ℓ : ℝ) (u : Dist),
          Disjoint (M.constBWavefrontSet m ℓ (L u)) E →
          Disjoint (M.constBWavefrontSet m ℓ u) U →
          Disjoint (M.constBWavefrontSet m ℓ u) W :=
  ⟨fun h ↦ h.disjoint_of_reachesBackwardAlong, fun h ↦ ⟨h⟩⟩

/-- **Two-Step Bicharacteristic Wavefront Chaining.**
If `W` reaches `V` within `E₁` and `V` reaches `U` within `E₂`, then disjointness of
`WF_b^{m, ℓ}(L u)` from `E₁ ∪ E₂` and of `WF_b^{m, ℓ}(u)` from `U` propagates across `V`
to give `Disjoint (M.constBWavefrontSet m ℓ u) W` without requiring any group law on `Φ`. -/
theorem HasPrincipalTypeBPropagation.disjoint_of_two_step {X Phase Dist BdryDist : Type*}
    [AddCommGroup Dist] [Module ℂ Dist] [AddCommGroup BdryDist] [Module ℂ BdryDist]
    {M : MelroseBCalculus X Phase Dist BdryDist} {Φ : ℝ → Phase → Phase}
    {L : Dist →ₗ[ℂ] Dist} (hL : HasPrincipalTypeBPropagation M Φ L)
    {W V U E₁ E₂ : Set Phase}
    (hWV : ReachesBackwardAlong Φ W V E₁) (hVU : ReachesBackwardAlong Φ V U E₂)
    (m ℓ : ℝ) {u : Dist}
    (hLu : Disjoint (M.constBWavefrontSet m ℓ (L u)) (E₁ ∪ E₂))
    (huU : Disjoint (M.constBWavefrontSet m ℓ u) U) :
    Disjoint (M.constBWavefrontSet m ℓ u) W :=
  hL.disjoint_of_reachesBackwardAlong hWV m ℓ u (hLu.mono_right Set.subset_union_left)
    (hL.disjoint_of_reachesBackwardAlong hVU m ℓ u (hLu.mono_right Set.subset_union_right) huU)

/-- `Prop` interface packaging semiclassical real-principal-type propagation estimates at variable
order `s` on a `SemiclassicalBCalculus`. -/
class HasSemiclassicalPrincipalTypePropagation {X Phase Dist : Type*} [AddCommGroup Dist]
    [Module ℂ Dist] (S : SemiclassicalBCalculus X Phase Dist) (Φ : ℝ → Phase → Phase)
    (L : ℝ → (Dist →ₗ[ℂ] Dist)) (s : Phase → ℝ) : Prop where
  /-- Quantitative semiclassical principal-type estimate along backward bicharacteristics. -/
  bound_of_reachesBackwardAlong :
    ∀ (N : ℝ) ⦃A B G : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
      A ∈ S.psiBhOp 0 → B ∈ S.psiBhOp 0 → G ∈ S.psiBhOp 0 →
      ReachesBackwardAlong Φ (S.operatorMicrosupport B) (S.ellipticSet 0 A) (S.ellipticSet 0 G) →
      ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
        S.graphNorm L h s (B h u) ≤
          (C / h) * S.bSobolevNorm h s (G h (L h u)) +
            C * S.graphNorm L h s (A h u) + C * h * S.bSobolevNorm h (fun _ ↦ -N) u

/-- Unfolding characterization of `HasSemiclassicalPrincipalTypePropagation`. -/
theorem hasSemiclassicalPrincipalTypePropagation_iff {X Phase Dist : Type*}
    [AddCommGroup Dist] [Module ℂ Dist] (S : SemiclassicalBCalculus X Phase Dist)
    (Φ : ℝ → Phase → Phase) (L : ℝ → (Dist →ₗ[ℂ] Dist)) (s : Phase → ℝ) :
    HasSemiclassicalPrincipalTypePropagation S Φ L s ↔
      ∀ (N : ℝ) ⦃A B G : ℝ → (Dist →ₗ[ℂ] Dist)⦄,
        A ∈ S.psiBhOp 0 → B ∈ S.psiBhOp 0 → G ∈ S.psiBhOp 0 →
        ReachesBackwardAlong Φ (S.operatorMicrosupport B) (S.ellipticSet 0 A)
          (S.ellipticSet 0 G) →
        ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioo 0 S.hMax, ∀ u : Dist,
          S.graphNorm L h s (B h u) ≤
            (C / h) * S.bSobolevNorm h s (G h (L h u)) +
              C * S.graphNorm L h s (A h u) + C * h * S.bSobolevNorm h (fun _ ↦ -N) u :=
  ⟨fun h ↦ h.bound_of_reachesBackwardAlong, fun h ↦ ⟨h⟩⟩

section SequenceModelWitnesses

private noncomputable def seqDiagOp (φ : ℕ → ℂ) : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) where
  toFun u := u.sum fun n c ↦ Finsupp.single n (φ n * c)
  map_add' u v := by
    ext n
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.sum_apply]
    rw [Finsupp.sum_add_index' (by intro m; simp) (by intro m a b; simp [mul_add])]
  map_smul' a u := by
    ext n
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum_apply]
    rw [Finsupp.sum_smul_index' (by intro m; simp), Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Finsupp.single_apply]
    split_ifs <;> ring

private lemma seqDiagOp_apply (φ : ℕ → ℂ) (u : ℕ →₀ ℂ) (n : ℕ) :
    seqDiagOp φ u n = φ n * u n := by
  classical
  change (u.sum fun m c ↦ Finsupp.single m (φ m * c)) n = φ n * u n
  rw [Finsupp.sum_apply]
  simp only [Finsupp.sum, Finsupp.single_apply]
  by_cases hn : n ∈ u.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [hmn]
    · intro hnot; exact False.elim (hnot hn)
  · rw [Finsupp.notMem_support_iff.mp hn, mul_zero]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
      simp [hmn]

private lemma seqDiagOp_one : seqDiagOp (fun _ ↦ 1) = LinearMap.id := by
  ext u n; simp [seqDiagOp_apply]

private noncomputable def seqWeightOp : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  seqDiagOp (fun n ↦ ((1 + (n : ℝ) : ℝ) : ℂ))

private lemma seqWeightOp_ne_zero : seqWeightOp ≠ 0 := by
  intro h
  have h0 : seqWeightOp (Finsupp.single 0 1) 0 = 0 := by rw [h]; simp
  simp [seqWeightOp, seqDiagOp_apply] at h0

private noncomputable def twoRegimeOp (c₀ c₁ : ℂ) : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  seqDiagOp (fun n ↦ if Even n then c₀ else c₁)

private lemma twoRegimeOp_apply (c₀ c₁ : ℂ) (u : ℕ →₀ ℂ) (n : ℕ) :
    twoRegimeOp c₀ c₁ u n = (if Even n then c₀ else c₁) * u n :=
  seqDiagOp_apply _ u n

private def IsTwoRegimeDiag (A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) : Prop :=
  ∃ c₀ c₁ : ℂ, A = twoRegimeOp c₀ c₁

private lemma isTwoRegimeDiag_iff (A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) :
    IsTwoRegimeDiag A ↔
      A = twoRegimeOp (A (Finsupp.single 0 1) 0) (A (Finsupp.single 1 1) 1) := by
  constructor
  · rintro ⟨c₀, c₁, hA⟩
    have h0 : A (Finsupp.single 0 1) 0 = c₀ := by rw [hA, twoRegimeOp_apply]; simp
    have h1 : A (Finsupp.single 1 1) 1 = c₁ := by rw [hA, twoRegimeOp_apply]; simp
    rw [h0, h1, hA]
  · intro h
    exact ⟨A (Finsupp.single 0 1) 0, A (Finsupp.single 1 1) 1, h⟩

private lemma IsTwoRegimeDiag.apply_eq {A : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)} (hA : IsTwoRegimeDiag A)
    (u : ℕ →₀ ℂ) (n : ℕ) :
    A u n = (if Even n then A (Finsupp.single 0 1) 0 else A (Finsupp.single 1 1) 1) * u n := by
  have h := (isTwoRegimeDiag_iff A).mp hA
  conv_lhs => rw [h, twoRegimeOp_apply]

private lemma IsTwoRegimeDiag.comm_eq_zero {A B : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)}
    (hA : IsTwoRegimeDiag A) (hB : IsTwoRegimeDiag B) : A.comp B - B.comp A = 0 := by
  rcases hA with ⟨a₀, a₁, rfl⟩
  rcases hB with ⟨b₀, b₁, rfl⟩
  refine LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_
  simp only [LinearMap.sub_apply, Finsupp.coe_sub, Pi.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
  rw [twoRegimeOp_apply, twoRegimeOp_apply, twoRegimeOp_apply, twoRegimeOp_apply]
  split_ifs <;> ring

private noncomputable def twoRegimeSubmodule :
    Submodule ℂ ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) where
  carrier := {A | IsTwoRegimeDiag A}
  zero_mem' := ⟨0, 0, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by simp [twoRegimeOp_apply]⟩
  add_mem' := by
    rintro A B ⟨a₀, a₁, rfl⟩ ⟨b₀, b₁, rfl⟩
    refine ⟨a₀ + b₀, a₁ + b₁, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_⟩
    simp only [LinearMap.add_apply, Finsupp.coe_add, Pi.add_apply, twoRegimeOp_apply]
    split_ifs <;> ring
  smul_mem' := by
    rintro c A ⟨a₀, a₁, rfl⟩
    refine ⟨c * a₀, c * a₁, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_⟩
    simp only [LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      twoRegimeOp_apply]
    split_ifs <;> ring

private noncomputable def twoRegimeAdjoint :
    ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) →ₛₗ[starRingEnd ℂ] ((ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) where
  toFun A := twoRegimeOp (starRingEnd ℂ (A (Finsupp.single 0 1) 0))
    (starRingEnd ℂ (A (Finsupp.single 1 1) 1))
  map_add' A B := LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by
    simp only [LinearMap.add_apply, Finsupp.coe_add, Pi.add_apply, map_add, twoRegimeOp_apply]
    split_ifs <;> ring
  map_smul' c A := LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by
    simp only [LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      twoRegimeOp_apply]
    split_ifs <;> ring

private noncomputable def seqSobolevSeminorm (s : ℝ → ℝ) : Seminorm ℂ (ℕ →₀ ℂ) where
  toFun u := u.sum fun n c ↦ (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) * ‖c‖
  map_zero' := by simp
  add_le' u v := by
    classical
    change (u + v).sum (fun n c ↦ (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) * ‖c‖) ≤
      u.sum (fun n c ↦ (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) * ‖c‖) +
        v.sum (fun n c ↦ (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) * ‖c‖)
    rw [Finsupp.sum_of_support_subset (u + v) Finsupp.support_add (fun n c ↦
        (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) * ‖c‖) (by intro n; simp),
      Finsupp.sum_of_support_subset u Finset.subset_union_left _ (by intro n; simp),
      Finsupp.sum_of_support_subset v Finset.subset_union_right _ (by intro n; simp),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hw : 0 ≤ (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) := by positivity
    simpa [mul_add] using mul_le_mul_of_nonneg_left (norm_add_le (u n) (v n)) hw
  neg' u := by
    simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.coe_neg, Pi.neg_apply, norm_neg]
  smul' a u := by
    classical
    change (a • u).sum (fun n c ↦ (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) * ‖c‖) =
      ‖a‖ * u.sum (fun n c ↦ (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) * ‖c‖)
    rw [Finsupp.sum_of_support_subset (a • u) Finsupp.support_smul _ (by intro n; simp),
      Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    ring

private lemma seqSobolevSeminorm_apply (s : ℝ → ℝ) (u : ℕ →₀ ℂ) :
    seqSobolevSeminorm s u =
      u.sum fun n c ↦ (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) * ‖c‖ :=
  rfl

private noncomputable def seqBdryAdjoint : (ℂ →ₗ[ℂ] ℂ) →ₛₗ[starRingEnd ℂ] (ℂ →ₗ[ℂ] ℂ) where
  toFun B := LinearMap.mulLeft ℂ (starRingEnd ℂ (B 1))
  map_add' A B := LinearMap.ext fun z ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.add_apply, map_add]; ring
  map_smul' c A := LinearMap.ext fun z ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul, map_mul]; ring

private lemma mem_if_twoRegimeSubmodule {m : ℝ} {T : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)}
    (hT : T ∈ if m < 0 then (⊥ : Submodule ℂ _) else twoRegimeSubmodule) : IsTwoRegimeDiag T := by
  split_ifs at hT
  · rw [(Submodule.mem_bot ℂ).mp hT]
    exact ⟨0, 0, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by simp [twoRegimeOp_apply]⟩
  · exact hT

private noncomputable def seqMelrose : MelroseBCalculus ℝ ℝ (ℕ →₀ ℂ) ℂ where
  baseProj q := q
  boundaryDefFun x := |x|
  psiBOp m := if m < 0 then ⊥ else twoRegimeSubmodule
  formalAdjoint := twoRegimeAdjoint
  scalarSymbolOps m := if m < 0 then ⊥ else twoRegimeSubmodule
  principalSymbol _ A q := if |q| < 1 then A (Finsupp.single 0 1) 0 else A (Finsupp.single 1 1) 1
  bPoissonBracket _ _ _ := 0
  operatorMicrosupport A :=
    {q : ℝ | if |q| < 1 then A (Finsupp.single 0 1) 0 ≠ 0 else A (Finsupp.single 1 1) 1 ≠ 0}
  normalOp A := LinearMap.mulLeft ℂ (A (Finsupp.single 0 1) 0)
  mellinNormalOp A _ := LinearMap.mulLeft ℂ (A (Finsupp.single 0 1) 0)
  bdryFormalAdjoint := seqBdryAdjoint
  bSobolevNorm s _ := seqSobolevSeminorm s
  bWavefrontSet _ _ u := {q : ℝ | 1 ≤ |q| ∧ ∃ k : ℕ, u (2 * k + 1) ≠ 0}
  boundaryDefFun_nonneg := abs_nonneg
  id_mem_psiBOp := by
    simp only [lt_self_iff_false, ↓reduceIte]
    exact ⟨1, 1, seqDiagOp_one.symm.trans (LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ by
      rw [seqDiagOp_apply, twoRegimeOp_apply]; split_ifs <;> rfl)⟩
  psiBOp_mono m m' hmm' := by
    by_cases h1 : m < 0 <;> by_cases h2 : m' < 0 <;>
      simp only [h1, h2, ↓reduceIte, le_rfl, bot_le]
    exact False.elim (h1 (hmm'.trans_lt h2))
  comp_mem_psiBOp m₁ m₂ A B hA hB := by
    split_ifs with hsum
    · by_cases hm₁ : m₁ < 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm₁ h] at hA
        rw [(Submodule.mem_bot ℂ).mp hA]; simp
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : m₂ < 0) h] at hB
        rw [(Submodule.mem_bot ℂ).mp hB]; simp
    · rcases mem_if_twoRegimeSubmodule hA with ⟨a₀, a₁, rfl⟩
      rcases mem_if_twoRegimeSubmodule hB with ⟨b₀, b₁, rfl⟩
      refine ⟨a₀ * b₀, a₁ * b₁, LinearMap.ext fun u ↦ Finsupp.ext fun n ↦ ?_⟩
      simp only [LinearMap.comp_apply, twoRegimeOp_apply]
      split_ifs <;> ring
  formalAdjoint_mem_psiBOp _ A hA := by
    split_ifs at hA ⊢
    · rw [(Submodule.mem_bot ℂ).mp hA, map_zero]; exact Submodule.zero_mem _
    · exact ⟨_, _, rfl⟩
  scalarSymbolOps_le_psiBOp _ := le_rfl
  principalSymbol_id q := by simp only [LinearMap.id_apply]; split_ifs <;> simp
  principalSymbol_add _ A B _ _ q := by
    simp only [LinearMap.add_apply, Finsupp.coe_add, Pi.add_apply]; split_ifs <;> rfl
  principalSymbol_smul _ c A _ q := by
    simp only [LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rfl
  principalSymbol_comp _ _ A B hA _ q := by
    have hdA := mem_if_twoRegimeSubmodule hA
    simp only [LinearMap.comp_apply]
    rw [hdA.apply_eq (B (Finsupp.single 0 1)) 0, hdA.apply_eq (B (Finsupp.single 1 1)) 1]
    simp only [show Even 0 by decide, ↓reduceIte, Nat.not_even_one]
    split_ifs <;> rfl
  principalSymbol_formalAdjoint _ A _ q := by
    simp only [twoRegimeAdjoint, LinearMap.coe_mk, AddHom.coe_mk]
    rw [twoRegimeOp_apply, twoRegimeOp_apply]
    simp only [show Even 0 by decide, ↓reduceIte, Nat.not_even_one, Finsupp.single_eq_same,
      mul_one]
    split_ifs <;> rfl
  comm_mem_psiBOp _ _ _ _ hA hB := by
    rw [(mem_if_twoRegimeSubmodule hA).comm_eq_zero (mem_if_twoRegimeSubmodule hB)]
    exact Submodule.zero_mem _
  principalSymbol_comm _ _ _ _ hA hB q := by
    rw [(mem_if_twoRegimeSubmodule hA).comm_eq_zero (mem_if_twoRegimeSubmodule hB)]
    simp
  operatorMicrosupport_comp_subset _ _ A B hA _ q hq := by
    have hdA := mem_if_twoRegimeSubmodule hA
    change (if |q| < 1 then A (B (Finsupp.single 0 1)) 0 ≠ 0 else
      A (B (Finsupp.single 1 1)) 1 ≠ 0) at hq
    rw [hdA.apply_eq (B (Finsupp.single 0 1)) 0, hdA.apply_eq (B (Finsupp.single 1 1)) 1] at hq
    simp only [show Even 0 by decide, ↓reduceIte, Nat.not_even_one] at hq
    by_cases hq1 : |q| < 1
    · simp only [hq1, ↓reduceIte] at hq
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hq1, ↓reduceIte]
      exact ⟨left_ne_zero_of_mul hq, right_ne_zero_of_mul hq⟩
    · simp only [hq1, ↓reduceIte] at hq
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hq1, ↓reduceIte]
      exact ⟨left_ne_zero_of_mul hq, right_ne_zero_of_mul hq⟩
  normalOp_id := LinearMap.ext fun _ ↦ by simp
  normalOp_mul _ _ A B hA _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.comp_apply]
    rw [(mem_if_twoRegimeSubmodule hA).apply_eq (B (Finsupp.single 0 1)) 0]
    simp [mul_assoc]
  mellinNormalOp_id _ := LinearMap.ext fun _ ↦ by simp
  mellinNormalOp_mul _ _ A B hA _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.comp_apply]
    rw [(mem_if_twoRegimeSubmodule hA).apply_eq (B (Finsupp.single 0 1)) 0]
    simp [mul_assoc]
  mellinNormalOp_formalAdjoint _ A _ _ := LinearMap.ext fun _ ↦ by
    simp [twoRegimeAdjoint, seqBdryAdjoint, twoRegimeOp_apply]
  bijective_bdryFormalAdjoint_iff B := by
    constructor
    · intro hbij
      have h0 : starRingEnd ℂ (B 1) ≠ 0 := fun hz ↦ by
        have h10 : seqBdryAdjoint B 1 = seqBdryAdjoint B 0 := by simp [seqBdryAdjoint, hz]
        exact one_ne_zero (hbij.injective h10)
      have hB1 : B 1 ≠ 0 := fun hz ↦ h0 (by simp [hz])
      have hB_eq : B = LinearMap.mulLeft ℂ (B 1) := LinearMap.ext fun z ↦ by
        rw [← mul_one z, ← smul_eq_mul, B.map_smul, smul_eq_mul, LinearMap.mulLeft_apply,
          mul_comm, smul_eq_mul, mul_one]
      rw [hB_eq]
      exact ⟨fun x y hxy ↦ mul_left_cancel₀ hB1 hxy,
        fun y ↦ ⟨y / B 1, by simp [mul_div_cancel₀ _ hB1]⟩⟩
    · intro hbij
      have hB1 : B 1 ≠ 0 := fun hz ↦ one_ne_zero (hbij.injective (by simp [hz]))
      have hs1 : starRingEnd ℂ (B 1) ≠ 0 := fun hz ↦ hB1 (by simpa using congr_arg star hz)
      change Function.Bijective (LinearMap.mulLeft ℂ (starRingEnd ℂ (B 1)))
      exact ⟨fun x y hxy ↦ mul_left_cancel₀ hs1 hxy,
        fun y ↦ ⟨y / starRingEnd ℂ (B 1), by simp [mul_div_cancel₀ _ hs1]⟩⟩
  bSobolevNorm_mono s₁ s₂ _ _ hs _ u := by
    simp only [seqSobolevSeminorm_apply]
    refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    split_ifs <;> [exact hs 0; exact hs 1]
  bSobolevNorm_op_le m A hA s _ := by
    split_ifs at hA with hm
    · rw [(Submodule.mem_bot ℂ).mp hA]
      exact ⟨0, le_rfl, fun _ ↦ by simp⟩
    · rcases hA with ⟨c₀, c₁, rfl⟩
      refine ⟨max ‖c₀‖ ‖c₁‖, le_max_of_le_left (norm_nonneg _), fun u ↦ ?_⟩
      simp only [seqSobolevSeminorm_apply]
      have hsupp : (twoRegimeOp c₀ c₁ u).support ⊆ u.support := fun n hn ↦ by
        simp only [Finsupp.mem_support_iff, twoRegimeOp_apply, ne_eq] at hn ⊢
        exact fun hu0 ↦ hn (by simp [hu0])
      rw [Finsupp.sum_of_support_subset (twoRegimeOp c₀ c₁ u) hsupp _ (by intro n; simp),
        Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      simp only [twoRegimeOp_apply, norm_mul]
      have : (0 : ℝ) ≤ m := not_lt.mp hm
      have hrp : (1 + (n : ℝ)) ^ (if Even n then s 0 - m else s 1 - m) ≤
          (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        split_ifs <;> linarith
      have hc : (if Even n then ‖c₀‖ else ‖c₁‖) ≤ max ‖c₀‖ ‖c₁‖ := by
        by_cases he : Even n <;> simp [he]
      have hmid : (1 + (n : ℝ)) ^ (if Even n then s 0 - m else s 1 - m) *
            ((if Even n then ‖c₀‖ else ‖c₁‖) * ‖u n‖) ≤
          (1 + (n : ℝ)) ^ (if Even n then s 0 else s 1) * (max ‖c₀‖ ‖c₁‖ * ‖u n‖) := by
        refine mul_le_mul hrp ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      have hleft : (if Even n then ‖c₀‖ else ‖c₁‖) = ‖if Even n then c₀ else c₁‖ := by
        by_cases he : Even n <;> simp [he]
      rw [← hleft]
      exact hmid.trans_eq (by ring)
  bWavefrontSet_zero _ _ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, hk⟩ ↦ hk rfl
  mem_bWavefrontSet_mono _ _ _ _ _ _ _ _ h := h
  bWavefrontSet_op_subset m A hA _ _ u q hq := by
    split_ifs at hA with hm
    · rw [(Submodule.mem_bot ℂ).mp hA] at hq
      rcases hq with ⟨_, k, hk⟩
      exact False.elim (hk rfl)
    · rcases hA with ⟨c₀, c₁, rfl⟩
      rcases hq with ⟨hq1, k, hk⟩
      have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
      rw [twoRegimeOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hodd] at hk
      have hq_not : ¬ |q| < 1 := not_lt.mpr hq1
      refine ⟨⟨hq1, k, right_ne_zero_of_mul hk⟩, ?_⟩
      simp only [Set.mem_ofPred_eq, hq_not, ↓reduceIte]
      rw [twoRegimeOp_apply]
      simp only [Nat.not_even_one, ↓reduceIte, Finsupp.single_eq_same, mul_one]
      exact left_ne_zero_of_mul hk

private noncomputable def seqSemiclassical : SemiclassicalBCalculus ℝ ℝ (ℕ →₀ ℂ) where
  hMax := 1
  baseProj q := q
  boundaryDefFun x := |x|
  psiBhOp m := (seqMelrose.psiBOp m).map (LinearMap.pi fun _ : ℝ ↦ LinearMap.id)
  scalarSymbolOps m := (seqMelrose.psiBOp m).map (LinearMap.pi fun _ : ℝ ↦ LinearMap.id)
  principalSymbol m A := seqMelrose.principalSymbol m (A 0)
  bPoissonBracket := seqMelrose.bPoissonBracket
  operatorMicrosupport A := seqMelrose.operatorMicrosupport (A 0)
  bSobolevNorm _ s := seqSobolevSeminorm s
  bWavefrontSet s := seqMelrose.bWavefrontSet s 0
  hMax_pos := zero_lt_one
  boundaryDefFun_nonneg := seqMelrose.boundaryDefFun_nonneg
  id_mem_psiBhOp := ⟨LinearMap.id, seqMelrose.id_mem_psiBOp, rfl⟩
  psiBhOp_mono _ _ h := Submodule.map_mono (seqMelrose.psiBOp_mono h)
  comp_mem_psiBhOp := by
    rintro _ _ _ _ ⟨A₀, hA₀, rfl⟩ ⟨B₀, hB₀, rfl⟩
    exact ⟨A₀.comp B₀, seqMelrose.comp_mem_psiBOp hA₀ hB₀, rfl⟩
  scalarSymbolOps_le_psiBhOp _ := le_rfl
  principalSymbol_id := seqMelrose.principalSymbol_id
  principalSymbol_comp := by
    rintro _ _ _ _ ⟨A₀, hA₀, rfl⟩ ⟨B₀, hB₀, rfl⟩ q
    exact seqMelrose.principalSymbol_comp hA₀ hB₀ q
  scalar_commutator := by
    rintro m₁ m₂ _ _ ⟨A₀, hA₀, rfl⟩ ⟨B₀, hB₀, rfl⟩
    refine ⟨0, Submodule.zero_mem _, fun h _ ↦ ?_, fun q ↦ ?_⟩
    · change A₀.comp B₀ - B₀.comp A₀ = (h : ℂ) • (0 : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ))
      rw [(mem_if_twoRegimeSubmodule hA₀).comm_eq_zero (mem_if_twoRegimeSubmodule hB₀), smul_zero]
    · change Complex.I * seqMelrose.principalSymbol (m₁ + m₂ - 1) 0 q = 0
      rw [seqMelrose.principalSymbol_zero, mul_zero]
  operatorMicrosupport_comp_subset := by
    rintro _ _ _ _ ⟨A₀, hA₀, rfl⟩ ⟨B₀, hB₀, rfl⟩
    exact seqMelrose.operatorMicrosupport_comp_subset hA₀ hB₀
  bSobolevNorm_mono _ _ s₁ s₂ hs := seqMelrose.bSobolevNorm_mono (ℓ₁ := 0) (ℓ₂ := 0) hs le_rfl
  bSobolevNorm_op_le := by
    rintro _ _ ⟨A₀, hA₀, rfl⟩ s
    rcases seqMelrose.bSobolevNorm_op_le hA₀ s 0 with ⟨C, hC, hbound⟩
    exact ⟨C, hC, fun _ _ u ↦ hbound u⟩
  bWavefrontSet_zero s := seqMelrose.bWavefrontSet_zero s 0
  mem_bWavefrontSet_mono _ _ _ hs _ h := seqMelrose.mem_bWavefrontSet_mono le_rfl hs h
  bWavefrontSet_op_subset := by
    rintro _ _ ⟨A₀, hA₀, rfl⟩ _ _ s u
    exact seqMelrose.bWavefrontSet_op_subset hA₀ s 0 u

private lemma seqSemiclassical_hMax : seqSemiclassical.hMax = 1 := rfl

private lemma mem_seqSemiclassical_psiBhOp_const {A₀ : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)}
    (hA₀ : A₀ ∈ seqMelrose.psiBOp 0) :
    (fun _ : ℝ ↦ A₀) ∈ seqSemiclassical.psiBhOp 0 := by
  change (fun _ : ℝ ↦ A₀) ∈ (seqMelrose.psiBOp 0).map (LinearMap.pi fun _ : ℝ ↦ LinearMap.id)
  exact Submodule.mem_map.mpr ⟨A₀, hA₀, rfl⟩

private lemma mem_seqSemiclassical_psiBhOp {B : ℝ → (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)}
    (hB : B ∈ seqSemiclassical.psiBhOp 0) :
    ∃ b₀ b₁ : ℂ, B = fun _ ↦ twoRegimeOp b₀ b₁ := by
  change B ∈ (seqMelrose.psiBOp 0).map (LinearMap.pi fun _ : ℝ ↦ LinearMap.id) at hB
  rcases Submodule.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
  rcases mem_if_twoRegimeSubmodule hB₀ with ⟨b₀, b₁, rfl⟩
  exact ⟨b₀, b₁, rfl⟩

private lemma seq_regime_bound {b₀ b₁ g₀ g₁ : ℂ} (h0 : b₀ ≠ 0 → g₀ ≠ 0) (h1 : b₁ ≠ 0 → g₁ ≠ 0)
    (s : ℝ → ℝ) (u : ℕ →₀ ℂ) :
    seqSobolevSeminorm s (twoRegimeOp b₀ b₁ u) ≤
      ((if g₀ = 0 then 1 else ‖b₀‖ / ‖g₀‖ + 1) + (if g₁ = 0 then 1 else ‖b₁‖ / ‖g₁‖ + 1)) *
        seqSobolevSeminorm (fun q ↦ s q - 1) (twoRegimeOp g₀ g₁ (seqWeightOp u)) := by
  classical
  let c₀ : ℝ := if g₀ = 0 then 1 else ‖b₀‖ / ‖g₀‖ + 1
  let c₁ : ℝ := if g₁ = 0 then 1 else ‖b₁‖ / ‖g₁‖ + 1
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; split_ifs <;> positivity
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; split_ifs <;> positivity
  have hmode0 : ‖b₀‖ ≤ c₀ * ‖g₀‖ := by
    dsimp only [c₀]; split_ifs with hg
    · by_cases hb : b₀ = 0
      · simp [hb, hg]
      · exact False.elim ((h0 hb) hg)
    · linarith [div_mul_cancel₀ ‖b₀‖ (norm_ne_zero_iff.mpr hg), norm_nonneg g₀]
  have hmode1 : ‖b₁‖ ≤ c₁ * ‖g₁‖ := by
    dsimp only [c₁]; split_ifs with hg
    · by_cases hb : b₁ = 0
      · simp [hb, hg]
      · exact False.elim ((h1 hb) hg)
    · linarith [div_mul_cancel₀ ‖b₁‖ (norm_ne_zero_iff.mpr hg), norm_nonneg g₁]
  simp only [seqSobolevSeminorm_apply]
  have hsuppB : (twoRegimeOp b₀ b₁ u).support ⊆ u.support := fun n hn ↦ by
    simp only [Finsupp.mem_support_iff, twoRegimeOp_apply, ne_eq] at hn ⊢
    exact fun hu0 ↦ hn (by simp [hu0])
  have hsuppG : (twoRegimeOp g₀ g₁ (seqWeightOp u)).support ⊆ u.support := fun n hn ↦ by
    simp only [Finsupp.mem_support_iff, twoRegimeOp_apply, seqWeightOp, seqDiagOp_apply,
      ne_eq] at hn ⊢
    exact fun hu0 ↦ hn (by simp [hu0])
  rw [Finsupp.sum_of_support_subset _ hsuppB _ (by intro n; simp),
    Finsupp.sum_of_support_subset _ hsuppG _ (by intro n; simp), Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simp only [twoRegimeOp_apply, seqWeightOp, seqDiagOp_apply, norm_mul, Complex.norm_real]
  have h1n : (0 : ℝ) < 1 + (n : ℝ) := by positivity
  have hpow (e : ℝ) :
      (1 + (n : ℝ)) ^ e = (1 + (n : ℝ)) ^ (e - 1) * (1 + (n : ℝ)) := by
    conv_lhs => rw [show e = (e - 1) + 1 by ring, Real.rpow_add h1n, Real.rpow_one]
  rw [Real.norm_of_nonneg h1n.le]
  by_cases he : Even n
  · simp only [he, ↓reduceIte]
    rw [hpow (s 0)]
    have hc_le : c₀ ≤ c₀ + c₁ := le_add_of_nonneg_right hc₁.le
    calc (1 + (n : ℝ)) ^ (s 0 - 1) * (1 + (n : ℝ)) * (‖b₀‖ * ‖u n‖)
        ≤ (1 + (n : ℝ)) ^ (s 0 - 1) * (1 + (n : ℝ)) * (c₀ * ‖g₀‖ * ‖u n‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmode0 (norm_nonneg _))
            (by positivity)
      _ ≤ (c₀ + c₁) * ((1 + (n : ℝ)) ^ (s 0 - 1) * (‖g₀‖ * ((1 + (n : ℝ)) * ‖u n‖))) := by
          have : c₀ * ((1 + (n : ℝ)) ^ (s 0 - 1) * (‖g₀‖ * ((1 + (n : ℝ)) * ‖u n‖))) ≤
              (c₀ + c₁) * ((1 + (n : ℝ)) ^ (s 0 - 1) * (‖g₀‖ * ((1 + (n : ℝ)) * ‖u n‖))) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
          linarith
  · simp only [he, ↓reduceIte]
    rw [hpow (s 1)]
    have hc_le : c₁ ≤ c₀ + c₁ := le_add_of_nonneg_left hc₀.le
    calc (1 + (n : ℝ)) ^ (s 1 - 1) * (1 + (n : ℝ)) * (‖b₁‖ * ‖u n‖)
        ≤ (1 + (n : ℝ)) ^ (s 1 - 1) * (1 + (n : ℝ)) * (c₁ * ‖g₁‖ * ‖u n‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmode1 (norm_nonneg _))
            (by positivity)
      _ ≤ (c₀ + c₁) * ((1 + (n : ℝ)) ^ (s 1 - 1) * (‖g₁‖ * ((1 + (n : ℝ)) * ‖u n‖))) := by
          have : c₁ * ((1 + (n : ℝ)) ^ (s 1 - 1) * (‖g₁‖ * ((1 + (n : ℝ)) * ‖u n‖))) ≤
              (c₀ + c₁) * ((1 + (n : ℝ)) ^ (s 1 - 1) * (‖g₁‖ * ((1 + (n : ℝ)) * ‖u n‖))) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
          linarith

private lemma seq_sc_regime_bound {b₀ b₁ g₀ g₁ : ℂ} (h0 : b₀ ≠ 0 → g₀ ≠ 0) (h1 : b₁ ≠ 0 → g₁ ≠ 0)
    (s : ℝ → ℝ) (u : ℕ →₀ ℂ) :
    seqSemiclassical.graphNorm (fun _ ↦ seqWeightOp) (1 / 2) s (twoRegimeOp b₀ b₁ u) ≤
      2 * ((if g₀ = 0 then 1 else ‖b₀‖ / ‖g₀‖ + 1) +
        (if g₁ = 0 then 1 else ‖b₁‖ / ‖g₁‖ + 1)) *
        seqSobolevSeminorm s (twoRegimeOp g₀ g₁ (seqWeightOp u)) := by
  classical
  let c₀ : ℝ := if g₀ = 0 then 1 else ‖b₀‖ / ‖g₀‖ + 1
  let c₁ : ℝ := if g₁ = 0 then 1 else ‖b₁‖ / ‖g₁‖ + 1
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; split_ifs <;> positivity
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; split_ifs <;> positivity
  have hmode0 : ‖b₀‖ ≤ c₀ * ‖g₀‖ := by
    dsimp only [c₀]; split_ifs with hg
    · by_cases hb : b₀ = 0
      · simp [hb, hg]
      · exact False.elim ((h0 hb) hg)
    · linarith [div_mul_cancel₀ ‖b₀‖ (norm_ne_zero_iff.mpr hg), norm_nonneg g₀]
  have hmode1 : ‖b₁‖ ≤ c₁ * ‖g₁‖ := by
    dsimp only [c₁]; split_ifs with hg
    · by_cases hb : b₁ = 0
      · simp [hb, hg]
      · exact False.elim ((h1 hb) hg)
    · linarith [div_mul_cancel₀ ‖b₁‖ (norm_ne_zero_iff.mpr hg), norm_nonneg g₁]
  have hgn :=
    seqSemiclassical.graphNorm_le_add (fun _ ↦ seqWeightOp) (1 / 2) s (twoRegimeOp b₀ b₁ u)
  have hbs (v : ℕ →₀ ℂ) : seqSemiclassical.bSobolevNorm (1 / 2) s v = seqSobolevSeminorm s v := rfl
  rw [hbs, hbs] at hgn
  have hcomm : seqWeightOp (twoRegimeOp b₀ b₁ u) = twoRegimeOp b₀ b₁ (seqWeightOp u) := by
    ext n; simp only [seqWeightOp, twoRegimeOp_apply, seqDiagOp_apply]; ring
  have hsupp1 : (twoRegimeOp b₀ b₁ u).support ⊆ u.support := fun n hn ↦ by
    simp only [Finsupp.mem_support_iff, twoRegimeOp_apply, ne_eq] at hn ⊢
    exact fun hu0 ↦ hn (by simp [hu0])
  have hsupp2 : (twoRegimeOp b₀ b₁ (seqWeightOp u)).support ⊆ u.support := fun n hn ↦ by
    simp only [Finsupp.mem_support_iff, twoRegimeOp_apply, seqWeightOp, seqDiagOp_apply,
      ne_eq] at hn ⊢
    exact fun hu0 ↦ hn (by simp [hu0])
  have hsuppG : (twoRegimeOp g₀ g₁ (seqWeightOp u)).support ⊆ u.support := fun n hn ↦ by
    simp only [Finsupp.mem_support_iff, twoRegimeOp_apply, seqWeightOp, seqDiagOp_apply,
      ne_eq] at hn ⊢
    exact fun hu0 ↦ hn (by simp [hu0])
  have hle1 : seqSobolevSeminorm s (twoRegimeOp b₀ b₁ u) ≤
      seqSobolevSeminorm s (twoRegimeOp b₀ b₁ (seqWeightOp u)) := by
    simp only [seqSobolevSeminorm_apply]
    rw [Finsupp.sum_of_support_subset _ hsupp1 _ (by intro n; simp),
      Finsupp.sum_of_support_subset _ hsupp2 _ (by intro n; simp)]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    simp only [twoRegimeOp_apply, seqWeightOp, seqDiagOp_apply, norm_mul, Complex.norm_real]
    have h1n : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_of_nonneg (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖if Even n then b₀ else b₁‖ * ‖u n‖
        = ‖if Even n then b₀ else b₁‖ * (1 * ‖u n‖) := by ring
      _ ≤ ‖if Even n then b₀ else b₁‖ * ((1 + (n : ℝ)) * ‖u n‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1n (norm_nonneg _))
            (norm_nonneg _)
  have hle2 : seqSobolevSeminorm s (twoRegimeOp b₀ b₁ (seqWeightOp u)) ≤
      (c₀ + c₁) * seqSobolevSeminorm s (twoRegimeOp g₀ g₁ (seqWeightOp u)) := by
    simp only [seqSobolevSeminorm_apply]
    rw [Finsupp.sum_of_support_subset _ hsupp2 _ (by intro n; simp),
      Finsupp.sum_of_support_subset _ hsuppG _ (by intro n; simp), Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    simp only [twoRegimeOp_apply, seqWeightOp, seqDiagOp_apply, norm_mul, Complex.norm_real]
    by_cases he : Even n
    · simp only [he, ↓reduceIte]
      have h1 : ‖b₀‖ ≤ (c₀ + c₁) * ‖g₀‖ := hmode0.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc₁.le) (norm_nonneg _))
      calc (1 + (n : ℝ)) ^ (s 0) * (‖b₀‖ * (‖1 + (n : ℝ)‖ * ‖u n‖))
          ≤ (1 + (n : ℝ)) ^ (s 0) * ((c₀ + c₁) * ‖g₀‖ * (‖1 + (n : ℝ)‖ * ‖u n‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity))
              (by positivity)
        _ = (c₀ + c₁) * ((1 + (n : ℝ)) ^ (s 0) * (‖g₀‖ * (‖1 + (n : ℝ)‖ * ‖u n‖))) := by ring
    · simp only [he, ↓reduceIte]
      have h1 : ‖b₁‖ ≤ (c₀ + c₁) * ‖g₁‖ := hmode1.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc₀.le) (norm_nonneg _))
      calc (1 + (n : ℝ)) ^ (s 1) * (‖b₁‖ * (‖1 + (n : ℝ)‖ * ‖u n‖))
          ≤ (1 + (n : ℝ)) ^ (s 1) * ((c₀ + c₁) * ‖g₁‖ * (‖1 + (n : ℝ)‖ * ‖u n‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity))
              (by positivity)
        _ = (c₀ + c₁) * ((1 + (n : ℝ)) ^ (s 1) * (‖g₁‖ * (‖1 + (n : ℝ)‖ * ‖u n‖))) := by ring
  rw [hcomm] at hgn
  linarith [hgn, hle1, hle2]

private lemma exp_reaches_nhds_zero {W E : Set ℝ} (hE : ∀ q : ℝ, q ∈ E) :
    ∀ U : Set ℝ, IsOpen U → ({0} : Set ℝ) ⊆ U →
      ReachesBackwardAlong (fun t x : ℝ ↦ Real.exp t * x) W U E :=
  fun U hU hsub q _ ↦ by
    rcases Metric.mem_nhds_iff.mp (hU.mem_nhds (hsub rfl)) with ⟨ε, hε, hball⟩
    let t : ℝ := max 0 (Real.log (2 * (|q| + 1) / ε))
    refine ⟨t, le_max_left _ _, hball ?_, fun _ _ ↦ hE _⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
    have ht_ge : Real.log (2 * (|q| + 1) / ε) ≤ t := le_max_right _ _
    have hpos : 0 < 2 * (|q| + 1) / ε := by positivity
    have hexp : Real.exp (-t) ≤ ε / (2 * (|q| + 1)) := by
      rw [Real.exp_neg]
      calc (Real.exp t)⁻¹ ≤ (Real.exp (Real.log (2 * (|q| + 1) / ε)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ht_ge)
        _ = ε / (2 * (|q| + 1)) := by rw [Real.exp_log hpos, inv_div]
    calc Real.exp (-t) * |q|
        ≤ (ε / (2 * (|q| + 1))) * |q| := mul_le_mul_of_nonneg_right hexp (abs_nonneg q)
      _ < (ε / (2 * (|q| + 1))) * (|q| + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

private lemma seq_even_bWavefront_empty (s : ℝ → ℝ) (ℓ : ℝ) (k : ℕ) :
    seqMelrose.bWavefrontSet s ℓ (Finsupp.single (2 * k) 1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q ⟨_, m, hm⟩ ↦ ?_
  have hne : 2 * m + 1 ≠ 2 * k := by omega
  simp [hne] at hm

/-- Joint `[Nontrivial]` non-vacuity witness for `HasVasyBdryRadialEstimate` on an
infinite-dimensional sequence calculus with a genuine one-parameter group flow, disjoint nonempty
source and sink sets, and a non-zero operator `P ≠ 0`. -/
theorem exists_nontrivial_hasVasyBdryRadialEstimate :
    ∃ (X Phase Dist BdryDist : Type) (_ : TopologicalSpace Phase) (_ : Nontrivial X)
      (_ : Nontrivial Phase) (_ : AddCommGroup Dist) (_ : Module ℂ Dist) (_ : Nontrivial Dist)
      (_ : AddCommGroup BdryDist) (_ : Module ℂ BdryDist) (_ : Nontrivial BdryDist)
      (M : MelroseBCalculus X Phase Dist BdryDist) (sourceSet sinkSet : Set Phase)
      (Φ : ℝ → Phase → Phase) (P : ℂ → (Dist →ₗ[ℂ] Dist)) (u : Dist),
      sourceSet.Nonempty ∧ sinkSet.Nonempty ∧ Disjoint sourceSet sinkSet ∧
      (∀ t₁ t₂ q, Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q)) ∧ (∀ q, Φ 0 q = q) ∧
      P ≠ 0 ∧ u ≠ 0 ∧ M.MemConstBSobolev 1 0 u ∧
        HasVasyBdryRadialEstimate M sourceSet sinkSet Φ P := by
  refine ⟨ℝ, ℝ, ℕ →₀ ℂ, ℂ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    seqMelrose, {0}, {1}, fun t x ↦ Real.exp t * x, fun _ ↦ seqWeightOp,
    Finsupp.single 0 1, ⟨0, rfl⟩, ⟨1, rfl⟩, by simp,
    fun t₁ t₂ x ↦ by dsimp only; rw [Real.exp_add, mul_assoc], fun x ↦ by simp,
    fun h ↦ seqWeightOp_ne_zero (congr_fun h 0), Finsupp.single_ne_zero.mpr one_ne_zero,
    seq_even_bWavefront_empty _ _ 0, ⟨?_, ?_⟩⟩
  · intro _ N _ s₀ _ _ A B G _ hB hG _ _ htend
    rcases mem_if_twoRegimeSubmodule hB with ⟨b₀, b₁, rfl⟩
    rcases mem_if_twoRegimeSubmodule hG with ⟨g₀, g₁, rfl⟩
    have h0 : b₀ ≠ 0 → g₀ ≠ 0 := fun hb ↦ by
      rcases htend Set.univ isOpen_univ (Set.subset_univ _) 0
          (by simpa [seqMelrose, twoRegimeOp_apply] using hb) with ⟨t, ht0, _, hseg⟩
      simpa [seqMelrose, twoRegimeOp_apply] using hseg 0 ⟨le_rfl, ht0⟩
    have h1 : b₁ ≠ 0 → g₁ ≠ 0 := fun hb ↦ by
      rcases htend Set.univ isOpen_univ (Set.subset_univ _) 1
          (by simpa [seqMelrose, twoRegimeOp_apply] using hb) with ⟨t, ht0, _, hseg⟩
      simpa [seqMelrose, twoRegimeOp_apply] using hseg 0 ⟨le_rfl, ht0⟩
    let C : ℝ := (if g₀ = 0 then 1 else ‖b₀‖ / ‖g₀‖ + 1) +
      (if g₁ = 0 then 1 else ‖b₁‖ / ‖g₁‖ + 1)
    have hC : 0 < C := by dsimp only [C]; positivity
    refine ⟨C, hC, fun u _ ↦ ?_⟩
    have hcore : seqMelrose.constBSobolevNorm s₀ 0 (twoRegimeOp b₀ b₁ u) ≤
        C * seqMelrose.constBSobolevNorm (s₀ - 1) 0 (twoRegimeOp g₀ g₁ (seqWeightOp u)) :=
      seq_regime_bound h0 h1 _ u
    exact hcore.trans (by
      rw [mul_add]; exact le_add_of_nonneg_right (mul_nonneg hC.le (apply_nonneg _ _)))
  · intro _ N s₀ _ A B G _ hB hG _ hGs hreach
    rcases mem_if_twoRegimeSubmodule hB with ⟨b₀, b₁, rfl⟩
    rcases mem_if_twoRegimeSubmodule hG with ⟨g₀, g₁, rfl⟩
    have h0 : b₀ ≠ 0 → g₀ ≠ 0 := fun hb ↦ by
      rcases hreach 0 ⟨by simpa [seqMelrose, twoRegimeOp_apply] using hb, by norm_num⟩ with
        ⟨t, ht0, _, hseg⟩
      simpa [seqMelrose, twoRegimeOp_apply] using hseg 0 ⟨le_rfl, ht0⟩
    have h1 : b₁ ≠ 0 → g₁ ≠ 0 := fun _ ↦ by
      have hg := (MelroseBCalculus.mem_ellipticSet_iff _ _ _ _).mp (hGs rfl)
      simpa [seqMelrose, twoRegimeOp_apply] using hg
    let C : ℝ := (if g₀ = 0 then 1 else ‖b₀‖ / ‖g₀‖ + 1) +
      (if g₁ = 0 then 1 else ‖b₁‖ / ‖g₁‖ + 1)
    have hC : 0 < C := by dsimp only [C]; positivity
    refine ⟨C, hC, fun u ↦ ?_⟩
    have hcore : seqMelrose.constBSobolevNorm s₀ 0 (twoRegimeOp b₀ b₁ u) ≤
        C * seqMelrose.constBSobolevNorm (s₀ - 1) 0 (twoRegimeOp g₀ g₁ (seqWeightOp u)) :=
      seq_regime_bound h0 h1 _ u
    exact hcore.trans (by
      have h1_nn : 0 ≤ C * seqMelrose.constBSobolevNorm s₀ 0 (A u) :=
        mul_nonneg hC.le (apply_nonneg _ _)
      have h2_nn : 0 ≤ C * seqMelrose.constBSobolevNorm (-N) 0 u :=
        mul_nonneg hC.le (apply_nonneg _ _)
      linarith)

/-- Non-tautology witness: on the exact same sequence calculus `seqMelrose` and group flow,
the zero family `P ≡ 0` refutes `HasVasyBdryRadialEstimate`. -/
theorem exists_not_hasVasyBdryRadialEstimate :
    ∃ (M : MelroseBCalculus ℝ ℝ (ℕ →₀ ℂ) ℂ) (sourceSet sinkSet : Set ℝ) (Φ : ℝ → ℝ → ℝ),
      sourceSet.Nonempty ∧ sinkSet.Nonempty ∧ Disjoint sourceSet sinkSet ∧
      ¬ HasVasyBdryRadialEstimate M sourceSet sinkSet Φ (fun _ ↦ 0) := by
  refine ⟨seqMelrose, {0}, {1}, fun t x ↦ Real.exp t * x,
    ⟨0, rfl⟩, ⟨1, rfl⟩, by simp, fun hrad ↦ ?_⟩
  have hid := seqMelrose.id_mem_psiBOp
  have hell : ∀ q : ℝ, q ∈ seqMelrose.ellipticSet 0 LinearMap.id := fun _ ↦ by
    rw [MelroseBCalculus.mem_ellipticSet_iff, seqMelrose.principalSymbol_id]
    exact one_ne_zero
  rcases hrad.source_bound 0 0 1 1 (by change (1 / 2 : ℝ) + (0 : ℂ).im < 1; norm_num) le_rfl
    hid hid hid
    (fun q _ ↦ hell q) (fun q _ ↦ hell q) (exp_reaches_nhds_zero hell) with ⟨C, _, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hmem : seqMelrose.MemConstBSobolev 1 0
      ((LinearMap.id (R := ℂ)) (Finsupp.single (2 * k) (1 : ℂ))) :=
    seq_even_bWavefront_empty _ _ k
  have htest := hbound (Finsupp.single (2 * k) (1 : ℂ)) hmem
  have hlhs :
      seqMelrose.constBSobolevNorm 1 0 (Finsupp.single (2 * k) (1 : ℂ)) = 1 + 2 * (k : ℝ) := by
    simp [MelroseBCalculus.constBSobolevNorm_apply, seqMelrose, seqSobolevSeminorm_apply]
  have hrhs_zero : seqMelrose.constBSobolevNorm 0 0
      ((LinearMap.id (R := ℂ))
        ((0 : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) (Finsupp.single (2 * k) (1 : ℂ)))) = 0 := by
    simp
  have hrhs_u : seqMelrose.constBSobolevNorm (-0) 0 (Finsupp.single (2 * k) (1 : ℂ)) = 1 := by
    simp [MelroseBCalculus.constBSobolevNorm_apply, seqMelrose, seqSobolevSeminorm_apply]
  rw [LinearMap.id_apply, sub_self, hlhs, hrhs_zero, hrhs_u, zero_add, mul_one] at htest
  linarith

/-- Joint `[Nontrivial]` non-vacuity witness for `HasSemiclassicalRadialEstimate` on an
infinite-dimensional sequence calculus with a genuine one-parameter group flow, disjoint nonempty
source and sink sets, strict threshold separation, and a non-zero operator family `L ≠ 0`. -/
theorem exists_nontrivial_hasSemiclassicalRadialEstimate :
    ∃ (X Phase Dist : Type) (_ : TopologicalSpace Phase) (_ : Nontrivial X)
      (_ : Nontrivial Phase) (_ : AddCommGroup Dist) (_ : Module ℂ Dist) (_ : Nontrivial Dist)
      (S : SemiclassicalBCalculus X Phase Dist) (sourceSet sinkSet : Set Phase)
      (Φ : ℝ → Phase → Phase) (L : ℝ → (Dist →ₗ[ℂ] Dist)) (s : Phase → ℝ),
      sourceSet.Nonempty ∧ sinkSet.Nonempty ∧ Disjoint sourceSet sinkSet ∧
      (∀ q ∈ sourceSet, 0 < s q) ∧ (∀ q ∈ sinkSet, s q < 0) ∧
      (∀ t₁ t₂ q, Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q)) ∧ (∀ q, Φ 0 q = q) ∧
      L ≠ 0 ∧ HasSemiclassicalRadialEstimate S sourceSet sinkSet Φ L s 0 := by
  refine ⟨ℝ, ℝ, ℕ →₀ ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, seqSemiclassical, {0}, {1}, fun t x ↦ Real.exp t * x,
    fun _ ↦ seqWeightOp, fun q ↦ if |q| < 1 then 2 else -1,
    ⟨0, rfl⟩, ⟨1, rfl⟩, by simp, fun q hq ↦ by simp [Set.mem_singleton_iff.mp hq],
    fun q hq ↦ by simp [Set.mem_singleton_iff.mp hq],
    fun t₁ t₂ x ↦ by dsimp only; rw [Real.exp_add, mul_assoc], fun x ↦ by simp,
    fun h ↦ seqWeightOp_ne_zero (congr_fun h 0), ⟨?_, ?_⟩⟩
  · intro N _ _ _ A B G _ hB hG _ _ htend
    rcases mem_seqSemiclassical_psiBhOp hB with ⟨b₀, b₁, rfl⟩
    rcases mem_seqSemiclassical_psiBhOp hG with ⟨g₀, g₁, rfl⟩
    have h0 : b₀ ≠ 0 → g₀ ≠ 0 := fun hb ↦ by
      rcases htend Set.univ isOpen_univ (Set.subset_univ _) 0
          (by simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hb) with
        ⟨t, ht0, _, hseg⟩
      simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hseg 0 ⟨le_rfl, ht0⟩
    have h1 : b₁ ≠ 0 → g₁ ≠ 0 := fun hb ↦ by
      rcases htend Set.univ isOpen_univ (Set.subset_univ _) 1
          (by simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hb) with
        ⟨t, ht0, _, hseg⟩
      simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hseg 0 ⟨le_rfl, ht0⟩
    let C : ℝ := 2 * ((if g₀ = 0 then 1 else ‖b₀‖ / ‖g₀‖ + 1) +
      (if g₁ = 0 then 1 else ‖b₁‖ / ‖g₁‖ + 1))
    have hC : 0 < C := by dsimp only [C]; positivity
    refine ⟨C, hC, fun h hh u _ ↦ ?_⟩
    rw [seqSemiclassical_hMax] at hh
    have hcore := seq_sc_regime_bound h0 h1 (fun q ↦ if |q| < 1 then 2 else -1) u
    have hinv : 1 ≤ 1 / h := (one_le_div hh.1).mpr hh.2.le
    have hdiv : C * seqSobolevSeminorm (fun q ↦ if |q| < 1 then 2 else -1)
        (twoRegimeOp g₀ g₁ (seqWeightOp u)) ≤
        (C / h) * seqSobolevSeminorm (fun q ↦ if |q| < 1 then 2 else -1)
          (twoRegimeOp g₀ g₁ (seqWeightOp u)) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hinv) (apply_nonneg _ _)
    have hgn_eq : seqSemiclassical.graphNorm (fun _ ↦ seqWeightOp) h
        (fun q ↦ if |q| < 1 then 2 else -1) ((fun _ ↦ twoRegimeOp b₀ b₁) h u) =
        seqSemiclassical.graphNorm (fun _ ↦ seqWeightOp) (1 / 2)
          (fun q ↦ if |q| < 1 then 2 else -1) (twoRegimeOp b₀ b₁ u) := rfl
    have hbs_eq : seqSemiclassical.bSobolevNorm h (fun q ↦ if |q| < 1 then 2 else -1)
        ((fun _ ↦ twoRegimeOp g₀ g₁) h (seqWeightOp u)) =
        seqSobolevSeminorm (fun q ↦ if |q| < 1 then 2 else -1)
          (twoRegimeOp g₀ g₁ (seqWeightOp u)) := rfl
    rw [hgn_eq, hbs_eq]
    exact (hcore.trans hdiv).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hC.le hh.1.le) (apply_nonneg _ _)))
  · intro N _ A B G _ hB hG _ hGs hreach
    rcases mem_seqSemiclassical_psiBhOp hB with ⟨b₀, b₁, rfl⟩
    rcases mem_seqSemiclassical_psiBhOp hG with ⟨g₀, g₁, rfl⟩
    have h0 : b₀ ≠ 0 → g₀ ≠ 0 := fun hb ↦ by
      rcases hreach 0 ⟨by simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hb,
          by norm_num⟩ with ⟨t, ht0, _, hseg⟩
      simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hseg 0 ⟨le_rfl, ht0⟩
    have h1 : b₁ ≠ 0 → g₁ ≠ 0 := fun _ ↦ by
      have hg := (SemiclassicalBCalculus.mem_ellipticSet_iff _ _ _ _).mp (hGs rfl)
      simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hg
    let C : ℝ := 2 * ((if g₀ = 0 then 1 else ‖b₀‖ / ‖g₀‖ + 1) +
      (if g₁ = 0 then 1 else ‖b₁‖ / ‖g₁‖ + 1))
    have hC : 0 < C := by dsimp only [C]; positivity
    refine ⟨C, hC, fun h hh u ↦ ?_⟩
    rw [seqSemiclassical_hMax] at hh
    have hcore := seq_sc_regime_bound h0 h1 (fun q ↦ if |q| < 1 then 2 else -1) u
    have hinv : 1 ≤ 1 / h := (one_le_div hh.1).mpr hh.2.le
    have hdiv : C * seqSobolevSeminorm (fun q ↦ if |q| < 1 then 2 else -1)
        (twoRegimeOp g₀ g₁ (seqWeightOp u)) ≤
        (C / h) * seqSobolevSeminorm (fun q ↦ if |q| < 1 then 2 else -1)
          (twoRegimeOp g₀ g₁ (seqWeightOp u)) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hinv) (apply_nonneg _ _)
    have hgn_eq : seqSemiclassical.graphNorm (fun _ ↦ seqWeightOp) h
        (fun q ↦ if |q| < 1 then 2 else -1) ((fun _ ↦ twoRegimeOp b₀ b₁) h u) =
        seqSemiclassical.graphNorm (fun _ ↦ seqWeightOp) (1 / 2)
          (fun q ↦ if |q| < 1 then 2 else -1) (twoRegimeOp b₀ b₁ u) := rfl
    have hbs_eq : seqSemiclassical.bSobolevNorm h (fun q ↦ if |q| < 1 then 2 else -1)
        ((fun _ ↦ twoRegimeOp g₀ g₁) h (seqWeightOp u)) =
        seqSobolevSeminorm (fun q ↦ if |q| < 1 then 2 else -1)
          (twoRegimeOp g₀ g₁ (seqWeightOp u)) := rfl
    rw [hgn_eq, hbs_eq]
    exact (hcore.trans hdiv).trans ((le_add_of_nonneg_right
      (mul_nonneg hC.le (apply_nonneg _ _))).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hC.le hh.1.le) (apply_nonneg _ _))))

/-- Non-tautology witness: on the exact same semiclassical calculus `seqSemiclassical` and group
flow, the zero family `L ≡ 0` refutes `HasSemiclassicalRadialEstimate`. -/
theorem exists_not_hasSemiclassicalRadialEstimate :
    ∃ (S : SemiclassicalBCalculus ℝ ℝ (ℕ →₀ ℂ)) (sourceSet sinkSet : Set ℝ)
      (Φ : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      sourceSet.Nonempty ∧ sinkSet.Nonempty ∧ Disjoint sourceSet sinkSet ∧
      ¬ HasSemiclassicalRadialEstimate S sourceSet sinkSet Φ (fun _ ↦ 0) s 0 := by
  refine ⟨seqSemiclassical, {0}, {1}, fun t x ↦ Real.exp t * x,
    fun q ↦ if |q| < 1 then 2 else -1, ⟨0, rfl⟩, ⟨1, rfl⟩, by simp, fun hrad ↦ ?_⟩
  have hid := seqSemiclassical.id_mem_psiBhOp
  have hell : ∀ q : ℝ, q ∈ seqSemiclassical.ellipticSet 0 (fun _ ↦ LinearMap.id) := fun _ ↦ by
    rw [SemiclassicalBCalculus.mem_ellipticSet_iff, seqSemiclassical.principalSymbol_id]
    exact one_ne_zero
  rcases hrad.source_bound 1 1 zero_lt_one (fun q hq ↦ by simp [Set.mem_singleton_iff.mp hq])
    hid hid hid (fun q _ ↦ hell q) (fun q _ ↦ hell q)
    (exp_reaches_nhds_zero hell) with ⟨C, hC, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hh0 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) seqSemiclassical.hMax := by
    rw [seqSemiclassical_hMax]; norm_num
  have hmem : seqSemiclassical.MemConstBSobolev 1
      ((LinearMap.id (R := ℂ)) (Finsupp.single (2 * k) (1 : ℂ))) := by
    simpa [SemiclassicalBCalculus.MemConstBSobolev, SemiclassicalBCalculus.constBWavefrontSet,
      seqSemiclassical] using seq_even_bWavefront_empty (fun _ ↦ 1) 0 k
  have hraw := hbound (1 / 2) hh0 (Finsupp.single (2 * k) (1 : ℂ)) hmem
  have hle := (seqSemiclassical.bSobolevNorm_le_graphNorm (fun _ ↦ 0) (1 / 2)
    (fun q ↦ if |q| < 1 then 2 else -1)
    ((LinearMap.id (R := ℂ)) (Finsupp.single (2 * k) (1 : ℂ)))).trans hraw
  have hlhs : seqSemiclassical.bSobolevNorm (1 / 2) (fun q ↦ if |q| < 1 then 2 else -1)
      ((LinearMap.id (R := ℂ)) (Finsupp.single (2 * k) (1 : ℂ))) = (1 + 2 * (k : ℝ)) ^ (2 : ℝ) := by
    simp [seqSemiclassical, seqSobolevSeminorm_apply]
  have hrhs_zero : seqSemiclassical.bSobolevNorm (1 / 2) (fun q ↦ if |q| < 1 then 2 else -1)
      ((LinearMap.id (R := ℂ))
        ((0 : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) (Finsupp.single (2 * k) (1 : ℂ)))) = 0 := by
    simp
  have hrhs_u : seqSemiclassical.bSobolevNorm (1 / 2) (fun _ ↦ (-1 : ℝ))
      (Finsupp.single (2 * k) (1 : ℂ)) = (1 + 2 * (k : ℝ)) ^ (-1 : ℝ) := by
    simp [seqSemiclassical, seqSobolevSeminorm_apply]
  rw [hlhs, hrhs_zero, hrhs_u, mul_zero, zero_add] at hle
  have h1k : (1 : ℝ) ≤ 1 + 2 * (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hneg_le : (1 + 2 * (k : ℝ)) ^ (-1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1k (by norm_num)
  have hsq : 1 + 2 * (k : ℝ) ≤ (1 + 2 * (k : ℝ)) ^ (2 : ℝ) := by
    rw [show (1 + 2 * (k : ℝ)) ^ (2 : ℝ) = (1 + 2 * (k : ℝ)) ^ ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    nlinarith
  have hbound2 : 1 + 2 * (k : ℝ) ≤ C * (1 / 2) * 1 :=
    hsq.trans (hle.trans (mul_le_mul_of_nonneg_left hneg_le (by positivity)))
  linarith

/-- Joint `[Nontrivial]` non-vacuity witness for `HasPrincipalTypeBPropagation` on `seqMelrose`
with the genuine group flow `Φ t x = Real.exp t * x` and `L ≠ 0`. -/
theorem exists_nontrivial_hasPrincipalTypeBPropagation :
    ∃ (X Phase Dist BdryDist : Type) (_ : Nontrivial X) (_ : Nontrivial Phase)
      (_ : AddCommGroup Dist) (_ : Module ℂ Dist) (_ : Nontrivial Dist)
      (_ : AddCommGroup BdryDist) (_ : Module ℂ BdryDist) (_ : Nontrivial BdryDist)
      (M : MelroseBCalculus X Phase Dist BdryDist) (Φ : ℝ → Phase → Phase)
      (L : Dist →ₗ[ℂ] Dist),
      (∀ t₁ t₂ q, Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q)) ∧ (∀ q, Φ 0 q = q) ∧
      L ≠ 0 ∧ HasPrincipalTypeBPropagation M Φ L := by
  refine ⟨ℝ, ℝ, ℕ →₀ ℂ, ℂ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    seqMelrose, fun t x ↦ Real.exp t * x, seqWeightOp,
    fun t₁ t₂ x ↦ by dsimp only; rw [Real.exp_add, mul_assoc], fun x ↦ by simp,
    seqWeightOp_ne_zero, ⟨?_⟩⟩
  intro W _ E hreach m ℓ u hLu _
  refine Set.disjoint_left.mpr fun q hwf hqW ↦ ?_
  rcases hreach q hqW with ⟨t, ht0, _, hseg⟩
  have hLwf : q ∈ seqMelrose.constBWavefrontSet m ℓ (seqWeightOp u) := by
    rw [MelroseBCalculus.mem_constBWavefrontSet_iff] at hwf ⊢
    rcases hwf with ⟨hq1, k, hk⟩
    refine ⟨hq1, k, ?_⟩
    simp only [seqWeightOp, seqDiagOp_apply, ne_eq, mul_eq_zero]
    push Not
    refine ⟨?_, hk⟩
    norm_cast
  exact Set.disjoint_left.mp hLu hLwf (by simpa using hseg 0 ⟨le_rfl, ht0⟩)

/-- Non-tautology witness: on the exact same `seqMelrose` and group flow, the zero operator `L = 0`
refutes `HasPrincipalTypeBPropagation`. -/
theorem exists_not_hasPrincipalTypeBPropagation :
    ∃ (M : MelroseBCalculus ℝ ℝ (ℕ →₀ ℂ) ℂ) (Φ : ℝ → ℝ → ℝ),
      ¬ HasPrincipalTypeBPropagation M Φ 0 := by
  refine ⟨seqMelrose, fun t x ↦ Real.exp t * x, fun hprop ↦ ?_⟩
  have hLu : Disjoint (seqMelrose.constBWavefrontSet 0 0
      ((0 : (ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ)) (Finsupp.single 1 1))) Set.univ := by
    rw [LinearMap.zero_apply, MelroseBCalculus.constBWavefrontSet_def,
      seqMelrose.bWavefrontSet_zero]
    exact Set.empty_disjoint _
  have huU : Disjoint (seqMelrose.constBWavefrontSet 0 0 (Finsupp.single 1 1))
      (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
      rw [MelroseBCalculus.mem_constBWavefrontSet_iff] at hq1
      have hab : |q| < 1 / 2 := abs_lt.mpr ⟨by linarith [hq2.1], hq2.2⟩
      linarith [hq1.1]
  have hreach : ReachesBackwardAlong (fun t x : ℝ ↦ Real.exp t * x)
      {1} (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) Set.univ := fun q hq ↦ by
    rcases Set.mem_singleton_iff.mp hq with rfl
    refine ⟨Real.log 4, Real.log_nonneg (by norm_num), ?_, fun _ _ ↦ Set.mem_univ _⟩
    dsimp only
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    constructor <;> norm_num
  exact Set.disjoint_singleton_right.mp (hprop.disjoint_of_reachesBackwardAlong
    hreach 0 0 (Finsupp.single 1 1) hLu huU) (by
      rw [MelroseBCalculus.mem_constBWavefrontSet_iff]
      exact ⟨by norm_num, 0, by simp⟩)

/-- Joint `[Nontrivial]` non-vacuity witness for `HasSemiclassicalPrincipalTypePropagation` on
`seqSemiclassical` with the genuine group flow `Φ t x = Real.exp t * x` and `L ≠ 0`. -/
theorem exists_nontrivial_hasSemiclassicalPrincipalTypePropagation :
    ∃ (X Phase Dist : Type) (_ : Nontrivial X) (_ : Nontrivial Phase)
      (_ : AddCommGroup Dist) (_ : Module ℂ Dist) (_ : Nontrivial Dist)
      (S : SemiclassicalBCalculus X Phase Dist) (Φ : ℝ → Phase → Phase)
      (L : ℝ → (Dist →ₗ[ℂ] Dist)) (s : Phase → ℝ),
      (∀ t₁ t₂ q, Φ (t₁ + t₂) q = Φ t₁ (Φ t₂ q)) ∧ (∀ q, Φ 0 q = q) ∧
      L ≠ 0 ∧ HasSemiclassicalPrincipalTypePropagation S Φ L s := by
  refine ⟨ℝ, ℝ, ℕ →₀ ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, seqSemiclassical, fun t x ↦ Real.exp t * x, fun _ ↦ seqWeightOp,
    fun q ↦ if |q| < 1 then 2 else -1,
    fun t₁ t₂ x ↦ by dsimp only; rw [Real.exp_add, mul_assoc], fun x ↦ by simp,
    fun h ↦ seqWeightOp_ne_zero (congr_fun h 0), ⟨fun N A B G _ hB hG hreach ↦ ?_⟩⟩
  rcases mem_seqSemiclassical_psiBhOp hB with ⟨b₀, b₁, rfl⟩
  rcases mem_seqSemiclassical_psiBhOp hG with ⟨g₀, g₁, rfl⟩
  have h0 : b₀ ≠ 0 → g₀ ≠ 0 := fun hb ↦ by
    rcases hreach 0 (by simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hb) with
      ⟨t, ht0, _, hseg⟩
    simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hseg 0 ⟨le_rfl, ht0⟩
  have h1 : b₁ ≠ 0 → g₁ ≠ 0 := fun hb ↦ by
    rcases hreach 1 (by simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hb) with
      ⟨t, ht0, _, hseg⟩
    simpa [seqSemiclassical, seqMelrose, twoRegimeOp_apply] using hseg 0 ⟨le_rfl, ht0⟩
  let C : ℝ := 2 * ((if g₀ = 0 then 1 else ‖b₀‖ / ‖g₀‖ + 1) +
    (if g₁ = 0 then 1 else ‖b₁‖ / ‖g₁‖ + 1))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun h hh u ↦ ?_⟩
  rw [seqSemiclassical_hMax] at hh
  have hcore := seq_sc_regime_bound h0 h1 (fun q ↦ if |q| < 1 then 2 else -1) u
  have hinv : 1 ≤ 1 / h := (one_le_div hh.1).mpr hh.2.le
  have hdiv : C * seqSobolevSeminorm (fun q ↦ if |q| < 1 then 2 else -1)
      (twoRegimeOp g₀ g₁ (seqWeightOp u)) ≤
      (C / h) * seqSobolevSeminorm (fun q ↦ if |q| < 1 then 2 else -1)
        (twoRegimeOp g₀ g₁ (seqWeightOp u)) := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hinv) (apply_nonneg _ _)
  have hgn_eq : seqSemiclassical.graphNorm (fun _ ↦ seqWeightOp) h
      (fun q ↦ if |q| < 1 then 2 else -1) ((fun _ ↦ twoRegimeOp b₀ b₁) h u) =
      seqSemiclassical.graphNorm (fun _ ↦ seqWeightOp) (1 / 2)
        (fun q ↦ if |q| < 1 then 2 else -1) (twoRegimeOp b₀ b₁ u) := rfl
  have hbs_eq : seqSemiclassical.bSobolevNorm h (fun q ↦ if |q| < 1 then 2 else -1)
      ((fun _ ↦ twoRegimeOp g₀ g₁) h (seqWeightOp u)) =
      seqSobolevSeminorm (fun q ↦ if |q| < 1 then 2 else -1)
        (twoRegimeOp g₀ g₁ (seqWeightOp u)) := rfl
  rw [hgn_eq, hbs_eq]
  exact (hcore.trans hdiv).trans ((le_add_of_nonneg_right
    (mul_nonneg hC.le (apply_nonneg _ _))).trans (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hC.le hh.1.le) (apply_nonneg _ _))))

/-- Non-tautology witness: on the exact same `seqSemiclassical`, group flow, and order `s`, the zero
family `L ≡ 0` refutes `HasSemiclassicalPrincipalTypePropagation`. -/
theorem exists_not_hasSemiclassicalPrincipalTypePropagation :
    ∃ (S : SemiclassicalBCalculus ℝ ℝ (ℕ →₀ ℂ)) (Φ : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      ¬ HasSemiclassicalPrincipalTypePropagation S Φ (fun _ ↦ 0) s := by
  let Φ : ℝ → ℝ → ℝ := fun t x ↦ Real.exp t * x
  refine ⟨seqSemiclassical, Φ, fun q ↦ if |q| < 1 then 2 else -1, fun hp ↦ ?_⟩
  let A₀ := twoRegimeOp 1 0
  let B₀ := twoRegimeOp 0 1
  have hA₀ : A₀ ∈ seqMelrose.psiBOp 0 := by
    simp only [seqMelrose, lt_self_iff_false, ↓reduceIte]; exact ⟨1, 0, rfl⟩
  have hB₀ : B₀ ∈ seqMelrose.psiBOp 0 := by
    simp only [seqMelrose, lt_self_iff_false, ↓reduceIte]; exact ⟨0, 1, rfl⟩
  have hreach : ReachesBackwardAlong Φ
      (seqSemiclassical.operatorMicrosupport fun _ ↦ B₀)
      (seqSemiclassical.ellipticSet 0 fun _ ↦ A₀)
      (seqSemiclassical.ellipticSet 0 fun _ ↦ LinearMap.id) := fun q _ ↦ by
    refine ⟨Real.log (|q| + 2), Real.log_nonneg (by linarith [abs_nonneg q]), ?_, fun _ _ ↦ ?_⟩
    · rw [SemiclassicalBCalculus.mem_ellipticSet_iff]
      have hlt : |Φ (-Real.log (|q| + 2)) q| < 1 := by
        dsimp only [Φ]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
          Real.exp_log (by linarith [abs_nonneg q]), inv_mul_lt_one₀ (by linarith [abs_nonneg q])]
        linarith
      dsimp only [seqSemiclassical, seqMelrose]
      simp [hlt, A₀, twoRegimeOp_apply]
    · rw [SemiclassicalBCalculus.mem_ellipticSet_iff, seqSemiclassical.principalSymbol_id]
      exact one_ne_zero
  rcases hp.bound_of_reachesBackwardAlong 2 (mem_seqSemiclassical_psiBhOp_const hA₀)
    (mem_seqSemiclassical_psiBhOp_const hB₀) seqSemiclassical.id_mem_psiBhOp hreach with
    ⟨C, _, hb⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hh0 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) seqSemiclassical.hMax := by
    rw [seqSemiclassical_hMax]; norm_num
  let u : ℕ →₀ ℂ := Finsupp.single (2 * k + 1) 1
  have hAu0 : A₀ u = 0 := by
    ext n
    by_cases hn : n = 2 * k + 1
    · subst hn; simp [A₀, twoRegimeOp_apply]
    · simp [A₀, u, twoRegimeOp_apply, hn]
  have hBu : B₀ u = u := by
    ext n
    by_cases hn : n = 2 * k + 1
    · subst hn; simp [B₀, u, twoRegimeOp_apply]
    · simp [B₀, u, twoRegimeOp_apply, hn]
  have hraw := hb (1 / 2) hh0 u
  have hle := (seqSemiclassical.bSobolevNorm_le_graphNorm (fun _ ↦ 0) (1 / 2)
    (fun q ↦ if |q| < 1 then 2 else -1) (B₀ u)).trans hraw
  simp only [hBu, hAu0, LinearMap.zero_apply, map_zero, mul_zero, zero_add, add_zero] at hle
  have hlhs : seqSemiclassical.bSobolevNorm (1 / 2) (fun q ↦ if |q| < 1 then 2 else -1) u =
      (2 + 2 * (k : ℝ)) ^ (-1 : ℝ) := by
    simp [u, seqSemiclassical, seqSobolevSeminorm_apply]
    ring_nf
  have hrhs : seqSemiclassical.bSobolevNorm (1 / 2) (fun _ ↦ (-2 : ℝ)) u =
      (2 + 2 * (k : ℝ)) ^ (-2 : ℝ) := by
    simp [u, seqSemiclassical, seqSobolevSeminorm_apply]
    ring_nf
  rw [hlhs, hrhs] at hle
  have hpos : (0 : ℝ) < 2 + 2 * (k : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hpos.le (2 : ℝ))
  rw [mul_assoc, ← Real.rpow_add hpos, ← Real.rpow_add hpos] at hmul
  have hpow1 : (2 + 2 * (k : ℝ)) ^ ((-1 : ℝ) + 2) = 2 + 2 * (k : ℝ) := by norm_num
  have hpow0 : (2 + 2 * (k : ℝ)) ^ ((-2 : ℝ) + 2) = 1 := by norm_num
  rw [hpow1, hpow0, mul_one] at hmul
  linarith

end SequenceModelWitnesses

end PaperLib.Microlocal

end
