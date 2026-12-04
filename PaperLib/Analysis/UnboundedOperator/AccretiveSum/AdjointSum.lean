/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Basic
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

import PaperLib.Analysis.UnboundedOperator.AccretiveSum.Relation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Adjoints of Sums of M-Accretive and Weakly Intertwined Unbounded Operators

This module establishes the WOT-intertwining adjoint-of-sum theorem together with its automatic
regularity criterion and its specialization to m-accretive operators with commuting resolvents:

1. **General adjoint inclusion**: `S† + T† ≤ (S + T)†`, closability of `S† + T†`, and
   `(S† + T†).closure ≤ (S + T)†` whenever `dom(S) ∩ dom(T)` is dense.
2. **WOT-intertwining adjoint-of-sum theorem**: under weak-operator-topology intertwining
   `L_ε S ⊆ S R_ε + K_ε`, `L_ε T ⊆ T R_ε + K̃_ε` with `L_ε → 1`, `R_ε → 1`, `K_ε, K̃_ε → 0`
   and the domain-regularity inclusion `L_ε†[dom((S+T)†)] ⊆ dom(S†) ∩ dom(T†)`, one has
   `(S + T)† = (S† + T†).closure`; moreover, boundedness of `S R_ε` together with `dom(S) ∩ dom(T)`
   being a core for `T` yields the regularity inclusion automatically.
3. **Resolvent-commuting m-accretive operators**: `(1 + S)⁻¹ (1 + T)⁻¹ = (1 + T)⁻¹ (1 + S)⁻¹`
   propagates to `(1 + ε S)⁻¹ T ⊆ T (1 + ε S)⁻¹` for all `ε > 0`, implies `dom(S) ∩ dom(T)` is
   a dense core for `T`, and yields `(S + T)† = (S† + T†).closure`.

## Main results

* `PaperLib.LinearPMap.adjoint_add_le_adjoint`, `PaperLib.LinearPMap.isClosable_adjoint_add`,
  `PaperLib.LinearPMap.closure_adjoint_add_le_adjoint`.
* `PaperLib.LinearPMap.adjoint_add_eq_closure_of_wot_intertwining`,
  `PaperLib.LinearPMap.adjoint_mem_domain_of_wot_intertwining`,
  `PaperLib.LinearPMap.adjoint_add_eq_closure_of_wot_intertwining_of_core`.
* `PaperLib.LinearPMap.invAddSmul_commute_of_commute`,
  `PaperLib.LinearPMap.invAddSmul_pcomp_le_of_commute`,
  `PaperLib.LinearPMap.hasCore_inf_domain_of_commute`,
  `PaperLib.LinearPMap.dense_inf_domain_of_commute`,
  `PaperLib.LinearPMap.adjoint_add_eq_closure_of_commute`.

## References

* Tosio Kato, *Perturbation Theory for Linear Operators*, Springer, 1995.
  DOI: `10.1007/978-3-642-66282-9`.
* Joachim Weidmann, *Linear Operators in Hilbert Spaces*, Graduate Texts in Mathematics, vol. 68,
  Springer, 1980.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace LinearPMap

namespace PaperLib.LinearPMap

open _root_.LinearPMap

section AdjointInclusion

variable {𝕜 H₀ H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]

/-- For densely intersected domains, `S† + T† ≤ (S + T)†`. -/
theorem adjoint_add_le_adjoint {S T : H₀ →ₗ.[𝕜] H₁}
    (hd : Dense ((S.domain ⊓ T.domain : Submodule 𝕜 H₀) : Set H₀)) :
    S† + T† ≤ (S + T)† := by
  have hdS : Dense (S.domain : Set H₀) := hd.mono inf_le_left
  have hdT : Dense (T.domain : Set H₀) := hd.mono inf_le_right
  have hdST : Dense ((S + T).domain : Set H₀) := by
    simpa only [add_domain] using hd
  have hfa : (S + T).IsFormalAdjoint (S† + T†) :=
    ((adjoint_isFormalAdjoint hdS).symm).add ((adjoint_isFormalAdjoint hdT).symm)
  exact hfa.le_adjoint hdST

/-- When `dom(S) ∩ dom(T)` is dense, `S† + T†` is closable. -/
theorem isClosable_adjoint_add {S T : H₀ →ₗ.[𝕜] H₁}
    (hd : Dense ((S.domain ⊓ T.domain : Submodule 𝕜 H₀) : Set H₀)) :
    (S† + T†).IsClosable := by
  have hdST : Dense ((S + T).domain : Set H₀) := by
    simpa only [add_domain] using hd
  exact (adjoint_isClosed hdST).isClosable.leIsClosable (adjoint_add_le_adjoint hd)

/-- When `dom(S) ∩ dom(T)` is dense, `(S† + T†).closure ≤ (S + T)†`. -/
theorem closure_adjoint_add_le_adjoint {S T : H₀ →ₗ.[𝕜] H₁}
    (hd : Dense ((S.domain ⊓ T.domain : Submodule 𝕜 H₀) : Set H₀)) :
    (S† + T†).closure ≤ (S + T)† := by
  have hdST : Dense ((S + T).domain : Set H₀) := by
    simpa only [add_domain] using hd
  have hcl : (S + T)†.IsClosed := adjoint_isClosed hdST
  simpa only [hcl.closure_eq] using hcl.isClosable.closure_mono (adjoint_add_le_adjoint hd)

end AdjointInclusion

section WOTIntertwining

variable {𝕜 H₀ H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]

/-- **WOT intertwining adjoint-of-sum theorem.** Let `S, T : H₀ →ₗ.[𝕜] H₁`
have dense common domain `dom(S) ∩ dom(T)`. Suppose bounded operator families `L ε : H₁ →L[𝕜] H₁`,
`R ε : H₀ →L[𝕜] H₀`, and `K ε, Ktilde ε : H₀ →L[𝕜] H₁` satisfy `L ε → 1`, `R ε → 1`, and
`K ε, Ktilde ε → 0` in the weak operator topology as `ε → 0⁺`, together with the intertwining
inclusions `L ε ∘ S ≤ S ∘ R ε + K ε`, `L ε ∘ T ≤ T ∘ R ε + Ktilde ε`, and the regularity
inclusion `(L ε)†[dom((S+T)†)] ⊆ dom(S†) ∩ dom(T†)` for all `ε > 0`. Then
`(S + T)† = (S† + T†).closure`. -/
theorem adjoint_add_eq_closure_of_wot_intertwining {S T : H₀ →ₗ.[𝕜] H₁}
    (hd : Dense ((S.domain ⊓ T.domain : Submodule 𝕜 H₀) : Set H₀))
    (L : ℝ → H₁ →L[𝕜] H₁) (R : ℝ → H₀ →L[𝕜] H₀) (K Ktilde : ℝ → H₀ →L[𝕜] H₁)
    (hL_wot : ∀ x y : H₁, Tendsto (fun eps ↦ ⟪y, L eps x⟫_𝕜) (𝓝[>] 0) (𝓝 ⟪y, x⟫_𝕜))
    (hR_wot : ∀ x y : H₀, Tendsto (fun eps ↦ ⟪y, R eps x⟫_𝕜) (𝓝[>] 0) (𝓝 ⟪y, x⟫_𝕜))
    (hK_wot : ∀ (x : H₀) (y : H₁), Tendsto (fun eps ↦ ⟪y, K eps x⟫_𝕜) (𝓝[>] 0) (𝓝 0))
    (hKtilde_wot : ∀ (x : H₀) (y : H₁), Tendsto (fun eps ↦ ⟪y, Ktilde eps x⟫_𝕜) (𝓝[>] 0) (𝓝 0))
    (hLS : ∀ eps > 0, pcomp ((L eps : H₁ →ₗ[𝕜] H₁).toPMap ⊤) S ≤
      pcomp S ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤) + ((K eps : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
    (hLT : ∀ eps > 0, pcomp ((L eps : H₁ →ₗ[𝕜] H₁).toPMap ⊤) T ≤
      pcomp T ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤) + ((Ktilde eps : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
    (hreg : ∀ eps > 0, ∀ u ∈ (S + T)†.domain, (L eps).adjoint u ∈ S†.domain ⊓ T†.domain) :
    (S + T)† = (S† + T†).closure := by
  have hdS : Dense (S.domain : Set H₀) := hd.mono inf_le_left
  have hdT : Dense (T.domain : Set H₀) := hd.mono inf_le_right
  have hdST : Dense ((S + T).domain : Set H₀) := by
    simpa only [add_domain] using hd
  have hclos : (S† + T†).IsClosable := isClosable_adjoint_add hd
  refine le_antisymm ?_ (closure_adjoint_add_le_adjoint hd)
  refine le_of_le_graph ?_
  rw [← hclos.graph_closure_eq_closure_graph]
  rintro ⟨u, w⟩ huw
  obtain ⟨u', rfl, rfl⟩ := (S + T)†.mem_graph_iff.mp huw
  rw [← Submodule.adjoint_adjoint (S† + T†).graph.topologicalClosure
    (S† + T†).graph.isClosed_topologicalClosure.isComplete, Submodule.mem_adjoint_iff]
  rintro a b hab
  rw [Submodule.adjoint_topologicalClosure] at hab
  let ueps : ∀ (eps : ℝ), 0 < eps → (S† + T†).domain := fun eps heps ↦
    ⟨(L eps).adjoint (u' : H₁), hreg eps heps (u' : H₁) u'.2⟩
  have heval_ueps : ∀ (eps : ℝ) (heps : 0 < eps),
      (S† + T†) (ueps eps heps) =
        (R eps).adjoint ((S + T)† u') + ((K eps + Ktilde eps).adjoint) (u' : H₁) := by
    intro eps heps
    refine hd.eq_of_inner_left 𝕜 fun v hv ↦ ?_
    have hvS : v ∈ S.domain := hv.1
    have hvT : v ∈ T.domain := hv.2
    have hvLS : v ∈ (pcomp ((L eps : H₁ →ₗ[𝕜] H₁).toPMap ⊤) S).domain := by
      simpa only [continuousLinearMap_pcomp_domain] using hvS
    have hvLT : v ∈ (pcomp ((L eps : H₁ →ₗ[𝕜] H₁).toPMap ⊤) T).domain := by
      simpa only [continuousLinearMap_pcomp_domain] using hvT
    have hvSR : v ∈ (pcomp S ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).domain :=
      (Submodule.mem_inf.mp ((hLS eps heps).1 hvLS)).1
    have hvTR : v ∈ (pcomp T ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).domain :=
      (Submodule.mem_inf.mp ((hLT eps heps).1 hvLT)).1
    have hRS : R eps v ∈ S.domain := (mem_pcomp_continuousLinearMap_domain S (R eps) v).mp hvSR
    have hRT : R eps v ∈ T.domain := (mem_pcomp_continuousLinearMap_domain T (R eps) v).mp hvTR
    have hEqS : L eps (S ⟨v, hvS⟩) = S ⟨R eps v, hRS⟩ + K eps v := by
      have h := (hLS eps heps).2 (x := ⟨v, hvLS⟩)
        (y := ⟨v, Submodule.mem_inf.mpr ⟨hvSR, trivial⟩⟩) rfl
      have h_rhs : (pcomp S ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤) +
          ((K eps : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
          ⟨v, Submodule.mem_inf.mpr ⟨hvSR, trivial⟩⟩ =
          pcomp S ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤) ⟨v, hvSR⟩ + K eps v := rfl
      rw [continuousLinearMap_pcomp_apply] at h
      rw [pcomp_continuousLinearMap_apply] at h_rhs
      exact h.trans h_rhs
    have hEqT : L eps (T ⟨v, hvT⟩) = T ⟨R eps v, hRT⟩ + Ktilde eps v := by
      have h := (hLT eps heps).2 (x := ⟨v, hvLT⟩)
        (y := ⟨v, Submodule.mem_inf.mpr ⟨hvTR, trivial⟩⟩) rfl
      have h_rhs : (pcomp T ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤) +
          ((Ktilde eps : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
          ⟨v, Submodule.mem_inf.mpr ⟨hvTR, trivial⟩⟩ =
          pcomp T ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤) ⟨v, hvTR⟩ + Ktilde eps v := rfl
      rw [continuousLinearMap_pcomp_apply] at h
      rw [pcomp_continuousLinearMap_apply] at h_rhs
      exact h.trans h_rhs
    have hfa_st : ⟪(S† + T†) (ueps eps heps), v⟫_𝕜 =
        ⟪(ueps eps heps : H₁), (S + T) ⟨v, hv⟩⟫_𝕜 := by
      rw [_root_.LinearPMap.add_apply, inner_add_left]
      have hS1 := (adjoint_isFormalAdjoint hdS)
        ⟨(ueps eps heps : H₁), (ueps eps heps).2.1⟩ ⟨v, hvS⟩
      have hT1 := (adjoint_isFormalAdjoint hdT)
        ⟨(ueps eps heps : H₁), (ueps eps heps).2.2⟩ ⟨v, hvT⟩
      rw [hS1, hT1, ← inner_add_right]
      rfl
    have hadj_st := (adjoint_isFormalAdjoint hdST) u' ⟨R eps v, ⟨hRS, hRT⟩⟩
    calc ⟪(S† + T†) (ueps eps heps), v⟫_𝕜
        = ⟪(L eps).adjoint (u' : H₁), S ⟨v, hvS⟩ + T ⟨v, hvT⟩⟫_𝕜 := hfa_st
      _ = ⟪(u' : H₁), L eps (S ⟨v, hvS⟩) + L eps (T ⟨v, hvT⟩)⟫_𝕜 := by
          rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.map_add]
      _ = ⟪(u' : H₁), (S + T) ⟨R eps v, ⟨hRS, hRT⟩⟩ + (K eps + Ktilde eps) v⟫_𝕜 := by
          rw [hEqS, hEqT]
          congr 1
          change S ⟨R eps v, hRS⟩ + K eps v + (T ⟨R eps v, hRT⟩ + Ktilde eps v) =
            (S ⟨R eps v, hRS⟩ + T ⟨R eps v, hRT⟩) + (K eps v + Ktilde eps v)
          abel
      _ = ⟪(R eps).adjoint ((S + T)† u') + (K eps + Ktilde eps).adjoint (u' : H₁), v⟫_𝕜 := by
          rw [inner_add_right, ← hadj_st, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.adjoint_inner_left, inner_add_left]
  have hlim_zero : Tendsto
      (fun eps : ℝ ↦ ⟪(R eps).adjoint ((S + T)† u') + (K eps + Ktilde eps).adjoint (u' : H₁), a⟫_𝕜 -
        ⟪(L eps).adjoint (u' : H₁), b⟫_𝕜)
      (𝓝[>] 0) (𝓝 (⟪(S + T)† u', a⟫_𝕜 - ⟪(u' : H₁), b⟫_𝕜)) := by
    have hRlim : Tendsto (fun eps : ℝ ↦ ⟪(R eps).adjoint ((S + T)† u'), a⟫_𝕜)
        (𝓝[>] 0) (𝓝 ⟪(S + T)† u', a⟫_𝕜) := by
      simpa only [ContinuousLinearMap.adjoint_inner_left] using hR_wot a ((S + T)† u')
    have hKlim : Tendsto (fun eps : ℝ ↦ ⟪(K eps + Ktilde eps).adjoint (u' : H₁), a⟫_𝕜)
        (𝓝[>] 0) (𝓝 0) := by
      have hsum : (fun eps : ℝ ↦ ⟪(K eps + Ktilde eps).adjoint (u' : H₁), a⟫_𝕜) =
          fun eps : ℝ ↦ ⟪(u' : H₁), K eps a⟫_𝕜 + ⟪(u' : H₁), Ktilde eps a⟫_𝕜 := by
        funext eps
        rw [ContinuousLinearMap.adjoint_inner_left, _root_.add_apply, inner_add_right]
      rw [hsum]
      simpa only [add_zero] using (hK_wot a (u' : H₁)).add (hKtilde_wot a (u' : H₁))
    have hLlim : Tendsto (fun eps : ℝ ↦ ⟪(L eps).adjoint (u' : H₁), b⟫_𝕜)
        (𝓝[>] 0) (𝓝 ⟪(u' : H₁), b⟫_𝕜) := by
      simpa only [ContinuousLinearMap.adjoint_inner_left] using hL_wot b (u' : H₁)
    have hleft : Tendsto (fun eps : ℝ ↦
        ⟪(R eps).adjoint ((S + T)† u') + (K eps + Ktilde eps).adjoint (u' : H₁), a⟫_𝕜)
        (𝓝[>] 0) (𝓝 ⟪(S + T)† u', a⟫_𝕜) := by
      simp only [inner_add_left]
      simpa only [add_zero] using hRlim.add hKlim
    exact hleft.sub hLlim
  have hev_eq0 : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      ⟪(R eps).adjoint ((S + T)† u') + (K eps + Ktilde eps).adjoint (u' : H₁), a⟫_𝕜 -
        ⟪(L eps).adjoint (u' : H₁), b⟫_𝕜 = 0 := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have hepspos : 0 < eps := heps
    have hmemG := (S† + T†).mem_graph (ueps eps hepspos)
    have h0 := (Submodule.mem_adjoint_iff _ _).mp hab _ _ hmemG
    rw [heval_ueps eps hepspos] at h0
    exact h0
  have heq0 : ⟪(S + T)† u', a⟫_𝕜 - ⟪(u' : H₁), b⟫_𝕜 = 0 :=
    tendsto_nhds_unique (hlim_zero.congr' (hev_eq0.mono fun _ h ↦ h)) tendsto_const_nhds
  have heq_conj := congrArg (starRingEnd 𝕜) heq0
  dsimp only at heq_conj ⊢
  rw [_root_.map_sub, inner_conj_symm, inner_conj_symm, _root_.map_zero] at heq_conj
  linear_combination -heq_conj

/-- **Automatic regularity criterion.** In
`adjoint_add_eq_closure_of_wot_intertwining`, if `dom(S) ∩ dom(T)` is dense and a core for `T`,
and `S R` is bounded on its domain, then `L†[dom((S+T)†)] ⊆ dom(S†) ∩ dom(T†)` holds
automatically. -/
theorem adjoint_mem_domain_of_wot_intertwining {S T : H₀ →ₗ.[𝕜] H₁}
    (hd : Dense ((S.domain ⊓ T.domain : Submodule 𝕜 H₀) : Set H₀))
    (hcore : T.HasCore (S.domain ⊓ T.domain))
    {L : H₁ →L[𝕜] H₁} {R : H₀ →L[𝕜] H₀} {K Ktilde : H₀ →L[𝕜] H₁}
    (hLS : pcomp ((L : H₁ →ₗ[𝕜] H₁).toPMap ⊤) S ≤
      pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) + ((K : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
    (hLT : pcomp ((L : H₁ →ₗ[𝕜] H₁).toPMap ⊤) T ≤
      pcomp T ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) + ((Ktilde : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
    (hSR_bdd : ∃ C : ℝ, ∀ x : (pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).domain,
      ‖pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) x‖ ≤ C * ‖(x : H₀)‖)
    {u : H₁} (hu : u ∈ (S + T)†.domain) :
    L.adjoint u ∈ S†.domain ⊓ T†.domain := by
  have hdS : Dense (S.domain : Set H₀) := hd.mono inf_le_left
  have hdST : Dense ((S + T).domain : Set H₀) := by
    simpa only [add_domain] using hd
  obtain ⟨C, hC⟩ := hSR_bdd
  have huS : L.adjoint u ∈ S†.domain := by
    rw [mem_adjoint_domain_iff]
    refine AddMonoidHomClass.continuous_of_bound ((innerₛₗ 𝕜 (L.adjoint u)).comp S.toFun)
      (‖u‖ * (|C| + ‖K‖)) fun x ↦ ?_
    have hxLS : (x : H₀) ∈ (pcomp ((L : H₁ →ₗ[𝕜] H₁).toPMap ⊤) S).domain := by
      simpa only [continuousLinearMap_pcomp_domain] using x.2
    have hxSR : (x : H₀) ∈ (pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).domain :=
      (Submodule.mem_inf.mp (hLS.1 hxLS)).1
    have hEqS : L (S x) = pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) ⟨(x : H₀), hxSR⟩ + K (x : H₀) := by
      have h := hLS.2 (x := ⟨(x : H₀), hxLS⟩)
        (y := ⟨(x : H₀), Submodule.mem_inf.mpr ⟨hxSR, trivial⟩⟩) rfl
      have h_rhs : (pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) + ((K : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
          ⟨(x : H₀), Submodule.mem_inf.mpr ⟨hxSR, trivial⟩⟩ =
          pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) ⟨(x : H₀), hxSR⟩ + K (x : H₀) := rfl
      rw [continuousLinearMap_pcomp_apply] at h
      exact h.trans h_rhs
    have hbd_L : ‖L (S x)‖ ≤ (|C| + ‖K‖) * ‖(x : H₀)‖ := by
      rw [hEqS]
      calc ‖pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) ⟨(x : H₀), hxSR⟩ + K (x : H₀)‖
          ≤ ‖pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) ⟨(x : H₀), hxSR⟩‖ + ‖K (x : H₀)‖ :=
            norm_add_le _ _
        _ ≤ C * ‖(x : H₀)‖ + ‖K‖ * ‖(x : H₀)‖ :=
            add_le_add (hC ⟨(x : H₀), hxSR⟩) (K.le_opNorm _)
        _ ≤ |C| * ‖(x : H₀)‖ + ‖K‖ * ‖(x : H₀)‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)) le_rfl
        _ = (|C| + ‖K‖) * ‖(x : H₀)‖ := by ring
    change ‖⟪L.adjoint u, S x⟫_𝕜‖ ≤ ‖u‖ * (|C| + ‖K‖) * ‖x‖
    rw [ContinuousLinearMap.adjoint_inner_left]
    calc ‖⟪u, L (S x)⟫_𝕜‖ ≤ ‖u‖ * ‖L (S x)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * ((|C| + ‖K‖) * ‖(x : H₀)‖) := mul_le_mul_of_nonneg_left hbd_L (norm_nonneg _)
      _ = ‖u‖ * (|C| + ‖K‖) * ‖x‖ := by rw [show ‖(x : H₀)‖ = ‖x‖ from rfl, mul_assoc]
  refine ⟨huS, ?_⟩
  let w : H₀ :=
    R.adjoint ((S + T)† ⟨u, hu⟩) + (K + Ktilde).adjoint u - S† ⟨L.adjoint u, huS⟩
  have hw_core : ∀ v : (S.domain ⊓ T.domain : Submodule 𝕜 H₀),
      ⟪w, (v : H₀)⟫_𝕜 = ⟪L.adjoint u, T ⟨(v : H₀), v.2.2⟩⟫_𝕜 := by
    intro v
    have hvS : (v : H₀) ∈ S.domain := v.2.1
    have hvT : (v : H₀) ∈ T.domain := v.2.2
    have hvLS : (v : H₀) ∈ (pcomp ((L : H₁ →ₗ[𝕜] H₁).toPMap ⊤) S).domain := by
      simpa only [continuousLinearMap_pcomp_domain] using hvS
    have hvLT : (v : H₀) ∈ (pcomp ((L : H₁ →ₗ[𝕜] H₁).toPMap ⊤) T).domain := by
      simpa only [continuousLinearMap_pcomp_domain] using hvT
    have hvSR : (v : H₀) ∈ (pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).domain :=
      (Submodule.mem_inf.mp (hLS.1 hvLS)).1
    have hvTR : (v : H₀) ∈ (pcomp T ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).domain :=
      (Submodule.mem_inf.mp (hLT.1 hvLT)).1
    have hRS : R (v : H₀) ∈ S.domain :=
      (mem_pcomp_continuousLinearMap_domain S R (v : H₀)).mp hvSR
    have hRT : R (v : H₀) ∈ T.domain :=
      (mem_pcomp_continuousLinearMap_domain T R (v : H₀)).mp hvTR
    have hEqS : L (S ⟨(v : H₀), hvS⟩) = S ⟨R (v : H₀), hRS⟩ + K (v : H₀) := by
      have h := hLS.2 (x := ⟨(v : H₀), hvLS⟩)
        (y := ⟨(v : H₀), Submodule.mem_inf.mpr ⟨hvSR, trivial⟩⟩) rfl
      have h_rhs : (pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) + ((K : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
          ⟨(v : H₀), Submodule.mem_inf.mpr ⟨hvSR, trivial⟩⟩ =
          pcomp S ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) ⟨(v : H₀), hvSR⟩ + K (v : H₀) := rfl
      rw [continuousLinearMap_pcomp_apply] at h
      rw [pcomp_continuousLinearMap_apply] at h_rhs
      exact h.trans h_rhs
    have hEqT : L (T ⟨(v : H₀), hvT⟩) = T ⟨R (v : H₀), hRT⟩ + Ktilde (v : H₀) := by
      have h := hLT.2 (x := ⟨(v : H₀), hvLT⟩)
        (y := ⟨(v : H₀), Submodule.mem_inf.mpr ⟨hvTR, trivial⟩⟩) rfl
      have h_rhs : (pcomp T ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) + ((Ktilde : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
          ⟨(v : H₀), Submodule.mem_inf.mpr ⟨hvTR, trivial⟩⟩ =
          pcomp T ((R : H₀ →ₗ[𝕜] H₀).toPMap ⊤) ⟨(v : H₀), hvTR⟩ + Ktilde (v : H₀) := rfl
      rw [continuousLinearMap_pcomp_apply] at h
      rw [pcomp_continuousLinearMap_apply] at h_rhs
      exact h.trans h_rhs
    have hadj_st := (adjoint_isFormalAdjoint hdST) ⟨u, hu⟩ ⟨R (v : H₀), ⟨hRS, hRT⟩⟩
    have hadj_s := (adjoint_isFormalAdjoint hdS) ⟨L.adjoint u, huS⟩ ⟨(v : H₀), hvS⟩
    calc ⟪w, (v : H₀)⟫_𝕜
        = ⟪R.adjoint ((S + T)† ⟨u, hu⟩), (v : H₀)⟫_𝕜 + ⟪(K + Ktilde).adjoint u, (v : H₀)⟫_𝕜 -
            ⟪S† ⟨L.adjoint u, huS⟩, (v : H₀)⟫_𝕜 := by
          dsimp only [w]
          rw [inner_sub_left, inner_add_left]
      _ = ⟪(S + T)† ⟨u, hu⟩, R (v : H₀)⟫_𝕜 + ⟪u, (K + Ktilde) (v : H₀)⟫_𝕜 -
            ⟪L.adjoint u, S ⟨(v : H₀), hvS⟩⟫_𝕜 := by
          rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
            hadj_s]
      _ = ⟪u, (S + T) ⟨R (v : H₀), ⟨hRS, hRT⟩⟩ + (K (v : H₀) + Ktilde (v : H₀))⟫_𝕜 -
            ⟪u, L (S ⟨(v : H₀), hvS⟩)⟫_𝕜 := by
          rw [hadj_st, _root_.add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_left]
          dsimp only
          rw [inner_add_right, inner_add_right]
      _ = ⟪u, L (S ⟨(v : H₀), hvS⟩) + L (T ⟨(v : H₀), hvT⟩)⟫_𝕜 -
            ⟪u, L (S ⟨(v : H₀), hvS⟩)⟫_𝕜 := by
          congr 2
          rw [hEqS, hEqT]
          change (S ⟨R (v : H₀), hRS⟩ + T ⟨R (v : H₀), hRT⟩) + (K (v : H₀) + Ktilde (v : H₀)) =
            (S ⟨R (v : H₀), hRS⟩ + K (v : H₀)) + (T ⟨R (v : H₀), hRT⟩ + Ktilde (v : H₀))
          abel
      _ = ⟪L.adjoint u, T ⟨(v : H₀), hvT⟩⟫_𝕜 := by
          rw [inner_add_right, add_sub_cancel_left, ContinuousLinearMap.adjoint_inner_left]
  let s : Set (H₀ × H₁) := {p : H₀ × H₁ | ⟪w, p.1⟫_𝕜 = ⟪L.adjoint u, p.2⟫_𝕜}
  have hs_closed : _root_.IsClosed s :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have hs_sub : ((T.domRestrict (S.domain ⊓ T.domain)).graph : Set (H₀ × H₁)) ⊆ s := by
    rintro ⟨a, b⟩ hab
    obtain ⟨x, rfl, rfl⟩ := (T.domRestrict (S.domain ⊓ T.domain)).mem_graph_iff.mp hab
    have hxInf : (x : H₀) ∈ S.domain ⊓ T.domain := (Submodule.mem_inf.mp x.2).1
    have hxT : (x : H₀) ∈ T.domain := (Submodule.mem_inf.mp x.2).2
    have hdom_eval : (T.domRestrict (S.domain ⊓ T.domain)) x = T ⟨(x : H₀), hxT⟩ :=
      domRestrict_apply rfl
    change ⟪w, (x : H₀)⟫_𝕜 = ⟪L.adjoint u, (T.domRestrict (S.domain ⊓ T.domain)) x⟫_𝕜
    rw [hdom_eval]
    exact hw_core ⟨(x : H₀), hxInf⟩
  have hgraph_sub := hcore.graph_subset_of_isClosed hs_closed hs_sub
  refine mem_adjoint_domain_of_exists (L.adjoint u) ⟨w, fun x ↦ ?_⟩
  exact hgraph_sub (T.mem_graph x)

/-- Combined WOT-intertwining adjoint-of-sum theorem:
if `dom(S) ∩ dom(T)` is dense and a core for `T`, `S R_ε` is bounded for each `ε > 0`, and
`L_ε, R_ε, K_ε, K̃_ε` intertwine `S` and `T` with `L_ε → 1`, `R_ε → 1`, `K_ε, K̃_ε → 0` in WOT,
then `(S + T)† = (S† + T†).closure`. -/
theorem adjoint_add_eq_closure_of_wot_intertwining_of_core {S T : H₀ →ₗ.[𝕜] H₁}
    (hd : Dense ((S.domain ⊓ T.domain : Submodule 𝕜 H₀) : Set H₀))
    (hcore : T.HasCore (S.domain ⊓ T.domain))
    (L : ℝ → H₁ →L[𝕜] H₁) (R : ℝ → H₀ →L[𝕜] H₀) (K Ktilde : ℝ → H₀ →L[𝕜] H₁)
    (hL_wot : ∀ x y : H₁, Tendsto (fun eps ↦ ⟪y, L eps x⟫_𝕜) (𝓝[>] 0) (𝓝 ⟪y, x⟫_𝕜))
    (hR_wot : ∀ x y : H₀, Tendsto (fun eps ↦ ⟪y, R eps x⟫_𝕜) (𝓝[>] 0) (𝓝 ⟪y, x⟫_𝕜))
    (hK_wot : ∀ (x : H₀) (y : H₁), Tendsto (fun eps ↦ ⟪y, K eps x⟫_𝕜) (𝓝[>] 0) (𝓝 0))
    (hKtilde_wot : ∀ (x : H₀) (y : H₁), Tendsto (fun eps ↦ ⟪y, Ktilde eps x⟫_𝕜) (𝓝[>] 0) (𝓝 0))
    (hLS : ∀ eps > 0, pcomp ((L eps : H₁ →ₗ[𝕜] H₁).toPMap ⊤) S ≤
      pcomp S ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤) + ((K eps : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
    (hLT : ∀ eps > 0, pcomp ((L eps : H₁ →ₗ[𝕜] H₁).toPMap ⊤) T ≤
      pcomp T ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤) + ((Ktilde eps : H₀ →ₗ[𝕜] H₁).toPMap ⊤))
    (hSR_bdd : ∀ eps > 0, ∃ C : ℝ, ∀ x : (pcomp S ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤)).domain,
      ‖pcomp S ((R eps : H₀ →ₗ[𝕜] H₀).toPMap ⊤) x‖ ≤ C * ‖(x : H₀)‖) :
    (S + T)† = (S† + T†).closure :=
  adjoint_add_eq_closure_of_wot_intertwining hd L R K Ktilde hL_wot hR_wot hK_wot hKtilde_wot
    hLS hLT fun eps heps _ hu ↦
      adjoint_mem_domain_of_wot_intertwining hd hcore (hLS eps heps) (hLT eps heps)
        (hSR_bdd eps heps) hu

end WOTIntertwining

section ResolventCommutingSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Resolvent commutation propagation.** If `S : H →ₗ.[ℝ] H` is m-accretive and
`B : H →L[ℝ] H` commutes with `(1 + S)⁻¹ = invAddSmul S 1`, then `B` commutes with
`(1 + eps S)⁻¹ = invAddSmul S eps` for all `eps > 0`. -/
theorem invAddSmul_commute_of_commute {S : H →ₗ.[ℝ] H} (hS : IsMAccretive S) (B : H →L[ℝ] H)
    (hcomm : B ∘L invAddSmul S 1 = invAddSmul S 1 ∘L B) {eps : ℝ} (heps : 0 < eps) :
    B ∘L invAddSmul S eps = invAddSmul S eps ∘L B := by
  let U : H →L[ℝ] H := ContinuousLinearMap.id ℝ H + (eps⁻¹ - 1) • invAddSmul S 1
  have hU_inj : Function.Injective U := by
    intro z₁ z₂ hz
    rw [← sub_eq_zero, ← U.map_sub] at hz
    set z := z₁ - z₂
    let w : S.domain := ⟨invAddSmul S 1 z, invAddSmul_mem_domain hS one_pos z⟩
    have hzw : (w : H) + S w = z := by
      simpa only [one_smul] using invAddSmul_add_smul_apply hS one_pos z
    have hUeq : U z = eps⁻¹ • ((w : H) + eps • S w) := by
      simp only [U, _root_.add_apply, ContinuousLinearMap.coe_id', id_eq, _root_.smul_apply]
      have hw_def : invAddSmul S 1 z = (w : H) := rfl
      rw [hw_def, ← hzw]
      change (w : H) + S w + (eps⁻¹ - 1) • (w : H) = eps⁻¹ • ((w : H) + eps • S w)
      rw [smul_add, smul_smul, inv_mul_cancel₀ heps.ne', one_smul]
      module
    have hw0_eq : (w : H) + eps • S w = 0 :=
      smul_right_injective H (inv_ne_zero heps.ne')
        (hUeq.symm.trans (hz.trans (smul_zero _).symm))
    have hw0 : (w : H) = 0 := by
      have hleft := invAddSmul_apply_add_smul hS heps w
      rw [hw0_eq, ContinuousLinearMap.map_zero] at hleft
      exact hleft.symm
    have hwsub : w = 0 := Subtype.ext hw0
    have hz0 : z = 0 := by
      rw [← hzw, hwsub, ZeroMemClass.coe_zero, _root_.LinearPMap.map_zero, add_zero]
    exact sub_eq_zero.mp hz0
  have hU_comm : B ∘L U = U ∘L B := by
    ext x
    simp only [U, ContinuousLinearMap.comp_apply, _root_.add_apply, ContinuousLinearMap.coe_id',
      id_eq, _root_.smul_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    have hcx : B (invAddSmul S 1 x) = invAddSmul S 1 (B x) := DFunLike.congr_fun hcomm x
    rw [hcx]
  have hU_inv : ∀ y : H, U (invAddSmul S eps y) = eps⁻¹ • invAddSmul S 1 y := by
    intro y
    let x : S.domain := ⟨invAddSmul S eps y, invAddSmul_mem_domain hS heps y⟩
    have hxy : (x : H) + eps • S x = y := invAddSmul_add_smul_apply hS heps y
    have h1 : eps⁻¹ • invAddSmul S 1 y =
        invAddSmul S 1 ((x : H) + S x + (eps⁻¹ - 1) • (x : H)) := by
      rw [← ContinuousLinearMap.map_smul, ← hxy]
      congr 1
      rw [smul_add, smul_smul, inv_mul_cancel₀ heps.ne', one_smul]
      module
    rw [h1, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    have hx1 : invAddSmul S 1 ((x : H) + S x) = (x : H) := by
      simpa only [one_smul] using invAddSmul_apply_add_smul hS one_pos x
    rw [hx1]
    rfl
  ext y
  apply hU_inj
  have hcy : B (invAddSmul S 1 y) = invAddSmul S 1 (B y) := DFunLike.congr_fun hcomm y
  calc U (B (invAddSmul S eps y)) = B (U (invAddSmul S eps y)) :=
        (DFunLike.congr_fun hU_comm (invAddSmul S eps y)).symm
    _ = B (eps⁻¹ • invAddSmul S 1 y) := by rw [hU_inv]
    _ = eps⁻¹ • B (invAddSmul S 1 y) := B.map_smul _ _
    _ = eps⁻¹ • invAddSmul S 1 (B y) := by rw [hcy]
    _ = U (invAddSmul S eps (B y)) := (hU_inv (B y)).symm

/-- **Intertwining of `(1 + eps S)⁻¹` and `T`.** If `S` and `T` are
m-accretive with `(1 + S)⁻¹ (1 + T)⁻¹ = (1 + T)⁻¹ (1 + S)⁻¹`, then
`(1 + eps S)⁻¹ T ≤ T (1 + eps S)⁻¹` for every `eps > 0`. -/
theorem invAddSmul_pcomp_le_of_commute {S T : H →ₗ.[ℝ] H} (hS : IsMAccretive S)
    (hT : IsMAccretive T)
    (hcomm : invAddSmul S 1 ∘L invAddSmul T 1 = invAddSmul T 1 ∘L invAddSmul S 1)
    {eps : ℝ} (heps : 0 < eps) :
    pcomp ((invAddSmul S eps : H →ₗ[ℝ] H).toPMap ⊤) T ≤
      pcomp T ((invAddSmul S eps : H →ₗ[ℝ] H).toPMap ⊤) := by
  have hceps := invAddSmul_commute_of_commute hS (invAddSmul T 1) hcomm.symm heps
  have hmem : ∀ x ∈ T.domain, invAddSmul S eps x ∈ T.domain := fun x hx ↦ by
    let x' : T.domain := ⟨x, hx⟩
    let y : H := (x' : H) + (1 : ℝ) • T x'
    have hxy : invAddSmul T 1 y = x := invAddSmul_apply_add_smul hT one_pos x'
    have hcy : invAddSmul T 1 (invAddSmul S eps y) = invAddSmul S eps (invAddSmul T 1 y) :=
      DFunLike.congr_fun hceps y
    rw [← hxy, ← hcy]
    exact invAddSmul_mem_domain hT one_pos _
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [continuousLinearMap_pcomp_domain] at hx
    rw [mem_pcomp_continuousLinearMap_domain]
    exact hmem x hx
  · rw [continuousLinearMap_pcomp_apply, pcomp_continuousLinearMap_apply]
    have hxT : (x : H) ∈ T.domain :=
      (continuousLinearMap_pcomp_domain (invAddSmul S eps) T) ▸ x.2
    have hyT : invAddSmul S eps (y : H) ∈ T.domain :=
      (mem_pcomp_continuousLinearMap_domain T (invAddSmul S eps) (y : H)).mp y.2
    let x' : T.domain := ⟨(x : H), hxT⟩
    let z : H := (x' : H) + (1 : ℝ) • T x'
    have hcz : invAddSmul T 1 (invAddSmul S eps z) = invAddSmul S eps (invAddSmul T 1 z) :=
      DFunLike.congr_fun hceps z
    have h1 : invAddSmul T 1 (invAddSmul S eps z) = invAddSmul S eps (x : H) := by
      rw [hcz, invAddSmul_apply_add_smul hT one_pos x']
    have hadd_eval : invAddSmul S eps (y : H) + T ⟨invAddSmul S eps (y : H), hyT⟩ =
        invAddSmul S eps z := by
      have happ := invAddSmul_add_smul_apply hT one_pos (invAddSmul S eps z)
      rw [one_smul] at happ
      have hsub : (⟨invAddSmul T 1 (invAddSmul S eps z),
          invAddSmul_mem_domain hT one_pos _⟩ : T.domain) =
          ⟨invAddSmul S eps (y : H), hyT⟩ := Subtype.ext (h1.trans (congrArg _ hxy))
      rw [hsub, h1, congrArg (invAddSmul S eps) hxy] at happ
      exact happ
    have hSz : invAddSmul S eps z = invAddSmul S eps (x : H) + invAddSmul S eps (T x') := by
      dsimp only [z]
      rw [one_smul, ContinuousLinearMap.map_add]
    rw [hSz, hxy] at hadd_eval
    exact (add_left_cancel hadd_eval).symm

/-- **Core property for `dom(S) ∩ dom(T)`.** If `S` and `T` are
m-accretive with commuting resolvents `(1 + S)⁻¹` and `(1 + T)⁻¹`, then `dom(S) ∩ dom(T)` is a
core for `T`. -/
theorem hasCore_inf_domain_of_commute {S T : H →ₗ.[ℝ] H} (hS : IsMAccretive S)
    (hT : IsMAccretive T)
    (hcomm : invAddSmul S 1 ∘L invAddSmul T 1 = invAddSmul T 1 ∘L invAddSmul S 1) :
    T.HasCore (S.domain ⊓ T.domain) := by
  refine (hT.isClosed.hasCore_iff_graph_subset_closure inf_le_right).mpr ?_
  rintro ⟨a, b⟩ hab
  obtain ⟨x, rfl, rfl⟩ := T.mem_graph_iff.mp hab
  let γ : ℝ → H × H := fun eps ↦ (invAddSmul S eps (x : H), invAddSmul S eps (T x))
  have hlim : Tendsto γ (𝓝[>] 0) (𝓝 ((x : H), T x)) :=
    (hS.tendsto_invAddSmul_apply (x : H)).prodMk_nhds (hS.tendsto_invAddSmul_apply (T x))
  have hev : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      γ eps ∈ ((T.domRestrict (S.domain ⊓ T.domain)).graph : Set (H × H)) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have hepspos : 0 < eps := heps
    have hinter := invAddSmul_pcomp_le_of_commute hS hT hcomm hepspos
    have hxLS : (x : H) ∈ (pcomp ((invAddSmul S eps : H →ₗ[ℝ] H).toPMap ⊤) T).domain := by
      simpa only [continuousLinearMap_pcomp_domain] using x.2
    have hxT_eps : invAddSmul S eps (x : H) ∈ T.domain :=
      (mem_pcomp_continuousLinearMap_domain T (invAddSmul S eps) (x : H)).mp (hinter.1 hxLS)
    have hxS_eps : invAddSmul S eps (x : H) ∈ S.domain := invAddSmul_mem_domain hS hepspos (x : H)
    have hTeq : invAddSmul S eps (T x) = T ⟨invAddSmul S eps (x : H), hxT_eps⟩ := by
      have h := hinter.2 (x := ⟨(x : H), hxLS⟩)
        (y := ⟨(x : H), (mem_pcomp_continuousLinearMap_domain T _ _).mpr hxT_eps⟩) rfl
      simpa only [continuousLinearMap_pcomp_apply, pcomp_continuousLinearMap_apply] using h
    have hxDom : invAddSmul S eps (x : H) ∈ (T.domRestrict (S.domain ⊓ T.domain)).domain :=
      (domRestrict_domain T).symm ▸ Submodule.mem_inf.mpr ⟨⟨hxS_eps, hxT_eps⟩, hxT_eps⟩
    refine (T.domRestrict (S.domain ⊓ T.domain)).mem_graph_iff.mpr ⟨⟨_, hxDom⟩, rfl, ?_⟩
    have hval : (T.domRestrict (S.domain ⊓ T.domain)) ⟨invAddSmul S eps (x : H), hxDom⟩ =
        T ⟨invAddSmul S eps (x : H), hxT_eps⟩ :=
      domRestrict_apply rfl
    rw [hval, ← hTeq]
  exact mem_closure_of_tendsto hlim hev

/-- **Density of `dom(S) ∩ dom(T)`.** Under the hypotheses of
`hasCore_inf_domain_of_commute`, `dom(S) ∩ dom(T)` is dense in `H`. -/
theorem dense_inf_domain_of_commute {S T : H →ₗ.[ℝ] H} (hS : IsMAccretive S)
    (hT : IsMAccretive T)
    (hcomm : invAddSmul S 1 ∘L invAddSmul T 1 = invAddSmul T 1 ∘L invAddSmul S 1) :
    Dense ((S.domain ⊓ T.domain : Submodule ℝ H) : Set H) := by
  have hcore := hasCore_inf_domain_of_commute hS hT hcomm
  have hclos : (T.domRestrict (S.domain ⊓ T.domain)).IsClosable :=
    hT.isClosed.isClosable.leIsClosable domRestrict_le
  have hsub : (T.domain : Set H) ⊆
      _root_.closure ((S.domain ⊓ T.domain : Submodule ℝ H) : Set H) := by
    intro x hx
    have hmem : (x, T ⟨x, hx⟩) ∈
        _root_.closure ((T.domRestrict (S.domain ⊓ T.domain)).graph : Set (H × H)) := by
      have h0 : (x, T ⟨x, hx⟩) ∈
          ((T.domRestrict (S.domain ⊓ T.domain)).closure.graph : Set (H × H)) :=
        hcore.closure_eq.symm ▸ T.mem_graph ⟨x, hx⟩
      rwa [← hclos.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe] at h0
    have himg := image_closure_subset_closure_image continuous_fst ⟨_, hmem, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨p, hp, rfl⟩
    exact (Submodule.mem_inf.mp (mem_domain_of_mem_graph hp)).1
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro y
  rw [← closure_closure]
  exact closure_mono hsub (hT.dense_domain.closure_eq ▸ Set.mem_univ y)

/-- **Adjoint of a sum of resolvent-commuting m-accretive operators.** If
`S` and `T` are m-accretive operators on a real Hilbert space satisfying
`(1 + T)⁻¹ (1 + S)⁻¹ = (1 + S)⁻¹ (1 + T)⁻¹`, then `(S + T)† = (S† + T†).closure`. -/
theorem adjoint_add_eq_closure_of_commute {S T : H →ₗ.[ℝ] H} (hS : IsMAccretive S)
    (hT : IsMAccretive T)
    (hcomm : invAddSmul S 1 ∘L invAddSmul T 1 = invAddSmul T 1 ∘L invAddSmul S 1) :
    (S + T)† = (S† + T†).closure := by
  have hd := dense_inf_domain_of_commute hS hT hcomm
  have hcore := hasCore_inf_domain_of_commute hS hT hcomm
  let L : ℝ → H →L[ℝ] H := fun eps ↦ invAddSmul S eps
  have hWOT : ∀ x y : H, Tendsto (fun eps ↦ ⟪y, L eps x⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪y, x⟫_ℝ) :=
    fun x y ↦ ((innerSL ℝ y).continuous.tendsto x).comp (hS.tendsto_invAddSmul_apply x)
  have hLS : ∀ eps > 0, pcomp ((L eps : H →ₗ[ℝ] H).toPMap ⊤) S ≤
      pcomp S ((L eps : H →ₗ[ℝ] H).toPMap ⊤) + ((0 : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤ := by
    intro eps heps
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [continuousLinearMap_pcomp_domain] at hx
      exact ⟨(mem_pcomp_continuousLinearMap_domain S (L eps) x).mpr
        (invAddSmul_mem_domain hS heps x), trivial⟩
    · have hxS : (x : H) ∈ S.domain := (continuousLinearMap_pcomp_domain (L eps) S) ▸ x.2
      have hySR : (y : H) ∈ (pcomp S ((L eps : H →ₗ[ℝ] H).toPMap ⊤)).domain :=
        (Submodule.mem_inf.mp y.2).1
      have h0 : (pcomp S ((L eps : H →ₗ[ℝ] H).toPMap ⊤) +
          ((0 : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) y =
          (pcomp S ((L eps : H →ₗ[ℝ] H).toPMap ⊤)) ⟨(y : H), hySR⟩ + 0 := rfl
      rw [h0, add_zero, continuousLinearMap_pcomp_apply, pcomp_continuousLinearMap_apply]
      have h2 := invAddSmul_comm_apply hS heps ⟨(x : H), hxS⟩
      have hxy' : (x : H) = (y : H) := hxy
      change L eps (S ⟨(x : H), hxS⟩) =
        S ⟨L eps (y : H), (mem_pcomp_continuousLinearMap_domain S (L eps) (y : H)).mp hySR⟩
      rw [show L eps (S ⟨(x : H), hxS⟩) = invAddSmul S eps (S ⟨(x : H), hxS⟩) from rfl, h2]
      exact congrArg S (Subtype.ext (congrArg (L eps) hxy'))
  have hLT : ∀ eps > 0, pcomp ((L eps : H →ₗ[ℝ] H).toPMap ⊤) T ≤
      pcomp T ((L eps : H →ₗ[ℝ] H).toPMap ⊤) + ((0 : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤ := by
    intro eps heps
    have hle := invAddSmul_pcomp_le_of_commute hS hT hcomm heps
    refine ⟨fun x hx ↦ ⟨hle.1 hx, trivial⟩, fun x y hxy ↦ ?_⟩
    have hyTR : (y : H) ∈ (pcomp T ((L eps : H →ₗ[ℝ] H).toPMap ⊤)).domain :=
      (Submodule.mem_inf.mp y.2).1
    have h0 := hle.2 (x := x) (y := ⟨(y : H), hyTR⟩) hxy
    have h1 : (pcomp T ((L eps : H →ₗ[ℝ] H).toPMap ⊤) +
        ((0 : H →L[ℝ] H) : H →ₗ[ℝ] H).toPMap ⊤) y =
        (pcomp T ((L eps : H →ₗ[ℝ] H).toPMap ⊤)) ⟨(y : H), hyTR⟩ + 0 := rfl
    rw [h1, add_zero]
    exact h0
  have hSR_bdd : ∀ eps > 0, ∃ C : ℝ, ∀ x : (pcomp S ((L eps : H →ₗ[ℝ] H).toPMap ⊤)).domain,
      ‖pcomp S ((L eps : H →ₗ[ℝ] H).toPMap ⊤) x‖ ≤ C * ‖(x : H)‖ := by
    intro eps heps
    refine ⟨2 * eps⁻¹, fun x ↦ ?_⟩
    rw [pcomp_continuousLinearMap_apply, apply_invAddSmul_eq hS heps (x : H), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr heps)]
    have hsub : ‖(x : H) - invAddSmul S eps (x : H)‖ ≤ 2 * ‖(x : H)‖ := by
      calc ‖(x : H) - invAddSmul S eps (x : H)‖ ≤ ‖(x : H)‖ + ‖invAddSmul S eps (x : H)‖ :=
            norm_sub_le _ _
        _ ≤ ‖(x : H)‖ + ‖invAddSmul S eps‖ * ‖(x : H)‖ :=
            add_le_add le_rfl ((invAddSmul S eps).le_opNorm _)
        _ ≤ ‖(x : H)‖ + 1 * ‖(x : H)‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (norm_invAddSmul_le_one hS heps)
              (norm_nonneg _))
        _ = 2 * ‖(x : H)‖ := by ring
    calc eps⁻¹ * ‖(x : H) - invAddSmul S eps (x : H)‖ ≤ eps⁻¹ * (2 * ‖(x : H)‖) :=
          mul_le_mul_of_nonneg_left hsub (inv_pos.mpr heps).le
      _ = 2 * eps⁻¹ * ‖(x : H)‖ := by ring
  exact adjoint_add_eq_closure_of_wot_intertwining_of_core hd hcore L L (fun _ ↦ 0) (fun _ ↦ 0)
    hWOT hWOT (fun _ _ ↦ by simpa only [_root_.zero_apply, inner_zero_right] using
      tendsto_const_nhds)
    (fun _ _ ↦ by simpa only [_root_.zero_apply, inner_zero_right] using
      tendsto_const_nhds)
    hLS hLT hSR_bdd

end ResolventCommutingSum

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `S = I` and `T = rot2PMap` are m-accretive
with commuting resolvents, verifying `adjoint_add_eq_closure_of_commute`. -/
private theorem exists_adjoint_add_eq_closure_witness :
    ∃ S T : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2),
      IsMAccretive S ∧ IsMAccretive T ∧
        invAddSmul S 1 ∘L invAddSmul T 1 = invAddSmul T 1 ∘L invAddSmul S 1 ∧
        (S + T)† = (S† + T†).closure := by
  let E := EuclideanSpace ℝ (Fin 2)
  let S : E →ₗ.[ℝ] E := (LinearMap.id : E →ₗ[ℝ] E).toPMap ⊤
  let T : E →ₗ.[ℝ] E := rot2PMap
  have hS : IsMAccretive S := by
    refine (isMAccretive_iff S).mpr ⟨(isAccretive_iff S).mpr fun x ↦ ?_, 1, one_pos, fun y ↦ ?_⟩
    · have hx : S x = (x : E) := rfl
      rw [hx, RCLike.re_to_real]
      exact real_inner_self_nonneg
    · exact ⟨⟨(2⁻¹ : ℝ) • y, Submodule.mem_top⟩, by
        change (2⁻¹ : ℝ) • y + (1 : ℝ) • ((2⁻¹ : ℝ) • y) = y; module⟩
  have hT : IsMAccretive T := isMAccretive_rot2PMap
  have hS1 : invAddSmul S 1 = (2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E := by
    have hR : IsResolventAt S (-1) (-(2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E) := by
      refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
      · change (-1 : ℝ) • (-(2⁻¹ : ℝ) • y) - (-(2⁻¹ : ℝ) • y) = y
        module
      · change -(2⁻¹ : ℝ) • ((-1 : ℝ) • (x : E) - (x : E)) = (x : E)
        module
    rw [invAddSmul_def, inv_one, resolvent_eq_of_isResolventAt hR]
    module
  have hcomm : invAddSmul S 1 ∘L invAddSmul T 1 = invAddSmul T 1 ∘L invAddSmul S 1 := by
    rw [hS1]
    ext y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      _root_.smul_apply, ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.map_smul]
    rfl
  exact ⟨S, T, hS, hT, hcomm, adjoint_add_eq_closure_of_commute hS hT hcomm⟩

end Witnesses

end PaperLib.LinearPMap

end
