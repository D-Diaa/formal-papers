/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.Semicontinuity.Basic

import PaperLib.Analysis.Convex.LocallyUniformCompactness
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Near Convexity, Int-Near Convexity, and Extended-Real Lower Semicontinuous Hulls

This module develops the theory of nearly convex and int-nearly convex sets and extended-real
functions on real topological vector spaces, together with the neighborhood lower semicontinuous
hull `Convex.lscHull` on `X → EReal` and the int-nearly convex support-function sum rule.

## Main declarations

* `Convex.IsNearlyConvex`, `Convex.IsIntNearlyConvex`, `Convex.IsNearlyConvexFun`,
  `Convex.IsIntNearlyConvexFun`: sandwich definitions `C ⊆ Ω ⊆ closure C` (with nonempty
  `interior C` for int-near convexity) and epigraphical extensions to `X → EReal`.
* `Convex.isIntNearlyConvex_iff_convex_closure_and_nonempty_interior_closure_subset`,
  `Convex.interior_eq_interior_of_convex_subset_closure`, `Convex.IsIntNearlyConvex.inter`,
  `Convex.IsIntNearlyConvex.prod`, `Convex.surjective_of_isOpenMap_linear`,
  `Convex.IsIntNearlyConvex.image_of_isOpenMap`: topological characterizations, interior identities,
  and permanence under intersections, products, and open continuous linear maps.
* `Convex.lscHull`, `Convex.epigraph_lscHull_eq_closure`,
  `Convex.closure_strictEpigraph_eq_closure_epigraph`, `Convex.fenchelConjugate_lscHull_eq`:
  extended-real lower semicontinuous hull, epigraph closure identity, and conjugate invariance.
* `Convex.IsNearlyConvexFun.convex_epigraph_lscHull`,
  `Convex.IsIntNearlyConvexFun.isProper_lscHull`,
  `Convex.IsIntNearlyConvexFun.isIntNearlyConvex_effDom`,
  `Convex.IsIntNearlyConvexFun.interior_epigraph_eq`,
  `Convex.IsIntNearlyConvexFun.lscHull_eq_of_mem_interior_dom`,
  `Convex.IsIntNearlyConvexFun.continuousOn_interior_dom`,
  `Convex.IsIntNearlyConvexFun.exists_lipschitzOnWith_ball_of_mem_interior_dom`:
  hull convexity/properness, strict epigraph interior, domain-interior continuity, and normed
  local Lipschitz regularity.
* `Convex.supportFun_closure_eq`, `Convex.supportFun_inter_eq_add_of_isIntNearlyConvex`:
  closure invariance and int-nearly convex intersection sum rule for support functions.
* Concrete witnesses on `ℝ × ℝ` and `ℝ`: `Convex.openSquarePlusCorners_isIntNearlyConvex`,
  `Convex.not_convex_openSquarePlusCorners`, `Convex.not_isIntNearlyConvex_compl_zero`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Pointwise NNReal

namespace Convex

/-! ### Private topological and extended-real helpers -/

section PrivateHelpers

private lemma prod_mem_interior_epigraph_shift {X : Type*} [TopologicalSpace X]
    {f : X → EReal} {x : X} {μ r₀ : ℝ}
    (hmem : (x, μ) ∈ interior {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hμ : μ ≤ r₀) :
    (x, r₀) ∈ interior {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [mem_interior_iff_mem_nhds] at hmem ⊢
  rcases mem_nhds_prod_iff.1 hmem with ⟨U, hU, V, hV, hUV⟩
  refine mem_nhds_prod_iff.2 ⟨U, hU, (fun r ↦ r - (r₀ - μ)) ⁻¹' V, ?_, ?_⟩
  · exact (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hV)
  · rintro ⟨x', r'⟩ ⟨hx', hr'⟩
    have hp := hUV (mk_mem_prod hx' hr')
    simp only [mem_ofPred_eq] at hp ⊢
    exact hp.trans (EReal.coe_le_coe_iff.2 (by linarith))

private lemma epigraph_eq_bot_of_mem_interior_of_eq_bot {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {f : X → EReal} {C : Set (X × ℝ)} (hC : Convex ℝ C) (hCsub : C ⊆ {p : X × ℝ | f p.1 ≤ p.2})
    (hsubcl : {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} ⊆ closure C)
    {x₀ : X} {r₀ : ℝ} (hint : (x₀, r₀) ∈ interior C) {x₁ : X} (hx₁ : f x₁ = ⊥) :
    f x₀ = ⊥ := by
  have hclC : Convex ℝ (closure C) := hC.closure
  have h_bot_mem : ∀ r : ℝ, (x₀, r) ∈ closure C := by
    intro r
    have hlim : Tendsto (fun k : ℕ ↦ ((1 - 1 / ((k : ℝ) + 1)) • (x₀, r₀) +
        (1 / ((k : ℝ) + 1)) • (x₁, ((k : ℝ) + 1) * (r - r₀)))) atTop (𝓝 (x₀, r)) := by
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 1)) • x₀ +
          (1 / ((k : ℝ) + 1)) • x₁) atTop (𝓝 x₀) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul
          (tendsto_const_nhds (x := x₀)) |>.add (hinv.smul (tendsto_const_nhds (x := x₁)))
        simpa using h
      have h2 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 1)) * r₀ +
          (1 / ((k : ℝ) + 1)) * (((k : ℝ) + 1) * (r - r₀))) atTop (𝓝 r) := by
        have heq : (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 1)) * r₀ +
            (1 / ((k : ℝ) + 1)) * (((k : ℝ) + 1) * (r - r₀))) =
            fun k : ℕ ↦ r - (1 / ((k : ℝ) + 1)) * r₀ := by
          ext k
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk]
          ring
        rw [heq]
        simpa using (tendsto_const_nhds (x := r)).sub (hinv.mul (tendsto_const_nhds (x := r₀)))
      simpa [← nhds_prod_eq, Prod.smul_mk, smul_eq_mul] using h1.prodMk h2
    refine isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hmem1 : (x₀, r₀) ∈ closure C := subset_closure (interior_subset hint)
    have hmem2 : (x₁, ((k : ℝ) + 1) * (r - r₀)) ∈ closure C :=
      hsubcl (by simp [hx₁])
    exact hclC hmem1 hmem2 (sub_nonneg.2 hk_le) hk_pos.le (by ring)
  by_contra hne
  have hle : ∀ M : ℝ, f x₀ ≤ (M : EReal) := by
    intro M
    have hmid : ((1 / 2 : ℝ) • (x₀, r₀) + (1 / 2 : ℝ) • (x₀, 2 * M - r₀)) ∈ interior C :=
      hC.combo_interior_closure_mem_interior hint (h_bot_mem (2 * M - r₀)) (by norm_num)
        (by norm_num) (by norm_num)
    have hp : ((x₀, M) : X × ℝ) ∈ C := by
      refine interior_subset ?_
      convert hmid using 1
      ext
      · simp [← add_smul]; norm_num
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    exact hCsub hp
  rcases eq_or_ne (f x₀) ⊤ with htop | hntop
  · have := hle 0
    rw [htop, top_le_iff] at this
    exact EReal.coe_ne_top 0 this
  · have hlt := hle ((f x₀).toReal - 1)
    rw [← EReal.coe_toReal hntop hne, EReal.coe_le_coe_iff, EReal.toReal_coe] at hlt
    linarith

private lemma fenchelConjugate_eq_supportFun_epigraph {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] (f : X → EReal) (xstar : StrongDual ℝ X) :
    TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f xstar =
      VariationalAnalysis.supportFun (topDualPairing ℝ (X × ℝ)).flip
        {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}
        (xstar.coprod (-ContinuousLinearMap.id ℝ ℝ)) := by
  rw [TauCeti.fenchelConjugate_apply, VariationalAnalysis.supportFun_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup₂_le fun p hp ↦ ?_)
  · simp only [LinearMap.flip_apply, topDualPairing_apply]
    rcases eq_or_ne (f x) ⊤ with htop | hntop
    · simp [htop]
    rcases eq_or_ne (f x) ⊥ with hbot | hnbot
    · simp only [hbot, EReal.sub_bot, EReal.coe_ne_bot, ne_eq, not_false_eq_true, top_le_iff]
      refine eq_top_iff.2 (le_of_forall_lt fun c hc ↦ ?_)
      rcases eq_or_ne c ⊤ with rfl | hct
      · exact (lt_irrefl ⊤ hc).elim
      rcases eq_or_ne c ⊥ with rfl | hcb
      · exact bot_lt_iff_ne_bot.2 (fun h0 ↦ by
          have hmem : ((x, (0 : ℝ)) : X × ℝ) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
            simp [hbot]
          have hle := le_iSup₂ (f := fun p (_ : p ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) ↦
            (((topDualPairing ℝ (X × ℝ)).flip p)
              (xstar.coprod (-ContinuousLinearMap.id ℝ ℝ)) : EReal)) (x, (0 : ℝ)) hmem
          simp only [LinearMap.flip_apply, topDualPairing_apply] at hle h0
          rw [h0] at hle
          exact EReal.coe_ne_bot _ (le_bot_iff.1 hle))
      set r : ℝ := min 0 (xstar x - c.toReal - 1)
      have hmem : ((x, r) : X × ℝ) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by simp [hbot]
      refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun p (_ : p ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) ↦
        (((topDualPairing ℝ (X × ℝ)).flip p)
          (xstar.coprod (-ContinuousLinearMap.id ℝ ℝ)) : EReal)) (x, r) hmem)
      rw [← EReal.coe_toReal hct hcb, EReal.coe_lt_coe_iff]
      simp only [LinearMap.flip_apply, topDualPairing_apply,
        ContinuousLinearMap.coprod_apply, neg_apply,
        ContinuousLinearMap.id_apply]
      have hr : r ≤ xstar x - c.toReal - 1 := min_le_right _ _
      linarith
    · set a : ℝ := (f x).toReal
      have hfa : f x = (a : EReal) := (EReal.coe_toReal hntop hnbot).symm
      rw [hfa, ← EReal.coe_sub]
      have hmem : ((x, a) : X × ℝ) ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by simp [hfa]
      refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) ↦
        (((topDualPairing ℝ (X × ℝ)).flip p)
          (xstar.coprod (-ContinuousLinearMap.id ℝ ℝ)) : EReal)) (x, a) hmem)
      simp [LinearMap.flip_apply, topDualPairing_apply, sub_eq_add_neg]
  · simp only [LinearMap.flip_apply, topDualPairing_apply,
      ContinuousLinearMap.coprod_apply, mem_ofPred_eq] at hp ⊢
    refine le_trans ?_ (le_iSup (fun x ↦ ((xstar x : ℝ) : EReal) - f x) p.1)
    rcases eq_or_ne (f p.1) ⊥ with hbot | hnbot
    · simp [hbot]
    have hntop : f p.1 ≠ ⊤ := fun ht ↦ EReal.coe_ne_top p.2 (top_le_iff.1 (ht ▸ hp))
    have hle : (f p.1).toReal ≤ p.2 := by
      simpa only [EReal.toReal_coe] using
        EReal.toReal_le_toReal hp hnbot (EReal.coe_ne_top p.2)
    rw [← EReal.coe_toReal hntop hnbot, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    simp only [neg_apply, ContinuousLinearMap.id_apply]
    linarith

end PrivateHelpers

/-! ### 1. Nearly Convex Sets and Functions -/

section NearlyConvexDefs

variable {X : Type*} [AddCommMonoid X] [SMul ℝ X] [TopologicalSpace X]

/-- A subset `Ω ⊆ X` is *nearly convex* if there exists a convex set `C` satisfying
`C ⊆ Ω ⊆ closure C`. -/
def IsNearlyConvex (Ω : Set X) : Prop :=
  ∃ C : Set X, Convex ℝ C ∧ C ⊆ Ω ∧ Ω ⊆ closure C

/-- Definitional unfolding of `Convex.IsNearlyConvex`. -/
theorem isNearlyConvex_def (Ω : Set X) :
    IsNearlyConvex Ω = ∃ C : Set X, Convex ℝ C ∧ C ⊆ Ω ∧ Ω ⊆ closure C := by
  rw [IsNearlyConvex]

/-- Characterization of `Convex.IsNearlyConvex`. -/
theorem isNearlyConvex_iff {Ω : Set X} :
    IsNearlyConvex Ω ↔ ∃ C : Set X, Convex ℝ C ∧ C ⊆ Ω ∧ Ω ⊆ closure C := by
  rw [IsNearlyConvex]

/-- A subset `Ω ⊆ X` is *int-nearly convex* if there exists a convex set `C` with nonempty interior
satisfying `C ⊆ Ω ⊆ closure C`. -/
def IsIntNearlyConvex (Ω : Set X) : Prop :=
  ∃ C : Set X, Convex ℝ C ∧ (interior C).Nonempty ∧ C ⊆ Ω ∧ Ω ⊆ closure C

/-- Definitional unfolding of `Convex.IsIntNearlyConvex`. -/
theorem isIntNearlyConvex_def (Ω : Set X) :
    IsIntNearlyConvex Ω =
      ∃ C : Set X, Convex ℝ C ∧ (interior C).Nonempty ∧ C ⊆ Ω ∧ Ω ⊆ closure C := by
  rw [IsIntNearlyConvex]

/-- Characterization of `Convex.IsIntNearlyConvex`. -/
theorem isIntNearlyConvex_iff {Ω : Set X} :
    IsIntNearlyConvex Ω ↔
      ∃ C : Set X, Convex ℝ C ∧ (interior C).Nonempty ∧ C ⊆ Ω ∧ Ω ⊆ closure C := by
  rw [IsIntNearlyConvex]

/-- An extended-real function `f : X → EReal` is *nearly convex* if its real epigraph is
nearly convex in `X × ℝ`. -/
def IsNearlyConvexFun (f : X → EReal) : Prop :=
  IsNearlyConvex {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `Convex.IsNearlyConvexFun`. -/
theorem isNearlyConvexFun_def (f : X → EReal) :
    IsNearlyConvexFun f = IsNearlyConvex {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [IsNearlyConvexFun]

/-- Characterization of `Convex.IsNearlyConvexFun`. -/
theorem isNearlyConvexFun_iff {f : X → EReal} :
    IsNearlyConvexFun f ↔ IsNearlyConvex {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [IsNearlyConvexFun]

/-- An extended-real function `f : X → EReal` is *int-nearly convex* if its real epigraph is
int-nearly convex in `X × ℝ`. -/
def IsIntNearlyConvexFun (f : X → EReal) : Prop :=
  IsIntNearlyConvex {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `Convex.IsIntNearlyConvexFun`. -/
theorem isIntNearlyConvexFun_def (f : X → EReal) :
    IsIntNearlyConvexFun f = IsIntNearlyConvex {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [IsIntNearlyConvexFun]

/-- Characterization of `Convex.IsIntNearlyConvexFun`. -/
theorem isIntNearlyConvexFun_iff {f : X → EReal} :
    IsIntNearlyConvexFun f ↔ IsIntNearlyConvex {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  rw [IsIntNearlyConvexFun]

/-- Every convex set is nearly convex. -/
theorem isNearlyConvex_of_convex {Ω : Set X} (hΩ : Convex ℝ Ω) : IsNearlyConvex Ω :=
  ⟨Ω, hΩ, Subset.rfl, subset_closure⟩

/-- Every int-nearly convex set is nearly convex. -/
theorem IsIntNearlyConvex.isNearlyConvex {Ω : Set X} (hΩ : IsIntNearlyConvex Ω) :
    IsNearlyConvex Ω :=
  let ⟨C, hC, _, hsub, hcl⟩ := hΩ
  ⟨C, hC, hsub, hcl⟩

/-- Every convex set with nonempty interior is int-nearly convex. -/
theorem isIntNearlyConvex_of_convex {Ω : Set X} (hΩ : Convex ℝ Ω)
    (hint : (interior Ω).Nonempty) : IsIntNearlyConvex Ω :=
  ⟨Ω, hΩ, hint, Subset.rfl, subset_closure⟩

/-- Every int-nearly convex set has nonempty interior. -/
theorem IsIntNearlyConvex.nonempty_interior {Ω : Set X} (hΩ : IsIntNearlyConvex Ω) :
    (interior Ω).Nonempty := by
  rcases hΩ with ⟨C, _, ⟨x, hx⟩, hsub, _⟩
  exact ⟨x, interior_mono hsub hx⟩

/-- Every int-nearly convex set is nonempty. -/
theorem IsIntNearlyConvex.nonempty {Ω : Set X} (hΩ : IsIntNearlyConvex Ω) : Ω.Nonempty :=
  hΩ.nonempty_interior.mono interior_subset

end NearlyConvexDefs

/-! ### 2. Topological Characterizations and Calculus of Int-Nearly Convex Sets -/

section NearlyConvexSets

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- If `C ⊆ Ω ⊆ closure C` where `C` is convex with nonempty interior, then `C`, `Ω`, `closure Ω`,
and `closure C` all share the same interior. -/
theorem interior_eq_interior_of_convex_subset_closure {C Ω : Set X}
    (hC : Convex ℝ C) (hint : (interior C).Nonempty)
    (hsub : C ⊆ Ω) (hcl : Ω ⊆ closure C) :
    interior C = interior Ω ∧ interior Ω = interior (closure Ω) ∧
      interior (closure Ω) = interior (closure C) := by
  have hcl_eq : closure Ω = closure C :=
    Subset.antisymm (closure_minimal hcl isClosed_closure) (closure_mono hsub)
  have hint_eq : interior C = interior (closure C) :=
    (hC.interior_closure_eq_interior_of_nonempty_interior hint).symm
  have h1 : interior C ⊆ interior Ω := interior_mono hsub
  have h2 : interior Ω ⊆ interior (closure Ω) := interior_mono subset_closure
  have h3 : interior (closure Ω) = interior (closure C) := by rw [hcl_eq]
  refine ⟨Subset.antisymm h1 ?_, Subset.antisymm h2 ?_, h3⟩
  · rw [hint_eq, ← hcl_eq]; exact h2
  · rw [h3, ← hint_eq]; exact h1

/-- If `Ω` is nearly convex, then `closure Ω` is convex. -/
theorem IsNearlyConvex.closure_convex {Ω : Set X} (hΩ : IsNearlyConvex Ω) :
    Convex ℝ (closure Ω) := by
  rcases hΩ with ⟨C, hC, hsub, hcl⟩
  have hcl_eq : closure Ω = closure C :=
    Subset.antisymm (closure_minimal hcl isClosed_closure) (closure_mono hsub)
  rw [hcl_eq]
  exact hC.closure

/-- For any int-nearly convex set `Ω`, `interior Ω = interior (closure Ω)`. -/
theorem IsIntNearlyConvex.interior_eq_interior_closure {Ω : Set X} (hΩ : IsIntNearlyConvex Ω) :
    interior Ω = interior (closure Ω) := by
  rcases hΩ with ⟨C, hC, hint, hsub, hcl⟩
  exact (interior_eq_interior_of_convex_subset_closure hC hint hsub hcl).2.1

/-- A subset `Ω ⊆ X` is int-nearly convex if and only if `closure Ω` is convex and
`interior (closure Ω)` is nonempty and contained in `Ω`. -/
theorem isIntNearlyConvex_iff_convex_closure_and_nonempty_interior_closure_subset
    {Ω : Set X} :
    IsIntNearlyConvex Ω ↔
      Convex ℝ (closure Ω) ∧ (interior (closure Ω)).Nonempty ∧ interior (closure Ω) ⊆ Ω := by
  constructor
  · rintro ⟨C, hC, hint, hsub, hcl⟩
    have hcl_eq : closure Ω = closure C :=
      Subset.antisymm (closure_minimal hcl isClosed_closure) (closure_mono hsub)
    have hint_eq := interior_eq_interior_of_convex_subset_closure hC hint hsub hcl
    refine ⟨hcl_eq ▸ hC.closure, ?_, ?_⟩
    · rw [← hint_eq.2.1, ← hint_eq.1]; exact hint
    · rw [← hint_eq.2.1]; exact interior_subset
  · rintro ⟨hcl_conv, hint, hint_sub⟩
    refine ⟨interior (closure Ω), hcl_conv.interior, ?_, hint_sub, ?_⟩
    · rwa [interior_interior]
    · have hcl_int : closure (interior (closure Ω)) = closure Ω := by
        simpa using hcl_conv.closure_interior_eq_closure_of_nonempty_interior hint
      rw [hcl_int]
      exact subset_closure

/-- The intersection of two int-nearly convex sets whose interiors meet is int-nearly convex. -/
theorem IsIntNearlyConvex.inter {Ω₁ Ω₂ : Set X}
    (h₁ : IsIntNearlyConvex Ω₁) (h₂ : IsIntNearlyConvex Ω₂)
    (hint : (interior Ω₁ ∩ interior Ω₂).Nonempty) :
    IsIntNearlyConvex (Ω₁ ∩ Ω₂) := by
  rcases h₁ with ⟨C₁, hC₁, hint₁, hsub₁, hcl₁⟩
  rcases h₂ with ⟨C₂, hC₂, hint₂, hsub₂, hcl₂⟩
  have h1 := interior_eq_interior_of_convex_subset_closure hC₁ hint₁ hsub₁ hcl₁
  have h2 := interior_eq_interior_of_convex_subset_closure hC₂ hint₂ hsub₂ hcl₂
  let C : Set X := interior C₁ ∩ interior C₂
  have hC_conv : Convex ℝ C := hC₁.interior.inter hC₂.interior
  have hC_open : IsOpen C := isOpen_interior.inter isOpen_interior
  have hC_ne : C.Nonempty := by simpa [C, h1.1, h2.1] using hint
  refine ⟨C, hC_conv, by rwa [hC_open.interior_eq],
    inter_subset_inter (interior_subset.trans hsub₁) (interior_subset.trans hsub₂), ?_⟩
  rintro x ⟨hx₁, hx₂⟩
  rcases hC_ne with ⟨x₀, hx₀₁, hx₀₂⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 - t) • x + t • x₀) 0 :=
    ((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)).continuousAt
  rcases Metric.nhds_basis_ball.mem_iff.1 (hcont.preimage_mem_nhds (by simpa using hU)) with
    ⟨δ, hδ_pos, hδU⟩
  set t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hcomb1 : (1 - t) • x + t • x₀ ∈ interior C₁ := by
    rw [add_comm]
    exact hC₁.combo_interior_closure_mem_interior hx₀₁ (hcl₁ hx₁) ht_pos
      (sub_nonneg.2 ht_lt_one.le) (by linarith)
  have hcomb2 : (1 - t) • x + t • x₀ ∈ interior C₂ := by
    rw [add_comm]
    exact hC₂.combo_interior_closure_mem_interior hx₀₂ (hcl₂ hx₂) ht_pos
      (sub_nonneg.2 ht_lt_one.le) (by linarith)
  exact ⟨(1 - t) • x + t • x₀, hδU ht_ball, hcomb1, hcomb2⟩

omit [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
/-- The Cartesian product of two int-nearly convex sets is int-nearly convex. -/
theorem IsIntNearlyConvex.prod {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {Ω₁ : Set X} {Ω₂ : Set Y} (h₁ : IsIntNearlyConvex Ω₁) (h₂ : IsIntNearlyConvex Ω₂) :
    IsIntNearlyConvex (Ω₁ ×ˢ Ω₂) := by
  rcases h₁ with ⟨C₁, hC₁, hint₁, hsub₁, hcl₁⟩
  rcases h₂ with ⟨C₂, hC₂, hint₂, hsub₂, hcl₂⟩
  refine ⟨C₁ ×ˢ C₂, hC₁.prod hC₂, ?_, prod_mono hsub₁ hsub₂, ?_⟩
  · rw [interior_prod_eq]; exact hint₁.prod hint₂
  · rw [closure_prod_eq]; exact prod_mono hcl₁ hcl₂

omit [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
/-- Any open `ℝ`-linear map into a real topological vector space is surjective. -/
theorem surjective_of_isOpenMap_linear {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [ContinuousSMul ℝ Y] {T : X →ₗ[ℝ] Y} (hopen : IsOpenMap T) :
    Function.Surjective T := by
  have hopen_range : IsOpen (Set.range T) := by
    simpa using hopen Set.univ isOpen_univ
  have hnhds : Set.range T ∈ 𝓝 (0 : Y) :=
    hopen_range.mem_nhds ⟨0, map_zero T⟩
  intro y
  have hcont : ContinuousAt (fun t : ℝ ↦ t • y) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  rcases Metric.nhds_basis_ball.mem_iff.1
    (hcont.preimage_mem_nhds (by simpa using hnhds)) with ⟨δ, hδ_pos, hδ⟩
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hy_mem : t • y ∈ Set.range T := by
    refine hδ ?_
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  rcases hy_mem with ⟨x, hx⟩
  refine ⟨t⁻¹ • x, ?_⟩
  rw [map_smul, hx, inv_smul_smul₀ ht_pos.ne']

/-- The image of an int-nearly convex set under a continuous open `ℝ`-linear map is int-nearly
convex, and `interior (T '' Ω) = T '' interior Ω`. -/
theorem IsIntNearlyConvex.image_of_isOpenMap {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    {T : X →ₗ[ℝ] Y} (hcont : Continuous T) (hopen : IsOpenMap T)
    {Ω : Set X} (hΩ : IsIntNearlyConvex Ω) :
    IsIntNearlyConvex (T '' Ω) ∧ interior (T '' Ω) = T '' interior Ω := by
  rcases hΩ with ⟨C, hC, hint, hsub, hcl⟩
  have hTC_conv : Convex ℝ (T '' C) := hC.linear_image T
  have hopen_int : IsOpen (T '' interior C) := hopen _ isOpen_interior
  have hsub_int : T '' interior C ⊆ interior (T '' C) :=
    interior_maximal (image_mono interior_subset) hopen_int
  have hTC_int : (interior (T '' C)).Nonempty := (hint.image T).mono hsub_int
  have hTC_sub : T '' C ⊆ T '' Ω := image_mono hsub
  have hTC_cl : T '' Ω ⊆ closure (T '' C) :=
    (image_mono hcl).trans (image_closure_subset_closure_image hcont)
  refine ⟨⟨T '' C, hTC_conv, hTC_int, hTC_sub, hTC_cl⟩, ?_⟩
  have h1 := interior_eq_interior_of_convex_subset_closure hC hint hsub hcl
  have h2 := interior_eq_interior_of_convex_subset_closure hTC_conv hTC_int hTC_sub hTC_cl
  rw [← h1.1, ← h2.1]
  refine Subset.antisymm (fun y hy ↦ ?_) hsub_int
  rcases hint with ⟨x₀, hx₀⟩
  have hcont_ray : ContinuousAt (fun t : ℝ ↦ y + t • (y - T x₀)) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  rcases Metric.nhds_basis_ball.mem_iff.1
    (hcont_ray.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hy)) with
    ⟨δ, hδ_pos, hδ⟩
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hy₁ : y + t • (y - T x₀) ∈ T '' C := by
    refine hδ ?_
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  rcases hy₁ with ⟨x₁, hx₁, hx₁_eq⟩
  have hden : 0 < 1 + t := by linarith
  have hcomb_x : (t / (1 + t)) • x₀ + (1 / (1 + t)) • x₁ ∈ interior C :=
    hC.combo_interior_closure_mem_interior hx₀ (subset_closure hx₁) (div_pos ht_pos hden)
      (one_div_pos.2 hden).le (by field_simp [hden.ne']; ring)
  refine ⟨(t / (1 + t)) • x₀ + (1 / (1 + t)) • x₁, hcomb_x, ?_⟩
  rw [map_add, map_smul, map_smul, hx₁_eq]
  have hsum1 : (t / (1 + t)) + (1 / (1 + t)) = 1 := by field_simp [hden.ne']; ring
  calc (t / (1 + t)) • T x₀ + (1 / (1 + t)) • (y + t • (y - T x₀))
      = ((t / (1 + t)) + (1 / (1 + t))) • y := by module
    _ = y := by rw [hsum1, one_smul]

end NearlyConvexSets

/-! ### 3. Neighborhood Lower Semicontinuous Hull and Int-Nearly Convex Functions -/

section LscHullAndFunctions

variable {X : Type*} [TopologicalSpace X]

/-- The neighborhood lower semicontinuous hull (closed hull) $\bar{f} : X \to \overline{\mathbb{R}}$
of an extended-real function $f : X \to \overline{\mathbb{R}}$, given by
$\bar{f}(x_0) = \sup_{V \in \mathcal{N}(x_0)} \inf_{x \in V} f(x)$. -/
def lscHull (f : X → EReal) (x₀ : X) : EReal :=
  ⨆ (V : Set X) (_ : V ∈ 𝓝 x₀), ⨅ x ∈ V, f x

/-- Pointwise evaluation formula for `Convex.lscHull`. -/
theorem lscHull_apply (f : X → EReal) (x₀ : X) :
    lscHull f x₀ = ⨆ (V : Set X) (_ : V ∈ 𝓝 x₀), ⨅ x ∈ V, f x := by
  rw [lscHull]

/-- Definitional unfolding of `Convex.lscHull`. -/
theorem lscHull_def (f : X → EReal) :
    lscHull f = fun x₀ ↦ ⨆ (V : Set X) (_ : V ∈ 𝓝 x₀), ⨅ x ∈ V, f x := by
  ext x₀
  exact lscHull_apply f x₀

/-- The lower semicontinuous hull is always bounded above by the original function. -/
theorem lscHull_le (f : X → EReal) (x₀ : X) : lscHull f x₀ ≤ f x₀ := by
  rw [lscHull_apply]
  refine iSup₂_le fun V hV ↦ ?_
  exact biInf_le f (mem_of_mem_nhds hV)

/-- The lower semicontinuous hull `Convex.lscHull f` is lower semicontinuous. -/
theorem lowerSemicontinuous_lscHull (f : X → EReal) : LowerSemicontinuous (lscHull f) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  simp only [mem_preimage, mem_Ioi, lscHull_apply, lt_iSup_iff] at hx₀
  rcases hx₀ with ⟨V, hV, hlt⟩
  refine Filter.mem_of_superset (interior_mem_nhds.2 hV) fun x hx ↦ ?_
  simp only [mem_preimage, mem_Ioi, lscHull_apply]
  refine lt_of_lt_of_le hlt (le_iSup₂_of_le (interior V) (isOpen_interior.mem_nhds hx) ?_)
  exact biInf_mono fun z hz ↦ interior_subset hz

/-- The real epigraph of `Convex.lscHull f` equals the topological closure of the real epigraph
of `f`. -/
theorem epigraph_lscHull_eq_closure (f : X → EReal) :
    {p : X × ℝ | lscHull f p.1 ≤ (p.2 : EReal)} =
      closure {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  ext ⟨x₀, r⟩
  simp only [mem_ofPred_eq]
  constructor
  · intro hle
    rw [mem_closure_iff_nhds]
    intro W hW
    rcases mem_nhds_prod_iff.1 hW with ⟨U, hU, V, hV, hUV⟩
    rcases Metric.nhds_basis_ball.mem_iff.1 hV with ⟨ε, hε_pos, hεV⟩
    have hr_lt : r < r + ε / 2 := by linarith
    have hlt : ⨅ x ∈ U, f x < ((r + ε / 2 : ℝ) : EReal) := by
      refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.2 hr_lt)
      exact le_trans (le_iSup₂ (f := fun V (_ : V ∈ 𝓝 x₀) ↦ ⨅ x ∈ V, f x) U hU) hle
    rcases iInf_lt_iff.1 hlt with ⟨x, hlt_x⟩
    rcases iInf_lt_iff.1 hlt_x with ⟨hxU, hfx⟩
    have hrV : r + ε / 2 ∈ V := hεV <| by
      rw [Metric.mem_ball, Real.dist_eq, show r + ε / 2 - r = ε / 2 by ring,
        abs_of_pos (half_pos hε_pos)]
      exact half_lt_self hε_pos
    exact ⟨(x, r + ε / 2), hUV ⟨hxU, hrV⟩, hfx.le⟩
  · intro hcl
    rw [lscHull_apply]
    refine iSup₂_le fun U hU ↦ ?_
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_or_ne y ⊤ with rfl | hyt
    · exact le_top
    have hyb : y ≠ ⊥ := fun h ↦ by rw [h] at hy; exact not_lt_bot hy
    have hr_lt : r < y.toReal := by
      rw [← EReal.coe_toReal hyt hyb, EReal.coe_lt_coe_iff] at hy
      exact hy
    have hnhds : U ×ˢ Iio y.toReal ∈ 𝓝 (x₀, r) := prod_mem_nhds hU (Iio_mem_nhds hr_lt)
    rcases mem_closure_iff_nhds.1 hcl _ hnhds with ⟨⟨x, t⟩, ⟨hxU, ht⟩, hft⟩
    refine le_trans (biInf_le f hxU) (hft.trans ?_)
    rw [← EReal.coe_toReal hyt hyb, EReal.coe_le_coe_iff]
    exact ht.le

/-- The closure of the strict epigraph of `f` equals the closure of the epigraph of `f`. -/
theorem closure_strictEpigraph_eq_closure_epigraph (f : X → EReal) :
    closure {p : X × ℝ | f p.1 < (p.2 : EReal)} =
      closure {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  refine Subset.antisymm (closure_mono fun p (hp : f p.1 < (p.2 : EReal)) ↦ hp.le)
    (closure_minimal ?_ isClosed_closure)
  rintro ⟨x, r⟩ hle
  have hlim : Tendsto (fun k : ℕ ↦ (x, r + 1 / ((k : ℝ) + 1))) atTop (𝓝 (x, r)) := by
    rw [nhds_prod_eq]
    refine tendsto_const_nhds.prodMk ?_
    simpa using (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine isClosed_closure.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun k ↦ subset_closure ?_)
  simp only [mem_ofPred_eq] at hle ⊢
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.2 (by linarith))

/-- The support function of `closure S` equals the support function of `S`. -/
theorem supportFun_closure_eq {E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hB : ∀ y : F, Continuous fun x : E ↦ B x y) (S : Set E) :
    VariationalAnalysis.supportFun B (closure S) = VariationalAnalysis.supportFun B S := by
  ext y
  refine le_antisymm ?_ (VariationalAnalysis.supportFun_mono B subset_closure y)
  rw [VariationalAnalysis.supportFun_le_iff]
  intro x hx
  set c : EReal := VariationalAnalysis.supportFun B S y
  rcases eq_or_ne c ⊤ with htop | hntop
  · rw [htop]; exact le_top
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, closure_empty] at hx
    exact hx
  have hnbot : c ≠ ⊥ := by
    rcases hSne with ⟨s₀, hs₀⟩
    intro hbot
    have hle := VariationalAnalysis.le_supportFun B hs₀ y
    rw [show VariationalAnalysis.supportFun B S y = c from rfl, hbot, le_bot_iff] at hle
    exact EReal.coe_ne_bot _ hle
  have hsub : S ⊆ {z : E | B z y ≤ c.toReal} := by
    intro z hz
    have hle := VariationalAnalysis.le_supportFun B hz y
    rw [show VariationalAnalysis.supportFun B S y = c from rfl,
      ← EReal.coe_toReal hntop hnbot, EReal.coe_le_coe_iff] at hle
    exact hle
  have hcl_sub : closure S ⊆ {z : E | B z y ≤ c.toReal} :=
    closure_minimal hsub (isClosed_le (hB y) continuous_const)
  rw [← EReal.coe_toReal hntop hnbot, EReal.coe_le_coe_iff]
  exact hcl_sub hx

/-- Passing to the lower semicontinuous hull preserves the Fenchel conjugate:
`(lscHull f)^* = f^*`. -/
theorem fenchelConjugate_lscHull_eq [AddCommGroup X] [Module ℝ X] (f : X → EReal) :
    TauCeti.fenchelConjugate (topDualPairing ℝ X).flip (lscHull f) =
      TauCeti.fenchelConjugate (topDualPairing ℝ X).flip f := by
  ext xstar
  rw [fenchelConjugate_eq_supportFun_epigraph, fenchelConjugate_eq_supportFun_epigraph,
    epigraph_lscHull_eq_closure]
  exact congrFun (supportFun_closure_eq (topDualPairing ℝ (X × ℝ)).flip
    (fun ℓ ↦ ℓ.continuous) _) _

/-- If `f` is nearly convex, then the real epigraph of `lscHull f` is convex. -/
theorem IsNearlyConvexFun.convex_epigraph_lscHull [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {f : X → EReal}
    (hf : IsNearlyConvexFun f) :
    Convex ℝ {p : X × ℝ | lscHull f p.1 ≤ (p.2 : EReal)} := by
  rw [epigraph_lscHull_eq_closure]
  exact hf.closure_convex

/-- If `f` is proper and int-nearly convex, then `lscHull f` is proper. -/
theorem IsIntNearlyConvexFun.isProper_lscHull [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf : IsIntNearlyConvexFun f) :
    TauCeti.IsProper (lscHull f) := by
  rw [TauCeti.isProper_iff]
  refine ⟨?_, ?_⟩
  · rcases hf with ⟨C, hC, ⟨⟨x₀, r₀⟩, hint⟩, hCsub, hsubcl⟩
    intro x₁ hx₁
    have hcl_sub : {p : X × ℝ | lscHull f p.1 ≤ (p.2 : EReal)} ⊆ closure C := by
      rw [epigraph_lscHull_eq_closure]
      exact closure_minimal hsubcl isClosed_closure
    have hbar0 : lscHull f x₀ = ⊥ :=
      epigraph_eq_bot_of_mem_interior_of_eq_bot (f := lscHull f) hC
        (hCsub.trans fun p hp ↦ (lscHull_le f p.1).trans hp) hcl_sub hint hx₁
    have hbot0 : f x₀ = ⊥ := by
      by_contra hne
      have hle : ∀ M : ℝ, f x₀ ≤ (M : EReal) := by
        intro M
        have hmem_cl : (x₀, 2 * M - r₀) ∈ closure C :=
          hcl_sub (by simp [hbar0])
        have hmid : ((1 / 2 : ℝ) • (x₀, r₀) + (1 / 2 : ℝ) • (x₀, 2 * M - r₀)) ∈ interior C :=
          hC.combo_interior_closure_mem_interior hint hmem_cl (by norm_num)
            (by norm_num) (by norm_num)
        have hp : ((x₀, M) : X × ℝ) ∈ C := by
          refine interior_subset ?_
          convert hmid using 1
          ext
          · simp [← add_smul]; norm_num
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        exact hCsub hp
      rcases eq_or_ne (f x₀) ⊤ with htop | hntop
      · have := hle 0
        rw [htop, top_le_iff] at this
        exact EReal.coe_ne_top 0 this
      · have hlt := hle ((f x₀).toReal - 1)
        rw [← EReal.coe_toReal hntop hne, EReal.coe_le_coe_iff, EReal.toReal_coe] at hlt
        linarith
    exact hf_prop.ne_bot x₀ hbot0
  · rcases hf_prop.exists_ne_top with ⟨x₀, hx₀⟩
    exact ⟨x₀, ne_top_of_le_ne_top hx₀ (lscHull_le f x₀)⟩

/-- If `f` is proper and int-nearly convex, then its effective domain `{x | f x < ⊤}` is
int-nearly convex and `interior {x | f x < ⊤} = Prod.fst '' interior (epigraph f)`. -/
theorem IsIntNearlyConvexFun.isIntNearlyConvex_effDom [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf : IsIntNearlyConvexFun f) :
    IsIntNearlyConvex {x : X | f x < ⊤} ∧
      interior {x : X | f x < ⊤} =
        Prod.fst '' interior {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  have heff : {x : X | f x < ⊤} = Prod.fst '' {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    ext x
    simp only [mem_ofPred_eq, mem_image, Prod.exists]
    constructor
    · intro hlt
      have hntop : f x ≠ ⊤ := hlt.ne
      have hnbot : f x ≠ ⊥ := hf_prop.ne_bot x
      exact ⟨x, (f x).toReal, (EReal.coe_toReal hntop hnbot).ge, rfl⟩
    · rintro ⟨y, r, hr, rfl⟩
      exact lt_of_le_of_lt hr (EReal.coe_lt_top r)
  rw [heff]
  exact hf.image_of_isOpenMap (T := LinearMap.fst ℝ X ℝ) continuous_fst isOpenMap_fst

/-- For a proper int-nearly convex function `f`, the interior of its real epigraph coincides
with the strict epigraph restricted to `interior {x | f x < ⊤}`. -/
theorem IsIntNearlyConvexFun.interior_epigraph_eq [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf : IsIntNearlyConvexFun f) :
    interior {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} =
      {p : X × ℝ | p.1 ∈ interior {x : X | f x < ⊤} ∧ f p.1 < (p.2 : EReal)} := by
  have heff := (hf.isIntNearlyConvex_effDom hf_prop).2
  ext ⟨x, r⟩
  simp only [mem_ofPred_eq]
  constructor
  · intro hint
    refine ⟨?_, ?_⟩
    · rw [heff]
      exact ⟨(x, r), hint, rfl⟩
    · rw [mem_interior_iff_mem_nhds] at hint
      rcases mem_nhds_prod_iff.1 hint with ⟨U, hU, V, hV, hUV⟩
      rcases Metric.nhds_basis_ball.mem_iff.1 hV with ⟨δ, hδ_pos, hδV⟩
      have hrV : r - δ / 2 ∈ V := hδV <| by
        rw [Metric.mem_ball, Real.dist_eq, show r - δ / 2 - r = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      have hle : f x ≤ ((r - δ / 2 : ℝ) : EReal) :=
        hUV (mk_mem_prod (mem_of_mem_nhds hU) hrV)
      exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.2 (by linarith))
  · rintro ⟨hx, hlt⟩
    rw [heff] at hx
    rcases hx with ⟨⟨x', r₁⟩, hint₁, h_eq⟩
    dsimp only at h_eq
    subst h_eq
    by_cases hle : r₁ ≤ r
    · exact prod_mem_interior_epigraph_shift hint₁ hle
    · push Not at hle
      have hntop : f x' ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
      have hnbot : f x' ≠ ⊥ := hf_prop.ne_bot x'
      set a : ℝ := (f x').toReal
      have ha_lt : a < r := by
        rw [← EReal.coe_toReal hntop hnbot, EReal.coe_lt_coe_iff] at hlt
        exact hlt
      rcases hf with ⟨C, hC, hintC, hCsub, hsubcl⟩
      have hint_eq := interior_eq_interior_of_convex_subset_closure hC hintC hCsub hsubcl
      have hint₁C : (x', r₁) ∈ interior C := by rwa [hint_eq.1]
      have haC : (x', a) ∈ closure C := hsubcl (by simp [a, EReal.coe_toReal hntop hnbot])
      have hden : 0 < r₁ - a := by linarith
      set t : ℝ := (r₁ - r) / (r₁ - a)
      have ht_pos : 0 < t := div_pos (by linarith) hden
      have ht_lt_one : t < 1 := (div_lt_one hden).2 (by linarith)
      have hcomb : (1 - t) • (x', r₁) + t • (x', a) ∈ interior C :=
        hC.combo_interior_closure_mem_interior hint₁C haC (sub_pos.2 ht_lt_one)
          ht_pos.le (by ring)
      rw [← hint_eq.1]
      convert hcomb using 1
      ext
      · simp [← add_smul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
        field_simp [hden.ne']
        ring

/-- On the interior of its effective domain, a proper int-nearly convex function coincides with
its lower semicontinuous hull. -/
theorem IsIntNearlyConvexFun.lscHull_eq_of_mem_interior_dom [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf : IsIntNearlyConvexFun f)
    {x : X} (hx : x ∈ interior {x : X | f x < ⊤}) :
    lscHull f x = f x := by
  refine le_antisymm (lscHull_le f x) ?_
  by_contra hlt
  push Not at hlt
  have hfx_top : f x ≠ ⊤ := (interior_subset hx : f x < ⊤).ne
  have hfx_bot : f x ≠ ⊥ := hf_prop.ne_bot x
  have hbar_bot : lscHull f x ≠ ⊥ := (hf.isProper_lscHull hf_prop).ne_bot x
  have hbar_top : lscHull f x ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
  set b : ℝ := (lscHull f x).toReal
  set a : ℝ := (f x).toReal
  have hba : b < a := by
    rw [← EReal.coe_toReal hbar_top hbar_bot, ← EReal.coe_toReal hfx_top hfx_bot,
      EReal.coe_lt_coe_iff] at hlt
    exact hlt
  set r : ℝ := (b + a) / 2
  have hmem_bar : (x, b) ∈ {p : X × ℝ | lscHull f p.1 ≤ (p.2 : EReal)} := by
    simp [b, EReal.coe_toReal hbar_top hbar_bot]
  rw [epigraph_lscHull_eq_closure] at hmem_bar
  have hint_eq_fun := hf.interior_epigraph_eq hf_prop
  have hmem_int : (x, a + 1) ∈ interior {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    rw [hint_eq_fun]
    refine ⟨hx, ?_⟩
    rw [← EReal.coe_toReal hfx_top hfx_bot, EReal.coe_lt_coe_iff]
    linarith
  rcases hf with ⟨C, hC, hintC, hCsub, hsubcl⟩
  have hint_eq := interior_eq_interior_of_convex_subset_closure hC hintC hCsub hsubcl
  have hcl_eq : closure {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} = closure C :=
    Subset.antisymm (closure_minimal hsubcl isClosed_closure) (closure_mono hCsub)
  have hbC : (x, b) ∈ closure C := hcl_eq ▸ hmem_bar
  have ha1C : (x, a + 1) ∈ interior C := hint_eq.1 ▸ hmem_int
  have hden : 0 < a + 1 - b := by linarith
  set t : ℝ := (r - b) / (a + 1 - b)
  have ht_pos : 0 < t := div_pos (by linarith [show b < r by dsimp [r]; linarith]) hden
  have ht_lt_one : t < 1 :=
    (div_lt_one hden).2 (by linarith [show r < a + 1 by dsimp [r]; linarith])
  have hcomb : t • (x, a + 1) + (1 - t) • (x, b) ∈ interior C :=
    hC.combo_interior_closure_mem_interior ha1C hbC ht_pos (sub_nonneg.2 ht_lt_one.le) (by ring)
  have hcomb_epi : t • (x, a + 1) + (1 - t) • (x, b) ∈
      {p : X × ℝ | p.1 ∈ interior {x : X | f x < ⊤} ∧ f p.1 < (p.2 : EReal)} := by
    rw [← hint_eq_fun, ← hint_eq.1]
    exact hcomb
  have hr_eq : t * (a + 1) + (1 - t) * b = r := by
    dsimp [t]
    field_simp [hden.ne']
    ring
  have hlt_r : f x < (r : EReal) := by
    have h2 := hcomb_epi.2
    simp only [Prod.fst_add, Prod.smul_fst, ← add_smul, add_sub_cancel,
      one_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hr_eq] at h2
    exact h2
  rw [← EReal.coe_toReal hfx_top hfx_bot, EReal.coe_lt_coe_iff] at hlt_r
  dsimp [r] at hlt_r
  linarith

/-- A proper int-nearly convex function is continuous (as a real-valued function) on the
interior of its effective domain. -/
theorem IsIntNearlyConvexFun.continuousOn_interior_dom [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {f : X → EReal}
    (hf_prop : TauCeti.IsProper f) (hf : IsIntNearlyConvexFun f) :
    ContinuousOn (fun x : X ↦ (f x).toReal) (interior {x : X | f x < ⊤}) := by
  set U : Set X := interior {x : X | f x < ⊤}
  have hU_open : IsOpen U := isOpen_interior
  have hU_conv : Convex ℝ U := by
    have hdom := (hf.isIntNearlyConvex_effDom hf_prop).1
    rw [show U = interior (closure {x : X | f x < ⊤}) from hdom.interior_eq_interior_closure]
    exact hdom.isNearlyConvex.closure_convex.interior
  have hconv_bar : ConvexOn ℝ {x : X | lscHull f x ≠ ⊤} (fun x ↦ (lscHull f x).toReal) :=
    TauCeti.convexOn_toReal (IsNearlyConvexFun.convex_epigraph_lscHull hf.isNearlyConvex)
      (hf.isProper_lscHull hf_prop).ne_bot
  have hU_sub : U ⊆ {x : X | lscHull f x ≠ ⊤} := by
    intro x hx
    rw [mem_ofPred_eq, hf.lscHull_eq_of_mem_interior_dom hf_prop hx]
    exact (interior_subset hx : f x < ⊤).ne
  have hconv_U : ConvexOn ℝ U (fun x ↦ (f x).toReal) := by
    refine (hconv_bar.subset hU_sub hU_conv).congr fun x hx ↦ ?_
    dsimp only
    rw [hf.lscHull_eq_of_mem_interior_dom hf_prop hx]
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨x₀, hx₀⟩
  have hmem_int : (x₀, (f x₀).toReal + 1) ∈ interior {p : X × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    rw [hf.interior_epigraph_eq hf_prop]
    refine ⟨hx₀, ?_⟩
    have hntop : f x₀ ≠ ⊤ := (interior_subset hx₀ : f x₀ < ⊤).ne
    calc f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal hntop (hf_prop.ne_bot x₀)).symm
      _ < (((f x₀).toReal + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (lt_add_one _)
  rw [mem_interior_iff_mem_nhds] at hmem_int
  rcases mem_nhds_prod_iff.1 hmem_int with ⟨W₁, hW₁, V₁, hV₁, hW₁_sub⟩
  have hr₁_mem : (f x₀).toReal + 1 ∈ V₁ := mem_of_mem_nhds hV₁
  have hW_nhds : W₁ ∩ U ∈ 𝓝 x₀ := inter_mem hW₁ (hU_open.mem_nhds hx₀)
  set V₀ : Set X :=
    ((fun z : X ↦ x₀ + z) ⁻¹' (W₁ ∩ U)) ∩ ((fun z : X ↦ x₀ - z) ⁻¹' (W₁ ∩ U))
  have hV₀_nhds : V₀ ∈ 𝓝 (0 : X) := by
    refine inter_mem ?_ ?_
    · exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hW_nhds)
    · exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hW_nhds)
  rw [continuousAt_def]
  intro S hS
  rcases Metric.nhds_basis_ball.mem_iff.1 hS with ⟨ε, hε, hεS⟩
  set t : ℝ := min 1 (ε / 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hε)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le_eps : t ≤ ε / 2 := min_le_right _ _
  have hsmul_nhds : (fun x : X ↦ t⁻¹ • (x - x₀)) ⁻¹' V₀ ∈ 𝓝 x₀ := by
    have hcont : ContinuousAt (fun x : X ↦ t⁻¹ • (x - x₀)) x₀ :=
      (continuous_const.smul (continuous_id.sub continuous_const)).continuousAt
    exact hcont.preimage_mem_nhds (by simpa using hV₀_nhds)
  have hW_sub : Subtype.val ⁻¹' ((fun x : X ↦ t⁻¹ • (x - x₀)) ⁻¹' V₀) ∈ 𝓝 (⟨x₀, hx₀⟩ : U) := by
    rw [nhds_induced]
    exact Filter.preimage_mem_comap hsmul_nhds
  refine Filter.mem_of_superset hW_sub fun ⟨x, hxU⟩ hx_mem ↦ hεS ?_
  set v : X := t⁻¹ • (x - x₀)
  have hv_eq : x = x₀ + t • v := by
    simp only [v, smul_inv_smul₀ ht_pos.ne', add_sub_cancel]
  have hpos_v : x₀ + v ∈ W₁ ∩ U := hx_mem.1
  have hneg_v : x₀ - v ∈ W₁ ∩ U := hx_mem.2
  have hub (z : X) (hz : z ∈ W₁ ∩ U) : (f z).toReal ≤ (f x₀).toReal + 1 := by
    have hle : f z ≤ (((f x₀).toReal + 1 : ℝ) : EReal) :=
      hW₁_sub (mk_mem_prod hz.1 hr₁_mem)
    have hz_top : f z ≠ ⊤ := (interior_subset hz.2 : f z < ⊤).ne
    rw [← EReal.coe_toReal hz_top (hf_prop.ne_bot z), EReal.coe_le_coe_iff] at hle
    exact hle
  have hup_x : (f x).toReal ≤ (f x₀).toReal + t := by
    have hcomb : x = (1 - t) • x₀ + t • (x₀ + v) := by
      rw [hv_eq, smul_add, sub_smul, one_smul]; abel
    have hcv := hconv_U.2 hx₀ hpos_v.2 (sub_nonneg.2 ht_le1) ht_pos.le (by ring)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
    dsimp only at hcv
    have h1 := hub _ hpos_v
    nlinarith
  have hlow_x : (f x₀).toReal - t ≤ (f x).toReal := by
    have hcomb : x₀ = (1 / (1 + t)) • x + (t / (1 + t)) • (x₀ - v) := by
      have hden : (1 + t) ≠ 0 := by linarith
      have hmul : (1 / (1 + t)) * t = t / (1 + t) := by ring
      calc x₀ = (1 : ℝ) • x₀ := (one_smul ℝ x₀).symm
        _ = (1 / (1 + t) + t / (1 + t)) • x₀ := by congr 1; field_simp [hden]
        _ = (1 / (1 + t)) • (x₀ + t • v) + (t / (1 + t)) • (x₀ - v) := by
            rw [smul_add, smul_sub, smul_smul, hmul]
            module
        _ = (1 / (1 + t)) • x + (t / (1 + t)) • (x₀ - v) := by rw [← hv_eq]
    have hden : 0 < 1 + t := by linarith
    have hcv := hconv_U.2 hxU hneg_v.2 (one_div_nonneg.2 hden.le) (div_nonneg ht_pos.le hden.le)
      (by field_simp [hden.ne'])
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
    dsimp only at hcv
    have h1 := hub _ hneg_v
    have hmul : (1 + t) * (f x₀).toReal ≤ (f x).toReal + t * ((f x₀).toReal + 1) := by
      have h2 := mul_le_mul_of_nonneg_left hcv hden.le
      have hsimpl : (1 + t) * (1 / (1 + t) * (f x).toReal + t / (1 + t) * (f (x₀ - v)).toReal) =
          (f x).toReal + t * (f (x₀ - v)).toReal := by
        field_simp [hden.ne']
      rw [hsimpl] at h2
      nlinarith
    linarith
  simp only [Set.domRestrict_apply]
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- On a normed space, a proper int-nearly convex function is locally Lipschitz continuous
around every point in the interior of its effective domain. -/
theorem IsIntNearlyConvexFun.exists_lipschitzOnWith_ball_of_mem_interior_dom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal}
    (hf_prop : TauCeti.IsProper f) (hf : IsIntNearlyConvexFun f)
    {x₀ : E} (hx₀ : x₀ ∈ interior {x : E | f x < ⊤}) :
    ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ Metric.ball x₀ r ⊆ interior {x : E | f x < ⊤} ∧
      LipschitzOnWith K (fun x : E ↦ (f x).toReal) (Metric.ball x₀ r) := by
  set U : Set E := interior {x : E | f x < ⊤}
  have hU_conv : Convex ℝ U := by
    have hdom := (hf.isIntNearlyConvex_effDom hf_prop).1
    rw [show U = interior (closure {x : E | f x < ⊤}) from hdom.interior_eq_interior_closure]
    exact hdom.isNearlyConvex.closure_convex.interior
  have hconv_bar : ConvexOn ℝ {x : E | lscHull f x ≠ ⊤} (fun x ↦ (lscHull f x).toReal) :=
    TauCeti.convexOn_toReal (IsNearlyConvexFun.convex_epigraph_lscHull hf.isNearlyConvex)
      (hf.isProper_lscHull hf_prop).ne_bot
  have hU_sub : U ⊆ {x : E | lscHull f x ≠ ⊤} := by
    intro x hx
    rw [mem_ofPred_eq, hf.lscHull_eq_of_mem_interior_dom hf_prop hx]
    exact (interior_subset hx : f x < ⊤).ne
  have hconv_U : ConvexOn ℝ U (fun x ↦ (f x).toReal) := by
    refine (hconv_bar.subset hU_sub hU_conv).congr fun x hx ↦ ?_
    dsimp only
    rw [hf.lscHull_eq_of_mem_interior_dom hf_prop hx]
  have hmem_int : (x₀, (f x₀).toReal + 1) ∈ interior {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    rw [hf.interior_epigraph_eq hf_prop]
    refine ⟨hx₀, ?_⟩
    have hntop : f x₀ ≠ ⊤ := (interior_subset hx₀ : f x₀ < ⊤).ne
    calc f x₀ = ((f x₀).toReal : EReal) := (EReal.coe_toReal hntop (hf_prop.ne_bot x₀)).symm
      _ < (((f x₀).toReal + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (lt_add_one _)
  rw [mem_interior_iff_mem_nhds] at hmem_int
  rcases mem_nhds_prod_iff.1 hmem_int with ⟨W₁, hW₁, V₁, hV₁, hW₁_sub⟩
  have hr₁_mem : (f x₀).toReal + 1 ∈ V₁ := mem_of_mem_nhds hV₁
  have hnhds : W₁ ∩ U ∈ 𝓝 x₀ := inter_mem hW₁ (isOpen_interior.mem_nhds hx₀)
  rcases Metric.nhds_basis_ball.mem_iff.1 hnhds with ⟨R, hR_pos, hR_sub⟩
  have hball_U : Metric.ball x₀ R ⊆ U := hR_sub.trans inter_subset_right
  have hub : ∀ z ∈ Metric.ball x₀ R, (f z).toReal ≤ (f x₀).toReal + 1 := by
    intro z hz
    have hle : f z ≤ (((f x₀).toReal + 1 : ℝ) : EReal) :=
      hW₁_sub (mk_mem_prod (hR_sub hz).1 hr₁_mem)
    have hz_top : f z ≠ ⊤ := (interior_subset (hball_U hz) : f z < ⊤).ne
    rw [← EReal.coe_toReal hz_top (hf_prop.ne_bot z), EReal.coe_le_coe_iff] at hle
    exact hle
  have hlb : ∀ z ∈ Metric.ball x₀ R, (f x₀).toReal - 1 ≤ (f z).toReal := by
    intro z hz
    have hsym : (2 : ℝ) • x₀ - z ∈ Metric.ball x₀ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have heq : (2 : ℝ) • x₀ - z - x₀ = -(z - x₀) := by module
      rw [heq, norm_neg]
      exact hz
    have hmid : x₀ = ((1 / 2 : ℝ)) • z + ((1 / 2 : ℝ)) • ((2 : ℝ) • x₀ - z) := by module
    have hcv := hconv_U.2 (hball_U hz) (hball_U hsym) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid, smul_eq_mul, smul_eq_mul] at hcv
    linarith [hub _ hsym]
  refine ⟨R / 2, Real.toNNReal (4 / R), half_pos hR_pos,
    (Metric.ball_subset_ball (half_le_self hR_pos.le)).trans hball_U, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal (4 / R) (by positivity)]
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; simp
  set d : ℝ := dist x y
  have hd_pos : 0 < d := dist_pos.2 hxy
  set z : E := y + ((R / 2) / d) • (y - x)
  have hz_ball : z ∈ Metric.ball x₀ R := by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have h1 : z - x₀ = (y - x₀) + ((R / 2) / d) • (y - x) := by dsimp [z]; abel
    rw [h1]
    calc ‖(y - x₀) + ((R / 2) / d) • (y - x)‖
        ≤ ‖y - x₀‖ + ‖((R / 2) / d) • (y - x)‖ := norm_add_le _ _
      _ = ‖y - x₀‖ + ((R / 2) / d) * ‖y - x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = ‖y - x₀‖ + R / 2 := by
          have : ‖y - x‖ = d := by rw [← dist_eq_norm, dist_comm]
          rw [this, div_mul_cancel₀ _ hd_pos.ne']
      _ < R / 2 + R / 2 := by linarith
      _ = R := add_halves R
  have hden : 0 < d + R / 2 := by linarith
  set t : ℝ := d / (d + R / 2)
  have ht_nonneg : 0 ≤ t := div_nonneg hd_pos.le hden.le
  have ht_le1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
  have hy_comb : y = (1 - t) • x + t • z := by
    dsimp [t, z]
    have h1 : 1 - d / (d + R / 2) = (R / 2) / (d + R / 2) := by
      field_simp [hden.ne']; ring
    rw [h1, smul_add, smul_smul]
    have hmul : (d / (d + R / 2)) * ((R / 2) / d) = (R / 2) / (d + R / 2) := by
      field_simp [hden.ne', hd_pos.ne']
    rw [hmul, smul_sub]
    have hsum1 : (R / 2) / (d + R / 2) + d / (d + R / 2) = 1 := by
      field_simp [hden.ne']; ring
    calc y = (1 : ℝ) • y := (one_smul ℝ y).symm
      _ = ((R / 2) / (d + R / 2) + d / (d + R / 2)) • y := by rw [hsum1]
      _ = ((R / 2) / (d + R / 2)) • x +
            ((d / (d + R / 2)) • y + (((R / 2) / (d + R / 2)) • y -
              ((R / 2) / (d + R / 2)) • x)) := by module
  have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball (half_le_self hR_pos.le) hx
  have hcv := hconv_U.2 (hball_U hxR) (hball_U hz_ball) (sub_nonneg.2 ht_le1) ht_nonneg (by ring)
  rw [← hy_comb, smul_eq_mul, smul_eq_mul] at hcv
  have hdiff : (f y).toReal - (f x).toReal ≤ (4 / R) * d := by
    have hzx : (f z).toReal - (f x).toReal ≤ 2 := by linarith [hub z hz_ball, hlb x hxR]
    have h1 : (f y).toReal - (f x).toReal ≤ t * ((f z).toReal - (f x).toReal) := by linarith
    have h2 : t * ((f z).toReal - (f x).toReal) ≤ t * 2 :=
      mul_le_mul_of_nonneg_left hzx ht_nonneg
    have h3 : t * 2 ≤ (4 / R) * d := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have hmul : (4 / R) * d * (d + R / 2) = (4 / R) * d ^ 2 + 2 * d := by
        field_simp [hR_pos.ne']; ring
      nlinarith [sq_nonneg d, div_pos (by norm_num : (0 : ℝ) < 4) hR_pos]
    linarith
  have hdiff_symm : (f x).toReal - (f y).toReal ≤ (4 / R) * d := by
    set z' : E := x + ((R / 2) / d) • (x - y)
    have hz'_ball : z' ∈ Metric.ball x₀ R := by
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      have h1 : z' - x₀ = (x - x₀) + ((R / 2) / d) • (x - y) := by dsimp [z']; abel
      rw [h1]
      calc ‖(x - x₀) + ((R / 2) / d) • (x - y)‖
          ≤ ‖x - x₀‖ + ‖((R / 2) / d) • (x - y)‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ((R / 2) / d) * ‖x - y‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ = ‖x - x₀‖ + R / 2 := by
            have : ‖x - y‖ = d := by rw [← dist_eq_norm]
            rw [this, div_mul_cancel₀ _ hd_pos.ne']
        _ < R / 2 + R / 2 := by linarith
        _ = R := add_halves R
    have hx_comb : x = (1 - t) • y + t • z' := by
      dsimp [t, z']
      have h1 : 1 - d / (d + R / 2) = (R / 2) / (d + R / 2) := by
        field_simp [hden.ne']; ring
      rw [h1, smul_add, smul_smul]
      have hmul : (d / (d + R / 2)) * ((R / 2) / d) = (R / 2) / (d + R / 2) := by
        field_simp [hden.ne', hd_pos.ne']
      rw [hmul, smul_sub]
      have hsum1 : (R / 2) / (d + R / 2) + d / (d + R / 2) = 1 := by
        field_simp [hden.ne']; ring
      calc x = (1 : ℝ) • x := (one_smul ℝ x).symm
        _ = ((R / 2) / (d + R / 2) + d / (d + R / 2)) • x := by rw [hsum1]
        _ = ((R / 2) / (d + R / 2)) • y +
              ((d / (d + R / 2)) • x + (((R / 2) / (d + R / 2)) • x -
                ((R / 2) / (d + R / 2)) • y)) := by module
    have hyR : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball (half_le_self hR_pos.le) hy
    have hcv' := hconv_U.2 (hball_U hyR) (hball_U hz'_ball) (sub_nonneg.2 ht_le1) ht_nonneg
      (by ring)
    rw [← hx_comb, smul_eq_mul, smul_eq_mul] at hcv'
    have hzy : (f z').toReal - (f y).toReal ≤ 2 := by linarith [hub z' hz'_ball, hlb y hyR]
    have h1 : (f x).toReal - (f y).toReal ≤ t * ((f z').toReal - (f y).toReal) := by linarith
    have h2 : t * ((f z').toReal - (f y).toReal) ≤ t * 2 :=
      mul_le_mul_of_nonneg_left hzy ht_nonneg
    have h3 : t * 2 ≤ (4 / R) * d := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have hmul : (4 / R) * d * (d + R / 2) = (4 / R) * d ^ 2 + 2 * d := by
        field_simp [hR_pos.ne']; ring
      nlinarith [sq_nonneg d, div_pos (by norm_num : (0 : ℝ) < 4) hR_pos]
    linarith
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hdiff], hdiff_symm⟩

/-! ### 4. Support-Function Sum Rule for Int-Nearly Convex Sets -/

/-- **Support-function sum rule for int-nearly convex sets**: if `Ω₁, Ω₂ ⊆ X` are int-nearly
convex with `(interior Ω₁ ∩ interior Ω₂).Nonempty`, then
`σ_{Ω₁ ∩ Ω₂} = σ_{Ω₁} □ σ_{Ω₂}` and at every `x*` where `σ_{Ω₁ ∩ Ω₂}(x*) ≠ ⊤`, the infimal
convolution is attained by some `x₁* + x₂* = x*`. -/
theorem supportFun_inter_eq_add_of_isIntNearlyConvex [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] {Ω₁ Ω₂ : Set X}
    (h₁ : IsIntNearlyConvex Ω₁) (h₂ : IsIntNearlyConvex Ω₂)
    (hint : (interior Ω₁ ∩ interior Ω₂).Nonempty) :
    VariationalAnalysis.supportFun (topDualPairing ℝ X).flip (Ω₁ ∩ Ω₂) =
        VariationalAnalysis.infConv
          (VariationalAnalysis.supportFun (topDualPairing ℝ X).flip Ω₁)
          (VariationalAnalysis.supportFun (topDualPairing ℝ X).flip Ω₂) ∧
      ∀ xstar : StrongDual ℝ X,
        VariationalAnalysis.supportFun (topDualPairing ℝ X).flip (Ω₁ ∩ Ω₂) xstar ≠ ⊤ →
          ∃ xstar₁ xstar₂ : StrongDual ℝ X, xstar₁ + xstar₂ = xstar ∧
            VariationalAnalysis.supportFun (topDualPairing ℝ X).flip (Ω₁ ∩ Ω₂) xstar =
              VariationalAnalysis.supportFun (topDualPairing ℝ X).flip Ω₁ xstar₁ +
                VariationalAnalysis.supportFun (topDualPairing ℝ X).flip Ω₂ xstar₂ := by
  rcases h₁ with ⟨C₁, hC₁, hint₁, hsub₁, hcl₁⟩
  rcases h₂ with ⟨C₂, hC₂, hint₂, hsub₂, hcl₂⟩
  have hint_eq1 := interior_eq_interior_of_convex_subset_closure hC₁ hint₁ hsub₁ hcl₁
  have hint_eq2 := interior_eq_interior_of_convex_subset_closure hC₂ hint₂ hsub₂ hcl₂
  have hcl_eq1 : closure Ω₁ = closure C₁ :=
    Subset.antisymm (closure_minimal hcl₁ isClosed_closure) (closure_mono hsub₁)
  have hcl_eq2 : closure Ω₂ = closure C₂ :=
    Subset.antisymm (closure_minimal hcl₂ isClosed_closure) (closure_mono hsub₂)
  set K₁ : Set X := closure C₁
  set K₂ : Set X := closure C₂
  have hcl_inter : closure (Ω₁ ∩ Ω₂) = K₁ ∩ K₂ := by
    refine Subset.antisymm (closure_inter_subset_inter_closure Ω₁ Ω₂ |>.trans ?_) ?_
    · rw [hcl_eq1, hcl_eq2]
    · rintro x ⟨hx₁, hx₂⟩
      rcases hint with ⟨x₀, hx₀₁, hx₀₂⟩
      have hx₀1C : x₀ ∈ interior C₁ := by rwa [hint_eq1.1]
      have hx₀2C : x₀ ∈ interior C₂ := by rwa [hint_eq2.1]
      rw [mem_closure_iff_nhds]
      intro U hU
      have hcont : ContinuousAt (fun t : ℝ ↦ (1 - t) • x + t • x₀) 0 :=
        ((continuous_const.sub continuous_id).smul continuous_const |>.add
          (continuous_id.smul continuous_const)).continuousAt
      rcases Metric.nhds_basis_ball.mem_iff.1
        (hcont.preimage_mem_nhds (by simpa using hU)) with ⟨δ, hδ_pos, hδU⟩
      set t : ℝ := min (δ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
      have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hcomb1 : (1 - t) • x + t • x₀ ∈ interior C₁ := by
        rw [add_comm]
        exact hC₁.combo_interior_closure_mem_interior hx₀1C hx₁ ht_pos
          (sub_nonneg.2 ht_lt_one.le) (by linarith)
      have hcomb2 : (1 - t) • x + t • x₀ ∈ interior C₂ := by
        rw [add_comm]
        exact hC₂.combo_interior_closure_mem_interior hx₀2C hx₂ ht_pos
          (sub_nonneg.2 ht_lt_one.le) (by linarith)
      refine ⟨(1 - t) • x + t • x₀, hδU ?_,
        hsub₁ (interior_subset hcomb1), hsub₂ (interior_subset hcomb2)⟩
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hB_cont (ℓ : StrongDual ℝ X) :
      Continuous fun x : X ↦ (topDualPairing ℝ X).flip x ℓ := ℓ.continuous
  have hs1 : VariationalAnalysis.supportFun (topDualPairing ℝ X).flip Ω₁ =
      VariationalAnalysis.supportFun (topDualPairing ℝ X).flip K₁ := by
    rw [← hcl_eq1]; exact (supportFun_closure_eq _ hB_cont Ω₁).symm
  have hs2 : VariationalAnalysis.supportFun (topDualPairing ℝ X).flip Ω₂ =
      VariationalAnalysis.supportFun (topDualPairing ℝ X).flip K₂ := by
    rw [← hcl_eq2]; exact (supportFun_closure_eq _ hB_cont Ω₂).symm
  have hs12 : VariationalAnalysis.supportFun (topDualPairing ℝ X).flip (Ω₁ ∩ Ω₂) =
      VariationalAnalysis.supportFun (topDualPairing ℝ X).flip (K₁ ∩ K₂) := by
    rw [← hcl_inter]; exact (supportFun_closure_eq _ hB_cont (Ω₁ ∩ Ω₂)).symm
  have hf_conv : Convex ℝ {p : X × ℝ | VariationalAnalysis.charIndicator K₁ p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hC₁.closure
  have hg_conv : Convex ℝ {p : X × ℝ | VariationalAnalysis.charIndicator K₂ p.1 ≤ (p.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hC₂.closure
  rcases hint with ⟨x₀, hx₀₁, hx₀₂⟩
  have hqual : ∃ z₀ : X, VariationalAnalysis.charIndicator K₁ z₀ ≠ ⊤ ∧
      VariationalAnalysis.charIndicator K₂ z₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, VariationalAnalysis.charIndicator K₂ w ≤ (M : EReal) := by
    refine ⟨x₀, ?_, ?_, 0, ?_⟩
    · simp [hcl₁ (interior_subset hx₀₁)]
    · simp [hcl₂ (interior_subset hx₀₂)]
    · refine Filter.mem_of_superset (isOpen_interior.mem_nhds hx₀₂) fun w hw ↦ ?_
      simp [hcl₂ (interior_subset hw)]
  have hconj1 : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip
      (VariationalAnalysis.charIndicator K₁) =
      VariationalAnalysis.supportFun (topDualPairing ℝ X).flip K₁ :=
    VariationalAnalysis.fenchelConjugate_charIndicator _ K₁
  have hconj2 : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip
      (VariationalAnalysis.charIndicator K₂) =
      VariationalAnalysis.supportFun (topDualPairing ℝ X).flip K₂ :=
    VariationalAnalysis.fenchelConjugate_charIndicator _ K₂
  have hconj12 : TauCeti.fenchelConjugate (topDualPairing ℝ X).flip
      (VariationalAnalysis.charIndicator K₁ + VariationalAnalysis.charIndicator K₂) =
      VariationalAnalysis.supportFun (topDualPairing ℝ X).flip (K₁ ∩ K₂) := by
    rw [← VariationalAnalysis.charIndicator_inter]
    exact VariationalAnalysis.fenchelConjugate_charIndicator _ (K₁ ∩ K₂)
  rw [hs1, hs2, hs12]
  refine ⟨?_, ?_⟩
  · ext xstar
    have hMR := congrFun (TauCeti.fenchelConjugate_add_eq_infimalConv hf_conv hg_conv
      (VariationalAnalysis.charIndicator_ne_bot K₁)
      (VariationalAnalysis.charIndicator_ne_bot K₂) hqual) xstar
    rw [hconj12, hconj1, hconj2] at hMR
    rw [hMR, TauCeti.infimalConv_apply, VariationalAnalysis.infConv_apply]
  · intro xstar hntop
    rw [← hconj12] at hntop
    rcases TauCeti.exists_isExactInfimalConvAt_fenchelConjugate_add hf_conv hg_conv
      (VariationalAnalysis.charIndicator_ne_bot K₁)
      (VariationalAnalysis.charIndicator_ne_bot K₂) hqual hntop with ⟨η, hsum, _⟩
    rw [hconj12, hconj1, hconj2] at hsum
    exact ⟨η, xstar - η, add_sub_cancel η xstar, hsum⟩

end LscHullAndFunctions

/-! ### 5. Concrete Non-Convex Witnesses and Sharpness -/

section Witnesses

/-- The open unit square `(-1, 1) ×ˢ (-1, 1)` together with two adjacent corners `(1, 1)` and
`(1, -1)` in `ℝ × ℝ`. -/
def openSquarePlusCorners : Set (ℝ × ℝ) :=
  Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∪ {((1 : ℝ), (1 : ℝ)), ((1 : ℝ), (-1 : ℝ))}

/-- `Convex.openSquarePlusCorners` is int-nearly convex in `ℝ × ℝ`. -/
theorem openSquarePlusCorners_isIntNearlyConvex : IsIntNearlyConvex openSquarePlusCorners := by
  refine ⟨Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, (convex_Ioo _ _).prod (convex_Ioo _ _), ?_,
    subset_union_left, ?_⟩
  · rw [interior_prod_eq, isOpen_Ioo.interior_eq]
    exact ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    rintro p (⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | hpt)
    · exact ⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hpt
      rcases hpt with rfl | rfl <;> simp

/-- `Convex.openSquarePlusCorners` is not convex (the midpoint `(1, 0)` of `(1, 1)` and `(1, -1)`
lies outside the set). -/
theorem not_convex_openSquarePlusCorners : ¬ Convex ℝ openSquarePlusCorners := by
  intro hconv
  have h1 : ((1 : ℝ), (1 : ℝ)) ∈ openSquarePlusCorners := Or.inr (Or.inl rfl)
  have h2 : ((1 : ℝ), (-1 : ℝ)) ∈ openSquarePlusCorners := Or.inr (Or.inr rfl)
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have heq : (1 / 2 : ℝ) • ((1 : ℝ), (1 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (-1 : ℝ)) =
      ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp [smul_eq_mul]; norm_num
  rw [heq] at hmid
  simp [openSquarePlusCorners] at hmid

/-- The punctured line `{0}ᶜ ⊆ ℝ` is not int-nearly convex (its closure is `Set.univ`, whose
interior contains `0 ∉ {0}ᶜ`). -/
theorem not_isIntNearlyConvex_compl_zero : ¬ IsIntNearlyConvex ({(0 : ℝ)}ᶜ) := by
  intro h
  rcases (isIntNearlyConvex_iff_convex_closure_and_nonempty_interior_closure_subset.1 h) with
    ⟨_, _, hsub⟩
  have hcl : closure ({(0 : ℝ)}ᶜ) = Set.univ :=
    (dense_compl_singleton (0 : ℝ)).closure_eq
  rw [hcl, interior_univ] at hsub
  exact hsub (mem_univ (0 : ℝ)) rfl

end Witnesses

end Convex
