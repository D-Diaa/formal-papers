/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Minimax Value Function, Active Sets, and Lipschitz Continuity

Foundational setup and topological properties for the parametric minimax optimal value function
`V(φ) = inf_{γ ∈ Γ} sup_{ξ ∈ Ξ} φ(γ, ξ)` on `C(↥Γ × ↥Ξ, ℝ)` over nonempty compact subsets
`Γ ⊆ E` and `Ξ ⊆ F` of topological spaces `E` and `F`, proved under standard Lean axioms:

1. Inner supremum `innerSupVal`, minimax value `minimaxValue`, active maximizer set `activeMaxSet`,
   and outer optimal solution set `outerMinSet`.
2. Nonemptiness and compactness of `activeMaxSet`, continuity of `innerSupVal`, nonemptiness and
   compactness of `outerMinSet`, and upper hemicontinuity of `activeMaxSet`.
3. Global `1`-Lipschitz continuity of `minimaxValue` on `C(↥Γ × ↥Ξ, ℝ)` and equivalence of Hadamard
   and Dini directional lower/upper limits and directional differentiability.

## Main definitions

* `PaperLib.Optimization.Minimax.innerSupVal`,
  `PaperLib.Optimization.Minimax.minimaxValue`,
  `PaperLib.Optimization.Minimax.activeMaxSet`,
  `PaperLib.Optimization.Minimax.outerMinSet`.

## Main results

* `PaperLib.Optimization.Minimax.nonempty_activeMaxSet`,
  `PaperLib.Optimization.Minimax.isCompact_activeMaxSet`,
  `PaperLib.Optimization.Minimax.continuous_innerSupVal`,
  `PaperLib.Optimization.Minimax.nonempty_outerMinSet`,
  `PaperLib.Optimization.Minimax.isCompact_outerMinSet`,
  `PaperLib.Optimization.Minimax.minimaxValue_eq_innerSupVal`,
  `PaperLib.Optimization.Minimax.exists_nhds_activeMaxSet_subset`,
  `PaperLib.Optimization.Minimax.abs_minimaxValue_sub_le`,
  `PaperLib.Optimization.Minimax.liminf_hadamard_minimaxValue_eq_dini`,
  `PaperLib.Optimization.Minimax.limsup_hadamard_minimaxValue_eq_dini`,
  `PaperLib.Optimization.Minimax.tendsto_hadamard_minimaxValue_iff_dini`.

## References

* J. Frédéric Bonnans and Alexander Shapiro, *Perturbation Analysis of Optimization Problems*,
  Springer, 2000, Chapter 4 and Section 5.4.4, https://doi.org/10.1007/978-1-4612-1394-9.
-/

public section

noncomputable section

open Filter Set Topology

namespace PaperLib.Optimization.Minimax

section MinimaxSetup

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Inner supremum value `M_φ(γ) = sup_{ξ ∈ Ξ} φ(γ, ξ)` for `φ : C(↥Γ × ↥Ξ, ℝ)` and `γ : ↥Γ`. -/
@[expose] def innerSupVal (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) : ℝ :=
  ⨆ ξ : ↥Ξ, φ (γ, ξ)

lemma innerSupVal_def (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) :
    innerSupVal Γ Ξ φ γ = ⨆ ξ : ↥Ξ, φ (γ, ξ) := rfl

/-- Minimax optimal value function `V(φ) = inf_{γ ∈ Γ} M_φ(γ)` on `C(↥Γ × ↥Ξ, ℝ)`. -/
@[expose] def minimaxValue (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) : ℝ :=
  ⨅ γ : ↥Γ, innerSupVal Γ Ξ φ γ

lemma minimaxValue_def (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) :
    minimaxValue Γ Ξ φ = ⨅ γ : ↥Γ, innerSupVal Γ Ξ φ γ := rfl

/-- Inner active maximizer set `Ξ*_φ(γ) = {ξ ∈ Ξ | φ(γ, ξ) = M_φ(γ)}` as a subset of `F`. -/
@[expose] def activeMaxSet (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) : Set F :=
  {ξ : F | ∃ hξ : ξ ∈ Ξ, φ (γ, ⟨ξ, hξ⟩) = innerSupVal Γ Ξ φ γ}

lemma activeMaxSet_def (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) :
    activeMaxSet Γ Ξ φ γ = {ξ : F | ∃ hξ : ξ ∈ Ξ, φ (γ, ⟨ξ, hξ⟩) = innerSupVal Γ Ξ φ γ} := rfl

lemma mem_activeMaxSet_iff {Γ : Set E} {Ξ : Set F} {φ : C(↥Γ × ↥Ξ, ℝ)} {γ : ↥Γ} {ξ : F} :
    ξ ∈ activeMaxSet Γ Ξ φ γ ↔ ∃ hξ : ξ ∈ Ξ, φ (γ, ⟨ξ, hξ⟩) = innerSupVal Γ Ξ φ γ := Iff.rfl

lemma activeMaxSet_subset (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) :
    activeMaxSet Γ Ξ φ γ ⊆ Ξ := fun _ ⟨hξ, _⟩ ↦ hξ

/-- Outer optimal solution set `Γ*_φ = {γ ∈ Γ | M_φ(γ) = V(φ)}` as a subset of `E`. -/
@[expose] def outerMinSet (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) : Set E :=
  {γ : E | ∃ hγ : γ ∈ Γ, innerSupVal Γ Ξ φ ⟨γ, hγ⟩ = minimaxValue Γ Ξ φ}

lemma outerMinSet_def (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) :
    outerMinSet Γ Ξ φ = {γ : E | ∃ hγ : γ ∈ Γ, innerSupVal Γ Ξ φ ⟨γ, hγ⟩ = minimaxValue Γ Ξ φ} :=
  rfl

lemma mem_outerMinSet_iff {Γ : Set E} {Ξ : Set F} {φ : C(↥Γ × ↥Ξ, ℝ)} {γ : E} :
    γ ∈ outerMinSet Γ Ξ φ ↔ ∃ hγ : γ ∈ Γ, innerSupVal Γ Ξ φ ⟨γ, hγ⟩ = minimaxValue Γ Ξ φ :=
  Iff.rfl

lemma outerMinSet_subset (Γ : Set E) (Ξ : Set F) (φ : C(↥Γ × ↥Ξ, ℝ)) :
    outerMinSet Γ Ξ φ ⊆ Γ := fun _ ⟨hγ, _⟩ ↦ hγ

end MinimaxSetup

section MinimaxBasic

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

private lemma bddAbove_inner_range {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) :
    BddAbove (Set.range fun ξ : ↥Ξ ↦ φ (γ, ξ)) :=
  (isCompact_range (φ.continuous.comp (continuous_const.prodMk continuous_id))).bddAbove

lemma le_innerSupVal {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) (ξ : ↥Ξ) :
    φ (γ, ξ) ≤ innerSupVal Γ Ξ φ γ :=
  le_ciSup (bddAbove_inner_range φ γ) ξ

/-- Part (1a) of Proposition 1: for every `γ ∈ Γ`, the active maximizer set `Ξ*_φ(γ)` is
nonempty. -/
theorem nonempty_activeMaxSet {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    (hΞ_ne : Ξ.Nonempty) (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) :
    (activeMaxSet Γ Ξ φ γ).Nonempty := by
  have : Nonempty ↥Ξ := hΞ_ne.to_subtype
  have hcont : Continuous fun ξ : ↥Ξ ↦ φ (γ, ξ) :=
    φ.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ξ₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨ξ₀.1, ξ₀.2, le_antisymm (le_innerSupVal φ γ ξ₀) ?_⟩
  exact ciSup_le fun ξ ↦ hmax (Set.mem_univ ξ)

/-- Part (1b) of Proposition 1: for every `γ ∈ Γ`, `Ξ*_φ(γ)` is compact. -/
theorem isCompact_activeMaxSet {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) :
    IsCompact (activeMaxSet Γ Ξ φ γ) := by
  have hclosed_sub : IsClosed {ξ : ↥Ξ | innerSupVal Γ Ξ φ γ ≤ φ (γ, ξ)} :=
    isClosed_le continuous_const (φ.continuous.comp (continuous_const.prodMk continuous_id))
  have hcomp_sub : IsCompact {ξ : ↥Ξ | innerSupVal Γ Ξ φ γ ≤ φ (γ, ξ)} :=
    hclosed_sub.isCompact
  have himg : activeMaxSet Γ Ξ φ γ =
      Subtype.val '' {ξ : ↥Ξ | innerSupVal Γ Ξ φ γ ≤ φ (γ, ξ)} := by
    ext ξ
    constructor
    · rintro ⟨hξ, heq⟩
      exact ⟨⟨ξ, hξ⟩, heq.symm.le, rfl⟩
    · rintro ⟨⟨ξ, hξ⟩, hle, rfl⟩
      exact ⟨hξ, le_antisymm (le_innerSupVal φ γ ⟨ξ, hξ⟩) hle⟩
  rw [himg]
  exact hcomp_sub.image continuous_subtype_val

/-- Uniform tube estimate for `φ : C(↥Γ × ↥Ξ, ℝ)` around `γ₀ : ↥Γ`. -/
private lemma tube_uniform_close_subtype {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    (φ : C(↥Γ × ↥Ξ, ℝ)) (γ₀ : ↥Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 γ₀, ∀ γ ∈ U, ∀ ξ : ↥Ξ, |φ (γ, ξ) - φ (γ₀, ξ)| < ε := by
  have hcover : ∀ ξ : ↥Ξ, ∃ (U : Set ↥Γ) (O : Set ↥Ξ),
      IsOpen U ∧ IsOpen O ∧ γ₀ ∈ U ∧ ξ ∈ O ∧
      ∀ γ ∈ U, ∀ ξ' ∈ O, |φ (γ, ξ') - φ (γ₀, ξ)| < ε / 2 := by
    intro ξ
    have hcont : Filter.Tendsto (fun p : ↥Γ × ↥Ξ ↦ φ p) (𝓝 (γ₀, ξ)) (𝓝 (φ (γ₀, ξ))) :=
      φ.continuous.continuousAt
    have hball : ∀ᶠ p : ↥Γ × ↥Ξ in 𝓝 γ₀ ×ˢ 𝓝 ξ, |φ p - φ (γ₀, ξ)| < ε / 2 := by
      rw [← nhds_prod_eq]
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hcont (ε / 2) (by positivity)
    rw [Filter.eventually_prod_iff] at hball
    rcases hball with ⟨pU, hpU, pO, hpO, hsub⟩
    obtain ⟨U, hU_sub, hU_open, hγ₀U⟩ := mem_nhds_iff.mp hpU
    obtain ⟨O, hO_sub, hO_open, hξO⟩ := mem_nhds_iff.mp hpO
    exact ⟨U, O, hU_open, hO_open, hγ₀U, hξO, fun γ hγ ξ' hξ' ↦ hsub (hU_sub hγ) (hO_sub hξ')⟩
  choose U O hU_open hO_open hγ₀U hξO hbound using hcover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO_open
    fun ξ _ ↦ Set.mem_iUnion.mpr ⟨ξ, hξO ξ⟩
  refine ⟨⋂ ξ ∈ (s : Set ↥Ξ), U ξ, ?_, fun γ hγ ξ' ↦ ?_⟩
  · exact (Filter.biInter_mem s.finite_toSet).mpr fun ξ _ ↦ (hU_open ξ).mem_nhds (hγ₀U ξ)
  · have hmem : ξ' ∈ ⋃ ξ ∈ s, O ξ := hs (Set.mem_univ ξ')
    obtain ⟨ξ, hξs, hξ'O⟩ := Set.mem_iUnion₂.mp hmem
    have hγU : γ ∈ U ξ := (Set.mem_iInter₂.mp hγ) ξ hξs
    have h1 := hbound ξ γ hγU ξ' hξ'O
    have h2 := hbound ξ γ₀ (hγ₀U ξ) ξ' hξ'O
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith

/-- Part (1c) of Proposition 1: the inner supremum function `M_φ : Γ → ℝ` is continuous on `Γ`. -/
@[fun_prop]
theorem continuous_innerSupVal {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    (hΞ_ne : Ξ.Nonempty) (φ : C(↥Γ × ↥Ξ, ℝ)) :
    Continuous (innerSupVal Γ Ξ φ) := by
  have : Nonempty ↥Ξ := hΞ_ne.to_subtype
  rw [continuous_iff_continuousAt]
  intro γ₀
  dsimp only [ContinuousAt]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU_nhds, hU_bound⟩ := tube_uniform_close_subtype φ γ₀ (ε := ε / 2) (by positivity)
  filter_upwards [hU_nhds] with γ hγ
  have h1 : innerSupVal Γ Ξ φ γ ≤ innerSupVal Γ Ξ φ γ₀ + ε / 2 := by
    refine ciSup_le fun ξ ↦ ?_
    have hlt := (abs_lt.mp (hU_bound γ hγ ξ)).2
    linarith [le_innerSupVal φ γ₀ ξ]
  have h2 : innerSupVal Γ Ξ φ γ₀ ≤ innerSupVal Γ Ξ φ γ + ε / 2 := by
    refine ciSup_le fun ξ ↦ ?_
    have hlt := (abs_lt.mp (hU_bound γ hγ ξ)).1
    linarith [le_innerSupVal φ γ ξ]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma bddBelow_outer_range {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΞ_ne : Ξ.Nonempty) (φ : C(↥Γ × ↥Ξ, ℝ)) :
    BddBelow (Set.range (innerSupVal Γ Ξ φ)) :=
  (isCompact_range (continuous_innerSupVal hΞ_ne φ)).bddBelow

lemma minimaxValue_le {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Γ] [CompactSpace ↥Ξ]
    (hΞ_ne : Ξ.Nonempty) (φ : C(↥Γ × ↥Ξ, ℝ)) (γ : ↥Γ) :
    minimaxValue Γ Ξ φ ≤ innerSupVal Γ Ξ φ γ :=
  ciInf_le (bddBelow_outer_range hΞ_ne φ) γ

/-- Part (2a) of Proposition 1: `Γ*_φ` is nonempty. -/
theorem nonempty_outerMinSet {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Γ] [CompactSpace ↥Ξ]
    (hΓ_ne : Γ.Nonempty) (hΞ_ne : Ξ.Nonempty) (φ : C(↥Γ × ↥Ξ, ℝ)) :
    (outerMinSet Γ Ξ φ).Nonempty := by
  have : Nonempty ↥Γ := hΓ_ne.to_subtype
  have hcont := continuous_innerSupVal hΞ_ne φ
  obtain ⟨γ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨γ₀.1, γ₀.2, le_antisymm ?_ (minimaxValue_le hΞ_ne φ γ₀)⟩
  exact le_ciInf fun γ ↦ hmin (Set.mem_univ γ)

/-- Part (2b) of Proposition 1: `Γ*_φ` is compact. -/
theorem isCompact_outerMinSet {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Γ] [CompactSpace ↥Ξ]
    (hΞ_ne : Ξ.Nonempty) (φ : C(↥Γ × ↥Ξ, ℝ)) :
    IsCompact (outerMinSet Γ Ξ φ) := by
  have hclosed_sub : IsClosed {γ : ↥Γ | innerSupVal Γ Ξ φ γ ≤ minimaxValue Γ Ξ φ} :=
    isClosed_le (continuous_innerSupVal hΞ_ne φ) continuous_const
  have hcomp_sub : IsCompact {γ : ↥Γ | innerSupVal Γ Ξ φ γ ≤ minimaxValue Γ Ξ φ} :=
    hclosed_sub.isCompact
  have himg : outerMinSet Γ Ξ φ =
      Subtype.val '' {γ : ↥Γ | innerSupVal Γ Ξ φ γ ≤ minimaxValue Γ Ξ φ} := by
    ext γ
    constructor
    · rintro ⟨hγ, heq⟩
      exact ⟨⟨γ, hγ⟩, heq.le, rfl⟩
    · rintro ⟨⟨γ, hγ⟩, hle, rfl⟩
      exact ⟨hγ, le_antisymm hle (minimaxValue_le hΞ_ne φ ⟨γ, hγ⟩)⟩
  rw [himg]
  exact hcomp_sub.image continuous_subtype_val

/-- Part (2c) of Proposition 1: `V(φ) = M_φ(γ*)` for every `γ* ∈ Γ*_φ`. -/
theorem minimaxValue_eq_innerSupVal {Γ : Set E} {Ξ : Set F}
    {φ : C(↥Γ × ↥Ξ, ℝ)} {γ : ↥Γ} (hγ : γ.1 ∈ outerMinSet Γ Ξ φ) :
    minimaxValue Γ Ξ φ = innerSupVal Γ Ξ φ γ := by
  rcases hγ with ⟨_, heq⟩
  exact heq.symm

/-- Part (3) of Proposition 1: upper hemicontinuity of `Ξ*_φ` on `Γ`. -/
theorem exists_nhds_activeMaxSet_subset {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    (hΞ_ne : Ξ.Nonempty) (φ : C(↥Γ × ↥Ξ, ℝ)) (γ₀ : ↥Γ) {O : Set F}
    (hO : IsOpen O) (hsub : activeMaxSet Γ Ξ φ γ₀ ⊆ O) :
    ∃ N ∈ 𝓝 γ₀, ∀ γ ∈ N, activeMaxSet Γ Ξ φ γ ⊆ O := by
  by_cases hK_empty : (Ξ \ O).Nonempty
  · set K_sub : Set ↥Ξ := (Subtype.val ⁻¹' O)ᶜ
    have hK_sub_ne : K_sub.Nonempty := by
      obtain ⟨ξ, hξΞ, hξO⟩ := hK_empty
      exact ⟨⟨ξ, hξΞ⟩, hξO⟩
    have hK_sub_closed : IsClosed K_sub := (hO.preimage continuous_subtype_val).isClosed_compl
    have hK_sub_comp : IsCompact K_sub := hK_sub_closed.isCompact
    have hcont_sub : ContinuousOn (fun ξ : ↥Ξ ↦ φ (γ₀, ξ)) K_sub :=
      (φ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨ξm, hξmK, hmax⟩ := hK_sub_comp.exists_isMaxOn hK_sub_ne hcont_sub
    set m : ℝ := φ (γ₀, ξm)
    have hm_lt : m < innerSupVal Γ Ξ φ γ₀ := by
      have hle : m ≤ innerSupVal Γ Ξ φ γ₀ := le_innerSupVal φ γ₀ ξm
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hact : ξm.1 ∈ activeMaxSet Γ Ξ φ γ₀ := ⟨ξm.2, heq⟩
      exact hξmK (hsub hact)
    set ε : ℝ := (innerSupVal Γ Ξ φ γ₀ - m) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN_nhds, hN_bound⟩ := tube_uniform_close_subtype φ γ₀ hε
    obtain ⟨ξ₀, hξ₀_act⟩ := nonempty_activeMaxSet hΞ_ne φ γ₀
    rcases hξ₀_act with ⟨hξ₀Ξ, hξ₀_eq⟩
    refine ⟨N, hN_nhds, fun γ hγ ξ hξ_act ↦ ?_⟩
    rcases hξ_act with ⟨hξΞ, hξ_eq⟩
    by_contra hξO
    have hξK : (⟨ξ, hξΞ⟩ : ↥Ξ) ∈ K_sub := hξO
    have hm_ge : φ (γ₀, ⟨ξ, hξΞ⟩) ≤ m := hmax hξK
    have h1 := (abs_lt.mp (hN_bound γ hγ ⟨ξ, hξΞ⟩)).2
    have h2 := (abs_lt.mp (hN_bound γ hγ ⟨ξ₀, hξ₀Ξ⟩)).1
    have h3 : φ (γ, ⟨ξ₀, hξ₀Ξ⟩) ≤ φ (γ, ⟨ξ, hξΞ⟩) := by
      rw [hξ_eq]
      exact le_innerSupVal φ γ ⟨ξ₀, hξ₀Ξ⟩
    dsimp [ε] at h1 h2
    linarith [hξ₀_eq]
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hK_empty
    exact ⟨Set.univ, Filter.univ_mem, fun γ _ ξ hξ ↦ hK_empty (activeMaxSet_subset Γ Ξ φ γ hξ)⟩

/-- Part (4a) of Proposition 1: `V` is globally `1`-Lipschitz on `C(↥Γ × ↥Ξ, ℝ)`. -/
theorem abs_minimaxValue_sub_le {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Γ] [CompactSpace ↥Ξ]
    (hΓ_ne : Γ.Nonempty) (hΞ_ne : Ξ.Nonempty) (φ ψ : C(↥Γ × ↥Ξ, ℝ)) :
    |minimaxValue Γ Ξ φ - minimaxValue Γ Ξ ψ| ≤ ‖φ - ψ‖ := by
  have : Nonempty ↥Γ := hΓ_ne.to_subtype
  have : Nonempty ↥Ξ := hΞ_ne.to_subtype
  have hle_pair : ∀ a b : C(↥Γ × ↥Ξ, ℝ), minimaxValue Γ Ξ a - minimaxValue Γ Ξ b ≤ ‖a - b‖ := by
    intro a b
    have hsup : ∀ γ : ↥Γ, innerSupVal Γ Ξ a γ ≤ innerSupVal Γ Ξ b γ + ‖a - b‖ := by
      intro γ
      refine ciSup_le fun ξ ↦ ?_
      have hpt : a (γ, ξ) - b (γ, ξ) ≤ ‖a - b‖ :=
        (le_abs_self _).trans
          (by simpa [ContinuousMap.sub_apply] using (a - b).norm_coe_le_norm (γ, ξ))
      linarith [le_innerSupVal b γ ξ]
    have hle_each : ∀ γ : ↥Γ, minimaxValue Γ Ξ a - ‖a - b‖ ≤ innerSupVal Γ Ξ b γ := by
      intro γ
      linarith [minimaxValue_le hΞ_ne a γ, hsup γ]
    have hinf : minimaxValue Γ Ξ a - ‖a - b‖ ≤ minimaxValue Γ Ξ b := by
      rw [minimaxValue_def]
      exact le_ciInf hle_each
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hle_pair φ ψ, ?_⟩
  rw [norm_sub_rev]
  exact hle_pair ψ φ

/-- Helper: uniform boundedness of Hadamard difference quotients near `(0⁺, η)`. -/
private lemma isBoundedUnder_hadamard_minimaxValue {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΓ_ne : Γ.Nonempty) (hΞ_ne : Ξ.Nonempty)
    (f η : C(↥Γ × ↥Ξ, ℝ)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η)
      (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1) ∧
    Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η)
      (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1) := by
  have hev : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η,
      |(minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1| ≤ ‖η‖ + 1 := by
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hball : ∀ᶠ η' : C(↥Γ × ↥Ξ, ℝ) in 𝓝 η, ‖η'‖ ≤ ‖η‖ + 1 := by
      filter_upwards [Metric.ball_mem_nhds η one_pos] with η' hη'
      rw [Metric.mem_ball, dist_eq_norm] at hη'
      linarith [norm_sub_norm_le η' η]
    filter_upwards [Filter.Eventually.prod_mk hpos hball] with p ⟨ht, hη'⟩
    have hlip := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + p.1 • p.2) f
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc |minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f|
        ≤ p.1 * ‖p.2‖ := hlip
      _ ≤ (‖η‖ + 1) * p.1 := by nlinarith
  refine ⟨⟨‖η‖ + 1, hev.mono fun p hp ↦ (abs_le.mp hp).2⟩,
    ⟨-(‖η‖ + 1), hev.mono fun p hp ↦ (abs_le.mp hp).1⟩⟩

private lemma isBoundedUnder_dini_minimaxValue {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΓ_ne : Γ.Nonempty) (hΞ_ne : Ξ.Nonempty)
    (f η : C(↥Γ × ↥Ξ, ℝ)) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun t : ℝ ↦ (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t) ∧
    Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun t : ℝ ↦ (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      |(minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t| ≤ ‖η‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hlip := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + t • η) f
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    linarith
  exact ⟨⟨‖η‖, hev.mono fun t ht ↦ (abs_le.mp ht).2⟩,
    ⟨-‖η‖, hev.mono fun t ht ↦ (abs_le.mp ht).1⟩⟩

/-- Part (4b) of Proposition 1: the Hadamard lower directional derivative of `V` at `f` along `η`
coincides with the Dini lower directional derivative. -/
theorem liminf_hadamard_minimaxValue_eq_dini {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΓ_ne : Γ.Nonempty) (hΞ_ne : Ξ.Nonempty)
    (f η : C(↥Γ × ↥Ξ, ℝ)) :
    Filter.liminf (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) =
    Filter.liminf (fun t : ℝ ↦
        (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t)
      (𝓝[>] (0 : ℝ)) := by
  let qH : ℝ × C(↥Γ × ↥Ξ, ℝ) → ℝ := fun p ↦
    (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1
  let qD : ℝ → ℝ := fun t ↦ (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t
  have hq_eq : ∀ t : ℝ, qH (t, η) = qD t := fun _ ↦ rfl
  have hB_H := isBoundedUnder_hadamard_minimaxValue hΓ_ne hΞ_ne f η
  have hB_D := isBoundedUnder_dini_minimaxValue hΓ_ne hΞ_ne f η
  have hdiff : ∀ p : ℝ × C(↥Γ × ↥Ξ, ℝ), 0 < p.1 → |qH p - qD p.1| ≤ ‖p.2 - η‖ := by
    intro p hp
    dsimp [qH, qD]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have h1 := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + p.1 • p.2) (f + p.1 • η)
    have h2 : (f + p.1 • p.2) - (f + p.1 • η) = p.1 • (p.2 - η) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    rw [h2, norm_smul, Real.norm_of_nonneg hp.le] at h1
    linarith [mul_comm p.1 ‖p.2 - η‖]
  refine le_antisymm ?_ ?_
  · refine Filter.liminf_le_of_le (f := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) hB_H.2 fun b hb ↦ ?_
    refine Filter.le_liminf_of_le (f := 𝓝[>] (0 : ℝ)) hB_D.1.isCoboundedUnder_ge ?_
    rw [Filter.eventually_prod_iff] at hb
    rcases hb with ⟨p1, hp1, p2, hp2, hp12⟩
    have hη_mem : p2 η := hp2.self_of_nhds
    exact hp1.mono fun t ht ↦ by simpa [hq_eq t] using hp12 ht hη_mem
  · refine Filter.liminf_le_of_le (f := 𝓝[>] (0 : ℝ)) hB_D.2 fun b hb ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle_ev : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, b - ε ≤ qH p := by
      have h1 : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, b ≤ qD p.1 :=
        Filter.tendsto_fst.eventually hb
      have h2 : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, 0 < p.1 :=
        Filter.tendsto_fst.eventually self_mem_nhdsWithin
      have h3 : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, ‖p.2 - η‖ < ε :=
        Filter.tendsto_snd.eventually (by
          filter_upwards [Metric.ball_mem_nhds η hε] with η' hη'
          simpa [Metric.mem_ball, dist_eq_norm] using hη')
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
      have hd := (abs_le.mp (hdiff p hp2)).1
      linarith
    have hsub : b - ε ≤ Filter.liminf qH (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) :=
      Filter.le_liminf_of_le (f := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) hB_H.1.isCoboundedUnder_ge hle_ev
    linarith

/-- Part (4c) of Proposition 1: the Hadamard upper directional derivative of `V` at `f` along `η`
coincides with the Dini upper directional derivative. -/
theorem limsup_hadamard_minimaxValue_eq_dini {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΓ_ne : Γ.Nonempty) (hΞ_ne : Ξ.Nonempty)
    (f η : C(↥Γ × ↥Ξ, ℝ)) :
    Filter.limsup (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) =
    Filter.limsup (fun t : ℝ ↦
        (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t)
      (𝓝[>] (0 : ℝ)) := by
  let qH : ℝ × C(↥Γ × ↥Ξ, ℝ) → ℝ := fun p ↦
    (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1
  let qD : ℝ → ℝ := fun t ↦ (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t
  have hq_eq : ∀ t : ℝ, qH (t, η) = qD t := fun _ ↦ rfl
  have hB_H := isBoundedUnder_hadamard_minimaxValue hΓ_ne hΞ_ne f η
  have hB_D := isBoundedUnder_dini_minimaxValue hΓ_ne hΞ_ne f η
  have hdiff : ∀ p : ℝ × C(↥Γ × ↥Ξ, ℝ), 0 < p.1 → |qH p - qD p.1| ≤ ‖p.2 - η‖ := by
    intro p hp
    dsimp [qH, qD]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have h1 := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + p.1 • p.2) (f + p.1 • η)
    have h2 : (f + p.1 • p.2) - (f + p.1 • η) = p.1 • (p.2 - η) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    rw [h2, norm_smul, Real.norm_of_nonneg hp.le] at h1
    linarith [mul_comm p.1 ‖p.2 - η‖]
  refine le_antisymm ?_ ?_
  · refine Filter.le_limsup_of_le (f := 𝓝[>] (0 : ℝ)) hB_D.1 fun b hb ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle_ev : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, qH p ≤ b + ε := by
      have h1 : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, qD p.1 ≤ b :=
        Filter.tendsto_fst.eventually hb
      have h2 : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, 0 < p.1 :=
        Filter.tendsto_fst.eventually self_mem_nhdsWithin
      have h3 : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, ‖p.2 - η‖ < ε :=
        Filter.tendsto_snd.eventually (by
          filter_upwards [Metric.ball_mem_nhds η hε] with η' hη'
          simpa [Metric.mem_ball, dist_eq_norm] using hη')
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
      have hd := (abs_le.mp (hdiff p hp2)).2
      linarith
    exact Filter.limsup_le_of_le (f := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) hB_H.2.isCoboundedUnder_le hle_ev
  · refine Filter.le_limsup_of_le (f := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) hB_H.1 fun b hb ↦ ?_
    refine Filter.limsup_le_of_le (f := 𝓝[>] (0 : ℝ)) hB_D.2.isCoboundedUnder_le ?_
    rw [Filter.eventually_prod_iff] at hb
    rcases hb with ⟨p1, hp1, p2, hp2, hp12⟩
    have hη_mem : p2 η := hp2.self_of_nhds
    exact hp1.mono fun t ht ↦ by simpa [hq_eq t] using hp12 ht hη_mem

/-- Part (4d) of Proposition 1: equivalence of Hadamard and Dini directional differentiability of
`V` at `f` along `η`. -/
theorem tendsto_hadamard_minimaxValue_iff_dini {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΓ_ne : Γ.Nonempty) (hΞ_ne : Ξ.Nonempty)
    (f η : C(↥Γ × ↥Ξ, ℝ)) (d : ℝ) :
    Tendsto (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) (𝓝 d) ↔
    Tendsto (fun t : ℝ ↦ (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  constructor
  · intro hH
    have hprod : Tendsto (fun t : ℝ ↦ (t, η)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) :=
      tendsto_id.prodMk tendsto_const_nhds
    have hcomp := hH.comp hprod
    simpa only [Function.comp_def] using hcomp
  · intro hD
    rw [Metric.tendsto_nhds] at hD ⊢
    intro ε hε
    have h0 : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, 0 < p.1 :=
      Filter.tendsto_fst.eventually self_mem_nhdsWithin
    have h1 : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η,
        dist ((minimaxValue Γ Ξ (f + p.1 • η) - minimaxValue Γ Ξ f) / p.1) d < ε / 2 :=
      Filter.tendsto_fst.eventually (hD (ε / 2) (by positivity))
    have h2 : ∀ᶠ p : ℝ × C(↥Γ × ↥Ξ, ℝ) in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 η, ‖p.2 - η‖ < ε / 2 :=
      Filter.tendsto_snd.eventually (by
        filter_upwards [Metric.ball_mem_nhds η (half_pos hε)] with η' hη'
        simpa [Metric.mem_ball, dist_eq_norm] using hη')
    filter_upwards [h0, h1, h2] with p hp0 hp1 hp2
    have hlip := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + p.1 • p.2) (f + p.1 • η)
    have hsub : (f + p.1 • p.2) - (f + p.1 • η) = p.1 • (p.2 - η) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg hp0.le] at hlip
    rw [Real.dist_eq] at hp1 ⊢
    have hq_diff : |(minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1 -
        (minimaxValue Γ Ξ (f + p.1 • η) - minimaxValue Γ Ξ f) / p.1| ≤ ‖p.2 - η‖ := by
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
      linarith [mul_comm p.1 ‖p.2 - η‖]
    linarith [abs_sub_le ((minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      ((minimaxValue Γ Ξ (f + p.1 • η) - minimaxValue Γ Ξ f) / p.1) d]

end MinimaxBasic

end PaperLib.Optimization.Minimax

end
