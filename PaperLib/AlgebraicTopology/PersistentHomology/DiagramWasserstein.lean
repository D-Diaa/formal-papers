module

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases

/-!
# Planar $L^\infty$ Bottleneck Distance, $p$-Wasserstein Distances, and Bottleneck Limit

This module develops persistence diagram $L^\infty$ bottleneck and $p$-Wasserstein theory on finite
planar diagrams $D : \iota \to \mathbb{R} \times \mathbb{R}$ and on
`AlgebraicTopology.PlanarDiagramSpace`: planar $L^\infty$ bottleneck distance
(`diagramBottleneckDist`, `PlanarDiagramSpace.lInfBottleneckDist`), $p$-Wasserstein distances
(`diagramWassersteinDist` with `PiLp` Minkowski triangle inequality for $1 \le p$,
`PlanarDiagramSpace.wassersteinDist`), fixed-index bijection $p$-Wasserstein distance
(`diagramBijectionWassersteinDist`), bottleneck–Wasserstein bounds, the $p \to \infty$ limit
(`tendsto_diagramWassersteinDist_atTop`), and concrete `Fin 2` witnesses.

## Main declarations

- `AlgebraicTopology.diagramBottleneckLeftCost`, `AlgebraicTopology.diagramBottleneckRightCost`,
  `AlgebraicTopology.diagramBottleneckCost`, `AlgebraicTopology.diagramBottleneckDist`,
  `AlgebraicTopology.diagramBottleneckDist_le_iff_isDiagBottleneckMatched`,
  `AlgebraicTopology.diagramBottleneckDist_eq_zero_iff_offDiagMultiset_eq`,
  `AlgebraicTopology.PlanarDiagramSpace.lInfBottleneckDist`.
- `AlgebraicTopology.diagramWassersteinPowSum`, `AlgebraicTopology.diagramWassersteinCost`,
  `AlgebraicTopology.diagramWassersteinDist`, `AlgebraicTopology.diagramWassersteinDist_triangle`,
  `AlgebraicTopology.diagramWassersteinDist_eq_zero_iff_offDiagMultiset_eq`,
  `AlgebraicTopology.diagramWassersteinDist_one_eq_inf'`,
  `AlgebraicTopology.PlanarDiagramSpace.wassersteinDist`.
- `AlgebraicTopology.diagramBijectionWassersteinCost`,
  `AlgebraicTopology.diagramBijectionWassersteinDist`,
  `AlgebraicTopology.diagramWassersteinDist_le_diagramBijectionWassersteinDist`,
  `AlgebraicTopology.diagramBottleneckDist_le_diagramWassersteinDist`,
  `AlgebraicTopology.diagramWassersteinDist_le_card_rpow_mul_diagramBottleneckDist`,
  `AlgebraicTopology.tendsto_diagramWassersteinDist_atTop`.
-/

@[expose] public section

namespace AlgebraicTopology

section Helpers

variable {α β γ ι₁ ι₂ κ₁ κ₂ κ : Type*}

private def pequivCompEquiv (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) (m : ι₁ ≃. ι₂) : κ₁ ≃. κ₂ where
  toFun k₁ := (m (e₁ k₁)).map e₂.symm
  invFun k₂ := (m.symm (e₂ k₂)).map e₁.symm
  inv k₁ k₂ := by simp [Option.map_eq_some_iff, m.eq_some_iff, e₁.symm_apply_eq, e₂.symm_apply_eq]

private def pequivSumInl (m : ι₁ ≃. ι₂) : ι₁ ≃. (ι₂ ⊕ κ) where
  toFun i := (m i).map Sum.inl
  invFun := Sum.elim m.symm fun _ ↦ none
  inv i x := by rcases x with j | k <;> rcases h : m i with _ | j' <;> simp [h, m.eq_some_iff]

private def pequivRestrictInl (m' : ι₁ ≃. (ι₂ ⊕ κ)) : ι₁ ≃. ι₂ where
  toFun i := match m' i with | some (Sum.inl j) => some j | _ => none
  invFun j := m'.symm (Sum.inl j)
  inv i j := by rw [m'.eq_some_iff]; rcases m' i with _ | (j' | k) <;> simp

private lemma pequiv_trans_eq_none_of_fst (f : α ≃. β) (g : β ≃. γ) {a : α}
    (hf : f a = none) : (f.trans g) a = none := by simp [PEquiv.trans_eq_none, hf]

private lemma pequiv_trans_eq_none_of_snd (f : α ≃. β) (g : β ≃. γ) {a : α} {b : β}
    (hf : f a = some b) (hg : g b = none) : (f.trans g) a = none := by
  rw [PEquiv.trans_eq_none]; intro b₁ c
  rcases eq_or_ne b b₁ with rfl | hne <;> [simp [hg]; simp [hf, hne]]

private lemma rpow_match_some_zero (x : Option α) (φ : α → ℝ) {p : ℝ} (hp : p ≠ 0) :
    (match x with | some a => φ a | none => 0) ^ p =
      match x with | some a => φ a ^ p | none => 0 := by cases x <;> simp [hp]

private lemma rpow_match_none_zero (x : Option α) (c : ℝ) {p : ℝ} (hp : p ≠ 0) :
    (match x with | none => c | some _ => 0) ^ p =
      match x with | none => c ^ p | some _ => 0 := by cases x <;> simp [hp]

private lemma sum_pequiv_match_some [Fintype ι₁] [Fintype ι₂] (m : ι₁ ≃. ι₂)
    (f : ι₁ → ι₂ → ℝ) : (∑ i : ι₁, match m i with | some j => f i j | none => 0) =
      ∑ j : ι₂, match m.symm j with | some i => f i j | none => 0 := by
  classical
  have hL (i : ι₁) : (match m i with | some j => f i j | none => 0) =
      ∑ j : ι₂, if m i = some j then f i j else 0 := by rcases m i with _ | j <;> simp
  have hR (j : ι₂) : (match m.symm j with | some i => f i j | none => 0) =
      ∑ i : ι₁, if m.symm j = some i then f i j else 0 := by rcases m.symm j with _ | i <;> simp
  simp_rw [hL, hR]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp [m.eq_some_iff]

end Helpers

/-! ### Planar $L^\infty$ bottleneck distance -/

section DiagramBottleneck

variable {ι ι₁ ι₂ ι₃ κ₁ κ₂ κ : Type*}

/-- Left $L^\infty$ bottleneck cost of $i \in \iota_1$ under $m : \iota_1 \simeq. \iota_2$. -/
noncomputable def diagramBottleneckLeftCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (i : ι₁) : ℝ :=
  match m i with | some j => dist (D₁ i) (D₂ j) | none => dist (D₁ i) (diagonalProj (D₁ i))

lemma diagramBottleneckLeftCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    diagramBottleneckLeftCost D₁ D₂ m i = match m i with
    | some j => dist (D₁ i) (D₂ j) | none => dist (D₁ i) (diagonalProj (D₁ i)) := rfl

lemma diagramBottleneckLeftCost_of_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    {i : ι₁} {j : ι₂} (h : m i = some j) :
    diagramBottleneckLeftCost D₁ D₂ m i = dist (D₁ i) (D₂ j) := by
  simp [diagramBottleneckLeftCost_def, h]

@[simp, grind =] lemma diagramBottleneckLeftCost_of_eq_none (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) {i : ι₁} (h : m i = none) :
    diagramBottleneckLeftCost D₁ D₂ m i = dist (D₁ i) (diagonalProj (D₁ i)) := by
  simp [diagramBottleneckLeftCost_def, h]

lemma diagramBottleneckLeftCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (i : ι₁) : 0 ≤ diagramBottleneckLeftCost D₁ D₂ m i := by
  rw [diagramBottleneckLeftCost_def]; cases m i <;> exact dist_nonneg

private lemma leftCost_pequivCompEquiv (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁)
    (e₂ : κ₂ ≃ ι₂) (m : ι₁ ≃. ι₂) (k₁ : κ₁) :
    diagramBottleneckLeftCost (D₁ ∘ e₁) (D₂ ∘ e₂) (pequivCompEquiv e₁ e₂ m) k₁ =
      diagramBottleneckLeftCost D₁ D₂ m (e₁ k₁) := by
  rcases h : m (e₁ k₁) with _ | i₂
  · have hk : pequivCompEquiv e₁ e₂ m k₁ = none := by simp [pequivCompEquiv, h]
    rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hk,
      diagramBottleneckLeftCost_of_eq_none _ _ _ h]; rfl
  · have hk : pequivCompEquiv e₁ e₂ m k₁ = some (e₂.symm i₂) := by simp [pequivCompEquiv, h]
    rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hk,
      diagramBottleneckLeftCost_of_eq_some _ _ _ h]; simp [Function.comp_apply]

private lemma leftCost_pequivSumInl (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (ΔK : κ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (i : ι₁) :
    diagramBottleneckLeftCost D₁ (Sum.elim D₂ ΔK) (pequivSumInl m) i =
      diagramBottleneckLeftCost D₁ D₂ m i := by
  rcases h : m i with _ | j
  · have hi : pequivSumInl (κ := κ) m i = none := by simp [pequivSumInl, h]
    rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hi,
      diagramBottleneckLeftCost_of_eq_none _ _ _ h]
  · have hi : pequivSumInl (κ := κ) m i = some (Sum.inl j) := by simp [pequivSumInl, h]
    rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hi,
      diagramBottleneckLeftCost_of_eq_some _ _ _ h]; rfl

private lemma leftCost_pequivRestrictInl_le (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) (m' : ι₁ ≃. (ι₂ ⊕ κ)) (i : ι₁) :
    diagramBottleneckLeftCost D₁ D₂ (pequivRestrictInl m') i ≤
      diagramBottleneckLeftCost D₁ (Sum.elim D₂ ΔK) m' i := by
  rcases h : m' i with _ | (j | k)
  · have hi : pequivRestrictInl m' i = none := by simp [pequivRestrictInl, h]
    rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hi,
      diagramBottleneckLeftCost_of_eq_none _ _ _ h]
  · have hi : pequivRestrictInl m' i = some j := by simp [pequivRestrictInl, h]
    rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hi,
      diagramBottleneckLeftCost_of_eq_some _ _ _ h]; rfl
  · have hi : pequivRestrictInl m' i = none := by simp [pequivRestrictInl, h]
    rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hi,
      diagramBottleneckLeftCost_of_eq_some _ _ _ h]
    exact dist_diagonalProj_le_of_mem_diagonal (D₁ i) (hΔ k)

/-- Right $L^\infty$ bottleneck cost of $j \in \iota_2$ under $m : \iota_1 \simeq. \iota_2$. -/
noncomputable def diagramBottleneckRightCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (j : ι₂) : ℝ :=
  match m.symm j with | some i => dist (D₁ i) (D₂ j) | none => dist (D₂ j) (diagonalProj (D₂ j))

lemma diagramBottleneckRightCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (j : ι₂) : diagramBottleneckRightCost D₁ D₂ m j = match m.symm j with
    | some i => dist (D₁ i) (D₂ j) | none => dist (D₂ j) (diagonalProj (D₂ j)) := rfl

lemma diagramBottleneckRightCost_of_symm_eq_some (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) {j : ι₂} {i : ι₁} (h : m.symm j = some i) :
    diagramBottleneckRightCost D₁ D₂ m j = dist (D₁ i) (D₂ j) := by
  simp [diagramBottleneckRightCost_def, h]

@[simp, grind =] lemma diagramBottleneckRightCost_of_symm_eq_none (D₁ : ι₁ → ℝ × ℝ)
    (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) {j : ι₂} (h : m.symm j = none) :
    diagramBottleneckRightCost D₁ D₂ m j = dist (D₂ j) (diagonalProj (D₂ j)) := by
  simp [diagramBottleneckRightCost_def, h]

lemma diagramBottleneckRightCost_eq_leftCost_symm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (j : ι₂) :
    diagramBottleneckRightCost D₁ D₂ m j = diagramBottleneckLeftCost D₂ D₁ m.symm j := by
  rcases h : m.symm j with _ | i
  · rw [diagramBottleneckRightCost_of_symm_eq_none _ _ _ h,
      diagramBottleneckLeftCost_of_eq_none _ _ _ h]
  · rw [diagramBottleneckRightCost_of_symm_eq_some _ _ _ h,
      diagramBottleneckLeftCost_of_eq_some _ _ _ h, dist_comm]

lemma diagramBottleneckRightCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂)
    (j : ι₂) : 0 ≤ diagramBottleneckRightCost D₁ D₂ m j := by
  rw [diagramBottleneckRightCost_eq_leftCost_symm]; exact diagramBottleneckLeftCost_nonneg _ _ _ j

section FiniteBottleneck

variable [Fintype ι₁] [Fintype ι₂]

/-- Total diagonal-padded planar $L^\infty$ bottleneck matching cost of $m : \iota_1 \simeq.
\iota_2$. -/
noncomputable def diagramBottleneckCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) : ℝ :=
  max (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
      Finset.univ.sup' h₁ (diagramBottleneckLeftCost D₁ D₂ m) else 0)
    (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
      Finset.univ.sup' h₂ (diagramBottleneckRightCost D₁ D₂ m) else 0)

lemma diagramBottleneckCost_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramBottleneckCost D₁ D₂ m =
      max (if h₁ : (Finset.univ : Finset ι₁).Nonempty then
          Finset.univ.sup' h₁ (diagramBottleneckLeftCost D₁ D₂ m) else 0)
        (if h₂ : (Finset.univ : Finset ι₂).Nonempty then
          Finset.univ.sup' h₂ (diagramBottleneckRightCost D₁ D₂ m) else 0) := rfl

@[simp, grind =] lemma diagramBottleneckCost_of_isEmpty [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramBottleneckCost D₁ D₂ m = 0 := by simp [diagramBottleneckCost_def]

lemma diagramBottleneckLeftCost_le_diagramBottleneckCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (i : ι₁) :
    diagramBottleneckLeftCost D₁ D₂ m i ≤ diagramBottleneckCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₁).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [diagramBottleneckCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (diagramBottleneckLeftCost D₁ D₂ m) (Finset.mem_univ i)).trans
    (le_max_left _ _)

lemma diagramBottleneckRightCost_le_diagramBottleneckCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (j : ι₂) :
    diagramBottleneckRightCost D₁ D₂ m j ≤ diagramBottleneckCost D₁ D₂ m := by
  have hne : (Finset.univ : Finset ι₂).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [diagramBottleneckCost_def, dite_eq_left hne]
  exact (Finset.le_sup' (diagramBottleneckRightCost D₁ D₂ m) (Finset.mem_univ j)).trans
    (le_max_right _ _)

lemma diagramBottleneckCost_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    0 ≤ diagramBottleneckCost D₁ D₂ m := by
  rw [diagramBottleneckCost_def]; by_cases h₁ : (Finset.univ : Finset ι₁).Nonempty
  · obtain ⟨i, hi⟩ := h₁; rw [dite_eq_left ⟨i, hi⟩]
    exact ((diagramBottleneckLeftCost_nonneg D₁ D₂ m i).trans
      (Finset.le_sup' (diagramBottleneckLeftCost D₁ D₂ m) hi)).trans (le_max_left _ _)
  · rw [dite_eq_right h₁]; exact le_max_left _ _

/-- Exact upper-bound characterization of `diagramBottleneckCost`. -/
@[grind =] theorem diagramBottleneckCost_le_iff (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) (δ : ℝ) : diagramBottleneckCost D₁ D₂ m ≤ δ ↔ 0 ≤ δ ∧
      (∀ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i ≤ δ) ∧
      (∀ j : ι₂, diagramBottleneckRightCost D₁ D₂ m j ≤ δ) := by
  refine ⟨fun h ↦ ⟨(diagramBottleneckCost_nonneg D₁ D₂ m).trans h,
    fun i ↦ (diagramBottleneckLeftCost_le_diagramBottleneckCost D₁ D₂ m i).trans h,
    fun j ↦ (diagramBottleneckRightCost_le_diagramBottleneckCost D₁ D₂ m j).trans h⟩, ?_⟩
  rintro ⟨hδ, hL, hR⟩; rw [diagramBottleneckCost_def, max_le_iff]
  refine ⟨?_, ?_⟩ <;> split_ifs with hne
  · exact (Finset.sup'_le_iff hne _).mpr fun i _ ↦ hL i
  · exact hδ
  · exact (Finset.sup'_le_iff hne _).mpr fun j _ ↦ hR j
  · exact hδ

lemma diagramBottleneckCost_le_of_bounds {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {m : ι₁ ≃. ι₂}
    {δ : ℝ} (hδ : 0 ≤ δ) (hpair : ∀ i j, m i = some j → dist (D₁ i) (D₂ j) ≤ δ)
    (hleft : ∀ i, m i = none → dist (D₁ i) (diagonalProj (D₁ i)) ≤ δ)
    (hright : ∀ j, m.symm j = none → dist (D₂ j) (diagonalProj (D₂ j)) ≤ δ) :
    diagramBottleneckCost D₁ D₂ m ≤ δ := by
  rw [diagramBottleneckCost_le_iff]; refine ⟨hδ, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases h : m i with _ | j
    · rw [diagramBottleneckLeftCost_of_eq_none _ _ _ h]; exact hleft i h
    · rw [diagramBottleneckLeftCost_of_eq_some _ _ _ h]; exact hpair i j h
  · rcases h : m.symm j with _ | i
    · rw [diagramBottleneckRightCost_of_symm_eq_none _ _ _ h]; exact hright j h
    · rw [diagramBottleneckRightCost_of_symm_eq_some _ _ _ h]
      exact hpair i j ((m.eq_some_iff).mp h)

lemma diagramBottleneckCost_symm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramBottleneckCost D₂ D₁ m.symm = diagramBottleneckCost D₁ D₂ m := by
  apply le_antisymm <;> rw [diagramBottleneckCost_le_iff]
  · exact ⟨diagramBottleneckCost_nonneg _ _ _,
      fun j ↦ (diagramBottleneckRightCost_eq_leftCost_symm D₁ D₂ m j).symm ▸
        diagramBottleneckRightCost_le_diagramBottleneckCost D₁ D₂ m j,
      fun i ↦ by rw [diagramBottleneckRightCost_eq_leftCost_symm, PEquiv.symm_symm]
                 exact diagramBottleneckLeftCost_le_diagramBottleneckCost D₁ D₂ m i⟩
  · exact ⟨diagramBottleneckCost_nonneg _ _ _,
      fun i ↦ by have h := diagramBottleneckRightCost_le_diagramBottleneckCost D₂ D₁ m.symm i
                 rwa [diagramBottleneckRightCost_eq_leftCost_symm, PEquiv.symm_symm] at h,
      fun j ↦ (diagramBottleneckRightCost_eq_leftCost_symm D₁ D₂ m j).symm ▸
        diagramBottleneckLeftCost_le_diagramBottleneckCost D₂ D₁ m.symm j⟩

/-- Diagonal-padded planar $L^\infty$ bottleneck distance
$d_\infty(D_1, D_2) = \min_{m : \iota_1 \simeq. \iota_2} \mathrm{cost}_\infty(m; D_1, D_2)$. -/
noncomputable def diagramBottleneckDist (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (diagramBottleneckCost D₁ D₂)

lemma diagramBottleneckDist_def (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramBottleneckDist D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (diagramBottleneckCost D₁ D₂) := rfl

/-- Attainment of `diagramBottleneckDist` by an optimal partial equivalence. -/
theorem exists_pequiv_diagramBottleneckCost_eq (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∃ m : ι₁ ≃. ι₂, diagramBottleneckCost D₁ D₂ m = diagramBottleneckDist D₁ D₂ := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (diagramBottleneckCost D₁ D₂)
  exact ⟨m, hm.symm⟩

lemma diagramBottleneckDist_le_diagramBottleneckCost (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) : diagramBottleneckDist D₁ D₂ ≤ diagramBottleneckCost D₁ D₂ m :=
  Finset.inf'_le (diagramBottleneckCost D₁ D₂) (Finset.mem_univ m)

@[simp, grind =] lemma diagramBottleneckDist_le_iff (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    diagramBottleneckDist D₁ D₂ ≤ δ ↔ ∃ m : ι₁ ≃. ι₂, diagramBottleneckCost D₁ D₂ m ≤ δ := by
  rw [diagramBottleneckDist_def, Finset.inf'_le_iff]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_univ m, hm⟩⟩

@[simp, grind =] lemma le_diagramBottleneckDist_iff (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (δ : ℝ) :
    δ ≤ diagramBottleneckDist D₁ D₂ ↔ ∀ m : ι₁ ≃. ι₂, δ ≤ diagramBottleneckCost D₁ D₂ m := by
  rw [diagramBottleneckDist_def, Finset.le_inf'_iff]
  exact ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩

@[simp, grind =] lemma diagramBottleneckDist_of_isEmpty [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : diagramBottleneckDist D₁ D₂ = 0 := by
  obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq D₁ D₂
  rw [← hm, diagramBottleneckCost_of_isEmpty]

/-- Nonnegativity of `diagramBottleneckDist`. -/
theorem diagramBottleneckDist_nonneg (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    0 ≤ diagramBottleneckDist D₁ D₂ :=
  (le_diagramBottleneckDist_iff D₁ D₂ 0).mpr (diagramBottleneckCost_nonneg D₁ D₂)

/-- Symmetry of `diagramBottleneckDist` across finite index types. -/
theorem diagramBottleneckDist_comm (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramBottleneckDist D₁ D₂ = diagramBottleneckDist D₂ D₁ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq D₂ D₁
    rw [← hm, ← diagramBottleneckCost_symm]
    exact diagramBottleneckDist_le_diagramBottleneckCost D₁ D₂ _
  · obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq D₁ D₂
    rw [← hm, ← diagramBottleneckCost_symm]
    exact diagramBottleneckDist_le_diagramBottleneckCost D₂ D₁ _

/-- Equivalence between `diagramBottleneckDist D₁ D₂ ≤ δ` and `IsDiagBottleneckMatched D₁ D₂ δ`.
-/
theorem diagramBottleneckDist_le_iff_isDiagBottleneckMatched (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (δ : ℝ) : diagramBottleneckDist D₁ D₂ ≤ δ ↔ IsDiagBottleneckMatched D₁ D₂ δ := by
  rw [diagramBottleneckDist_le_iff, isDiagBottleneckMatched_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨hδ, m, hp, hl, hr⟩ ↦
    ⟨m, diagramBottleneckCost_le_of_bounds hδ hp hl hr⟩⟩
  rcases (diagramBottleneckCost_le_iff D₁ D₂ m δ).mp hm with ⟨hδ, hL, hR⟩
  exact ⟨hδ, m,
    fun i j hij ↦ by simpa [diagramBottleneckLeftCost_of_eq_some _ _ _ hij] using hL i,
    fun i hi ↦ by simpa [diagramBottleneckLeftCost_of_eq_none _ _ _ hi] using hL i,
    fun j hj ↦ by simpa [diagramBottleneckRightCost_of_symm_eq_none _ _ _ hj] using hR j⟩

/-- Triangle inequality for `diagramBottleneckDist` across finite index types. -/
theorem diagramBottleneckDist_triangle [Fintype ι₃] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (D₃ : ι₃ → ℝ × ℝ) :
    diagramBottleneckDist D₁ D₃ ≤ diagramBottleneckDist D₁ D₂ + diagramBottleneckDist D₂ D₃ :=
  (diagramBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₃ _).mpr
    (((diagramBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₂ _).mp le_rfl).trans
      ((diagramBottleneckDist_le_iff_isDiagBottleneckMatched D₂ D₃ _).mp le_rfl))

private lemma diagramBottleneckDist_comp_equiv_le [Fintype κ₁] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    diagramBottleneckDist (D₁ ∘ e₁) (D₂ ∘ e₂) ≤ diagramBottleneckDist D₁ D₂ := by
  obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq D₁ D₂; rw [← hm]
  refine (diagramBottleneckDist_le_diagramBottleneckCost _ _ (pequivCompEquiv e₁ e₂ m)).trans ?_
  rw [diagramBottleneckCost_le_iff]
  refine ⟨diagramBottleneckCost_nonneg _ _ _, fun k₁ ↦ ?_, fun k₂ ↦ ?_⟩
  · rw [leftCost_pequivCompEquiv]; exact diagramBottleneckLeftCost_le_diagramBottleneckCost _ _ _ _
  · rw [diagramBottleneckRightCost_eq_leftCost_symm]
    have hsym : (pequivCompEquiv e₁ e₂ m).symm = pequivCompEquiv e₂ e₁ m.symm := rfl
    rw [hsym, leftCost_pequivCompEquiv, ← diagramBottleneckRightCost_eq_leftCost_symm]
    exact diagramBottleneckRightCost_le_diagramBottleneckCost _ _ _ _

/-- Bijective reindexing invariance of `diagramBottleneckDist`. -/
theorem diagramBottleneckDist_comp_equiv [Fintype κ₁] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    diagramBottleneckDist (D₁ ∘ e₁) (D₂ ∘ e₂) = diagramBottleneckDist D₁ D₂ := by
  refine le_antisymm (diagramBottleneckDist_comp_equiv_le D₁ D₂ e₁ e₂) ?_
  have h1 : (D₁ ∘ e₁) ∘ e₁.symm = D₁ := funext fun _ ↦ by simp
  have h2 : (D₂ ∘ e₂) ∘ e₂.symm = D₂ := funext fun _ ↦ by simp
  simpa [h1, h2] using diagramBottleneckDist_comp_equiv_le (D₁ ∘ e₁) (D₂ ∘ e₂) e₁.symm e₂.symm

/-- Left reindexing invariance of `diagramBottleneckDist`. -/
theorem diagramBottleneckDist_comp_equiv_left [Fintype κ₁] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (e₁ : κ₁ ≃ ι₁) : diagramBottleneckDist (D₁ ∘ e₁) D₂ = diagramBottleneckDist D₁ D₂ :=
  diagramBottleneckDist_comp_equiv D₁ D₂ e₁ (Equiv.refl ι₂)

/-- Right reindexing invariance of `diagramBottleneckDist`. -/
theorem diagramBottleneckDist_comp_equiv_right [Fintype κ₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (e₂ : κ₂ ≃ ι₂) : diagramBottleneckDist D₁ (D₂ ∘ e₂) = diagramBottleneckDist D₁ D₂ :=
  diagramBottleneckDist_comp_equiv D₁ D₂ (Equiv.refl ι₁) e₂

/-- Right diagonal disjoint-union invariance for `diagramBottleneckDist`. -/
theorem diagramBottleneckDist_sumElim_diagonal_right [Fintype κ]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) {ΔK : κ → ℝ × ℝ}
    (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    diagramBottleneckDist D₁ (Sum.elim D₂ ΔK) = diagramBottleneckDist D₁ D₂ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq D₁ D₂; rw [← hm]
    refine (diagramBottleneckDist_le_diagramBottleneckCost D₁ _ (pequivSumInl m)).trans ?_
    rw [diagramBottleneckCost_le_iff]
    refine ⟨diagramBottleneckCost_nonneg _ _ _, fun i ↦ ?_, fun x ↦ ?_⟩
    · rw [leftCost_pequivSumInl]; exact diagramBottleneckLeftCost_le_diagramBottleneckCost _ _ _ i
    · rcases x with j | k
      · have hj : (pequivSumInl (κ := κ) m).symm (Sum.inl j) = m.symm j := rfl
        have hR := diagramBottleneckRightCost_le_diagramBottleneckCost D₁ D₂ m j
        rcases h : m.symm j with _ | i
        · rw [diagramBottleneckRightCost_of_symm_eq_none _ _ _ (hj.trans h)]
          rwa [diagramBottleneckRightCost_of_symm_eq_none _ _ _ h] at hR
        · rw [diagramBottleneckRightCost_of_symm_eq_some _ _ _ (hj.trans h)]
          rwa [diagramBottleneckRightCost_of_symm_eq_some _ _ _ h] at hR
      · have hk : (pequivSumInl (κ := κ) m).symm (Sum.inr k) = none := rfl
        rw [diagramBottleneckRightCost_of_symm_eq_none _ _ _ hk, Sum.elim_inr,
          diagonalProj_eq_self_of_mem_diagonal (hΔ k), dist_self]
        exact diagramBottleneckCost_nonneg _ _ _
  · obtain ⟨m', hm'⟩ := exists_pequiv_diagramBottleneckCost_eq D₁ (Sum.elim D₂ ΔK); rw [← hm']
    refine (diagramBottleneckDist_le_diagramBottleneckCost D₁ D₂ (pequivRestrictInl m')).trans ?_
    rw [diagramBottleneckCost_le_iff]
    refine ⟨diagramBottleneckCost_nonneg _ _ _, fun i ↦
      (leftCost_pequivRestrictInl_le D₁ D₂ hΔ m' i).trans
        (diagramBottleneckLeftCost_le_diagramBottleneckCost _ _ _ i), fun j ↦ ?_⟩
    have hj : (pequivRestrictInl m').symm j = m'.symm (Sum.inl j) := rfl
    have hR :=
      diagramBottleneckRightCost_le_diagramBottleneckCost D₁ (Sum.elim D₂ ΔK) m' (Sum.inl j)
    rcases h : m'.symm (Sum.inl j) with _ | i
    · rw [diagramBottleneckRightCost_of_symm_eq_none _ _ _ (hj.trans h)]
      rwa [diagramBottleneckRightCost_of_symm_eq_none _ _ _ h] at hR
    · rw [diagramBottleneckRightCost_of_symm_eq_some _ _ _ (hj.trans h)]
      rwa [diagramBottleneckRightCost_of_symm_eq_some _ _ _ h] at hR

/-- Left diagonal disjoint-union invariance for `diagramBottleneckDist`. -/
theorem diagramBottleneckDist_sumElim_diagonal_left [Fintype κ]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) {ΔK : κ → ℝ × ℝ}
    (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    diagramBottleneckDist (Sum.elim ΔK D₁) D₂ = diagramBottleneckDist D₁ D₂ := by
  have hswap : Sum.elim ΔK D₁ = Sum.elim D₁ ΔK ∘ Equiv.sumComm κ ι₁ :=
    funext fun x ↦ by rcases x with k | i <;> rfl
  rw [hswap, diagramBottleneckDist_comp_equiv_left, diagramBottleneckDist_comm,
    diagramBottleneckDist_sumElim_diagonal_right D₂ D₁ hΔ, diagramBottleneckDist_comm]

/-- Planar $L^\infty$ bottleneck distance is at most planar $\ell_1$ bottleneck distance. -/
theorem diagramBottleneckDist_le_planarBottleneckDist (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramBottleneckDist D₁ D₂ ≤ planarBottleneckDist D₁ D₂ :=
  (diagramBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₂ _).mpr
    (isDiagBottleneckMatched_of_planarBottleneckDist_le le_rfl)

/-- Planar $\ell_1$ bottleneck distance is at most twice planar $L^\infty$ bottleneck distance. -/
theorem planarBottleneckDist_le_two_mul_diagramBottleneckDist (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist D₁ D₂ ≤ 2 * diagramBottleneckDist D₁ D₂ :=
  ((diagramBottleneckDist_le_iff_isDiagBottleneckMatched D₁ D₂ _).mp
    le_rfl).planarBottleneckDist_le_two_mul

/-- Zero-distance characterization for `diagramBottleneckDist` via `offDiagMultiset`. -/
theorem diagramBottleneckDist_eq_zero_iff_offDiagMultiset_eq
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramBottleneckDist D₁ D₂ = 0 ↔ offDiagMultiset D₁ = offDiagMultiset D₂ := by
  rw [← planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq]
  refine ⟨fun h0 ↦ le_antisymm ?_ (planarBottleneckDist_nonneg D₁ D₂),
      fun h0 ↦ le_antisymm ?_ (diagramBottleneckDist_nonneg D₁ D₂)⟩
  · have hle := planarBottleneckDist_le_two_mul_diagramBottleneckDist D₁ D₂
    rwa [h0, mul_zero] at hle
  · have hle := diagramBottleneckDist_le_planarBottleneckDist D₁ D₂; rwa [h0] at hle

end FiniteBottleneck

/-- Reflexivity of `diagramBottleneckDist`. -/
@[simp, grind =] theorem diagramBottleneckDist_self [Fintype ι] (D : ι → ℝ × ℝ) :
    diagramBottleneckDist D D = 0 :=
  le_antisymm ((diagramBottleneckDist_le_diagramBottleneckCost D D (PEquiv.refl ι)).trans
    (diagramBottleneckCost_le_of_bounds le_rfl (by rintro i _ ⟨rfl⟩; simp) (by simp) (by simp)))
    (diagramBottleneckDist_nonneg D D)

end DiagramBottleneck

namespace PlanarDiagramSpace

variable {ι₁ ι₂ : Type*}

private lemma diagramBottleneckDist_congr_of_eq_zero {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {A₁ : α₁ → ℝ × ℝ} {B₁ : β₁ → ℝ × ℝ} {A₂ : α₂ → ℝ × ℝ} {B₂ : β₂ → ℝ × ℝ}
    (h₁ : planarBottleneckDist A₁ B₁ = 0) (h₂ : planarBottleneckDist A₂ B₂ = 0) :
    diagramBottleneckDist A₁ A₂ = diagramBottleneckDist B₁ B₂ := by
  have h1' : diagramBottleneckDist A₁ B₁ = 0 := le_antisymm
    ((diagramBottleneckDist_le_planarBottleneckDist A₁ B₁).trans_eq h₁)
    (diagramBottleneckDist_nonneg A₁ B₁)
  have h2' : diagramBottleneckDist A₂ B₂ = 0 := le_antisymm
    ((diagramBottleneckDist_le_planarBottleneckDist A₂ B₂).trans_eq h₂)
    (diagramBottleneckDist_nonneg A₂ B₂)
  apply le_antisymm <;> linarith [diagramBottleneckDist_triangle A₁ B₁ A₂,
    diagramBottleneckDist_triangle B₁ B₂ A₂, diagramBottleneckDist_comm B₂ A₂,
    diagramBottleneckDist_triangle B₁ A₁ B₂, diagramBottleneckDist_triangle A₁ A₂ B₂,
    diagramBottleneckDist_comm B₁ A₁]

/-- Planar $L^\infty$ bottleneck distance descended to `PlanarDiagramSpace`. -/
noncomputable def lInfBottleneckDist : PlanarDiagramSpace → PlanarDiagramSpace → ℝ :=
  Quotient.lift₂ (fun x y : RawPlanarDiagram ↦ diagramBottleneckDist x.2 y.2)
    fun _ _ _ _ hx hy ↦ by exact diagramBottleneckDist_congr_of_eq_zero hx hy

lemma lInfBottleneckDist_def (x y : PlanarDiagramSpace) : lInfBottleneckDist x y =
    Quotient.lift₂ (fun a b : RawPlanarDiagram ↦ diagramBottleneckDist a.2 b.2)
      (fun _ _ _ _ ha hb ↦ by exact diagramBottleneckDist_congr_of_eq_zero ha hb) x y := rfl

/-- Evaluation of `PlanarDiagramSpace.lInfBottleneckDist` on diagram families. -/
@[simp, grind =] theorem lInfBottleneckDist_ofFamily [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    lInfBottleneckDist (ofFamily D₁) (ofFamily D₂) = diagramBottleneckDist D₁ D₂ := by
  change diagramBottleneckDist (D₁ ∘ (Fintype.equivFin ι₁).symm)
    (D₂ ∘ (Fintype.equivFin ι₂).symm) = diagramBottleneckDist D₁ D₂
  exact diagramBottleneckDist_comp_equiv D₁ D₂ (Fintype.equivFin ι₁).symm
    (Fintype.equivFin ι₂).symm

/-- Nonnegativity of `PlanarDiagramSpace.lInfBottleneckDist`. -/
theorem lInfBottleneckDist_nonneg (x y : PlanarDiagramSpace) : 0 ≤ lInfBottleneckDist x y := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact diagramBottleneckDist_nonneg _ _

/-- Reflexivity of `PlanarDiagramSpace.lInfBottleneckDist`. -/
@[simp, grind =] theorem lInfBottleneckDist_self (x : PlanarDiagramSpace) :
    lInfBottleneckDist x x = 0 := by
  induction x using Quotient.ind; exact diagramBottleneckDist_self _

/-- Symmetry of `PlanarDiagramSpace.lInfBottleneckDist`. -/
theorem lInfBottleneckDist_comm (x y : PlanarDiagramSpace) :
    lInfBottleneckDist x y = lInfBottleneckDist y x := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact diagramBottleneckDist_comm _ _

/-- Triangle inequality for `PlanarDiagramSpace.lInfBottleneckDist`. -/
theorem lInfBottleneckDist_triangle (x y z : PlanarDiagramSpace) :
    lInfBottleneckDist x z ≤ lInfBottleneckDist x y + lInfBottleneckDist y z := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact diagramBottleneckDist_triangle _ _ _

/-- Definiteness of `PlanarDiagramSpace.lInfBottleneckDist`: `lInfBottleneckDist x y = 0 ↔ x = y`.
-/
theorem lInfBottleneckDist_eq_zero_iff {x y : PlanarDiagramSpace} :
    lInfBottleneckDist x y = 0 ↔ x = y := by
  have h1 : lInfBottleneckDist x y ≤ dist x y := by
    induction x using Quotient.ind; induction y using Quotient.ind
    exact diagramBottleneckDist_le_planarBottleneckDist _ _
  have h2 : dist x y ≤ 2 * lInfBottleneckDist x y := by
    induction x using Quotient.ind; induction y using Quotient.ind
    exact planarBottleneckDist_le_two_mul_diagramBottleneckDist _ _
  rw [← dist_eq_zero (x := x) (y := y)]
  exact ⟨fun h ↦ le_antisymm (by linarith) dist_nonneg,
    fun h ↦ le_antisymm (by linarith) (lInfBottleneckDist_nonneg x y)⟩

end PlanarDiagramSpace

/-! ### Persistence diagram $p$-Wasserstein distance -/

section DiagramWasserstein

variable {ι ι₁ ι₂ ι₃ κ₁ κ₂ κ : Type*}

private lemma sum_leftCost_rpow_split (p : ℝ) [Fintype ι₁] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) : (∑ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i ^ p) =
      (∑ i : ι₁, match m i with | some j => dist (D₁ i) (D₂ j) ^ p | none => 0) +
        ∑ i : ι₁, match m i with
          | none => dist (D₁ i) (diagonalProj (D₁ i)) ^ p | some _ => 0 := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
    rcases h : m i with _ | j <;>
      simp [diagramBottleneckLeftCost_of_eq_none, diagramBottleneckLeftCost_of_eq_some, h]

private lemma rpow_sum_triangle_piLp {κ : Type*} [Fintype κ] {p : ℝ} (hp : 1 ≤ p)
    {f g h : κ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hle : ∀ x, h x ≤ f x + g x) :
    (∑ x : κ, h x ^ p) ^ p⁻¹ ≤ (∑ x : κ, f x ^ p) ^ p⁻¹ + (∑ x : κ, g x ^ p) ^ p⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let q : ENNReal := ENNReal.ofReal p
  have : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hq_pos : 0 < q.toReal := hq_toReal.symm ▸ hp0
  let F : PiLp q (fun _ : κ ↦ ℝ) := WithLp.toLp q f
  let G : PiLp q (fun _ : κ ↦ ℝ) := WithLp.toLp q g
  let H : PiLp q (fun _ : κ ↦ ℝ) := WithLp.toLp q h
  have hnorm (u : κ → ℝ) (hu : ∀ x, 0 ≤ u x) : ‖WithLp.toLp q u‖ = (∑ x : κ, u x ^ p) ^ p⁻¹ := by
    rw [PiLp.norm_eq_sum hq_pos, hq_toReal, one_div]
    exact congrArg (· ^ p⁻¹) (Finset.sum_congr rfl fun x _ ↦ by
      rw [PiLp.toLp_apply, Real.norm_of_nonneg (hu x)])
  have hFG : F + G = WithLp.toLp q (f + g) := rfl
  have hH_le : ‖H‖ ≤ ‖F + G‖ := by
    rw [hFG, hnorm h hh, hnorm (f + g) fun x ↦ add_nonneg (hf x) (hg x)]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (hh x) p)
      (Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (hh x) (hle x) hp0.le)
      (inv_nonneg.mpr hp0.le)
  calc (∑ x : κ, h x ^ p) ^ p⁻¹ = ‖H‖ := (hnorm h hh).symm
    _ ≤ ‖F + G‖ := hH_le
    _ ≤ ‖F‖ + ‖G‖ := norm_add_le F G
    _ = (∑ x : κ, f x ^ p) ^ p⁻¹ + (∑ x : κ, g x ^ p) ^ p⁻¹ := by rw [hnorm f hf, hnorm g hg]

section FiniteWasserstein

variable [Fintype ι₁] [Fintype ι₂]

/-- Sum of $p$-th powers of matched and diagonal-unmatched $L^\infty$ distances under `m`. -/
noncomputable def diagramWassersteinPowSum (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) : ℝ :=
  (∑ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i ^ p) +
    ∑ j : ι₂, match m.symm j with | none => dist (D₂ j) (diagonalProj (D₂ j)) ^ p | some _ => 0

lemma diagramWassersteinPowSum_def (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramWassersteinPowSum p D₁ D₂ m =
      (∑ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i ^ p) +
        ∑ j : ι₂, match m.symm j with
          | none => dist (D₂ j) (diagonalProj (D₂ j)) ^ p | some _ => 0 := rfl

@[simp, grind =] lemma diagramWassersteinPowSum_of_isEmpty [IsEmpty ι₁] [IsEmpty ι₂] (p : ℝ)
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramWassersteinPowSum p D₁ D₂ m = 0 := by simp [diagramWassersteinPowSum_def]

lemma diagramWassersteinPowSum_nonneg (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) : 0 ≤ diagramWassersteinPowSum p D₁ D₂ m := by
  rw [diagramWassersteinPowSum_def]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg (diagramBottleneckLeftCost_nonneg _ _ _ i) p) (Finset.sum_nonneg fun j _ ↦ ?_)
  cases m.symm j <;> [exact Real.rpow_nonneg dist_nonneg p; exact le_rfl]

lemma diagramWassersteinPowSum_symm (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramWassersteinPowSum p D₂ D₁ m.symm = diagramWassersteinPowSum p D₁ D₂ m := by
  rw [diagramWassersteinPowSum_def, diagramWassersteinPowSum_def, sum_leftCost_rpow_split,
    sum_leftCost_rpow_split, sum_pequiv_match_some m (fun i j ↦ dist (D₁ i) (D₂ j) ^ p)]
  have h1 : (∑ j : ι₂, match m.symm j with | some i => dist (D₂ j) (D₁ i) ^ p | none => 0) =
      ∑ j : ι₂, match m.symm j with | some i => dist (D₁ i) (D₂ j) ^ p | none => 0 :=
    Finset.sum_congr rfl fun j _ ↦ by cases m.symm j <;> [rfl; simp [dist_comm]]
  have h2 : (∑ i : ι₁, match m.symm.symm i with
      | none => dist (D₁ i) (diagonalProj (D₁ i)) ^ p | some _ => 0) =
      ∑ i : ι₁, match m i with
        | none => dist (D₁ i) (diagonalProj (D₁ i)) ^ p | some _ => 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [PEquiv.symm_symm]
  exact (add_right_comm _ _ _).trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) rfl)

lemma diagramWassersteinPowSum_one_eq (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramWassersteinPowSum 1 D₁ D₂ m = (∑ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i) +
      ∑ j : ι₂, match m.symm j with | none => dist (D₂ j) (diagonalProj (D₂ j)) | some _ => 0 := by
  simp [diagramWassersteinPowSum_def]

private lemma diagramBottleneckLeftCost_rpow_le_diagramWassersteinPowSum (p : ℝ)
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    diagramBottleneckLeftCost D₁ D₂ m i ^ p ≤ diagramWassersteinPowSum p D₁ D₂ m := by
  rw [diagramWassersteinPowSum_def]
  exact le_add_of_le_of_nonneg (Finset.single_le_sum (fun i' _ ↦
    Real.rpow_nonneg (diagramBottleneckLeftCost_nonneg _ _ _ i') p) (Finset.mem_univ i))
    (Finset.sum_nonneg fun j _ ↦ by
      cases m.symm j <;> [exact Real.rpow_nonneg dist_nonneg p; exact le_rfl])

private lemma diagramBottleneckRightCost_rpow_le_diagramWassersteinPowSum (p : ℝ)
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    diagramBottleneckRightCost D₁ D₂ m j ^ p ≤ diagramWassersteinPowSum p D₁ D₂ m := by
  rw [diagramBottleneckRightCost_eq_leftCost_symm, ← diagramWassersteinPowSum_symm]
  exact diagramBottleneckLeftCost_rpow_le_diagramWassersteinPowSum p D₂ D₁ m.symm j

/-- $p$-Wasserstein matching cost `diagramWassersteinPowSum p D₁ D₂ m ^ p⁻¹`. -/
noncomputable def diagramWassersteinCost (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) : ℝ := diagramWassersteinPowSum p D₁ D₂ m ^ p⁻¹

lemma diagramWassersteinCost_def (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramWassersteinCost p D₁ D₂ m = diagramWassersteinPowSum p D₁ D₂ m ^ p⁻¹ := rfl

lemma diagramWassersteinCost_of_isEmpty {p : ℝ} (hp : p ≠ 0) [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramWassersteinCost p D₁ D₂ m = 0 := by
  rw [diagramWassersteinCost_def, diagramWassersteinPowSum_of_isEmpty,
    Real.zero_rpow (inv_ne_zero hp)]

lemma diagramWassersteinCost_nonneg (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    0 ≤ diagramWassersteinCost p D₁ D₂ m :=
  Real.rpow_nonneg (diagramWassersteinPowSum_nonneg p D₁ D₂ m) p⁻¹

lemma diagramWassersteinCost_symm (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramWassersteinCost p D₂ D₁ m.symm = diagramWassersteinCost p D₁ D₂ m := by
  rw [diagramWassersteinCost_def, diagramWassersteinCost_def, diagramWassersteinPowSum_symm]

lemma diagramWassersteinCost_one_eq (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramWassersteinCost 1 D₁ D₂ m = (∑ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i) +
      ∑ j : ι₂, match m.symm j with | none => dist (D₂ j) (diagonalProj (D₂ j)) | some _ => 0 := by
  rw [diagramWassersteinCost_def, inv_one, Real.rpow_one, diagramWassersteinPowSum_one_eq]

lemma diagramBottleneckCost_le_diagramWassersteinCost {p : ℝ} (hp : 0 < p)
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    diagramBottleneckCost D₁ D₂ m ≤ diagramWassersteinCost p D₁ D₂ m := by
  rw [diagramBottleneckCost_le_iff]
  refine ⟨diagramWassersteinCost_nonneg p D₁ D₂ m, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h0 := diagramBottleneckLeftCost_nonneg D₁ D₂ m i
    exact (Real.rpow_rpow_inv h0 hp.ne').symm.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg h0 p)
      (diagramBottleneckLeftCost_rpow_le_diagramWassersteinPowSum p D₁ D₂ m i)
      (inv_nonneg.mpr hp.le))
  · have h0 := diagramBottleneckRightCost_nonneg D₁ D₂ m j
    exact (Real.rpow_rpow_inv h0 hp.ne').symm.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg h0 p)
      (diagramBottleneckRightCost_rpow_le_diagramWassersteinPowSum p D₁ D₂ m j)
      (inv_nonneg.mpr hp.le))

/-- Persistence diagram $p$-Wasserstein distance
$W_p(D_1, D_2) = \min_{m : \iota_1 \simeq. \iota_2} \mathrm{cost}_p(m; D_1, D_2)$. -/
noncomputable def diagramWassersteinDist (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (diagramWassersteinCost p D₁ D₂)

lemma diagramWassersteinDist_def (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramWassersteinDist p D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (diagramWassersteinCost p D₁ D₂) := rfl

/-- Attainment of `diagramWassersteinDist` by an optimal partial equivalence. -/
theorem exists_pequiv_diagramWassersteinCost_eq (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    ∃ m : ι₁ ≃. ι₂, diagramWassersteinCost p D₁ D₂ m = diagramWassersteinDist p D₁ D₂ := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (diagramWassersteinCost p D₁ D₂)
  exact ⟨m, hm.symm⟩

lemma diagramWassersteinDist_le_diagramWassersteinCost (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (m : ι₁ ≃. ι₂) : diagramWassersteinDist p D₁ D₂ ≤ diagramWassersteinCost p D₁ D₂ m :=
  Finset.inf'_le (diagramWassersteinCost p D₁ D₂) (Finset.mem_univ m)

@[simp, grind =] lemma diagramWassersteinDist_le_iff (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (δ : ℝ) : diagramWassersteinDist p D₁ D₂ ≤ δ ↔
      ∃ m : ι₁ ≃. ι₂, diagramWassersteinCost p D₁ D₂ m ≤ δ := by
  rw [diagramWassersteinDist_def, Finset.inf'_le_iff]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_univ m, hm⟩⟩

@[simp, grind =] lemma le_diagramWassersteinDist_iff (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (δ : ℝ) : δ ≤ diagramWassersteinDist p D₁ D₂ ↔
      ∀ m : ι₁ ≃. ι₂, δ ≤ diagramWassersteinCost p D₁ D₂ m := by
  rw [diagramWassersteinDist_def, Finset.le_inf'_iff]
  exact ⟨fun h m ↦ h m (Finset.mem_univ m), fun h m _ ↦ h m⟩

lemma diagramWassersteinDist_of_isEmpty {p : ℝ} (hp : p ≠ 0) [IsEmpty ι₁] [IsEmpty ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : diagramWassersteinDist p D₁ D₂ = 0 := by
  obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂
  rw [← hm, diagramWassersteinCost_of_isEmpty hp]

/-- Nonnegativity of `diagramWassersteinDist`. -/
theorem diagramWassersteinDist_nonneg (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    0 ≤ diagramWassersteinDist p D₁ D₂ :=
  (le_diagramWassersteinDist_iff p D₁ D₂ 0).mpr (diagramWassersteinCost_nonneg p D₁ D₂)

/-- Symmetry of `diagramWassersteinDist` across finite index types. -/
theorem diagramWassersteinDist_comm (p : ℝ) (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramWassersteinDist p D₁ D₂ = diagramWassersteinDist p D₂ D₁ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₂ D₁
    rw [← hm, ← diagramWassersteinCost_symm]
    exact diagramWassersteinDist_le_diagramWassersteinCost p D₁ D₂ _
  · obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂
    rw [← hm, ← diagramWassersteinCost_symm]
    exact diagramWassersteinDist_le_diagramWassersteinCost p D₂ D₁ _

end FiniteWasserstein

/-- Reflexivity of `diagramWassersteinDist` for $0 < p$. -/
@[simp, grind =] theorem diagramWassersteinDist_self {p : ℝ} (hp : 0 < p) [Fintype ι]
    (D : ι → ℝ × ℝ) : diagramWassersteinDist p D D = 0 := by
  refine le_antisymm ?_ (diagramWassersteinDist_nonneg p D D)
  refine (diagramWassersteinDist_le_diagramWassersteinCost p D D (PEquiv.refl ι)).trans ?_
  have h1 : (∑ i : ι, diagramBottleneckLeftCost D D (PEquiv.refl ι) i ^ p) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [diagramBottleneckLeftCost_of_eq_some _ _ _ (PEquiv.refl_apply i), dist_self,
        Real.zero_rpow hp.ne']
  have hpow : diagramWassersteinPowSum p D D (PEquiv.refl ι) = 0 := by
    rw [diagramWassersteinPowSum_def, h1, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [PEquiv.symm_refl, PEquiv.refl_apply]
  rw [diagramWassersteinCost_def, hpow, Real.zero_rpow (inv_pos.mpr hp).ne']

/-- Triangle inequality for `diagramWassersteinDist` when $1 \le p$, via `PiLp` `norm_add_le`. -/
theorem diagramWassersteinDist_triangle {p : ℝ} (hp : 1 ≤ p)
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (D₃ : ι₃ → ℝ × ℝ) :
    diagramWassersteinDist p D₁ D₃ ≤
      diagramWassersteinDist p D₁ D₂ + diagramWassersteinDist p D₂ D₃ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨m₁₂, hm₁₂⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂
  obtain ⟨m₂₃, hm₂₃⟩ := exists_pequiv_diagramWassersteinCost_eq p D₂ D₃
  rw [← hm₁₂, ← hm₂₃]
  refine (diagramWassersteinDist_le_diagramWassersteinCost p D₁ D₃ (m₁₂.trans m₂₃)).trans ?_
  let κ := ι₁ ⊕ ι₂ ⊕ ι₃
  let f : κ → ℝ := Sum.elim (diagramBottleneckLeftCost D₁ D₂ m₁₂) (Sum.elim
    (fun j ↦ match m₁₂.symm j with | none => dist (D₂ j) (diagonalProj (D₂ j)) | some _ => 0)
    (fun _ ↦ 0))
  let g : κ → ℝ := Sum.elim
    (fun i ↦ match m₁₂ i with | some j => diagramBottleneckLeftCost D₂ D₃ m₂₃ j | none => 0)
    (Sum.elim
      (fun j ↦ match m₁₂.symm j with
        | none => diagramBottleneckLeftCost D₂ D₃ m₂₃ j | some _ => 0)
      (fun k ↦ match m₂₃.symm k with | none => dist (D₃ k) (diagonalProj (D₃ k)) | some _ => 0))
  let h : κ → ℝ := Sum.elim (diagramBottleneckLeftCost D₁ D₃ (m₁₂.trans m₂₃)) (Sum.elim
    (fun j ↦ match m₁₂.symm j with
      | none => match m₂₃ j with | some k => dist (D₃ k) (diagonalProj (D₃ k)) | none => 0
      | some _ => 0)
    (fun k ↦ match m₂₃.symm k with | none => dist (D₃ k) (diagonalProj (D₃ k)) | some _ => 0))
  have hf_nn : ∀ x : κ, 0 ≤ f x := fun x ↦ by
    rcases x with i | j | k <;> dsimp only [f, Sum.elim_inl, Sum.elim_inr]
    · exact diagramBottleneckLeftCost_nonneg _ _ _ i
    · cases m₁₂.symm j <;> [exact dist_nonneg; exact le_rfl]
    · exact le_rfl
  have hg_nn : ∀ x : κ, 0 ≤ g x := fun x ↦ by
    rcases x with i | j | k <;> dsimp only [g, Sum.elim_inl, Sum.elim_inr]
    · cases m₁₂ i <;> [exact le_rfl; exact diagramBottleneckLeftCost_nonneg _ _ _ _]
    · cases m₁₂.symm j <;> [exact diagramBottleneckLeftCost_nonneg _ _ _ j; exact le_rfl]
    · cases m₂₃.symm k <;> [exact dist_nonneg; exact le_rfl]
  have hh_nn : ∀ x : κ, 0 ≤ h x := fun x ↦ by
    rcases x with i | j | k <;> dsimp only [h, Sum.elim_inl, Sum.elim_inr]
    · exact diagramBottleneckLeftCost_nonneg _ _ _ i
    · cases m₁₂.symm j <;> [cases m₂₃ j <;> [exact le_rfl; exact dist_nonneg]; exact le_rfl]
    · cases m₂₃.symm k <;> [exact dist_nonneg; exact le_rfl]
  have hle : ∀ x : κ, h x ≤ f x + g x := fun x ↦ by
    rcases x with i | j | k <;> dsimp only [f, g, h, Sum.elim_inl, Sum.elim_inr]
    · rcases h12 : m₁₂ i with _ | j
      · rw [diagramBottleneckLeftCost_of_eq_none _ _ _ h12,
          diagramBottleneckLeftCost_of_eq_none _ _ _ (pequiv_trans_eq_none_of_fst m₁₂ m₂₃ h12)]
        dsimp only; linarith
      · rcases h23 : m₂₃ j with _ | k
        · rw [diagramBottleneckLeftCost_of_eq_some _ _ _ h12, diagramBottleneckLeftCost_of_eq_none _
            _ _ (pequiv_trans_eq_none_of_snd m₁₂ m₂₃ h12 h23)]
          dsimp only; rw [diagramBottleneckLeftCost_of_eq_none _ _ _ h23]
          exact (dist_diagonalProj_le_of_mem_diagonal _
            (diagonalProj_mem_diagonal (D₂ j))).trans (dist_triangle _ _ _)
        · rw [diagramBottleneckLeftCost_of_eq_some _ _ _ h12, diagramBottleneckLeftCost_of_eq_some _
            _ _ ((PEquiv.trans_eq_some m₁₂ m₂₃ i k).mpr ⟨j, h12, h23⟩)]
          dsimp only; rw [diagramBottleneckLeftCost_of_eq_some _ _ _ h23]
          exact dist_triangle _ _ _
    · rcases h12 : m₁₂.symm j with _ | i
      · rcases h23 : m₂₃ j with _ | k
        · exact add_nonneg dist_nonneg (diagramBottleneckLeftCost_nonneg _ _ _ j)
        · simp only [diagramBottleneckLeftCost_of_eq_some _ _ _ h23]
          calc dist (D₃ k) (diagonalProj (D₃ k)) ≤ dist (D₃ k) (diagonalProj (D₂ j)) :=
                dist_diagonalProj_le_of_mem_diagonal _ (diagonalProj_mem_diagonal (D₂ j))
            _ ≤ dist (D₃ k) (D₂ j) + dist (D₂ j) (diagonalProj (D₂ j)) := dist_triangle _ _ _
            _ = dist (D₂ j) (diagonalProj (D₂ j)) + dist (D₂ j) (D₃ k) := by
                rw [dist_comm (D₃ k) (D₂ j), add_comm]
      · simp
    · exact (zero_add _).ge
  have hsum_f : (∑ x : κ, f x ^ p) = diagramWassersteinPowSum p D₁ D₂ m₁₂ := by
    simp only [κ, f, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Real.zero_rpow hp0.ne',
      Finset.sum_const_zero, add_zero, diagramWassersteinPowSum_def,
      rpow_match_none_zero _ _ hp0.ne']
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)
  have hsum_g : (∑ x : κ, g x ^ p) = diagramWassersteinPowSum p D₂ D₃ m₂₃ := by
    simp only [κ, g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, diagramWassersteinPowSum_def,
      rpow_match_some_zero _ _ hp0.ne', rpow_match_none_zero _ _ hp0.ne']
    rw [← add_assoc,
      sum_pequiv_match_some m₁₂ (fun _ j ↦ diagramBottleneckLeftCost D₂ D₃ m₂₃ j ^ p),
      ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by cases m₁₂.symm j <;> ring)
      (Finset.sum_congr rfl fun _ _ ↦ rfl)
  have hsum_h : (∑ x : κ, h x ^ p) = diagramWassersteinPowSum p D₁ D₃ (m₁₂.trans m₂₃) := by
    simp only [κ, h, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, diagramWassersteinPowSum_def]
    refine congrArg (_ + ·) ?_
    have hconv : (∑ j : ι₂, (match m₁₂.symm j with
        | none => match m₂₃ j with | some k => dist (D₃ k) (diagonalProj (D₃ k)) | none => 0
        | some _ => 0) ^ p) = ∑ j : ι₂, match m₂₃ j with
        | some k => match m₁₂.symm j with
          | none => dist (D₃ k) (diagonalProj (D₃ k)) ^ p | some _ => 0
        | none => 0 :=
      Finset.sum_congr rfl fun j _ ↦ by cases m₁₂.symm j <;> cases m₂₃ j <;> simp [hp0.ne']
    have htail : (∑ k : ι₃, (match m₂₃.symm k with
        | none => dist (D₃ k) (diagonalProj (D₃ k)) | some _ => 0) ^ p) =
        ∑ k : ι₃, match m₂₃.symm k with
          | none => dist (D₃ k) (diagonalProj (D₃ k)) ^ p | some _ => 0 :=
      Finset.sum_congr rfl fun k _ ↦ rpow_match_none_zero _ _ hp0.ne'
    rw [hconv, htail, sum_pequiv_match_some m₂₃ (fun j k ↦ match m₁₂.symm j with
      | none => dist (D₃ k) (diagonalProj (D₃ k)) ^ p | some _ => 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [PEquiv.symm_trans_rev]
    rcases h23 : m₂₃.symm k with _ | j
    · simp [pequiv_trans_eq_none_of_fst m₂₃.symm m₁₂.symm h23]
    · rcases h12 : m₁₂.symm j with _ | i
      · simp [pequiv_trans_eq_none_of_snd m₂₃.symm m₁₂.symm h23 h12, h12]
      · simp [(PEquiv.trans_eq_some m₂₃.symm m₁₂.symm k i).mpr ⟨j, h23, h12⟩, h12]
  rw [diagramWassersteinCost_def, diagramWassersteinCost_def, diagramWassersteinCost_def,
    ← hsum_h, ← hsum_f, ← hsum_g]
  exact rpow_sum_triangle_piLp hp hf_nn hg_nn hh_nn hle

private lemma diagramWassersteinDist_comp_equiv_le (p : ℝ) [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    diagramWassersteinDist p (D₁ ∘ e₁) (D₂ ∘ e₂) ≤ diagramWassersteinDist p D₁ D₂ := by
  obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂; rw [← hm]
  let m' := pequivCompEquiv e₁ e₂ m
  refine (diagramWassersteinDist_le_diagramWassersteinCost p (D₁ ∘ e₁) (D₂ ∘ e₂) m').trans ?_
  have hpow : diagramWassersteinPowSum p (D₁ ∘ e₁) (D₂ ∘ e₂) m' =
      diagramWassersteinPowSum p D₁ D₂ m := by
    rw [diagramWassersteinPowSum_def, diagramWassersteinPowSum_def]; congr 1
    · exact Fintype.sum_equiv e₁ _ _ fun k₁ ↦ by
        change diagramBottleneckLeftCost (D₁ ∘ e₁) (D₂ ∘ e₂) m' k₁ ^ p =
          diagramBottleneckLeftCost D₁ D₂ m (e₁ k₁) ^ p
        rw [leftCost_pequivCompEquiv]
    · refine Fintype.sum_equiv e₂ _ _ fun k₂ ↦ ?_
      have hm' : m'.symm k₂ = (m.symm (e₂ k₂)).map e₁.symm := rfl
      rw [hm']; cases m.symm (e₂ k₂) <;> rfl
  rw [diagramWassersteinCost_def, diagramWassersteinCost_def, hpow]

/-- Bijective reindexing invariance of `diagramWassersteinDist`. -/
theorem diagramWassersteinDist_comp_equiv (p : ℝ) [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    diagramWassersteinDist p (D₁ ∘ e₁) (D₂ ∘ e₂) = diagramWassersteinDist p D₁ D₂ := by
  refine le_antisymm (diagramWassersteinDist_comp_equiv_le p D₁ D₂ e₁ e₂) ?_
  have h1 : (D₁ ∘ e₁) ∘ e₁.symm = D₁ := funext fun _ ↦ by simp
  have h2 : (D₂ ∘ e₂) ∘ e₂.symm = D₂ := funext fun _ ↦ by simp
  simpa [h1, h2] using diagramWassersteinDist_comp_equiv_le p (D₁ ∘ e₁) (D₂ ∘ e₂) e₁.symm e₂.symm

/-- Left reindexing invariance of `diagramWassersteinDist`. -/
theorem diagramWassersteinDist_comp_equiv_left (p : ℝ) [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) :
    diagramWassersteinDist p (D₁ ∘ e₁) D₂ = diagramWassersteinDist p D₁ D₂ :=
  diagramWassersteinDist_comp_equiv p D₁ D₂ e₁ (Equiv.refl ι₂)

/-- Right reindexing invariance of `diagramWassersteinDist`. -/
theorem diagramWassersteinDist_comp_equiv_right (p : ℝ) [Fintype ι₁] [Fintype ι₂] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₂ : κ₂ ≃ ι₂) :
    diagramWassersteinDist p D₁ (D₂ ∘ e₂) = diagramWassersteinDist p D₁ D₂ :=
  diagramWassersteinDist_comp_equiv p D₁ D₂ (Equiv.refl ι₁) e₂

/-- Right diagonal disjoint-union invariance for `diagramWassersteinDist` when $0 < p$. -/
theorem diagramWassersteinDist_sumElim_diagonal_right {p : ℝ} (hp : 0 < p)
    [Fintype ι₁] [Fintype ι₂] [Fintype κ] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    diagramWassersteinDist p D₁ (Sum.elim D₂ ΔK) = diagramWassersteinDist p D₁ D₂ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂; rw [← hm]
    let m' : ι₁ ≃. (ι₂ ⊕ κ) := pequivSumInl m
    refine (diagramWassersteinDist_le_diagramWassersteinCost p D₁ _ m').trans ?_
    have hpow : diagramWassersteinPowSum p D₁ (Sum.elim D₂ ΔK) m' =
        diagramWassersteinPowSum p D₁ D₂ m := by
      rw [diagramWassersteinPowSum_def, diagramWassersteinPowSum_def]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [leftCost_pequivSumInl]
      · rw [Fintype.sum_sum_type]
        have hzero : (∑ k : κ, match m'.symm (Sum.inr k) with
            | none => dist (Sum.elim D₂ ΔK (Sum.inr k))
                (diagonalProj (Sum.elim D₂ ΔK (Sum.inr k))) ^ p | some _ => 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hn : m'.symm (Sum.inr k) = none := rfl
            simp [hn, diagonalProj_eq_self_of_mem_diagonal (hΔ k), Real.zero_rpow hp.ne']
        have hleft : (∑ j : ι₂, match m'.symm (Sum.inl j) with
            | none => dist (Sum.elim D₂ ΔK (Sum.inl j))
                (diagonalProj (Sum.elim D₂ ΔK (Sum.inl j))) ^ p | some _ => 0) =
            ∑ j : ι₂, match m.symm j with
              | none => dist (D₂ j) (diagonalProj (D₂ j)) ^ p | some _ => 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hjl : m'.symm (Sum.inl j) = m.symm j := rfl; rw [hjl, Sum.elim_inl]
        exact (add_eq_left.mpr hzero).trans hleft
    rw [diagramWassersteinCost_def, diagramWassersteinCost_def, hpow]
  · obtain ⟨m', hm'⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ (Sum.elim D₂ ΔK); rw [← hm']
    let m := pequivRestrictInl m'
    refine (diagramWassersteinDist_le_diagramWassersteinCost p D₁ D₂ m).trans ?_
    refine Real.rpow_le_rpow (diagramWassersteinPowSum_nonneg p D₁ D₂ m) ?_ (inv_nonneg.mpr hp.le)
    rw [diagramWassersteinPowSum_def, diagramWassersteinPowSum_def]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow
      (diagramBottleneckLeftCost_nonneg _ _ _ i) (leftCost_pequivRestrictInl_le D₁ D₂ hΔ m' i)
      hp.le) ?_
    rw [Fintype.sum_sum_type]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_nonneg fun k _ ↦
      by cases m'.symm (Sum.inr k) <;> [exact Real.rpow_nonneg dist_nonneg p; exact le_rfl])
    have hj : m.symm j = m'.symm (Sum.inl j) := rfl
    rw [hj]; cases m'.symm (Sum.inl j) <;> rfl

/-- Left diagonal disjoint-union invariance for `diagramWassersteinDist` when $0 < p$. -/
theorem diagramWassersteinDist_sumElim_diagonal_left {p : ℝ} (hp : 0 < p)
    [Fintype ι₁] [Fintype ι₂] [Fintype κ] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ)
    {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    diagramWassersteinDist p (Sum.elim ΔK D₁) D₂ = diagramWassersteinDist p D₁ D₂ := by
  have hswap : Sum.elim ΔK D₁ = Sum.elim D₁ ΔK ∘ Equiv.sumComm κ ι₁ :=
    funext fun x ↦ by rcases x with k | i <;> rfl
  rw [hswap, diagramWassersteinDist_comp_equiv_left, diagramWassersteinDist_comm,
    diagramWassersteinDist_sumElim_diagonal_right hp D₂ D₁ hΔ, diagramWassersteinDist_comm]

/-- Zero-distance characterization for `diagramWassersteinDist` when $0 < p$. -/
theorem diagramWassersteinDist_eq_zero_iff_offDiagMultiset_eq {p : ℝ} (hp : 0 < p)
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramWassersteinDist p D₁ D₂ = 0 ↔ offDiagMultiset D₁ = offDiagMultiset D₂ := by
  rw [← diagramBottleneckDist_eq_zero_iff_offDiagMultiset_eq]
  constructor
  · intro h0
    obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂; rw [h0] at hm
    exact le_antisymm ((diagramBottleneckDist_le_diagramBottleneckCost D₁ D₂ m).trans
      ((diagramBottleneckCost_le_diagramWassersteinCost hp D₁ D₂ m).trans_eq hm))
      (diagramBottleneckDist_nonneg D₁ D₂)
  · intro h0
    obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq D₁ D₂; rw [h0] at hm
    have hs1 : (∑ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i ^ p) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hi : diagramBottleneckLeftCost D₁ D₂ m i = 0 := le_antisymm
          ((diagramBottleneckLeftCost_le_diagramBottleneckCost D₁ D₂ m i).trans_eq hm)
          (diagramBottleneckLeftCost_nonneg _ _ _ i)
        rw [hi, Real.zero_rpow hp.ne']
    have hs2 : (∑ j : ι₂, match m.symm j with
        | none => dist (D₂ j) (diagonalProj (D₂ j)) ^ p | some _ => 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rcases hj : m.symm j with _ | i
        · have hr : diagramBottleneckRightCost D₁ D₂ m j = 0 := le_antisymm
            ((diagramBottleneckRightCost_le_diagramBottleneckCost D₁ D₂ m j).trans_eq hm)
            (diagramBottleneckRightCost_nonneg _ _ _ j)
          rw [diagramBottleneckRightCost_of_symm_eq_none _ _ _ hj] at hr
          rw [hr, Real.zero_rpow hp.ne']
        · rfl
    have hpow : diagramWassersteinPowSum p D₁ D₂ m = 0 := by
      rw [diagramWassersteinPowSum_def, hs1, zero_add]; exact hs2
    exact le_antisymm ((diagramWassersteinDist_le_diagramWassersteinCost p D₁ D₂ m).trans_eq
      (by rw [diagramWassersteinCost_def, hpow, Real.zero_rpow (inv_pos.mpr hp).ne']))
      (diagramWassersteinDist_nonneg p D₁ D₂)

/-- Exact finite-infimum formula for `diagramWassersteinDist 1`. -/
theorem diagramWassersteinDist_one_eq_inf' [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramWassersteinDist 1 D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty fun m : ι₁ ≃. ι₂ ↦
        (∑ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i) +
          ∑ j : ι₂, match m.symm j with
            | none => dist (D₂ j) (diagonalProj (D₂ j)) | some _ => 0 := by
  rw [diagramWassersteinDist_def]
  exact congrArg (Finset.univ.inf' Finset.univ_nonempty)
    (funext fun m ↦ diagramWassersteinCost_one_eq D₁ D₂ m)

end DiagramWasserstein

namespace PlanarDiagramSpace

variable {ι₁ ι₂ : Type*}

private lemma diagramWassersteinDist_eq_offDiag {p : ℝ} (hp : 0 < p) {α : Type*} [Fintype α]
    (A : α → ℝ × ℝ) {β : Type*} [Fintype β] (B : β → ℝ × ℝ)
    [Fintype {i : α // (A i).1 ≠ (A i).2}] :
    diagramWassersteinDist p A B =
      diagramWassersteinDist p (fun x : {i : α // (A i).1 ≠ (A i).2} ↦ A x.1) B := by
  classical
  let e : ({i : α // ¬ (A i).1 ≠ (A i).2} ⊕ {i : α // (A i).1 ≠ (A i).2}) ≃ α :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl fun i : α ↦ (A i).1 ≠ (A i).2)
  have hcomp : A ∘ e =
      Sum.elim (fun x : {i : α // ¬ (A i).1 ≠ (A i).2} ↦ A x.1)
        (fun x : {i : α // (A i).1 ≠ (A i).2} ↦ A x.1) :=
    funext fun x ↦ by rcases x with x | x <;> rfl
  rw [← diagramWassersteinDist_comp_equiv_left p A B e, hcomp]
  exact diagramWassersteinDist_sumElim_diagonal_left hp _ B fun x ↦ by
    have hx := x.2; push Not at hx; exact hx

private lemma diagramWassersteinDist_congr_left_of_eq_zero {p : ℝ} (hp : 0 < p)
    {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    {A₁ : α₁ → ℝ × ℝ} {A₂ : α₂ → ℝ × ℝ} {B : β → ℝ × ℝ}
    (h : planarBottleneckDist A₁ A₂ = 0) :
    diagramWassersteinDist p A₁ B = diagramWassersteinDist p A₂ B := by
  classical
  rw [diagramWassersteinDist_eq_offDiag hp A₁ B, diagramWassersteinDist_eq_offDiag hp A₂ B]
  obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq A₁ A₂; rw [h] at hm
  have hfwd : ∀ x : {i : α₁ // (A₁ i).1 ≠ (A₁ i).2},
      ∃ j : α₂, m x.1 = some j ∧ A₂ j = A₁ x.1 := by
    rintro ⟨i, hi⟩
    have hpos : 0 < planarDiagL1Dist (A₁ i) := abs_pos.mpr (sub_ne_zero.mpr hi.symm)
    have hL := planarMatchingLeftCost_le_planarMatchingCost A₁ A₂ m i; rw [hm] at hL
    rcases hmi : m i with _ | j
    · rw [planarMatchingLeftCost_of_eq_none _ _ _ hmi] at hL; linarith
    · rw [planarMatchingLeftCost_of_eq_some _ _ _ hmi] at hL
      exact ⟨j, rfl, (planarL1Dist_eq_zero_iff.mp
        (le_antisymm hL (planarL1Dist_nonneg _ _))).symm⟩
  have hbwd : ∀ y : {j : α₂ // (A₂ j).1 ≠ (A₂ j).2},
      ∃ i : α₁, m.symm y.1 = some i ∧ A₁ i = A₂ y.1 := by
    rintro ⟨j, hj⟩
    have hpos : 0 < planarDiagL1Dist (A₂ j) := abs_pos.mpr (sub_ne_zero.mpr hj.symm)
    have hR := planarMatchingRightCost_le_planarMatchingCost A₁ A₂ m j; rw [hm] at hR
    rcases hmj : m.symm j with _ | i
    · rw [planarMatchingRightCost_of_symm_eq_none _ _ _ hmj] at hR; linarith
    · rw [planarMatchingRightCost_of_symm_eq_some _ _ _ hmj] at hR
      exact ⟨i, rfl, planarL1Dist_eq_zero_iff.mp (le_antisymm hR (planarL1Dist_nonneg _ _))⟩
  choose f hf using hfwd; choose g hg using hbwd
  let e : {i : α₁ // (A₁ i).1 ≠ (A₁ i).2} ≃ {j : α₂ // (A₂ j).1 ≠ (A₂ j).2} :=
    { toFun := fun x ↦ ⟨f x, by rw [(hf x).2]; exact x.2⟩
      invFun := fun y ↦ ⟨g y, by rw [(hg y).2]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext <| Option.some.inj <|
        (hg ⟨f x, _⟩).1.symm.trans ((m.eq_some_iff).mpr (hf x).1)
      right_inv := fun y ↦ Subtype.ext <| Option.some.inj <|
        (hf ⟨g y, _⟩).1.symm.trans ((m.eq_some_iff).mp (hg y).1) }
  have hcomp : (fun y : {j : α₂ // (A₂ j).1 ≠ (A₂ j).2} ↦ A₂ y.1) ∘ e =
      (fun x : {i : α₁ // (A₁ i).1 ≠ (A₁ i).2} ↦ A₁ x.1) := funext fun x ↦ (hf x).2
  convert diagramWassersteinDist_comp_equiv_left p
    (fun y : {j : α₂ // (A₂ j).1 ≠ (A₂ j).2} ↦ A₂ y.1) B e using 1
  congr 1; exact hcomp.symm

private lemma diagramWassersteinDist_congr_of_eq_zero {p : ℝ} (hp : 0 < p)
    {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {A₁ : α₁ → ℝ × ℝ} {B₁ : β₁ → ℝ × ℝ} {A₂ : α₂ → ℝ × ℝ} {B₂ : β₂ → ℝ × ℝ}
    (h₁ : planarBottleneckDist A₁ B₁ = 0) (h₂ : planarBottleneckDist A₂ B₂ = 0) :
    diagramWassersteinDist p A₁ A₂ = diagramWassersteinDist p B₁ B₂ := by
  rw [diagramWassersteinDist_congr_left_of_eq_zero hp h₁, diagramWassersteinDist_comm p B₁ A₂,
    diagramWassersteinDist_congr_left_of_eq_zero hp h₂, diagramWassersteinDist_comm p B₂ B₁]

/-- Persistence diagram $p$-Wasserstein distance descended to `PlanarDiagramSpace` for $p > 0$
(taking value $0$ for $p \le 0$). -/
noncomputable def wassersteinDist (p : ℝ) : PlanarDiagramSpace → PlanarDiagramSpace → ℝ :=
  if hp : 0 < p then
    Quotient.lift₂ (fun x y : RawPlanarDiagram ↦ diagramWassersteinDist p x.2 y.2)
      fun _ _ _ _ hx hy ↦ by exact diagramWassersteinDist_congr_of_eq_zero hp hx hy
  else fun _ _ ↦ 0

lemma wassersteinDist_def (p : ℝ) : wassersteinDist p = if hp : 0 < p then
    Quotient.lift₂ (fun x y : RawPlanarDiagram ↦ diagramWassersteinDist p x.2 y.2)
      fun _ _ _ _ hx hy ↦ by exact diagramWassersteinDist_congr_of_eq_zero hp hx hy
    else fun _ _ ↦ 0 := rfl

/-- Evaluation of `PlanarDiagramSpace.wassersteinDist` on diagram families for $0 < p$. -/
@[simp, grind =] theorem wassersteinDist_ofFamily {p : ℝ} (hp : 0 < p) [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    wassersteinDist p (ofFamily D₁) (ofFamily D₂) = diagramWassersteinDist p D₁ D₂ := by
  rw [wassersteinDist_def, dite_eq_left hp]
  change diagramWassersteinDist p (D₁ ∘ (Fintype.equivFin ι₁).symm)
    (D₂ ∘ (Fintype.equivFin ι₂).symm) = diagramWassersteinDist p D₁ D₂
  exact diagramWassersteinDist_comp_equiv p D₁ D₂
    (Fintype.equivFin ι₁).symm (Fintype.equivFin ι₂).symm

/-- Nonnegativity of `PlanarDiagramSpace.wassersteinDist`. -/
theorem wassersteinDist_nonneg (p : ℝ) (x y : PlanarDiagramSpace) :
    0 ≤ wassersteinDist p x y := by
  rw [wassersteinDist_def]; split_ifs with hp
  · induction x using Quotient.ind; induction y using Quotient.ind
    exact diagramWassersteinDist_nonneg p _ _
  · exact le_rfl

/-- Reflexivity of `PlanarDiagramSpace.wassersteinDist` for $0 < p$. -/
@[simp, grind =] theorem wassersteinDist_self {p : ℝ} (hp : 0 < p) (x : PlanarDiagramSpace) :
    wassersteinDist p x x = 0 := by
  rw [wassersteinDist_def, dite_eq_left hp]
  induction x using Quotient.ind; exact diagramWassersteinDist_self hp _

/-- Symmetry of `PlanarDiagramSpace.wassersteinDist`. -/
theorem wassersteinDist_comm (p : ℝ) (x y : PlanarDiagramSpace) :
    wassersteinDist p x y = wassersteinDist p y x := by
  rw [wassersteinDist_def]; split_ifs with hp
  · induction x using Quotient.ind; induction y using Quotient.ind
    exact diagramWassersteinDist_comm p _ _
  · rfl

/-- Triangle inequality for `PlanarDiagramSpace.wassersteinDist` when $1 \le p$. -/
theorem wassersteinDist_triangle {p : ℝ} (hp : 1 ≤ p) (x y z : PlanarDiagramSpace) :
    wassersteinDist p x z ≤ wassersteinDist p x y + wassersteinDist p y z := by
  rw [wassersteinDist_def, dite_eq_left (zero_lt_one.trans_le hp)]
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact diagramWassersteinDist_triangle hp _ _ _

/-- Definiteness of `PlanarDiagramSpace.wassersteinDist` for $0 < p$. -/
theorem wassersteinDist_eq_zero_iff {p : ℝ} (hp : 0 < p) {x y : PlanarDiagramSpace} :
    wassersteinDist p x y = 0 ↔ x = y := by
  have heq : wassersteinDist p x y = 0 ↔ lInfBottleneckDist x y = 0 := by
    rw [wassersteinDist_def, dite_eq_left hp]
    induction x using Quotient.ind; induction y using Quotient.ind
    change diagramWassersteinDist p _ _ = 0 ↔ diagramBottleneckDist _ _ = 0
    rw [diagramWassersteinDist_eq_zero_iff_offDiagMultiset_eq hp,
      diagramBottleneckDist_eq_zero_iff_offDiagMultiset_eq]
  exact heq.trans lInfBottleneckDist_eq_zero_iff

end PlanarDiagramSpace

/-! ### Fixed-index bijection $p$-Wasserstein distance and bottleneck limit -/

section BijectionWassersteinAndLimit

variable {ι ι₁ ι₂ : Type*}

section Bijection

variable [Fintype ι]

/-- Fixed-index bijection $p$-Wasserstein matching cost over `Equiv.Perm ι`. -/
noncomputable def diagramBijectionWassersteinCost (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ)
    (σ : Equiv.Perm ι) : ℝ := (∑ i : ι, dist (D₁ i) (D₂ (σ i)) ^ p) ^ p⁻¹

lemma diagramBijectionWassersteinCost_def (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ) (σ : Equiv.Perm ι) :
    diagramBijectionWassersteinCost p D₁ D₂ σ = (∑ i : ι, dist (D₁ i) (D₂ (σ i)) ^ p) ^ p⁻¹ := rfl

lemma diagramBijectionWassersteinCost_nonneg (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ) (σ : Equiv.Perm ι) :
    0 ≤ diagramBijectionWassersteinCost p D₁ D₂ σ :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p) p⁻¹

lemma diagramBijectionWassersteinCost_one_eq (D₁ D₂ : ι → ℝ × ℝ) (σ : Equiv.Perm ι) :
    diagramBijectionWassersteinCost 1 D₁ D₂ σ = ∑ i : ι, dist (D₁ i) (D₂ (σ i)) := by
  simp [diagramBijectionWassersteinCost_def]

lemma diagramBijectionWassersteinCost_symm (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ) (σ : Equiv.Perm ι) :
    diagramBijectionWassersteinCost p D₂ D₁ σ.symm = diagramBijectionWassersteinCost p D₁ D₂ σ :=
  congrArg (· ^ p⁻¹) (Fintype.sum_equiv σ.symm _ _ fun j ↦ by simp [dist_comm])

lemma diagramWassersteinCost_toPEquiv (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ) (σ : Equiv.Perm ι) :
    diagramWassersteinCost p D₁ D₂ σ.toPEquiv = diagramBijectionWassersteinCost p D₁ D₂ σ := by
  rw [diagramWassersteinCost_def, diagramBijectionWassersteinCost_def, diagramWassersteinPowSum_def]
  have hL : (∑ i : ι, diagramBottleneckLeftCost D₁ D₂ σ.toPEquiv i ^ p) =
      ∑ i : ι, dist (D₁ i) (D₂ (σ i)) ^ p :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [diagramBottleneckLeftCost_of_eq_some _ _ _ (Equiv.toPEquiv_apply σ i)]
  rw [hL]; congr 1; rw [add_eq_left]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Equiv.toPEquiv_symm, Equiv.toPEquiv_apply]

/-- Fixed-index bijection $p$-Wasserstein distance over `Equiv.Perm ι`. -/
noncomputable def diagramBijectionWassersteinDist (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ) : ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty (diagramBijectionWassersteinCost p D₁ D₂)

lemma diagramBijectionWassersteinDist_def [DecidableEq ι] (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ) :
    diagramBijectionWassersteinDist p D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty (diagramBijectionWassersteinCost p D₁ D₂) :=
  congrArg (fun inst : Fintype (Equiv.Perm ι) ↦
    Finset.inf' (@Finset.univ _ inst) (@Finset.univ_nonempty _ inst _)
      (diagramBijectionWassersteinCost p D₁ D₂)) (Subsingleton.elim _ _)

/-- Attainment of `diagramBijectionWassersteinDist` by an optimal permutation. -/
theorem exists_perm_diagramBijectionWassersteinCost_eq (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ) :
    ∃ σ : Equiv.Perm ι,
      diagramBijectionWassersteinCost p D₁ D₂ σ = diagramBijectionWassersteinDist p D₁ D₂ := by
  classical
  rw [diagramBijectionWassersteinDist_def]
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (diagramBijectionWassersteinCost p D₁ D₂)
  exact ⟨σ, hσ.symm⟩

lemma diagramBijectionWassersteinDist_le_diagramBijectionWassersteinCost (p : ℝ)
    (D₁ D₂ : ι → ℝ × ℝ) (σ : Equiv.Perm ι) :
    diagramBijectionWassersteinDist p D₁ D₂ ≤ diagramBijectionWassersteinCost p D₁ D₂ σ := by
  classical
  rw [diagramBijectionWassersteinDist_def]
  exact Finset.inf'_le (diagramBijectionWassersteinCost p D₁ D₂) (Finset.mem_univ σ)

/-- Nonnegativity of `diagramBijectionWassersteinDist`. -/
theorem diagramBijectionWassersteinDist_nonneg (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ) :
    0 ≤ diagramBijectionWassersteinDist p D₁ D₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_diagramBijectionWassersteinCost_eq p D₁ D₂
  rw [← hσ]; exact diagramBijectionWassersteinCost_nonneg p D₁ D₂ σ

/-- Symmetry of `diagramBijectionWassersteinDist`. -/
theorem diagramBijectionWassersteinDist_comm (p : ℝ) (D₁ D₂ : ι → ℝ × ℝ) :
    diagramBijectionWassersteinDist p D₁ D₂ = diagramBijectionWassersteinDist p D₂ D₁ := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_perm_diagramBijectionWassersteinCost_eq p D₂ D₁
    rw [← hσ, ← diagramBijectionWassersteinCost_symm]
    exact diagramBijectionWassersteinDist_le_diagramBijectionWassersteinCost p D₁ D₂ σ.symm
  · obtain ⟨σ, hσ⟩ := exists_perm_diagramBijectionWassersteinCost_eq p D₁ D₂
    rw [← hσ, ← diagramBijectionWassersteinCost_symm]
    exact diagramBijectionWassersteinDist_le_diagramBijectionWassersteinCost p D₂ D₁ σ.symm

/-- Reflexivity of `diagramBijectionWassersteinDist` for $0 < p$. -/
@[simp, grind =] theorem diagramBijectionWassersteinDist_self {p : ℝ} (hp : 0 < p)
    (D : ι → ℝ × ℝ) : diagramBijectionWassersteinDist p D D = 0 := by
  refine le_antisymm ?_ (diagramBijectionWassersteinDist_nonneg p D D)
  refine (diagramBijectionWassersteinDist_le_diagramBijectionWassersteinCost p D D
    (Equiv.refl ι)).trans ?_
  rw [diagramBijectionWassersteinCost_def]
  have hsum : (∑ i : ι, dist (D i) (D ((Equiv.refl ι) i)) ^ p) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Real.zero_rpow hp.ne']
  rw [hsum, Real.zero_rpow (inv_pos.mpr hp).ne']

/-- On a shared finite index type, `diagramWassersteinDist ≤ diagramBijectionWassersteinDist`
for $0 < p$. -/
theorem diagramWassersteinDist_le_diagramBijectionWassersteinDist {p : ℝ} (hp : 0 < p)
    (D₁ D₂ : ι → ℝ × ℝ) :
    diagramWassersteinDist p D₁ D₂ ≤ diagramBijectionWassersteinDist p D₁ D₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_diagramBijectionWassersteinCost_eq p D₁ D₂
  rw [← hσ, ← diagramWassersteinCost_toPEquiv]
  refine (diagramWassersteinDist_le_diagramWassersteinCost p D₁ D₂ σ.toPEquiv).trans ?_
  exact Real.rpow_le_rpow (diagramWassersteinPowSum_nonneg p D₁ D₂ σ.toPEquiv) le_rfl
    (inv_nonneg.mpr hp.le)

/-- Exact finite-infimum formula for `diagramBijectionWassersteinDist 1`. -/
theorem diagramBijectionWassersteinDist_one_eq [DecidableEq ι] (D₁ D₂ : ι → ℝ × ℝ) :
    diagramBijectionWassersteinDist 1 D₁ D₂ =
      Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm ι ↦
        ∑ i : ι, dist (D₁ i) (D₂ (σ i)) := by
  rw [diagramBijectionWassersteinDist_def]
  exact congrArg (Finset.univ.inf' Finset.univ_nonempty)
    (funext fun σ ↦ diagramBijectionWassersteinCost_one_eq D₁ D₂ σ)

end Bijection

/-- For $1 \le p$, $d_\infty(D_1, D_2) \le W_p(D_1, D_2)$. -/
theorem diagramBottleneckDist_le_diagramWassersteinDist {p : ℝ} (hp : 1 ≤ p)
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramBottleneckDist D₁ D₂ ≤ diagramWassersteinDist p D₁ D₂ := by
  obtain ⟨m, hm⟩ := exists_pequiv_diagramWassersteinCost_eq p D₁ D₂; rw [← hm]
  exact (diagramBottleneckDist_le_diagramBottleneckCost D₁ D₂ m).trans
    (diagramBottleneckCost_le_diagramWassersteinCost (zero_lt_one.trans_le hp) D₁ D₂ m)

/-- For $1 \le p$, $W_p(D_1, D_2) \le (|\iota_1| + |\iota_2|)^{1/p} \, d_\infty(D_1, D_2)$. -/
theorem diagramWassersteinDist_le_card_rpow_mul_diagramBottleneckDist {p : ℝ} (hp : 1 ≤ p)
    [Fintype ι₁] [Fintype ι₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    diagramWassersteinDist p D₁ D₂ ≤
      (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) ^ p⁻¹ * diagramBottleneckDist D₁ D₂ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨m, hm⟩ := exists_pequiv_diagramBottleneckCost_eq D₁ D₂
  set M := diagramBottleneckDist D₁ D₂; have hM : 0 ≤ M := diagramBottleneckDist_nonneg D₁ D₂
  have hL : (∑ i : ι₁, diagramBottleneckLeftCost D₁ D₂ m i ^ p) ≤ (Fintype.card ι₁ : ℝ) * M ^ p :=
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (diagramBottleneckLeftCost_nonneg _ _ _ i)
      ((diagramBottleneckLeftCost_le_diagramBottleneckCost D₁ D₂ m i).trans_eq hm) hp0.le).trans
      (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hR_sum : (∑ _j : ι₂, M ^ p) = (Fintype.card ι₂ : ℝ) * M ^ p := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hR : (∑ j : ι₂, match m.symm j with
      | none => dist (D₂ j) (diagonalProj (D₂ j)) ^ p | some _ => 0) ≤
      (Fintype.card ι₂ : ℝ) * M ^ p := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq hR_sum
    rcases hj : m.symm j with _ | i
    · have hc := (diagramBottleneckRightCost_le_diagramBottleneckCost D₁ D₂ m j).trans_eq hm
      rw [diagramBottleneckRightCost_of_symm_eq_none _ _ _ hj] at hc
      exact Real.rpow_le_rpow dist_nonneg hc hp0.le
    · exact Real.rpow_nonneg hM p
  have hpow : diagramWassersteinPowSum p D₁ D₂ m ≤
      (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) * M ^ p := by
    rw [diagramWassersteinPowSum_def]; exact (add_le_add hL hR).trans_eq (add_mul _ _ _).symm
  refine (diagramWassersteinDist_le_diagramWassersteinCost p D₁ D₂ m).trans ?_
  calc diagramWassersteinPowSum p D₁ D₂ m ^ p⁻¹
      ≤ ((Fintype.card ι₁ + Fintype.card ι₂ : ℝ) * M ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (diagramWassersteinPowSum_nonneg p D₁ D₂ m) hpow (inv_nonneg.mpr hp0.le)
    _ = (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) ^ p⁻¹ * (M ^ p) ^ p⁻¹ :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hM p)
    _ = (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) ^ p⁻¹ * M := by rw [Real.rpow_rpow_inv hM hp0.ne']

/-- Bottleneck limit of $p$-Wasserstein distances as $p \to \infty$. -/
theorem tendsto_diagramWassersteinDist_atTop [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    Filter.Tendsto (fun p : ℝ ↦ diagramWassersteinDist p D₁ D₂) Filter.atTop
      (nhds (diagramBottleneckDist D₁ D₂)) := by
  by_cases hcard : Fintype.card ι₁ + Fintype.card ι₂ = 0
  · have : IsEmpty ι₁ := Fintype.card_eq_zero_iff.mp (by omega)
    have : IsEmpty ι₂ := Fintype.card_eq_zero_iff.mp (by omega)
    rw [diagramBottleneckDist_of_isEmpty]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with p hp
    exact (diagramWassersteinDist_of_isEmpty (zero_lt_one.trans_le hp).ne' D₁ D₂).symm
  · set C : ℝ := (Fintype.card ι₁ + Fintype.card ι₂ : ℝ)
    have hC : C ≠ 0 := by
      have hpos : (0 : ℝ) < ((Fintype.card ι₁ + Fintype.card ι₂ : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
      rw [Nat.cast_add] at hpos; exact hpos.ne'
    have hpow : Filter.Tendsto (fun p : ℝ ↦ C ^ p⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.rpow tendsto_inv_atTop_zero (.inl hC)
    have hupper : Filter.Tendsto (fun p : ℝ ↦ C ^ p⁻¹ * diagramBottleneckDist D₁ D₂)
        Filter.atTop (nhds (diagramBottleneckDist D₁ D₂)) := by
      simpa [one_mul] using hpow.mul tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with p hp
      exact diagramBottleneckDist_le_diagramWassersteinDist hp D₁ D₂
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with p hp
      exact diagramWassersteinDist_le_card_rpow_mul_diagramBottleneckDist hp D₁ D₂

end BijectionWassersteinAndLimit

/-! ### Positive and negative witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2`: $D_1 = [(0, 4), (0, 2)]$ and $D_2 = [(0, 4), (10, 12)]$ have
$d_\infty(D_1, D_2) = 1$, $W_1(D_1, D_2) = 2$, and $W_{1, \mathrm{bij}}(D_1, D_2) = 10$. -/
theorem fin_two_bottleneck_and_wasserstein_witness :
    let D₁ : Fin 2 → ℝ × ℝ := ![(0, 4), (0, 2)]
    let D₂ : Fin 2 → ℝ × ℝ := ![(0, 4), (10, 12)]
    diagramBottleneckDist D₁ D₂ = 1 ∧
      diagramWassersteinDist 1 D₁ D₂ = 2 ∧
      diagramBijectionWassersteinDist 1 D₁ D₂ = 10 := by
  intro D₁ D₂
  have hD₁0 : D₁ 0 = (0, 4) := rfl; have hD₁1 : D₁ 1 = (0, 2) := rfl
  have hD₂0 : D₂ 0 = (0, 4) := rfl; have hD₂1 : D₂ 1 = (10, 12) := rfl
  have hd00 : dist (D₁ 0) (D₂ 0) = 0 := by rw [hD₁0, hD₂0, dist_self]
  have hd10 : dist (D₁ 1) (D₂ 0) = 2 := by
    rw [hD₁1, hD₂0, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
  have hd01 : dist (D₁ 0) (D₂ 1) = 10 := by
    rw [hD₁0, hD₂1, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
  have hd11 : dist (D₁ 1) (D₂ 1) = 10 := by
    rw [hD₁1, hD₂1, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
  have hdiag1 : dist (D₁ 1) (diagonalProj (D₁ 1)) = 1 := by rw [hD₁1, dist_diagonalProj]; norm_num
  have hdiag2 : dist (D₂ 1) (diagonalProj (D₂ 1)) = 1 := by rw [hD₂1, dist_diagonalProj]; norm_num
  let m₀ : Fin 2 ≃. Fin 2 :=
    { toFun := fun i ↦ if i = 0 then some 0 else none
      invFun := fun j ↦ if j = 0 then some 0 else none
      inv := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp }
  have hbot : diagramBottleneckDist D₁ D₂ = 1 := by
    refine le_antisymm ((diagramBottleneckDist_le_diagramBottleneckCost D₁ D₂ m₀).trans ?_) ?_
    · refine diagramBottleneckCost_le_of_bounds zero_le_one (fun i j hij ↦ ?_)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · fin_cases i <;> fin_cases j <;> simp [m₀] at hij; dsimp; rw [hd00]; norm_num
      · fin_cases i <;> [simp [m₀] at hi; exact hdiag1.le]
      · fin_cases j <;> [simp [m₀, PEquiv.symm] at hj; exact hdiag2.le]
    · rw [le_diagramBottleneckDist_iff]; intro m
      have hL := diagramBottleneckLeftCost_le_diagramBottleneckCost D₁ D₂ m 1
      rcases h1 : m 1 with _ | j
      · rw [diagramBottleneckLeftCost_of_eq_none _ _ _ h1, hdiag1] at hL; exact hL
      · rw [diagramBottleneckLeftCost_of_eq_some _ _ _ h1] at hL
        fin_cases j <;> dsimp at hL <;> [rw [hd10] at hL; rw [hd11] at hL] <;> linarith
  have hw1 : diagramWassersteinDist 1 D₁ D₂ = 2 := by
    apply le_antisymm
    · refine (diagramWassersteinDist_le_diagramWassersteinCost 1 D₁ D₂ m₀).trans ?_
      rw [diagramWassersteinCost_one_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have hm0 : m₀ 0 = some 0 := rfl; have hm1 : m₀ 1 = none := rfl
      have hs0 : m₀.symm 0 = some 0 := rfl; have hs1 : m₀.symm 1 = none := rfl
      rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hm0,
        diagramBottleneckLeftCost_of_eq_none _ _ _ hm1, hs0, hs1, hd00, hdiag1, hdiag2]; norm_num
    · rw [le_diagramWassersteinDist_iff]; intro m
      rw [diagramWassersteinCost_one_eq, Fin.sum_univ_two]
      have h0 := diagramBottleneckLeftCost_nonneg D₁ D₂ m 0
      have h1 : 1 ≤ diagramBottleneckLeftCost D₁ D₂ m 1 := by
        rcases hm1 : m 1 with _ | j
        · rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hm1, hdiag1]
        · rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hm1]
          fin_cases j <;> dsimp <;> [rw [hd10]; rw [hd11]] <;> norm_num
      rcases hsym1 : m.symm 1 with _ | i
      · refine (by norm_num : (2 : ℝ) ≤ 1 + 1).trans
          (add_le_add (le_add_of_nonneg_of_le h0 h1) ?_)
        rw [Fin.sum_univ_two]
        refine le_add_of_nonneg_of_le ?_ (by rw [hsym1, hdiag2])
        cases m.symm 0 <;> [exact dist_nonneg; exact le_rfl]
      · have hbig : 10 ≤ diagramBottleneckLeftCost D₁ D₂ m i := by
          rw [diagramBottleneckLeftCost_of_eq_some _ _ _ ((m.eq_some_iff).mp hsym1)]
          fin_cases i <;> dsimp <;> [rw [hd01]; rw [hd11]]
        have hL2 : 2 ≤ diagramBottleneckLeftCost D₁ D₂ m 0 + diagramBottleneckLeftCost D₁ D₂ m 1 :=
          by fin_cases i <;> dsimp at hbig ⊢ <;> linarith
        exact le_add_of_le_of_nonneg hL2 (Finset.sum_nonneg fun j _ ↦ by
          cases m.symm j <;> [exact dist_nonneg; exact le_rfl])
  have hbij : diagramBijectionWassersteinDist 1 D₁ D₂ = 10 := by
    apply le_antisymm
    · refine (diagramBijectionWassersteinDist_le_diagramBijectionWassersteinCost 1 D₁ D₂
        (Equiv.refl (Fin 2))).trans ?_
      rw [diagramBijectionWassersteinCost_one_eq, Fin.sum_univ_two]
      change dist (D₁ 0) (D₂ 0) + dist (D₁ 1) (D₂ 1) ≤ 10; rw [hd00, hd11]; norm_num
    · obtain ⟨σ, hσ⟩ := exists_perm_diagramBijectionWassersteinCost_eq 1 D₁ D₂
      rw [← hσ, diagramBijectionWassersteinCost_one_eq, Fin.sum_univ_two]
      have h0 : 0 ≤ dist (D₁ 0) (D₂ (σ 0)) := dist_nonneg
      have h1 : 0 ≤ dist (D₁ 1) (D₂ (σ 1)) := dist_nonneg
      have hi : σ (σ.symm 1) = 1 := σ.apply_symm_apply 1
      generalize σ.symm 1 = i at hi
      fin_cases i <;> dsimp at hi
      · have hge : dist (D₁ 0) (D₂ (σ 0)) = 10 := by rw [hi, hd01]
        linarith
      · have hge : dist (D₁ 1) (D₂ (σ 1)) = 10 := by rw [hi, hd11]
        linarith
  exact ⟨hbot, hw1, hbij⟩

/-- Negative witness on `Fin 2`: `diagramBottleneckDist` does not vanish on distinct off-diagonal
diagrams, and the $p$-Wasserstein triangle inequality fails at $p = 1/2$ on `Fin 2`. -/
theorem fin_two_negative_witnesses :
    let D₁ : Fin 2 → ℝ × ℝ := ![(0, 4), (0, 2)]
    let D₂ : Fin 2 → ℝ × ℝ := ![(0, 4), (10, 12)]
    let A : Fin 2 → ℝ × ℝ := ![(0, 100), (0, 100)]
    let B : Fin 2 → ℝ × ℝ := ![(1, 100), (0, 100)]
    let C : Fin 2 → ℝ × ℝ := ![(1, 100), (1, 100)]
    diagramBottleneckDist D₁ D₂ ≠ 0 ∧
      diagramWassersteinDist (1 / 2) A B + diagramWassersteinDist (1 / 2) B C <
        diagramWassersteinDist (1 / 2) A C := by
  intro D₁ D₂ A B C
  have hne : diagramBottleneckDist D₁ D₂ ≠ 0 := by
    rw [fin_two_bottleneck_and_wasserstein_witness.1]; norm_num
  have hle_one (X Y : Fin 2 → ℝ × ℝ)
      (hsum : dist (X 0) (Y 0) ^ (1 / 2 : ℝ) + dist (X 1) (Y 1) ^ (1 / 2 : ℝ) ≤ 1) :
      diagramWassersteinDist (1 / 2) X Y ≤ 1 := by
    refine (diagramWassersteinDist_le_diagramWassersteinCost (1 / 2) X Y (PEquiv.refl _)).trans ?_
    have hpow : diagramWassersteinPowSum (1 / 2) X Y (PEquiv.refl _) =
        dist (X 0) (Y 0) ^ (1 / 2 : ℝ) + dist (X 1) (Y 1) ^ (1 / 2 : ℝ) := by
      rw [diagramWassersteinPowSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
      have hm0 : (PEquiv.refl (Fin 2)) 0 = some 0 := rfl
      have hm1 : (PEquiv.refl (Fin 2)) 1 = some 1 := rfl
      rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hm0,
        diagramBottleneckLeftCost_of_eq_some _ _ _ hm1]
      simp [PEquiv.symm_refl]
    rw [diagramWassersteinCost_def, hpow]
    exact Real.rpow_le_one (add_nonneg (Real.rpow_nonneg dist_nonneg _)
      (Real.rpow_nonneg dist_nonneg _)) hsum (by norm_num)
  have hA0 : A 0 = (0, 100) := rfl; have hA1 : A 1 = (0, 100) := rfl
  have hB0 : B 0 = (1, 100) := rfl; have hB1 : B 1 = (0, 100) := rfl
  have hC0 : C 0 = (1, 100) := rfl; have hC1 : C 1 = (1, 100) := rfl
  have hAB : diagramWassersteinDist (1 / 2) A B ≤ 1 := by
    have h0 : dist (A 0) (B 0) = 1 := by
      rw [hA0, hB0, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
    have h1 : dist (A 1) (B 1) = 0 := by rw [hA1, hB1, dist_self]
    exact hle_one A B (by rw [h0, h1]; norm_num)
  have hBC : diagramWassersteinDist (1 / 2) B C ≤ 1 := by
    have h0 : dist (B 0) (C 0) = 0 := by rw [hB0, hC0, dist_self]
    have h1 : dist (B 1) (C 1) = 1 := by
      rw [hB1, hC1, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
    exact hle_one B C (by rw [h0, h1]; norm_num)
  have hAC : (4 : ℝ) ≤ diagramWassersteinDist (1 / 2) A C := by
    rw [le_diagramWassersteinDist_iff]; intro m
    have hterm (i : Fin 2) : (1 : ℝ) ≤ diagramBottleneckLeftCost A C m i ^ (1 / 2 : ℝ) := by
      rcases hm : m i with _ | j
      · rw [diagramBottleneckLeftCost_of_eq_none _ _ _ hm, dist_diagonalProj]
        have ha : |(A i).2 - (A i).1| / 2 = 50 := by
          fin_cases i <;> dsimp <;> [rw [hA0]; rw [hA1]] <;> norm_num
        rw [ha]; calc (1 : ℝ) = (1 : ℝ) ^ (1 / 2 : ℝ) := (Real.one_rpow _).symm
          _ ≤ (50 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow zero_le_one (by norm_num) (by norm_num)
      · rw [diagramBottleneckLeftCost_of_eq_some _ _ _ hm]
        have hp1 : dist (A i) (C j) = 1 := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          fin_cases i <;> fin_cases j <;> dsimp <;> simp [hA0, hA1, hC0, hC1]
        rw [hp1, Real.one_rpow]
    have hpow : (2 : ℝ) ≤ diagramWassersteinPowSum (1 / 2) A C m := by
      rw [diagramWassersteinPowSum_def, Fin.sum_univ_two]
      exact le_add_of_le_of_nonneg (by linarith [hterm 0, hterm 1]) (Finset.sum_nonneg fun j _ ↦ by
        cases m.symm j <;> [exact Real.rpow_nonneg dist_nonneg _; exact le_rfl])
    rw [diagramWassersteinCost_def, show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num]
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ diagramWassersteinPowSum (1 / 2) A C m ^ (2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hpow (by norm_num)
  exact ⟨hne, by linarith⟩

end Witnesses

end AlgebraicTopology
