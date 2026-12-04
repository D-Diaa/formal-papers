module

public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti
public import PaperLib.AlgebraicTopology.PersistentHomology.ExtendedBarcode
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Analysis.MeanInequalities

/-!
# Extended Diagram Distances and $q$-Tame Persistence Modules

This module defines the extended bottleneck distance `AlgebraicTopology.extendedBottleneckDist`
and the extended $p$-Wasserstein distance `AlgebraicTopology.extendedWassersteinDist` (valued in
`ℝ≥0∞`) on `AlgebraicTopology.ExtendedPersistenceDiagram`, establishes their extended metric laws
and exact restriction to finite planar persistence diagrams, and introduces the class
`CategoryTheory.IsQTamePersistenceModule` of $q$-tame one-parameter persistence modules.

## Main declarations

- `AlgebraicTopology.extendedBottleneckDist`, `AlgebraicTopology.extendedWassersteinDist`:
  extended bottleneck and $p$-Wasserstein distances valued in `ℝ≥0∞`, proved to satisfy
  reflexivity, symmetry, the triangle inequality (`1 ≤ p` for Wasserstein), identity of
  indiscernibles, and compatibility with `ofPersistenceDiagram`.
- `CategoryTheory.IsQTamePersistenceModule`: one-parameter persistence modules `M : ℝ ⥤
  ModuleCat.{v} K` whose strict transition images `persistentSubmodule M hst.le` (`s < t`) are
  finite-dimensional, with isomorphism invariance, closure under binary and finite biproducts,
  inclusion of pointwise finite-dimensional modules, and a negative infinite-rank witness.

## Formalization notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory

universe v u

namespace AlgebraicTopology

open PaperLib.AlgebraicTopology

/-! ### Extended bottleneck distance -/

private noncomputable def essentialBottleneckPermCost {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : ℝ :=
  ((Finset.univ.sup fun i : Fin m ↦ ‖ess₁ i - ess₂ (σ i)‖₊ : ℝ≥0) : ℝ)

private lemma essentialBottleneckPermCost_nonneg {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    0 ≤ essentialBottleneckPermCost ess₁ ess₂ σ := NNReal.coe_nonneg _

private lemma norm_sub_le_essentialBottleneckPermCost {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    ‖ess₁ i - ess₂ (σ i)‖ ≤ essentialBottleneckPermCost ess₁ ess₂ σ := by
  rw [essentialBottleneckPermCost, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun j : Fin m ↦ ‖ess₁ j - ess₂ (σ j)‖₊) (Finset.mem_univ i)

private lemma essentialBottleneckPermCost_le {m : ℕ}
    {ess₁ ess₂ : Fin m → ℝ} {σ : Equiv.Perm (Fin m)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i : Fin m, ‖ess₁ i - ess₂ (σ i)‖ ≤ δ) :
    essentialBottleneckPermCost ess₁ ess₂ σ ≤ δ := by
  rw [essentialBottleneckPermCost, ← NNReal.coe_mk δ hδ, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact fun i _ ↦ NNReal.coe_le_coe.mp (by simpa [coe_nnNorm] using h i)

private noncomputable def essentialBottleneckMatchDist {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (essentialBottleneckPermCost ess₁ ess₂)

private lemma essentialBottleneckMatchDist_nonneg {m : ℕ} (ess₁ ess₂ : Fin m → ℝ) :
    0 ≤ essentialBottleneckMatchDist ess₁ ess₂ :=
  (Finset.le_inf'_iff _ _).mpr fun σ _ ↦ essentialBottleneckPermCost_nonneg ess₁ ess₂ σ

private lemma exists_perm_essentialBottleneckPermCost_eq {m : ℕ} (ess₁ ess₂ : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m),
      essentialBottleneckPermCost ess₁ ess₂ σ = essentialBottleneckMatchDist ess₁ ess₂ := by
  obtain ⟨σ, -, hσ⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (essentialBottleneckPermCost ess₁ ess₂)
  exact ⟨σ, hσ.symm⟩

private lemma essentialBottleneckMatchDist_le_perm {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    essentialBottleneckMatchDist ess₁ ess₂ ≤ essentialBottleneckPermCost ess₁ ess₂ σ :=
  Finset.inf'_le (essentialBottleneckPermCost ess₁ ess₂) (Finset.mem_univ σ)

/-- Extended bottleneck distance $d_B(D_1, D_2) \in \mathbb{R}_{\ge 0}^\infty$: returns `⊤` if
`D₁.essentialCard ≠ D₂.essentialCard`, and otherwise takes the maximum of the planar bottleneck
distance on finite bars and the optimal bijection $L^\infty$ matching cost on essential birth
times. -/
noncomputable def extendedBottleneckDist
    (D₁ D₂ : ExtendedPersistenceDiagram) : ℝ≥0∞ :=
  if h : D₁.essentialCard = D₂.essentialCard then
    ENNReal.ofReal (max
      (bottleneckDist D₁.toPersistenceDiagram D₂.toPersistenceDiagram)
      (essentialBottleneckMatchDist D₁.toEssentialFamily
        (fun i ↦ D₂.toEssentialFamily (finCongr h i))))
  else ⊤

theorem extendedBottleneckDist_def (D₁ D₂ : ExtendedPersistenceDiagram) :
    extendedBottleneckDist D₁ D₂ =
      if h : D₁.essentialCard = D₂.essentialCard then
        ENNReal.ofReal (max
          (bottleneckDist D₁.toPersistenceDiagram D₂.toPersistenceDiagram)
          (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin D₁.essentialCard) ↦
            ((Finset.univ.sup fun i : Fin D₁.essentialCard ↦
              ‖D₁.toEssentialFamily i -
                D₂.toEssentialFamily (finCongr h (σ i))‖₊ : ℝ≥0) : ℝ)))
      else ⊤ := by rfl

theorem extendedBottleneckDist_of_essentialCard_ne
    {D₁ D₂ : ExtendedPersistenceDiagram} (h : D₁.essentialCard ≠ D₂.essentialCard) :
    extendedBottleneckDist D₁ D₂ = ⊤ := by
  rw [extendedBottleneckDist]; split_ifs with h'; exacts [absurd h' h, rfl]

/-- `extendedBottleneckDist D₁ D₂ ≤ ENNReal.ofReal δ` (`0 ≤ δ`) if and only if `D₁` and `D₂` have
the same essential cardinality, planar `bottleneckDist ≤ δ`, and an essential-birth bijection
within `δ`. -/
theorem extendedBottleneckDist_le_ofReal_iff {D₁ D₂ : ExtendedPersistenceDiagram}
    {δ : ℝ} (hδ : 0 ≤ δ) :
    extendedBottleneckDist D₁ D₂ ≤ ENNReal.ofReal δ ↔
      ∃ h : D₁.essentialCard = D₂.essentialCard,
        bottleneckDist D₁.toPersistenceDiagram D₂.toPersistenceDiagram ≤ δ ∧
        ∃ σ : Equiv.Perm (Fin D₁.essentialCard),
          ∀ i : Fin D₁.essentialCard,
            ‖D₁.toEssentialFamily i - D₂.toEssentialFamily (finCongr h (σ i))‖ ≤ δ := by
  constructor
  · intro hle
    by_cases h : D₁.essentialCard = D₂.essentialCard
    · rw [extendedBottleneckDist] at hle; split_ifs at hle
      rw [ENNReal.ofReal_le_ofReal_iff hδ, max_le_iff] at hle
      obtain ⟨σ, hσ⟩ := exists_perm_essentialBottleneckPermCost_eq D₁.toEssentialFamily
        (fun i ↦ D₂.toEssentialFamily (finCongr h i))
      refine ⟨h, hle.1, σ, fun i ↦ ?_⟩
      exact (norm_sub_le_essentialBottleneckPermCost _ _ σ i).trans (hσ.trans_le hle.2)
    · rw [extendedBottleneckDist_of_essentialCard_ne h, top_le_iff] at hle
      exact absurd hle ENNReal.ofReal_ne_top
  · rintro ⟨h, hb, σ, hσ⟩
    rw [extendedBottleneckDist]; split_ifs
    refine ENNReal.ofReal_le_ofReal (max_le hb ?_)
    exact (essentialBottleneckMatchDist_le_perm _ _ σ).trans
      (essentialBottleneckPermCost_le hδ hσ)

/-- `extendedBottleneckDist D₁ D₂ = ⊤` if and only if `D₁` and `D₂` have different numbers of
essential bars. -/
@[simp, grind =]
theorem extendedBottleneckDist_eq_top_iff_essentialCard_ne
    {D₁ D₂ : ExtendedPersistenceDiagram} :
    extendedBottleneckDist D₁ D₂ = ⊤ ↔ D₁.essentialCard ≠ D₂.essentialCard := by
  rw [extendedBottleneckDist]; split_ifs with h <;> simp [h]

/-- On finite persistence diagrams embedded via `ofPersistenceDiagram`, `extendedBottleneckDist`
agrees with `ENNReal.ofReal (bottleneckDist D₁ D₂)`. -/
@[simp, grind =]
theorem extendedBottleneckDist_ofPersistenceDiagram (D₁ D₂ : PersistenceDiagram) :
    extendedBottleneckDist (ExtendedPersistenceDiagram.ofPersistenceDiagram D₁)
      (ExtendedPersistenceDiagram.ofPersistenceDiagram D₂) =
      ENNReal.ofReal (bottleneckDist D₁ D₂) := by
  have hcard : (ExtendedPersistenceDiagram.ofPersistenceDiagram D₁).essentialCard =
      (ExtendedPersistenceDiagram.ofPersistenceDiagram D₂).essentialCard := by simp
  rw [extendedBottleneckDist]; split_ifs
  rw [ExtendedPersistenceDiagram.toPersistenceDiagram_ofPersistenceDiagram,
    ExtendedPersistenceDiagram.toPersistenceDiagram_ofPersistenceDiagram]
  have hess : essentialBottleneckMatchDist
      (ExtendedPersistenceDiagram.ofPersistenceDiagram D₁).toEssentialFamily
      (fun i ↦ (ExtendedPersistenceDiagram.ofPersistenceDiagram D₂).toEssentialFamily
        (finCongr hcard i)) = 0 :=
    le_antisymm ((essentialBottleneckMatchDist_le_perm _ _ (Equiv.refl _)).trans
      (essentialBottleneckPermCost_le le_rfl fun i ↦ absurd i.isLt (by simp)))
      (essentialBottleneckMatchDist_nonneg _ _)
  rw [hess, max_eq_left (bottleneckDist_nonneg D₁ D₂)]

/-- Reflexivity of `extendedBottleneckDist`. -/
@[simp, grind =]
theorem extendedBottleneckDist_self (D : ExtendedPersistenceDiagram) :
    extendedBottleneckDist D D = 0 := by
  rw [extendedBottleneckDist]; split_ifs with h
  · rw [bottleneckDist_self]
    have hess : essentialBottleneckMatchDist D.toEssentialFamily
        (fun i ↦ D.toEssentialFamily (finCongr h i)) = 0 :=
      le_antisymm ((essentialBottleneckMatchDist_le_perm _ _ (Equiv.refl _)).trans
        (essentialBottleneckPermCost_le le_rfl fun i ↦ by simp))
        (essentialBottleneckMatchDist_nonneg _ _)
    rw [hess, max_self, ENNReal.ofReal_zero]
  · exact absurd rfl h

private lemma essentialBottleneckMatchDist_symm {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (f₁ : Fin m₁ → ℝ) (f₂ : Fin m₂ → ℝ) :
    essentialBottleneckMatchDist f₁ (fun i ↦ f₂ (finCongr h i)) =
      essentialBottleneckMatchDist f₂ (fun i ↦ f₁ (finCongr h.symm i)) := by
  subst h
  change essentialBottleneckMatchDist f₁ f₂ = essentialBottleneckMatchDist f₂ f₁
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_perm_essentialBottleneckPermCost_eq f₂ f₁
    rw [← hσ]
    refine (essentialBottleneckMatchDist_le_perm f₁ f₂ σ.symm).trans
      (essentialBottleneckPermCost_le (essentialBottleneckPermCost_nonneg f₂ f₁ σ) fun i ↦ ?_)
    simpa [norm_sub_rev] using norm_sub_le_essentialBottleneckPermCost f₂ f₁ σ (σ.symm i)
  · obtain ⟨σ, hσ⟩ := exists_perm_essentialBottleneckPermCost_eq f₁ f₂
    rw [← hσ]
    refine (essentialBottleneckMatchDist_le_perm f₂ f₁ σ.symm).trans
      (essentialBottleneckPermCost_le (essentialBottleneckPermCost_nonneg f₁ f₂ σ) fun i ↦ ?_)
    simpa [norm_sub_rev] using norm_sub_le_essentialBottleneckPermCost f₁ f₂ σ (σ.symm i)

/-- Symmetry of `extendedBottleneckDist`. -/
theorem extendedBottleneckDist_comm (D₁ D₂ : ExtendedPersistenceDiagram) :
    extendedBottleneckDist D₁ D₂ = extendedBottleneckDist D₂ D₁ := by
  by_cases h : D₁.essentialCard = D₂.essentialCard
  · have h' : D₂.essentialCard = D₁.essentialCard := h.symm
    rw [extendedBottleneckDist, extendedBottleneckDist]; split_ifs
    rw [bottleneckDist_comm, essentialBottleneckMatchDist_symm h]
  · rw [extendedBottleneckDist_of_essentialCard_ne h,
      extendedBottleneckDist_of_essentialCard_ne (Ne.symm h)]

private lemma essentialBottleneckMatchDist_triangle {m₁ m₂ m₃ : ℕ}
    (h₁₂ : m₁ = m₂) (h₂₃ : m₂ = m₃)
    (f₁ : Fin m₁ → ℝ) (f₂ : Fin m₂ → ℝ) (f₃ : Fin m₃ → ℝ) :
    essentialBottleneckMatchDist f₁ (fun i ↦ f₃ (finCongr (h₁₂.trans h₂₃) i)) ≤
      essentialBottleneckMatchDist f₁ (fun i ↦ f₂ (finCongr h₁₂ i)) +
        essentialBottleneckMatchDist f₂ (fun i ↦ f₃ (finCongr h₂₃ i)) := by
  subst h₁₂; subst h₂₃
  change essentialBottleneckMatchDist f₁ f₃ ≤
    essentialBottleneckMatchDist f₁ f₂ + essentialBottleneckMatchDist f₂ f₃
  obtain ⟨σ₁₂, hσ₁₂⟩ := exists_perm_essentialBottleneckPermCost_eq f₁ f₂
  obtain ⟨σ₂₃, hσ₂₃⟩ := exists_perm_essentialBottleneckPermCost_eq f₂ f₃
  rw [← hσ₁₂, ← hσ₂₃]
  refine (essentialBottleneckMatchDist_le_perm f₁ f₃ (σ₁₂.trans σ₂₃)).trans
    (essentialBottleneckPermCost_le
      (add_nonneg (essentialBottleneckPermCost_nonneg f₁ f₂ σ₁₂)
        (essentialBottleneckPermCost_nonneg f₂ f₃ σ₂₃)) fun i ↦ ?_)
  have htri : ‖f₁ i - f₃ (σ₂₃ (σ₁₂ i))‖ ≤
      ‖f₁ i - f₂ (σ₁₂ i)‖ + ‖f₂ (σ₁₂ i) - f₃ (σ₂₃ (σ₁₂ i))‖ := by
    simpa [sub_add_sub_cancel] using
      norm_add_le (f₁ i - f₂ (σ₁₂ i)) (f₂ (σ₁₂ i) - f₃ (σ₂₃ (σ₁₂ i)))
  exact htri.trans (add_le_add (norm_sub_le_essentialBottleneckPermCost f₁ f₂ σ₁₂ i)
    (norm_sub_le_essentialBottleneckPermCost f₂ f₃ σ₂₃ (σ₁₂ i)))

/-- Triangle inequality for `extendedBottleneckDist`. -/
theorem extendedBottleneckDist_triangle
    (D₁ D₂ D₃ : ExtendedPersistenceDiagram) :
    extendedBottleneckDist D₁ D₃ ≤
      extendedBottleneckDist D₁ D₂ + extendedBottleneckDist D₂ D₃ := by
  by_cases h₁₂ : D₁.essentialCard = D₂.essentialCard
  · by_cases h₂₃ : D₂.essentialCard = D₃.essentialCard
    · have h₁₃ : D₁.essentialCard = D₃.essentialCard := h₁₂.trans h₂₃
      rw [extendedBottleneckDist, extendedBottleneckDist, extendedBottleneckDist]; split_ifs
      have hm₁₂ : 0 ≤ max (bottleneckDist D₁.toPersistenceDiagram D₂.toPersistenceDiagram)
          (essentialBottleneckMatchDist D₁.toEssentialFamily
            fun i ↦ D₂.toEssentialFamily (finCongr h₁₂ i)) :=
        le_max_of_le_left (bottleneckDist_nonneg _ _)
      have hm₂₃ : 0 ≤ max (bottleneckDist D₂.toPersistenceDiagram D₃.toPersistenceDiagram)
          (essentialBottleneckMatchDist D₂.toEssentialFamily
            fun i ↦ D₃.toEssentialFamily (finCongr h₂₃ i)) :=
        le_max_of_le_left (bottleneckDist_nonneg _ _)
      rw [← ENNReal.ofReal_add hm₁₂ hm₂₃]
      refine ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
      · exact (bottleneckDist_triangle _ _ _).trans
          (add_le_add (le_max_left _ _) (le_max_left _ _))
      · exact (essentialBottleneckMatchDist_triangle h₁₂ h₂₃ _ _ _).trans
          (add_le_add (le_max_right _ _) (le_max_right _ _))
    · rw [extendedBottleneckDist_of_essentialCard_ne h₂₃, add_top]; exact le_top
  · rw [extendedBottleneckDist_of_essentialCard_ne h₁₂, top_add]; exact le_top

/-- Identity of indiscernibles for `extendedBottleneckDist`. -/
@[simp, grind =]
theorem extendedBottleneckDist_eq_zero_iff {D₁ D₂ : ExtendedPersistenceDiagram} :
    extendedBottleneckDist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ extendedBottleneckDist_self D₁⟩
  have hcard : D₁.essentialCard = D₂.essentialCard := by
    by_contra hne; exact ENNReal.top_ne_zero (extendedBottleneckDist_of_essentialCard_ne hne ▸ h0)
  rw [extendedBottleneckDist] at h0; split_ifs at h0; rw [ENNReal.ofReal_eq_zero] at h0
  have hb0 : bottleneckDist D₁.toPersistenceDiagram D₂.toPersistenceDiagram = 0 :=
    le_antisymm ((le_max_left _ _).trans h0) (bottleneckDist_nonneg _ _)
  have he0 : essentialBottleneckMatchDist D₁.toEssentialFamily
      (fun i ↦ D₂.toEssentialFamily (finCongr hcard i)) = 0 :=
    le_antisymm ((le_max_right _ _).trans h0) (essentialBottleneckMatchDist_nonneg _ _)
  obtain ⟨σ, hσ⟩ := exists_perm_essentialBottleneckPermCost_eq D₁.toEssentialFamily
    (fun i ↦ D₂.toEssentialFamily (finCongr hcard i))
  rw [he0] at hσ
  have hpt : D₁.toEssentialFamily = D₂.toEssentialFamily ∘ (σ.trans (finCongr hcard)) := by
    funext i
    have hle := (norm_sub_le_essentialBottleneckPermCost D₁.toEssentialFamily
      (fun j ↦ D₂.toEssentialFamily (finCongr hcard j)) σ i).trans_eq hσ
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hess : D₁.essentialBirths = D₂.essentialBirths := by
    rw [← D₁.multiset_map_toEssentialFamily, ← D₂.multiset_map_toEssentialFamily,
      hpt, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  exact ExtendedPersistenceDiagram.ext_iff_toPersistenceDiagram_and_essentialBirths.mpr
    ⟨bottleneckDist_eq_zero_iff.mp hb0, hess⟩

/-! ### Extended $p$-Wasserstein distance -/

private noncomputable def essentialWassersteinPermCost (p : ℝ) {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) : ℝ :=
  (∑ i : Fin m, ‖ess₁ i - ess₂ (σ i)‖ ^ p) ^ (1 / p)

private lemma essentialWassersteinPermCost_nonneg (p : ℝ) {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    0 ≤ essentialWassersteinPermCost p ess₁ ess₂ σ :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (1 / p)

private lemma essentialWassersteinPermCost_rpow {p : ℝ} (hp : 0 < p) {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    essentialWassersteinPermCost p ess₁ ess₂ σ ^ p =
      ∑ i : Fin m, ‖ess₁ i - ess₂ (σ i)‖ ^ p := by
  rw [essentialWassersteinPermCost, one_div]
  exact Real.rpow_inv_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hp.ne'

private noncomputable def essentialWassersteinMatchDist (p : ℝ) {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (essentialWassersteinPermCost p ess₁ ess₂)

private lemma essentialWassersteinMatchDist_nonneg (p : ℝ) {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) :
    0 ≤ essentialWassersteinMatchDist p ess₁ ess₂ :=
  (Finset.le_inf'_iff _ _).mpr fun σ _ ↦ essentialWassersteinPermCost_nonneg p ess₁ ess₂ σ

private lemma exists_perm_essentialWassersteinPermCost_eq (p : ℝ) {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m),
      essentialWassersteinPermCost p ess₁ ess₂ σ =
        essentialWassersteinMatchDist p ess₁ ess₂ := by
  obtain ⟨σ, -, hσ⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (essentialWassersteinPermCost p ess₁ ess₂)
  exact ⟨σ, hσ.symm⟩

private lemma essentialWassersteinMatchDist_le_perm (p : ℝ) {m : ℕ}
    (ess₁ ess₂ : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    essentialWassersteinMatchDist p ess₁ ess₂ ≤
      essentialWassersteinPermCost p ess₁ ess₂ σ :=
  Finset.inf'_le (essentialWassersteinPermCost p ess₁ ess₂) (Finset.mem_univ σ)

/-- Extended $p$-Wasserstein distance $W_p(D_1, D_2) \in \mathbb{R}_{\ge 0}^\infty$: returns `⊤`
if `D₁.essentialCard ≠ D₂.essentialCard`, and otherwise combines the planar $p$-Wasserstein
distance $w$ on finite bars with the optimal bijection $\ell^p$ distance $e$ on essential birth
times via `(w ^ p + e ^ p) ^ (1 / p)`. -/
noncomputable def extendedWassersteinDist (p : ℝ)
    (D₁ D₂ : ExtendedPersistenceDiagram) : ℝ≥0∞ :=
  if h : D₁.essentialCard = D₂.essentialCard then
    ENNReal.ofReal
      (((wassersteinDist p D₁.toPersistenceDiagram D₂.toPersistenceDiagram) ^ p +
        (essentialWassersteinMatchDist p D₁.toEssentialFamily
          (fun i ↦ D₂.toEssentialFamily (finCongr h i))) ^ p) ^ (1 / p))
  else ⊤

theorem extendedWassersteinDist_def (p : ℝ) (D₁ D₂ : ExtendedPersistenceDiagram) :
    extendedWassersteinDist p D₁ D₂ =
      if h : D₁.essentialCard = D₂.essentialCard then
        ENNReal.ofReal
          (((wassersteinDist p D₁.toPersistenceDiagram D₂.toPersistenceDiagram) ^ p +
            (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin D₁.essentialCard) ↦
              (∑ i : Fin D₁.essentialCard,
                ‖D₁.toEssentialFamily i -
                  D₂.toEssentialFamily (finCongr h (σ i))‖ ^ p) ^ (1 / p)) ^ p) ^ (1 / p))
      else ⊤ := by rfl

theorem extendedWassersteinDist_of_essentialCard_ne (p : ℝ)
    {D₁ D₂ : ExtendedPersistenceDiagram} (h : D₁.essentialCard ≠ D₂.essentialCard) :
    extendedWassersteinDist p D₁ D₂ = ⊤ := by
  rw [extendedWassersteinDist]; split_ifs with h'; exacts [absurd h' h, rfl]

/-- `extendedWassersteinDist p D₁ D₂ = ⊤` if and only if `D₁` and `D₂` have different numbers
of essential bars. -/
@[simp, grind =]
theorem extendedWassersteinDist_eq_top_iff_essentialCard_ne (p : ℝ)
    {D₁ D₂ : ExtendedPersistenceDiagram} :
    extendedWassersteinDist p D₁ D₂ = ⊤ ↔ D₁.essentialCard ≠ D₂.essentialCard := by
  rw [extendedWassersteinDist]; split_ifs with h <;> simp [h]

/-- On finite persistence diagrams embedded via `ofPersistenceDiagram`,
`extendedWassersteinDist p` agrees with `ENNReal.ofReal (wassersteinDist p D₁ D₂)` for `0 < p`. -/
@[simp, grind =]
theorem extendedWassersteinDist_ofPersistenceDiagram {p : ℝ} (hp : 0 < p)
    (D₁ D₂ : PersistenceDiagram) :
    extendedWassersteinDist p (ExtendedPersistenceDiagram.ofPersistenceDiagram D₁)
      (ExtendedPersistenceDiagram.ofPersistenceDiagram D₂) =
      ENNReal.ofReal (wassersteinDist p D₁ D₂) := by
  have hcard : (ExtendedPersistenceDiagram.ofPersistenceDiagram D₁).essentialCard =
      (ExtendedPersistenceDiagram.ofPersistenceDiagram D₂).essentialCard := by simp
  rw [extendedWassersteinDist]; split_ifs
  rw [ExtendedPersistenceDiagram.toPersistenceDiagram_ofPersistenceDiagram,
    ExtendedPersistenceDiagram.toPersistenceDiagram_ofPersistenceDiagram]
  have hess : essentialWassersteinMatchDist p
      (ExtendedPersistenceDiagram.ofPersistenceDiagram D₁).toEssentialFamily
      (fun i ↦ (ExtendedPersistenceDiagram.ofPersistenceDiagram D₂).toEssentialFamily
        (finCongr hcard i)) = 0 := by
    refine le_antisymm
      ((essentialWassersteinMatchDist_le_perm p _ _ (Equiv.refl _)).trans ?_)
      (essentialWassersteinMatchDist_nonneg p _ _)
    rw [essentialWassersteinPermCost]
    have hsum : (∑ i : Fin (ExtendedPersistenceDiagram.ofPersistenceDiagram D₁).essentialCard,
        ‖(ExtendedPersistenceDiagram.ofPersistenceDiagram D₁).toEssentialFamily i -
          (ExtendedPersistenceDiagram.ofPersistenceDiagram D₂).toEssentialFamily
            (finCongr hcard ((Equiv.refl _) i))‖ ^ p) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by simp)
    rw [hsum, Real.zero_rpow (one_div_ne_zero hp.ne')]
  rw [hess, Real.zero_rpow hp.ne', add_zero, one_div,
    Real.rpow_rpow_inv (wassersteinDist_nonneg p D₁ D₂) hp.ne']

/-- Reflexivity of `extendedWassersteinDist p` for `0 < p`. -/
@[simp, grind =]
theorem extendedWassersteinDist_self {p : ℝ} (hp : 0 < p)
    (D : ExtendedPersistenceDiagram) :
    extendedWassersteinDist p D D = 0 := by
  rw [extendedWassersteinDist]; split_ifs with h
  · rw [wassersteinDist_self hp]
    have hess : essentialWassersteinMatchDist p D.toEssentialFamily
        (fun i ↦ D.toEssentialFamily (finCongr h i)) = 0 := by
      refine le_antisymm
        ((essentialWassersteinMatchDist_le_perm p _ _ (Equiv.refl _)).trans ?_)
        (essentialWassersteinMatchDist_nonneg p _ _)
      rw [essentialWassersteinPermCost]
      have hsum : (∑ i : Fin D.essentialCard,
          ‖D.toEssentialFamily i -
            D.toEssentialFamily (finCongr h ((Equiv.refl _) i))‖ ^ p) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [Real.zero_rpow hp.ne']
      rw [hsum, Real.zero_rpow (one_div_ne_zero hp.ne')]
    rw [hess, Real.zero_rpow hp.ne', add_zero, Real.zero_rpow (one_div_ne_zero hp.ne'),
      ENNReal.ofReal_zero]
  · exact absurd rfl h

private lemma essentialWassersteinMatchDist_symm (p : ℝ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (f₁ : Fin m₁ → ℝ) (f₂ : Fin m₂ → ℝ) :
    essentialWassersteinMatchDist p f₁ (fun i ↦ f₂ (finCongr h i)) =
      essentialWassersteinMatchDist p f₂ (fun i ↦ f₁ (finCongr h.symm i)) := by
  subst h
  change essentialWassersteinMatchDist p f₁ f₂ = essentialWassersteinMatchDist p f₂ f₁
  have hcost : ∀ σ : Equiv.Perm (Fin m₁),
      essentialWassersteinPermCost p f₁ f₂ σ.symm =
        essentialWassersteinPermCost p f₂ f₁ σ := fun σ ↦ by
    rw [essentialWassersteinPermCost, essentialWassersteinPermCost]; congr 1
    exact Fintype.sum_equiv σ.symm _ _ fun i ↦ by simp [norm_sub_rev]
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_perm_essentialWassersteinPermCost_eq p f₂ f₁
    rw [← hσ, ← hcost σ]; exact essentialWassersteinMatchDist_le_perm p f₁ f₂ σ.symm
  · obtain ⟨σ, hσ⟩ := exists_perm_essentialWassersteinPermCost_eq p f₁ f₂
    have hsymm := hcost σ.symm; rw [Equiv.symm_symm] at hsymm
    rw [← hσ, hsymm]; exact essentialWassersteinMatchDist_le_perm p f₂ f₁ σ.symm

/-- Symmetry of `extendedWassersteinDist p`. -/
theorem extendedWassersteinDist_comm (p : ℝ) (D₁ D₂ : ExtendedPersistenceDiagram) :
    extendedWassersteinDist p D₁ D₂ = extendedWassersteinDist p D₂ D₁ := by
  by_cases h : D₁.essentialCard = D₂.essentialCard
  · have h' : D₂.essentialCard = D₁.essentialCard := h.symm
    rw [extendedWassersteinDist, extendedWassersteinDist]; split_ifs
    rw [wassersteinDist_comm, essentialWassersteinMatchDist_symm p h]
  · rw [extendedWassersteinDist_of_essentialCard_ne p h,
      extendedWassersteinDist_of_essentialCard_ne p (Ne.symm h)]

/-- Identity of indiscernibles for `extendedWassersteinDist p` when `0 < p`. -/
@[simp, grind =]
theorem extendedWassersteinDist_eq_zero_iff {p : ℝ} (hp : 0 < p)
    {D₁ D₂ : ExtendedPersistenceDiagram} :
    extendedWassersteinDist p D₁ D₂ = 0 ↔ D₁ = D₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ extendedWassersteinDist_self hp D₁⟩
  have hcard : D₁.essentialCard = D₂.essentialCard := by
    by_contra hne
    exact ENNReal.top_ne_zero (extendedWassersteinDist_of_essentialCard_ne p hne ▸ h0)
  rw [extendedWassersteinDist] at h0; split_ifs at h0; rw [ENNReal.ofReal_eq_zero] at h0
  set w := wassersteinDist p D₁.toPersistenceDiagram D₂.toPersistenceDiagram
  set e := essentialWassersteinMatchDist p D₁.toEssentialFamily
    (fun i ↦ D₂.toEssentialFamily (finCongr hcard i))
  have hw_nonneg : 0 ≤ w := wassersteinDist_nonneg p _ _
  have he_nonneg : 0 ≤ e := essentialWassersteinMatchDist_nonneg p _ _
  have hsum_nonneg : 0 ≤ w ^ p + e ^ p :=
    add_nonneg (Real.rpow_nonneg hw_nonneg p) (Real.rpow_nonneg he_nonneg p)
  have hrpow0 : (w ^ p + e ^ p) ^ (1 / p) = 0 :=
    le_antisymm h0 (Real.rpow_nonneg hsum_nonneg (1 / p))
  have hsum0 : w ^ p + e ^ p = 0 := by
    have hpow : ((w ^ p + e ^ p) ^ (1 / p)) ^ p = (0 : ℝ) ^ p := by rw [hrpow0]
    rwa [one_div, Real.rpow_inv_rpow hsum_nonneg hp.ne', Real.zero_rpow hp.ne'] at hpow
  have hw0 : w = 0 := by
    have hwp0 : w ^ p = 0 := le_antisymm
      ((le_add_of_nonneg_right (Real.rpow_nonneg he_nonneg p)).trans_eq hsum0)
      (Real.rpow_nonneg hw_nonneg p)
    have hpow : (w ^ p) ^ p⁻¹ = (0 : ℝ) ^ p⁻¹ := by rw [hwp0]
    rwa [Real.rpow_rpow_inv hw_nonneg hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')] at hpow
  have he0 : e = 0 := by
    have hep0 : e ^ p = 0 := le_antisymm
      ((le_add_of_nonneg_left (Real.rpow_nonneg hw_nonneg p)).trans_eq hsum0)
      (Real.rpow_nonneg he_nonneg p)
    have hpow : (e ^ p) ^ p⁻¹ = (0 : ℝ) ^ p⁻¹ := by rw [hep0]
    rwa [Real.rpow_rpow_inv he_nonneg hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')] at hpow
  obtain ⟨σ, hσ⟩ := exists_perm_essentialWassersteinPermCost_eq p D₁.toEssentialFamily
    (fun i ↦ D₂.toEssentialFamily (finCongr hcard i))
  have hperm0 : ∑ i : Fin D₁.essentialCard,
      ‖D₁.toEssentialFamily i - D₂.toEssentialFamily (finCongr hcard (σ i))‖ ^ p = 0 := by
    have hrp := essentialWassersteinPermCost_rpow hp D₁.toEssentialFamily
      (fun i ↦ D₂.toEssentialFamily (finCongr hcard i)) σ
    rw [hσ] at hrp; change e ^ p = _ at hrp
    rw [he0, Real.zero_rpow hp.ne'] at hrp; exact hrp.symm
  have hpt : D₁.toEssentialFamily = D₂.toEssentialFamily ∘ (σ.trans (finCongr hcard)) := by
    funext i
    have hterm0 : ‖D₁.toEssentialFamily i -
        D₂.toEssentialFamily (finCongr hcard (σ i))‖ ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p)).mp hperm0 i (Finset.mem_univ i)
    have hn0 : ‖D₁.toEssentialFamily i -
        D₂.toEssentialFamily (finCongr hcard (σ i))‖ = 0 := by
      have hpow : (‖D₁.toEssentialFamily i -
          D₂.toEssentialFamily (finCongr hcard (σ i))‖ ^ p) ^ p⁻¹ = (0 : ℝ) ^ p⁻¹ := by
        rw [hterm0]
      rwa [Real.rpow_rpow_inv (norm_nonneg _) hp.ne',
        Real.zero_rpow (inv_ne_zero hp.ne')] at hpow
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  have hess : D₁.essentialBirths = D₂.essentialBirths := by
    rw [← D₁.multiset_map_toEssentialFamily, ← D₂.multiset_map_toEssentialFamily,
      hpt, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  exact ExtendedPersistenceDiagram.ext_iff_toPersistenceDiagram_and_essentialBirths.mpr
    ⟨(wassersteinDist_eq_zero_iff hp).mp hw0, hess⟩

private lemma essentialWassersteinMatchDist_triangle {p : ℝ} (hp : 1 ≤ p)
    {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ = m₂) (h₂₃ : m₂ = m₃)
    (f₁ : Fin m₁ → ℝ) (f₂ : Fin m₂ → ℝ) (f₃ : Fin m₃ → ℝ) :
    essentialWassersteinMatchDist p f₁ (fun i ↦ f₃ (finCongr (h₁₂.trans h₂₃) i)) ≤
      essentialWassersteinMatchDist p f₁ (fun i ↦ f₂ (finCongr h₁₂ i)) +
        essentialWassersteinMatchDist p f₂ (fun i ↦ f₃ (finCongr h₂₃ i)) := by
  subst h₁₂; subst h₂₃
  change essentialWassersteinMatchDist p f₁ f₃ ≤
    essentialWassersteinMatchDist p f₁ f₂ + essentialWassersteinMatchDist p f₂ f₃
  obtain ⟨σ₁₂, hσ₁₂⟩ := exists_perm_essentialWassersteinPermCost_eq p f₁ f₂
  obtain ⟨σ₂₃, hσ₂₃⟩ := exists_perm_essentialWassersteinPermCost_eq p f₂ f₃
  rw [← hσ₁₂, ← hσ₂₃]
  refine (essentialWassersteinMatchDist_le_perm p f₁ f₃ (σ₁₂.trans σ₂₃)).trans ?_
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let u : Fin m₁ → ℝ := fun i ↦ ‖f₁ i - f₂ (σ₁₂ i)‖
  let v : Fin m₁ → ℝ := fun i ↦ ‖f₂ (σ₁₂ i) - f₃ (σ₂₃ (σ₁₂ i))‖
  have hle : essentialWassersteinPermCost p f₁ f₃ (σ₁₂.trans σ₂₃) ≤
      (∑ i : Fin m₁, |u i + v i| ^ p) ^ (1 / p) := by
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le)
      (one_div_nonneg.mpr hp0.le)
    have htri : ‖f₁ i - f₃ (σ₂₃ (σ₁₂ i))‖ ≤ u i + v i := by
      simpa [u, v, sub_add_sub_cancel] using
        norm_add_le (f₁ i - f₂ (σ₁₂ i)) (f₂ (σ₁₂ i) - f₃ (σ₂₃ (σ₁₂ i)))
    exact htri.trans (le_abs_self _)
  have hu_eq : (∑ i : Fin m₁, |u i| ^ p) ^ (1 / p) =
      essentialWassersteinPermCost p f₁ f₂ σ₁₂ := by
    rw [essentialWassersteinPermCost]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (norm_nonneg _)]
  have hv_eq : (∑ i : Fin m₁, |v i| ^ p) ^ (1 / p) =
      essentialWassersteinPermCost p f₂ f₃ σ₂₃ := by
    rw [essentialWassersteinPermCost]; congr 1
    exact Fintype.sum_equiv σ₁₂ _ _ fun i ↦ by rw [abs_of_nonneg (norm_nonneg _)]
  exact hle.trans ((Real.Lp_add_le Finset.univ u v hp).trans_eq (by rw [hu_eq, hv_eq]))

/-- Triangle inequality for `extendedWassersteinDist p` when `1 ≤ p`. -/
theorem extendedWassersteinDist_triangle {p : ℝ} (hp : 1 ≤ p)
    (D₁ D₂ D₃ : ExtendedPersistenceDiagram) :
    extendedWassersteinDist p D₁ D₃ ≤
      extendedWassersteinDist p D₁ D₂ + extendedWassersteinDist p D₂ D₃ := by
  by_cases h₁₂ : D₁.essentialCard = D₂.essentialCard
  · by_cases h₂₃ : D₂.essentialCard = D₃.essentialCard
    · have h₁₃ : D₁.essentialCard = D₃.essentialCard := h₁₂.trans h₂₃
      have hp0 : 0 < p := zero_lt_one.trans_le hp
      rw [extendedWassersteinDist, extendedWassersteinDist, extendedWassersteinDist]; split_ifs
      set w₁₂ := wassersteinDist p D₁.toPersistenceDiagram D₂.toPersistenceDiagram
      set w₂₃ := wassersteinDist p D₂.toPersistenceDiagram D₃.toPersistenceDiagram
      set w₁₃ := wassersteinDist p D₁.toPersistenceDiagram D₃.toPersistenceDiagram
      set e₁₂ := essentialWassersteinMatchDist p D₁.toEssentialFamily
        (fun i ↦ D₂.toEssentialFamily (finCongr h₁₂ i))
      set e₂₃ := essentialWassersteinMatchDist p D₂.toEssentialFamily
        (fun i ↦ D₃.toEssentialFamily (finCongr h₂₃ i))
      set e₁₃ := essentialWassersteinMatchDist p D₁.toEssentialFamily
        (fun i ↦ D₃.toEssentialFamily (finCongr h₁₃ i))
      have hw₁₂ : 0 ≤ w₁₂ := wassersteinDist_nonneg p _ _
      have hw₂₃ : 0 ≤ w₂₃ := wassersteinDist_nonneg p _ _
      have he₁₂ : 0 ≤ e₁₂ := essentialWassersteinMatchDist_nonneg p _ _
      have he₂₃ : 0 ≤ e₂₃ := essentialWassersteinMatchDist_nonneg p _ _
      have hr₁₂ : 0 ≤ (w₁₂ ^ p + e₁₂ ^ p) ^ (1 / p) :=
        Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hw₁₂ p) (Real.rpow_nonneg he₁₂ p)) (1 / p)
      have hr₂₃ : 0 ≤ (w₂₃ ^ p + e₂₃ ^ p) ^ (1 / p) :=
        Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hw₂₃ p) (Real.rpow_nonneg he₂₃ p)) (1 / p)
      rw [← ENNReal.ofReal_add hr₁₂ hr₂₃]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmono : (w₁₃ ^ p + e₁₃ ^ p) ^ (1 / p) ≤
          ((w₁₂ + w₂₃) ^ p + (e₁₂ + e₂₃) ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow
          (add_nonneg (Real.rpow_nonneg (wassersteinDist_nonneg p _ _) p)
            (Real.rpow_nonneg (essentialWassersteinMatchDist_nonneg p _ _) p))
          (add_le_add
            (Real.rpow_le_rpow (wassersteinDist_nonneg p _ _)
              (wassersteinDist_triangle hp _ _ _) hp0.le)
            (Real.rpow_le_rpow (essentialWassersteinMatchDist_nonneg p _ _)
              (essentialWassersteinMatchDist_triangle hp h₁₂ h₂₃ _ _ _) hp0.le))
          (one_div_nonneg.mpr hp0.le)
      let u : Fin 2 → ℝ := ![w₁₂, e₁₂]
      let v : Fin 2 → ℝ := ![w₂₃, e₂₃]
      have hmink := Real.Lp_add_le Finset.univ u v hp
      have hu : (∑ i : Fin 2, |u i| ^ p) ^ (1 / p) = (w₁₂ ^ p + e₁₂ ^ p) ^ (1 / p) := by
        rw [Fin.sum_univ_two]
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          abs_of_nonneg hw₁₂, abs_of_nonneg he₁₂]
      have hv : (∑ i : Fin 2, |v i| ^ p) ^ (1 / p) = (w₂₃ ^ p + e₂₃ ^ p) ^ (1 / p) := by
        rw [Fin.sum_univ_two]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          abs_of_nonneg hw₂₃, abs_of_nonneg he₂₃]
      have huv : (∑ i : Fin 2, |u i + v i| ^ p) ^ (1 / p) =
          ((w₁₂ + w₂₃) ^ p + (e₁₂ + e₂₃) ^ p) ^ (1 / p) := by
        rw [Fin.sum_univ_two]
        simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          abs_of_nonneg (add_nonneg hw₁₂ hw₂₃), abs_of_nonneg (add_nonneg he₁₂ he₂₃)]
      rw [hu, hv, huv] at hmink
      exact hmono.trans hmink
    · rw [extendedWassersteinDist_of_essentialCard_ne p h₂₃, add_top]; exact le_top
  · rw [extendedWassersteinDist_of_essentialCard_ne p h₁₂, top_add]; exact le_top

end AlgebraicTopology

/-! ### $q$-tame one-parameter persistence modules -/

namespace CategoryTheory

section QTame

variable {K : Type u} [Field K]

/-- A one-parameter persistence module `M : ℝ ⥤ ModuleCat.{v} K` over a field `K` is *$q$-tame*
if every strict transition map `M(s ≤ t)` (`s < t`) has finite-dimensional image
`persistentSubmodule M hst.le`. -/
def IsQTamePersistenceModule (M : ℝ ⥤ ModuleCat.{v} K) : Prop :=
  ∀ ⦃s t : ℝ⦄ (hst : s < t), FiniteDimensional K (persistentSubmodule M hst.le)

lemma isQTamePersistenceModule_def (M : ℝ ⥤ ModuleCat.{v} K) :
    IsQTamePersistenceModule M =
      (∀ ⦃s t : ℝ⦄ (hst : s < t), FiniteDimensional K (persistentSubmodule M hst.le)) := by rfl

@[simp, grind =]
lemma isQTamePersistenceModule_iff {M : ℝ ⥤ ModuleCat.{v} K} :
    IsQTamePersistenceModule M ↔
      ∀ ⦃s t : ℝ⦄ (hst : s < t), FiniteDimensional K (persistentSubmodule M hst.le) := by rfl

/-- Pointwise finite-dimensional persistence modules are $q$-tame. -/
theorem isQTamePersistenceModule_of_finiteDimensional {M : ℝ ⥤ ModuleCat.{v} K}
    (hfin : ∀ t : ℝ, FiniteDimensional K (M.obj t)) :
    IsQTamePersistenceModule M :=
  fun _ t _ ↦ have := hfin t; inferInstance

/-- Natural-isomorphism invariance of `IsQTamePersistenceModule`. -/
theorem isQTamePersistenceModule_ofIso {M N : ℝ ⥤ ModuleCat.{v} K}
    (e : M ≅ N) (hM : IsQTamePersistenceModule M) :
    IsQTamePersistenceModule N := by
  intro s t hst
  have := hM hst
  let f : persistentSubmodule M hst.le →ₗ[K] persistentSubmodule N hst.le :=
    { toFun := fun y ↦ ⟨(e.hom.app t).hom y.1, by
        rcases y.2 with ⟨x, hx⟩
        refine ⟨(e.hom.app s).hom x, ?_⟩
        have hnat := LinearMap.congr_fun
          (ModuleCat.hom_ext_iff.mp (e.hom.naturality (homOfLE hst.le))) x
        dsimp at hnat
        rw [← hnat, hx]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hsurj : Function.Surjective f := fun z ↦ by
    rcases z.2 with ⟨x', hx'⟩
    refine ⟨⟨(e.inv.app t).hom z.1, ⟨(e.inv.app s).hom x', ?_⟩⟩, Subtype.ext ?_⟩
    · have hnat := LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp (e.inv.naturality (homOfLE hst.le))) x'
      dsimp at hnat
      rw [← hnat, hx']
    · exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (e.inv_hom_id_app t)) z.1
  exact Module.Finite.of_surjective f hsurj

/-- The constant persistence module with fiber `ℕ →₀ K` is not $q$-tame because its identity
transition maps have infinite-dimensional image. -/
theorem not_isQTamePersistenceModule_const_finsupp_nat :
    ¬ IsQTamePersistenceModule ((Functor.const ℝ).obj (ModuleCat.of K (ℕ →₀ K))) := by
  intro hq
  have hfd : FiniteDimensional K
      (persistentSubmodule ((Functor.const ℝ).obj (ModuleCat.of K (ℕ →₀ K)))
        (zero_lt_one : (0 : ℝ) < 1).le) := hq zero_lt_one
  have htop : persistentSubmodule ((Functor.const ℝ).obj (ModuleCat.of K (ℕ →₀ K)))
      (zero_lt_one : (0 : ℝ) < 1).le = ⊤ := by
    rw [persistentSubmodule_def]
    exact LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  have : FiniteDimensional K (⊤ : Submodule K (ℕ →₀ K)) := htop ▸ hfd
  have : FiniteDimensional K (ℕ →₀ K) :=
    Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule K (ℕ →₀ K)) ≃ₗ[K] (ℕ →₀ K))
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ K _)
  exact not_finite ℕ

end QTame

end CategoryTheory
