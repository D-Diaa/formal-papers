/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex

import TauCeti.AlgebraicTopology.Cellular.Naturality
import all TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex

/-!
# Unconditional Naturality of Simplicial-Cellular Chains and Homology

This module proves unconditional naturality for the cellular-to-ordered simplicial chain comparison
`TauCeti.cellularChainRealizationLinearEquiv`, `TauCeti.cellularChainComplexRealizationIso`, and
`TauCeti.orderedSimplicialHomologyIsoSingularHomology` with respect to **arbitrary** simplicial
maps `f : K → L` (with no `StrictMonoOn` hypothesis).

## Main declarations

- `Equiv.Perm.permRemoveAt`, `Equiv.Perm.neg_one_pow_mul_sign_eq_neg_one_pow_mul_sign_permRemoveAt`:
  induced permutation on deleting an index and its sign identity.
- `PreAbstractSimplicialComplex.SimplicialMap`
  (`cellularChainGroupMap_realization_cellularChainBasis_of_not_injOn`,
  `cellularChainGroupMap_realization_cellularChainBasis_of_injOn`):
  cellular chain action of an arbitrary simplicial map on realization basis vectors.
- `PreAbstractSimplicialComplex.SimplicialMap.cellularChainRealizationLinearEquiv_naturality_uncond`
  and `cellularChainComplexRealizationIso_hom_naturality_uncond`:
  unconditional naturality of the cellular and chain-complex realization comparisons.
- `AbstractSimplicialComplex.orderedSimplicialHomologyIsoSingularHomology_hom_naturality_uncond`:
  unconditional naturality of `TauCeti.orderedSimplicialHomologyIsoSingularHomology`.
- `AbstractSimplicialComplex.cellularChainGroupMap_finThreeSwapMap_topCell`,
  `AbstractSimplicialComplex.cellularChainGroupMap_finThreeCollapseMap_topCell`:
  non-monotone and collapsing naturality witnesses on `Fin 3`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp Set Topology Topology.RelCWComplex

universe u v

/-! ### 1. Induced permutations on deleted indices and their sign identity -/

namespace Equiv.Perm

/-- Given `σ : Equiv.Perm (Fin (n + 1))` and `j : Fin (n + 1)`, the induced permutation
`permRemoveAt σ j : Equiv.Perm (Fin n)` satisfying `σ ∘ j.succAbove = (σ j).succAbove ∘ τ`. -/
def permRemoveAt {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv j).trans
    ((@Equiv.subtypeEquiv (Fin (n + 1)) (Fin (n + 1)) (· ≠ j) (· ≠ σ j) σ
        fun _ ↦ σ.injective.ne_iff.symm).trans
      (finSuccAboveEquiv (σ j)).symm)

/-- Definitional equation for `Equiv.Perm.permRemoveAt`. -/
theorem permRemoveAt_def {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    permRemoveAt σ j =
      (finSuccAboveEquiv j).trans
        ((@Equiv.subtypeEquiv (Fin (n + 1)) (Fin (n + 1)) (· ≠ j) (· ≠ σ j) σ
            fun _ ↦ σ.injective.ne_iff.symm).trans
          (finSuccAboveEquiv (σ j)).symm) :=
  rfl

/-- Applying `(σ j).succAbove` to `permRemoveAt σ j k` equals `σ (j.succAbove k)`. -/
@[simp, grind =]
theorem succAbove_permRemoveAt {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1))
    (k : Fin n) : (σ j).succAbove (permRemoveAt σ j k) = σ (j.succAbove k) := by
  have h := congrArg Subtype.val
    ((finSuccAboveEquiv (σ j)).apply_symm_apply
      ((@Equiv.subtypeEquiv (Fin (n + 1)) (Fin (n + 1)) (· ≠ j) (· ≠ σ j) σ
        fun _ ↦ σ.injective.ne_iff.symm) (finSuccAboveEquiv j k)))
  simpa only [permRemoveAt_def, Equiv.trans_apply, finSuccAboveEquiv_apply,
    Equiv.subtypeEquiv_apply] using h

/-- Function composition form of `Equiv.Perm.succAbove_permRemoveAt`. -/
theorem comp_succAbove_eq_succAbove_comp_permRemoveAt {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    ⇑σ ∘ j.succAbove = (σ j).succAbove ∘ permRemoveAt σ j :=
  funext fun k ↦ (succAbove_permRemoveAt σ j k).symm

/-- Uniqueness of the induced permutation `τ` satisfying `σ ∘ j.succAbove = (σ j).succAbove ∘ τ`.
-/
theorem eq_permRemoveAt_of_comp_succAbove {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    {j : Fin (n + 1)} {τ : Equiv.Perm (Fin n)}
    (hτ : ⇑σ ∘ j.succAbove = (σ j).succAbove ∘ τ) :
    τ = permRemoveAt σ j := by
  refine Equiv.ext fun k ↦ ?_
  apply Fin.succAbove_right_injective
  calc
    (σ j).succAbove (τ k) = σ (j.succAbove k) := (congrFun hτ k).symm
    _ = (σ j).succAbove (permRemoveAt σ j k) := (succAbove_permRemoveAt σ j k).symm

/-- **Sign identity for deleting an index from a permutation**: if
`σ : Equiv.Perm (Fin (n + 2))`, `j : Fin (n + 2)`, and `τ = permRemoveAt σ j`, then
`(-1) ^ j * sign σ = (-1) ^ (σ j) * sign τ`. -/
theorem neg_one_pow_mul_sign_eq_neg_one_pow_mul_sign_permRemoveAt {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) :
    (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ (σ j : ℕ) * (Equiv.Perm.sign (permRemoveAt σ j) : ℤ) := by
  have hperm : σ * Equiv.Perm.decomposeFin'Symm j 1 =
      Equiv.Perm.decomposeFin'Symm (σ j) (permRemoveAt σ j) := by
    ext x
    induction x using Fin.cases with
    | zero => simp
    | succ k => simp
  have hsign := congrArg (fun π ↦ (Equiv.Perm.sign π : ℤ)) hperm
  simp only [Equiv.Perm.sign_mul, Equiv.Perm.sign_decomposeFin'Symm, Equiv.Perm.sign_one,
    mul_one, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hsign
  rw [mul_comm (Equiv.Perm.sign σ : ℤ)] at hsign
  exact hsign

/-- Sign identity for any `τ : Equiv.Perm (Fin (n + 1))` satisfying
`σ ∘ j.succAbove = (σ j).succAbove ∘ τ`. -/
theorem neg_one_pow_mul_sign_eq_neg_one_pow_mul_sign_of_comp {n : ℕ}
    {σ : Equiv.Perm (Fin (n + 2))} {j : Fin (n + 2)} {τ : Equiv.Perm (Fin (n + 1))}
    (hτ : ⇑σ ∘ j.succAbove = (σ j).succAbove ∘ τ) :
    (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign σ : ℤ) =
      (-1 : ℤ) ^ (σ j : ℕ) * (Equiv.Perm.sign τ : ℤ) := by
  rw [eq_permRemoveAt_of_comp_succAbove hτ]
  exact neg_one_pow_mul_sign_eq_neg_one_pow_mul_sign_permRemoveAt σ j

/-- Rearranged form of the sign identity: `sign σ * (-1) ^ j * sign τ = (-1) ^ (σ j)`. -/
theorem sign_mul_neg_one_pow_mul_sign_of_comp {n : ℕ}
    {σ : Equiv.Perm (Fin (n + 2))} {j : Fin (n + 2)} {τ : Equiv.Perm (Fin (n + 1))}
    (hτ : ⇑σ ∘ j.succAbove = (σ j).succAbove ∘ τ) :
    (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign τ : ℤ) =
      (-1 : ℤ) ^ (σ j : ℕ) := by
  have h := neg_one_pow_mul_sign_eq_neg_one_pow_mul_sign_of_comp hτ
  have hsqτ : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  calc
    (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign τ : ℤ)
        = ((-1 : ℤ) ^ (j : ℕ) * (Equiv.Perm.sign σ : ℤ)) * (Equiv.Perm.sign τ : ℤ) := by
          rw [mul_comm (Equiv.Perm.sign σ : ℤ)]
    _ = ((-1 : ℤ) ^ (σ j : ℕ) * (Equiv.Perm.sign τ : ℤ)) * (Equiv.Perm.sign τ : ℤ) := by
          rw [h]
    _ = (-1 : ℤ) ^ (σ j : ℕ) * ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) := by
          rw [mul_assoc]
    _ = (-1 : ℤ) ^ (σ j : ℕ) := by rw [hsqτ, mul_one]

end Equiv.Perm

/-! ### 2. Unconditional naturality of cellular and ordered simplicial chains -/

namespace PreAbstractSimplicialComplex.SimplicialMap

section CellularUncond

open _root_.AbstractSimplicialComplex TauCeti Equiv.Perm

private def finsetSubcomplex {ι : Type u} (s : Finset ι) :
    _root_.AbstractSimplicialComplex ι where
  faces := {σ : Finset ι | (σ.Nonempty ∧ σ ⊆ s) ∨ ∃ v : ι, σ = {v}}
  isRelLowerSet_faces := by
    rintro σ (⟨hσ, hσs⟩ | ⟨v, rfl⟩)
    · exact ⟨hσ, fun τ hτσ hτ ↦ Or.inl ⟨hτ, hτσ.trans hσs⟩⟩
    · refine ⟨Finset.singleton_nonempty v, fun τ hτσ hτ ↦ ?_⟩
      rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
      · exact absurd rfl hτ.ne_empty
      · exact Or.inr ⟨v, rfl⟩
  singleton_mem v := Or.inr ⟨v, rfl⟩

private lemma finsetSubcomplex_le_of_mem {ι : Type u} {K : _root_.AbstractSimplicialComplex ι}
    {s : Finset ι} (hs : s ∈ K) : finsetSubcomplex s ≤ K := by
  rintro τ (⟨hτ, hτs⟩ | ⟨v, rfl⟩)
  · exact K.isRelLowerSet_faces.mem_of_le hs hτs hτ
  · exact K.singleton_mem v

private def simplicialMapFinsetSubcomplex {ι κ : Type u} [DecidableEq κ]
    (f : ι → κ) (s : Finset ι) :
    PreAbstractSimplicialComplex.SimplicialMap
      (finsetSubcomplex s).toPreAbstractSimplicialComplex
      (finsetSubcomplex (s.image f)).toPreAbstractSimplicialComplex where
  toFun := f
  map_face' := by
    rintro τ (⟨hτ, hτs⟩ | ⟨v, rfl⟩)
    · exact Or.inl ⟨hτ.image f, Finset.image_subset_image hτs⟩
    · exact Or.inr ⟨f v, Finset.image_singleton (f := f) (a := v)⟩

private lemma isEmpty_realizationCell_finsetSubcomplex_succ {ι : Type u} {s : Finset ι} {n : ℕ}
    (hs : s.card < n + 2) :
    IsEmpty (RealizationCell (finsetSubcomplex s) (n + 1)) := by
  refine ⟨fun d ↦ ?_⟩
  rcases d.1.2 with ⟨_, hsub⟩ | ⟨v, hv⟩
  · have hle := Finset.card_le_card hsub
    have hcard := d.2
    omega
  · have hcard := d.2
    rw [hv, Finset.card_singleton] at hcard
    omega

private lemma subsingleton_realizationCell_finsetSubcomplex_succ {ι : Type u} (s : Finset ι)
    (n : ℕ) (hs : s.card ≤ n + 2) :
    Subsingleton (RealizationCell (finsetSubcomplex s) (n + 1)) := by
  refine ⟨fun c d ↦ RealizationCell.ext ?_⟩
  have hc : c.1.1 ⊆ s := by
    rcases c.1.2 with ⟨_, hsub⟩ | ⟨v, hv⟩
    · exact hsub
    · have hcard := c.2
      rw [hv, Finset.card_singleton] at hcard
      omega
  have hd : d.1.1 ⊆ s := by
    rcases d.1.2 with ⟨_, hsub⟩ | ⟨v, hv⟩
    · exact hsub
    · have hcard := d.2
      rw [hv, Finset.card_singleton] at hcard
      omega
  exact (Finset.eq_of_subset_of_card_le hc (by rw [c.2]; exact hs)).trans
    (Finset.eq_of_subset_of_card_le hd (by rw [d.2]; exact hs)).symm

private lemma cellularChainGroupMap_realization_congr
    {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}
    (R : Type u) [Ring R] (n : ℕ)
    {φ₁ φ₂ : TopCat.of (univ : Set (Realization K)) ⟶
      TopCat.of (univ : Set (Realization L))}
    (h1 : let := realizationCWComplex K
      let := realizationCWComplex L
      IsCellular (univ : Set (Realization K)) (univ : Set (Realization L)) φ₁)
    (h2 : let := realizationCWComplex K
      let := realizationCWComplex L
      IsCellular (univ : Set (Realization K)) (univ : Set (Realization L)) φ₂)
    (hφ : φ₁ = φ₂) :
    let := realizationCWComplex K
    let := realizationCWComplex L
    cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L)) h1
        (ModuleCat.of R R) n =
      cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L)) h2
        (ModuleCat.of R R) n := by
  subst hφ
  rfl

private lemma cellularChainGroupMap_realization_comp
    {ι κ μ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]
    {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}
    {M : _root_.AbstractSimplicialComplex μ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (R : Type u) [Ring R] (n : ℕ) :
    let := realizationCWComplex K
    let := realizationCWComplex L
    let := realizationCWComplex M
    cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization M))
        (g.comp f).isCellular_realizationMap (ModuleCat.of R R) n =
      cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
        f.isCellular_realizationMap (ModuleCat.of R R) n ≫
      cellularChainGroupMap (univ : Set (Realization L)) (univ : Set (Realization M))
        g.isCellular_realizationMap (ModuleCat.of R R) n := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  let := realizationCWComplex M
  have hmap :
      TopCat.ofHom ((g.comp f).realizationMap.restrictPreimage univ) =
        TopCat.ofHom (f.realizationMap.restrictPreimage univ) ≫
          TopCat.ofHom (g.realizationMap.restrictPreimage univ) := by
    refine TopCat.hom_ext (ContinuousMap.ext fun x ↦ Subtype.ext ?_)
    exact congrArg (fun m ↦ m x.1)
      (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp g f)
  exact (cellularChainGroupMap_realization_congr R n
    (g.comp f).isCellular_realizationMap
    (IsCellular.comp (univ : Set (Realization K)) (univ : Set (Realization L))
      f.isCellular_realizationMap g.isCellular_realizationMap)
    hmap).trans
    (cellularChainGroupMap_comp (univ : Set (Realization K)) (univ : Set (Realization L))
      f.isCellular_realizationMap (univ : Set (Realization M)) g.isCellular_realizationMap
      (ModuleCat.of R R) n)

private lemma cellularChainGroupMap_realization_eq_of_comp_eq
    {ι₁ ι₂ κ₁ κ₂ : Type u} [LinearOrder ι₁] [LinearOrder ι₂] [LinearOrder κ₁] [LinearOrder κ₂]
    {K₁ : _root_.AbstractSimplicialComplex ι₁} {K₂ : _root_.AbstractSimplicialComplex ι₂}
    {L₁ : _root_.AbstractSimplicialComplex κ₁} {L₂ : _root_.AbstractSimplicialComplex κ₂}
    (f₁ : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex)
    (g₁ : PreAbstractSimplicialComplex.SimplicialMap
      K₂.toPreAbstractSimplicialComplex L₂.toPreAbstractSimplicialComplex)
    (f₂ : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex L₁.toPreAbstractSimplicialComplex)
    (g₂ : PreAbstractSimplicialComplex.SimplicialMap
      L₁.toPreAbstractSimplicialComplex L₂.toPreAbstractSimplicialComplex)
    (hcomp : g₁.comp f₁ = g₂.comp f₂) (R : Type u) [Ring R] (n : ℕ) :
    let := realizationCWComplex K₁
    let := realizationCWComplex K₂
    let := realizationCWComplex L₁
    let := realizationCWComplex L₂
    cellularChainGroupMap (univ : Set (Realization K₁)) (univ : Set (Realization K₂))
        f₁.isCellular_realizationMap (ModuleCat.of R R) n ≫
      cellularChainGroupMap (univ : Set (Realization K₂)) (univ : Set (Realization L₂))
        g₁.isCellular_realizationMap (ModuleCat.of R R) n =
      cellularChainGroupMap (univ : Set (Realization K₁)) (univ : Set (Realization L₁))
        f₂.isCellular_realizationMap (ModuleCat.of R R) n ≫
      cellularChainGroupMap (univ : Set (Realization L₁)) (univ : Set (Realization L₂))
        g₂.isCellular_realizationMap (ModuleCat.of R R) n := by
  let := realizationCWComplex K₁
  let := realizationCWComplex K₂
  let := realizationCWComplex L₁
  let := realizationCWComplex L₂
  rw [← cellularChainGroupMap_realization_comp f₁ g₁ R n,
    ← cellularChainGroupMap_realization_comp f₂ g₂ R n]
  exact cellularChainGroupMap_realization_congr R n _ _
    (congrArg (fun m ↦ (TopCat.ofHom (m.realizationMap.restrictPreimage univ) :
      TopCat.of (univ : Set (Realization K₁)) ⟶ TopCat.of (univ : Set (Realization L₂))))
      hcomp)

/-- An arbitrary simplicial map collapsing two vertices of a cell `c` sends the cellular basis
vector of `c` to `0`. -/
theorem cellularChainGroupMap_realization_cellularChainBasis_of_not_injOn
    {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}
    (R : Type u) [Ring R] {n : ℕ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (c : RealizationCell K n) (hf : ¬ Set.InjOn f (↑c.1.1 : Set ι)) :
    let := realizationCWComplex K
    let := realizationCWComplex L
    cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
        f.isCellular_realizationMap (ModuleCat.of R R) n
        (cellularChainBasis (univ : Set (Realization K)) R n
          ((realizationCellEquiv K n).symm c)) = 0 := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  cases n with
  | zero =>
    exfalso
    apply hf
    have hsub : (↑c.1.1 : Set ι).Subsingleton := Finset.card_le_one.mp c.2.le
    exact hsub.injOn f
  | succ m =>
    let S_K := finsetSubcomplex c.1.1
    let S_L := finsetSubcomplex (c.1.1.image f)
    have hSK : S_K ≤ K := finsetSubcomplex_le_of_mem c.1.2
    have hSL : S_L ≤ L := finsetSubcomplex_le_of_mem (f.map_face c.1.2)
    let ι_K := PreAbstractSimplicialComplex.SimplicialMap.inclusion hSK
    let ι_L := PreAbstractSimplicialComplex.SimplicialMap.inclusion hSL
    let f_res := simplicialMapFinsetSubcomplex f c.1.1
    have hcomp : f.comp ι_K = ι_L.comp f_res :=
      DFunLike.ext _ _ fun _ ↦ by simp [ι_K, ι_L, f_res, simplicialMapFinsetSubcomplex]
    let c' : RealizationCell S_K (m + 1) :=
      ⟨⟨c.1.1, Or.inl ⟨K.isRelLowerSet_faces.prop_of_mem c.1.2, Finset.Subset.rfl⟩⟩, c.2⟩
    have hιK_mono : StrictMonoOn ι_K (↑c'.1.1 : Set ι) :=
      fun a _ b _ hab ↦ by simpa [ι_K] using hab
    have hc'_map : c'.map ι_K hιK_mono.injOn = c := by
      apply RealizationCell.ext
      rw [RealizationCell.map_face,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
      simp [ι_K, c']
    let := realizationCWComplex S_K
    let := realizationCWComplex S_L
    have hpush :
        cellularChainGroupMap (univ : Set (Realization S_K)) (univ : Set (Realization K))
            ι_K.isCellular_realizationMap (ModuleCat.of R R) (m + 1)
            (cellularChainBasis (univ : Set (Realization S_K)) R (m + 1)
              ((realizationCellEquiv S_K (m + 1)).symm c')) =
          cellularChainBasis (univ : Set (Realization K)) R (m + 1)
            ((realizationCellEquiv K (m + 1)).symm c) := by
      rw [cellularChainGroupMap_realization_cellularChainBasis R ι_K c' hιK_mono, hc'_map]
    have hnat := congrArg (fun φ ↦ φ (cellularChainBasis (univ : Set (Realization S_K)) R (m + 1)
        ((realizationCellEquiv S_K (m + 1)).symm c')))
      (cellularChainGroupMap_realization_eq_of_comp_eq ι_K f f_res ι_L hcomp R (m + 1))
    simp only [ModuleCat.comp_apply] at hnat
    have hcard_lt : (c.1.1.image f).card < m + 2 := by
      have hne : (c.1.1.image f).card ≠ c.1.1.card := fun heq ↦ hf (Finset.card_image_iff.mp heq)
      exact lt_of_le_of_ne (Finset.card_image_le.trans_eq c.2) (by rw [c.2] at hne; exact hne)
    have hEmpty_cell : IsEmpty (RealizationCell S_L (m + 1)) :=
      isEmpty_realizationCell_finsetSubcomplex_succ hcard_lt
    have hEmpty_cw : IsEmpty (cell (univ : Set (Realization S_L)) (m + 1)) :=
      (realizationCellEquiv S_L (m + 1)).isEmpty
    have hzero : Limits.IsZero (cellularChainGroup (univ : Set (Realization S_L))
        (ModuleCat.of R R) (m + 1)) :=
      isZero_cellularChainGroup (univ : Set (Realization S_L)) (m + 1) (ModuleCat.of R R)
    have h0 :
        cellularChainGroupMap (univ : Set (Realization S_K)) (univ : Set (Realization S_L))
            f_res.isCellular_realizationMap (ModuleCat.of R R) (m + 1)
            (cellularChainBasis (univ : Set (Realization S_K)) R (m + 1)
              ((realizationCellEquiv S_K (m + 1)).symm c')) = 0 := by
      have hid : (𝟙 (cellularChainGroup (univ : Set (Realization S_L))
          (ModuleCat.of R R) (m + 1)) : _ ⟶ _) = 0 := hzero.eq_of_src _ _
      calc
        _ = (𝟙 _ : cellularChainGroup (univ : Set (Realization S_L))
              (ModuleCat.of R R) (m + 1) ⟶ _).hom _ := rfl
        _ = (0 : cellularChainGroup (univ : Set (Realization S_L))
              (ModuleCat.of R R) (m + 1) ⟶ _).hom _ := by rw [hid]
        _ = 0 := rfl
    calc
      cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
            f.isCellular_realizationMap (ModuleCat.of R R) (m + 1)
            (cellularChainBasis (univ : Set (Realization K)) R (m + 1)
              ((realizationCellEquiv K (m + 1)).symm c))
          = cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
              f.isCellular_realizationMap (ModuleCat.of R R) (m + 1)
              (cellularChainGroupMap (univ : Set (Realization S_K)) (univ : Set (Realization K))
                ι_K.isCellular_realizationMap (ModuleCat.of R R) (m + 1)
                (cellularChainBasis (univ : Set (Realization S_K)) R (m + 1)
                  ((realizationCellEquiv S_K (m + 1)).symm c'))) :=
              congrArg _ hpush.symm
      _ = cellularChainGroupMap (univ : Set (Realization S_L)) (univ : Set (Realization L))
              ι_L.isCellular_realizationMap (ModuleCat.of R R) (m + 1)
              (cellularChainGroupMap (univ : Set (Realization S_K)) (univ : Set (Realization S_L))
                f_res.isCellular_realizationMap (ModuleCat.of R R) (m + 1)
                (cellularChainBasis (univ : Set (Realization S_K)) R (m + 1)
                  ((realizationCellEquiv S_K (m + 1)).symm c'))) := hnat
      _ = 0 := by rw [h0, map_zero]

/-- **Unconditional cellular action on a non-collapsed cell**: if a simplicial map `f` is
injective on a cell `c`, sending `c` to `d := c.map f hf_inj` with vertex reordering
`f ∘ c.vertexEmbedding = d.vertexEmbedding ∘ σ`, then `f` sends the cellular basis vector of `c`
to `(Equiv.Perm.sign σ : ℤ)` times the cellular basis vector of `d`. -/
theorem cellularChainGroupMap_realization_cellularChainBasis_of_injOn
    {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}
    (R : Type u) [Ring R] {n : ℕ}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (c : RealizationCell K n) (hf_inj : Set.InjOn f (↑c.1.1 : Set ι))
    (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : f ∘ c.vertexEmbedding = (c.map f hf_inj).vertexEmbedding ∘ σ) :
    let := realizationCWComplex K
    let := realizationCWComplex L
    cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
        f.isCellular_realizationMap (ModuleCat.of R R) n
        (cellularChainBasis (univ : Set (Realization K)) R n
          ((realizationCellEquiv K n).symm c)) =
      (Equiv.Perm.sign σ : ℤ) •
        cellularChainBasis (univ : Set (Realization L)) R n
          ((realizationCellEquiv L n).symm (c.map f hf_inj)) := by
  revert K L f c hf_inj σ hσ
  intro K L
  induction n generalizing K L with
  | zero =>
    intro f c hf_inj σ _
    let := realizationCWComplex K
    let := realizationCWComplex L
    have hsub : (↑c.1.1 : Set ι).Subsingleton := Finset.card_le_one.mp c.2.le
    have hstrict : StrictMonoOn f (↑c.1.1 : Set ι) := hsub.strictMonoOn f
    have hσ1 : σ = 1 := Equiv.ext fun x ↦ Fin.ext (by omega)
    refine (cellularChainGroupMap_realization_cellularChainBasis R f c hstrict).trans ?_
    rw [hσ1, Equiv.Perm.sign_one, Units.val_one, one_zsmul]
  | succ n ih =>
    intro f c hf_inj σ hσ
    let := realizationCWComplex K
    let := realizationCWComplex L
    let d := c.map f hf_inj
    let Δ_c := finsetSubcomplex c.1.1
    let Δ_d := finsetSubcomplex (c.1.1.image f)
    have hΔc : Δ_c ≤ K := finsetSubcomplex_le_of_mem c.1.2
    have hΔd : Δ_d ≤ L := finsetSubcomplex_le_of_mem (f.map_face c.1.2)
    let ι_c := PreAbstractSimplicialComplex.SimplicialMap.inclusion hΔc
    let ι_d := PreAbstractSimplicialComplex.SimplicialMap.inclusion hΔd
    let f_res := simplicialMapFinsetSubcomplex f c.1.1
    have hcomp : f.comp ι_c = ι_d.comp f_res :=
      DFunLike.ext _ _ fun _ ↦ by simp [ι_c, ι_d, f_res, simplicialMapFinsetSubcomplex]
    let c' : RealizationCell Δ_c (n + 1) :=
      ⟨⟨c.1.1, Or.inl ⟨K.isRelLowerSet_faces.prop_of_mem c.1.2, Finset.Subset.rfl⟩⟩, c.2⟩
    have hf_inj' : Set.InjOn f_res (↑c'.1.1 : Set ι) := by
      simpa [f_res, simplicialMapFinsetSubcomplex, c'] using hf_inj
    let d' : RealizationCell Δ_d (n + 1) := c'.map f_res hf_inj'
    have hιc_mono : StrictMonoOn ι_c (↑c'.1.1 : Set ι) :=
      fun a _ b _ hab ↦ by simpa [ι_c] using hab
    have hιd_mono : StrictMonoOn ι_d (↑d'.1.1 : Set κ) :=
      fun a _ b _ hab ↦ by simpa [ι_d] using hab
    have hc'_map : c'.map ι_c hιc_mono.injOn = c := by
      apply RealizationCell.ext
      rw [RealizationCell.map_face,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
      simp [ι_c, c']
    have hd'_map : d'.map ι_d hιd_mono.injOn = d := by
      apply RealizationCell.ext
      rw [RealizationCell.map_face,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
      dsimp only [d', d]
      rw [RealizationCell.map_face,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
        RealizationCell.map_face,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
      simp [ι_d, f_res, simplicialMapFinsetSubcomplex, c']
    have hve_c' : ⇑c'.vertexEmbedding = ⇑c.vertexEmbedding := by
      have h := RealizationCell.vertexEmbedding_map c' ι_c hιc_mono
      rw [hc'_map, PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion,
        Function.id_comp] at h
      exact h.symm
    have hve_d' : ⇑d'.vertexEmbedding = ⇑d.vertexEmbedding := by
      have h := RealizationCell.vertexEmbedding_map d' ι_d hιd_mono
      rw [hd'_map, PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion,
        Function.id_comp] at h
      exact h.symm
    let := realizationCWComplex Δ_c
    let := realizationCWComplex Δ_d
    have hsub_cell : Subsingleton (RealizationCell Δ_d (n + 1)) :=
      subsingleton_realizationCell_finsetSubcomplex_succ (c.1.1.image f) n
        (Finset.card_image_le.trans_eq c.2)
    have hsub_cw : Subsingleton (cell (univ : Set (Realization Δ_d)) (n + 1)) :=
      (realizationCellEquiv Δ_d (n + 1)).injective.subsingleton
    let F_res := fun m ↦ cellularChainGroupMap (univ : Set (Realization Δ_c))
      (univ : Set (Realization Δ_d)) f_res.isCellular_realizationMap (ModuleCat.of R R) m
    let b_d := cellularChainBasis (univ : Set (Realization Δ_d)) R (n + 1)
    let i_d' := (realizationCellEquiv Δ_d (n + 1)).symm d'
    let i_c' := (realizationCellEquiv Δ_c (n + 1)).symm c'
    let y := F_res (n + 1) (cellularChainBasis (univ : Set (Realization Δ_c)) R (n + 1) i_c')
    let α : R := b_d.repr y i_d'
    have hy : y = α • b_d i_d' := by
      apply b_d.repr.injective
      ext i
      have hi : i = i_d' := Subsingleton.elim i i_d'
      rw [hi]
      simp [α]
    have hdiff := congrArg (cellularDifferential (univ : Set (Realization Δ_d))
      (ModuleCat.of R R) n) hy
    have hrhs :
        (cellularChainBasis (univ : Set (Realization Δ_d)) R n).repr
            (cellularDifferential (univ : Set (Realization Δ_d)) (ModuleCat.of R R) n
              (α • b_d i_d'))
            ((realizationCellEquiv Δ_d n).symm (d'.face 0)) =
          α * realizationFaceIncidence R n := by
      rw [map_smul, cellularDifferential_realization_cellularChainBasis]
      simp only [cellularIncidence_realization_face_eq_neg_one_pow_mul_realizationFaceIncidence,
        Finset.smul_sum, map_sum, map_smul, smul_smul, Module.Basis.repr_self,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (0 : Fin (n + 2))]
      · simp
      · intro k _ hk0
        have hne : (realizationCellEquiv Δ_d n).symm (d'.face k) ≠
            (realizationCellEquiv Δ_d n).symm (d'.face 0) :=
          fun h ↦ hk0 (d'.face_injective ((realizationCellEquiv Δ_d n).symm.injective h))
        simp [hne]
      · simp
    have hlhs_diff :
        cellularDifferential (univ : Set (Realization Δ_d)) (ModuleCat.of R R) n y =
          F_res n (cellularDifferential (univ : Set (Realization Δ_c)) (ModuleCat.of R R) n
            (cellularChainBasis (univ : Set (Realization Δ_c)) R (n + 1) i_c')) := by
      have hcomm := congrArg (fun φ ↦ φ.hom (cellularChainBasis (univ : Set (Realization Δ_c))
          R (n + 1) i_c'))
        (cellularChainGroupMap_comp_cellularDifferential (univ : Set (Realization Δ_c))
          (univ : Set (Realization Δ_d)) f_res.isCellular_realizationMap (ModuleCat.of R R) n)
      dsimp only [F_res, y]
      simpa only [ModuleCat.comp_apply] using hcomm
    have hface_map (j : Fin (n + 2)) :
        ∃ (hfj : Set.InjOn f_res (↑(c'.face j).1.1 : Set ι)),
          (c'.face j).map f_res hfj = d'.face (σ j) ∧
          ⇑f_res ∘ (c'.face j).vertexEmbedding =
            (d'.face (σ j)).vertexEmbedding ∘ permRemoveAt σ j := by
      have hfj : Set.InjOn f_res (↑(c'.face j).1.1 : Set ι) :=
        hf_inj'.mono (Finset.coe_subset.mpr (c'.face_val_subset j))
      have hfm : (c'.face j).map f_res hfj = d'.face (σ j) := by
        apply RealizationCell.ext
        rw [RealizationCell.map_face,
          TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
          RealizationCell.face_val, RealizationCell.face_val]
        dsimp only [d']
        rw [RealizationCell.map_face,
          TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
        have hfcj : (f_res (c'.vertexEmbedding j) : κ) = d'.vertexEmbedding (σ j) := by
          have h0 := congrFun hσ j
          simpa [hve_c', hve_d', f_res, simplicialMapFinsetSubcomplex] using h0
        rw [← hfcj]
        ext w
        simp only [Finset.mem_image, Finset.mem_erase, ne_eq]
        constructor
        · rintro ⟨a, ⟨hane, ha⟩, rfl⟩
          refine ⟨fun heq ↦ hane ?_, ⟨a, ha, rfl⟩⟩
          exact hf_inj' ha (c'.vertexEmbedding_mem j) heq
        · rintro ⟨hwne, a, ha, rfl⟩
          refine ⟨a, ⟨fun haeq ↦ hwne (congrArg f_res haeq), ha⟩, rfl⟩
      refine ⟨hfj, hfm, ?_⟩
      rw [RealizationCell.vertexEmbedding_face, RealizationCell.vertexEmbedding_face]
      have hfv : ⇑f_res ∘ c'.vertexEmbedding = d'.vertexEmbedding ∘ σ := by
        rw [hve_c', hve_d']
        exact hσ
      calc
        ⇑f_res ∘ c'.vertexEmbedding ∘ j.succAbove
            = (d'.vertexEmbedding ∘ σ) ∘ j.succAbove := by rw [← Function.comp_assoc, hfv]
        _ = d'.vertexEmbedding ∘ (⇑σ ∘ j.succAbove) := rfl
        _ = d'.vertexEmbedding ∘ ((σ j).succAbove ∘ permRemoveAt σ j) := by
              rw [comp_succAbove_eq_succAbove_comp_permRemoveAt]
        _ = (d'.vertexEmbedding ∘ (σ j).succAbove) ∘ permRemoveAt σ j := rfl
    have hterm (j : Fin (n + 2)) :
        (cellularChainBasis (univ : Set (Realization Δ_d)) R n).repr
            (((-1 : R) ^ (j : ℕ) * realizationFaceIncidence R n) •
              F_res n (cellularChainBasis (univ : Set (Realization Δ_c)) R n
                ((realizationCellEquiv Δ_c n).symm (c'.face j)))) =
          ((-1 : R) ^ (j : ℕ) * realizationFaceIncidence R n) •
            ((Equiv.Perm.sign (permRemoveAt σ j) : ℤ) •
              Finsupp.single ((realizationCellEquiv Δ_d n).symm (d'.face (σ j))) (1 : R)) := by
      obtain ⟨hfj, hfm, hfv⟩ := hface_map j
      have hih := ih f_res (c'.face j) hfj (permRemoveAt σ j) (by rw [hfm]; exact hfv)
      rw [hfm] at hih
      change (cellularChainBasis (univ : Set (Realization Δ_d)) R n).repr
          (((-1 : R) ^ (j : ℕ) * realizationFaceIncidence R n) •
            F_res n (cellularChainBasis (univ : Set (Realization Δ_c)) R n
              ((realizationCellEquiv Δ_c n).symm (c'.face j)))) = _
      rw [hih, map_smul, map_zsmul, Module.Basis.repr_self]
    have hlhs :
        (cellularChainBasis (univ : Set (Realization Δ_d)) R n).repr
            (cellularDifferential (univ : Set (Realization Δ_d)) (ModuleCat.of R R) n y)
            ((realizationCellEquiv Δ_d n).symm (d'.face 0)) =
          ((Equiv.Perm.sign σ : ℤ) : R) * realizationFaceIncidence R n := by
      rw [hlhs_diff, cellularDifferential_realization_cellularChainBasis, map_sum]
      simp only [cellularIncidence_realization_face_eq_neg_one_pow_mul_realizationFaceIncidence,
        map_smul]
      rw [map_sum]
      simp_rw [hterm]
      rw [Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single (σ.symm 0)]
      · simp only [Equiv.apply_symm_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
          zsmul_eq_mul, mul_one, smul_eq_mul]
        have hsign :
            (-1 : ℤ) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) *
                (Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ) =
              (Equiv.Perm.sign σ : ℤ) := by
          have h := neg_one_pow_mul_sign_eq_neg_one_pow_mul_sign_permRemoveAt σ (σ.symm 0)
          rw [Equiv.apply_symm_apply, Fin.val_zero, pow_zero, one_mul] at h
          have hsq : (-1 : ℤ) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) *
              (-1 : ℤ) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          calc
            (-1 : ℤ) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) *
                  (Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ)
                = (-1 : ℤ) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) *
                    ((-1 : ℤ) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) * (Equiv.Perm.sign σ : ℤ)) := by
                  rw [h]
            _ = ((-1 : ℤ) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) *
                    (-1 : ℤ) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ)) * (Equiv.Perm.sign σ : ℤ) := by
                  rw [mul_assoc]
            _ = (Equiv.Perm.sign σ : ℤ) := by rw [hsq, one_mul]
        have hcomm :
            realizationFaceIncidence R n *
                ((Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ) : R) =
              ((Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ) : R) *
                realizationFaceIncidence R n :=
          (Int.commute_cast (realizationFaceIncidence R n)
            (Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ)).eq
        calc
          (-1 : R) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) * realizationFaceIncidence R n *
                ((Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ) : R)
              = (-1 : R) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) *
                  (realizationFaceIncidence R n *
                    ((Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ) : R)) := by
                  rw [mul_assoc]
          _ = (-1 : R) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) *
                  (((Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ) : R) *
                    realizationFaceIncidence R n) := by
                  rw [hcomm]
          _ = ((-1 : R) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) *
                  ((Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ) : R)) *
                  realizationFaceIncidence R n := by
                  rw [← mul_assoc]
          _ = (((-1 : ℤ) ^ ((σ.symm 0 : Fin (n + 2)) : ℕ) *
                  (Equiv.Perm.sign (permRemoveAt σ (σ.symm 0)) : ℤ) : ℤ) : R) *
                  realizationFaceIncidence R n := by
                  push_cast
                  rfl
          _ = ((Equiv.Perm.sign σ : ℤ) : R) * realizationFaceIncidence R n := by rw [hsign]
      · intro j _ hj
        have hne : (realizationCellEquiv Δ_d n).symm (d'.face (σ j)) ≠
            (realizationCellEquiv Δ_d n).symm (d'.face 0) := by
          intro heq
          have h1 : d'.face (σ j) = d'.face 0 :=
            (realizationCellEquiv Δ_d n).symm.injective heq
          have h2 : σ j = 0 := d'.face_injective h1
          exact hj (σ.eq_symm_apply.mpr h2)
        simp [hne]
      · simp
    have hcoeff_eq : α * realizationFaceIncidence R n =
        ((Equiv.Perm.sign σ : ℤ) : R) * realizationFaceIncidence R n := by
      calc
        α * realizationFaceIncidence R n = _ := hrhs.symm
        _ = (cellularChainBasis (univ : Set (Realization Δ_d)) R n).repr
              (cellularDifferential (univ : Set (Realization Δ_d)) (ModuleCat.of R R) n y)
              ((realizationCellEquiv Δ_d n).symm (d'.face 0)) := by rw [hdiff]
        _ = ((Equiv.Perm.sign σ : ℤ) : R) * realizationFaceIncidence R n := hlhs
    have hα : α = ((Equiv.Perm.sign σ : ℤ) : R) :=
      (isUnit_realizationFaceIncidence R n).mul_left_inj.mp hcoeff_eq
    have hy_final : y = (Equiv.Perm.sign σ : ℤ) • b_d i_d' := by
      rw [hy, hα, Int.cast_smul_eq_zsmul]
    have hpush_c :
        cellularChainGroupMap (univ : Set (Realization Δ_c)) (univ : Set (Realization K))
            ι_c.isCellular_realizationMap (ModuleCat.of R R) (n + 1)
            (cellularChainBasis (univ : Set (Realization Δ_c)) R (n + 1) i_c') =
          cellularChainBasis (univ : Set (Realization K)) R (n + 1)
            ((realizationCellEquiv K (n + 1)).symm c) := by
      rw [cellularChainGroupMap_realization_cellularChainBasis R ι_c c' hιc_mono, hc'_map]
    have hpush_d :
        cellularChainGroupMap (univ : Set (Realization Δ_d)) (univ : Set (Realization L))
            ι_d.isCellular_realizationMap (ModuleCat.of R R) (n + 1) (b_d i_d') =
          cellularChainBasis (univ : Set (Realization L)) R (n + 1)
            ((realizationCellEquiv L (n + 1)).symm d) := by
      rw [cellularChainGroupMap_realization_cellularChainBasis R ι_d d' hιd_mono, hd'_map]
    have hnat := congrArg (fun φ ↦ φ (cellularChainBasis (univ : Set (Realization Δ_c)) R (n + 1)
        i_c'))
      (cellularChainGroupMap_realization_eq_of_comp_eq ι_c f f_res ι_d hcomp R (n + 1))
    simp only [ModuleCat.comp_apply] at hnat
    calc
      cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
            f.isCellular_realizationMap (ModuleCat.of R R) (n + 1)
            (cellularChainBasis (univ : Set (Realization K)) R (n + 1)
              ((realizationCellEquiv K (n + 1)).symm c))
          = cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
              f.isCellular_realizationMap (ModuleCat.of R R) (n + 1)
              (cellularChainGroupMap (univ : Set (Realization Δ_c)) (univ : Set (Realization K))
                ι_c.isCellular_realizationMap (ModuleCat.of R R) (n + 1)
                (cellularChainBasis (univ : Set (Realization Δ_c)) R (n + 1) i_c')) :=
              congrArg _ hpush_c.symm
      _ = cellularChainGroupMap (univ : Set (Realization Δ_d)) (univ : Set (Realization L))
              ι_d.isCellular_realizationMap (ModuleCat.of R R) (n + 1) y := hnat
      _ = (Equiv.Perm.sign σ : ℤ) •
            cellularChainBasis (univ : Set (Realization L)) R (n + 1)
              ((realizationCellEquiv L (n + 1)).symm d) := by
            rw [hy_final, map_zsmul, hpush_d]

end CellularUncond

open _root_.AbstractSimplicialComplex TauCeti Equiv.Perm

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
  (R : Type u) [Ring R]

/-- **Unconditional naturality on cellular chain groups**: the equivalence
`TauCeti.cellularChainRealizationLinearEquiv` intertwines the cellular realization map of an
arbitrary simplicial map `f` (with no `StrictMonoOn` hypothesis) with
`TauCeti.OrderedSimplicialChain.map`. -/
theorem cellularChainRealizationLinearEquiv_naturality_uncond (n : ℕ) :
    let := realizationCWComplex K
    let := realizationCWComplex L
    (cellularChainRealizationLinearEquiv L R n).toLinearMap ∘ₗ
        (cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
          f.isCellular_realizationMap (ModuleCat.of R R) n).hom =
      OrderedSimplicialChain.map R f n ∘ₗ
        (cellularChainRealizationLinearEquiv K R n).toLinearMap := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  refine (cellularChainBasis _ R n).ext fun i ↦ ?_
  obtain ⟨c, rfl⟩ := (realizationCellEquiv K n).symm.surjective i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [cellularChainRealizationLinearEquiv_cellularChainBasis,
    OrderedSimplicialChain.map_single]
  by_cases hf_inj : Set.InjOn f (↑c.1.1 : Set ι)
  · have hfc_inj : Function.Injective (f ∘ c.vertexEmbedding) := fun a b hab ↦
      c.vertexEmbedding.injective
        (hf_inj (c.vertexEmbedding_mem a) (c.vertexEmbedding_mem b) hab)
    have hmem : Finset.univ.image (f ∘ c.vertexEmbedding) ∈ L :=
      f.image_comp_mem (c.image_vertexEmbedding ▸ c.1.2)
    obtain ⟨d', σ, hσ⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hfc_inj hmem
    have hd' : d' = c.map f hf_inj := by
      apply RealizationCell.ext
      rw [RealizationCell.map_face,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
        ← d'.image_vertexEmbedding, ← c.image_vertexEmbedding, Finset.image_image]
      have himg : Finset.univ.image (f ∘ c.vertexEmbedding) =
          Finset.univ.image d'.vertexEmbedding := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, hσ, Function.comp_apply]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨σ.symm k, by simpa using hk⟩⟩
      exact himg.symm
    subst hd'
    rw [cellularChainGroupMap_realization_cellularChainBasis_of_injOn R f c hf_inj σ hσ,
      map_zsmul, cellularChainRealizationLinearEquiv_cellularChainBasis, hσ,
      OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      smul_comm (realizationChainScale R n : R) (Equiv.Perm.sign σ : ℤ)]
    simp only [smul_single, smul_eq_mul, mul_one]
  · have hnot : ¬ Function.Injective (f ∘ c.vertexEmbedding) := by
      intro hinj
      apply hf_inj
      intro a ha b hb hab
      rw [← c.image_vertexEmbedding, Finset.mem_coe, Finset.mem_image] at ha hb
      obtain ⟨i, -, rfl⟩ := ha
      obtain ⟨j, -, rfl⟩ := hb
      exact congrArg c.vertexEmbedding (hinj hab)
    rw [cellularChainGroupMap_realization_cellularChainBasis_of_not_injOn R f c hf_inj,
      map_zero, OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hnot, smul_zero]

/-- **Unconditional naturality of `TauCeti.cellularChainComplexRealizationIso`**: the cellular
chain map of an arbitrary simplicial map corresponds to `TauCeti.orderedSimplicialChainComplexMap`
with no `StrictMonoOn` hypothesis. -/
@[reassoc]
theorem cellularChainComplexRealizationIso_hom_naturality_uncond :
    let := realizationCWComplex K
    let := realizationCWComplex L
    cellularChainComplexMap (univ : Set (Realization K)) (univ : Set (Realization L))
        f.isCellular_realizationMap (ModuleCat.of R R) ≫
        (cellularChainComplexRealizationIso L R).hom =
      (cellularChainComplexRealizationIso K R).hom ≫
        orderedSimplicialChainComplexMap R f := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  ext n : 1
  simp only [HomologicalComplex.comp_f, cellularChainComplexMap_f,
    cellularChainComplexRealizationIso_hom_f, orderedSimplicialChainComplexMap_f,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h : cellularChainGroupMap (univ : Set (Realization K)) (univ : Set (Realization L))
        f.isCellular_realizationMap (ModuleCat.of R R) n ≫
        (cellularChainRealizationLinearEquiv L R n).toModuleIso.hom =
      (cellularChainRealizationLinearEquiv K R n).toModuleIso.hom ≫
        ModuleCat.ofHom (OrderedSimplicialChain.map R f n) :=
    ModuleCat.hom_ext (f.cellularChainRealizationLinearEquiv_naturality_uncond R n)
  congr 1
  simp only [← Category.assoc]
  rw [h]

end PreAbstractSimplicialComplex.SimplicialMap

namespace AbstractSimplicialComplex

open CategoryTheory TauCeti

/-- **Unconditional naturality of `TauCeti.orderedSimplicialHomologyIsoSingularHomology`**: for
every simplicial map `g : K → L` (with no `StrictMonoOn` hypothesis), the isomorphism between
ordered simplicial homology and singular homology of the realization intertwines the induced maps on
homology. -/
@[reassoc]
theorem orderedSimplicialHomologyIsoSingularHomology_hom_naturality_uncond
    {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (R : Type u) [Ring R] (n : ℕ) :
    HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R g) n ≫
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology L R n).hom =
      (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map (TopCat.ofHom g.realizationMap) := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  have hcell :
      HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R g) n ≫
          HomologicalComplex.homologyMap (TauCeti.cellularChainComplexRealizationIso L R).inv n =
        HomologicalComplex.homologyMap (TauCeti.cellularChainComplexRealizationIso K R).inv n ≫
          HomologicalComplex.homologyMap
            (TauCeti.cellularChainComplexMap (Set.univ : Set (Realization K))
              (Set.univ : Set (Realization L)) g.isCellular_realizationMap (ModuleCat.of R R))
            n := by
    rw [← cancel_epi (HomologicalComplex.homologyMap
        (TauCeti.cellularChainComplexRealizationIso K R).hom n),
      ← cancel_mono (HomologicalComplex.homologyMap
        (TauCeti.cellularChainComplexRealizationIso L R).hom n)]
    simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp,
      g.cellularChainComplexRealizationIso_hom_naturality_uncond R, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hcw := TauCeti.cellularSingularHomologyIsoOfCWComplex_hom_naturality
    (Set.univ : Set (Realization K)) (Set.univ : Set (Realization L))
    g.isCellular_realizationMap (ModuleCat.of R R) n
  have huniv :
      (TopCat.ofHom (g.realizationMap.restrictPreimage Set.univ) :
          TopCat.of ↥(Set.univ : Set (Realization K)) ⟶
            TopCat.of ↥(Set.univ : Set (Realization L))) ≫
          (TopCat.isoOfHomeo (Homeomorph.Set.univ (Realization L))).hom =
        (TopCat.isoOfHomeo (Homeomorph.Set.univ (Realization K))).hom ≫
          TopCat.ofHom g.realizationMap := by
    ext x
    rfl
  change HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R g) n ≫
      HomologicalComplex.homologyMap (TauCeti.cellularChainComplexRealizationIso L R).inv n ≫
        (TauCeti.cellularSingularHomologyIsoUniv (ModuleCat.of R R) n).hom =
    (HomologicalComplex.homologyMap (TauCeti.cellularChainComplexRealizationIso K R).inv n ≫
      (TauCeti.cellularSingularHomologyIsoUniv (ModuleCat.of R R) n).hom) ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).map (TopCat.ofHom g.realizationMap)
  rw [← Category.assoc, hcell, Category.assoc, TauCeti.cellularSingularHomologyIsoUniv_hom,
    TauCeti.cellularSingularHomologyIsoUniv_hom, reassoc_of% hcw, ← Functor.map_comp, huniv,
    Functor.map_comp, Category.assoc, Category.assoc]

end AbstractSimplicialComplex

/-! ### 3. Non-degenerate cellular naturality witnesses on `Fin 3` -/

namespace AbstractSimplicialComplex

section Witnesses

open TauCeti PreAbstractSimplicialComplex.SimplicialMap

/-- The transposition `0 ↔ 1` as a simplicial self-map on `Δ² = ⊤` over `Fin 3`. -/
def finThreeSwapMap :
    PreAbstractSimplicialComplex.SimplicialMap
      (⊤ : _root_.AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
      (⊤ : _root_.AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex where
  toFun := Equiv.swap (0 : Fin 3) 1
  map_face' _ hσ := Finset.image_nonempty.mpr hσ

/-- The vertex-collapsing simplicial map `![0, 0, 1]` on `Δ² = ⊤` over `Fin 3`. -/
def finThreeCollapseMap :
    PreAbstractSimplicialComplex.SimplicialMap
      (⊤ : _root_.AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
      (⊤ : _root_.AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex where
  toFun := ![0, 0, 1]
  map_face' _ hσ := Finset.image_nonempty.mpr hσ

/-- The unique `2`-cell of `Δ² = ⊤` on `Fin 3`. -/
def finThreeTopCell : RealizationCell (⊤ : _root_.AbstractSimplicialComplex (Fin 3)) 2 :=
  ⟨⟨Finset.univ, Finset.univ_nonempty⟩, by simp⟩

/-- Non-monotone cellular naturality witness on `Fin 3`: the transposition `0 ↔ 1` on `Δ²` is
not `StrictMonoOn`, and acts on the top cellular basis vector by `-1`. -/
theorem cellularChainGroupMap_finThreeSwapMap_topCell :
    let := realizationCWComplex (⊤ : _root_.AbstractSimplicialComplex (Fin 3))
    cellularChainGroupMap
        (univ : Set (Realization (⊤ : _root_.AbstractSimplicialComplex (Fin 3))))
        (univ : Set (Realization (⊤ : _root_.AbstractSimplicialComplex (Fin 3))))
        finThreeSwapMap.isCellular_realizationMap (ModuleCat.of ℤ ℤ) 2
        (cellularChainBasis
          (univ : Set (Realization (⊤ : _root_.AbstractSimplicialComplex (Fin 3)))) ℤ 2
          ((realizationCellEquiv (⊤ : _root_.AbstractSimplicialComplex (Fin 3)) 2).symm
            finThreeTopCell)) =
      - cellularChainBasis
          (univ : Set (Realization (⊤ : _root_.AbstractSimplicialComplex (Fin 3)))) ℤ 2
          ((realizationCellEquiv (⊤ : _root_.AbstractSimplicialComplex (Fin 3)) 2).symm
            finThreeTopCell) := by
  let := realizationCWComplex (⊤ : _root_.AbstractSimplicialComplex (Fin 3))
  have hve : ⇑finThreeTopCell.vertexEmbedding = id := by
    refine (finThreeTopCell.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT
      strictMono_id).mp ?_
    rw [Set.range_id]
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    have hx : x ∈ Finset.univ.image finThreeTopCell.vertexEmbedding := by
      rw [finThreeTopCell.image_vertexEmbedding]
      exact Finset.mem_univ x
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hx
  have hinj : Set.InjOn finThreeSwapMap (↑finThreeTopCell.1.1 : Set (Fin 3)) :=
    (Equiv.swap (0 : Fin 3) 1).injective.injOn
  have hmap : finThreeTopCell.map finThreeSwapMap hinj = finThreeTopCell := by
    apply RealizationCell.ext
    rw [RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
    simp [finThreeTopCell, finThreeSwapMap]
  have hσ : ⇑finThreeSwapMap ∘ ⇑finThreeTopCell.vertexEmbedding =
      ⇑(finThreeTopCell.map finThreeSwapMap hinj).vertexEmbedding ∘
        ⇑(Equiv.swap (0 : Fin 3) 1) := by
    rw [hmap, hve]
    rfl
  refine (cellularChainGroupMap_realization_cellularChainBasis_of_injOn ℤ finThreeSwapMap
    finThreeTopCell hinj (Equiv.swap (0 : Fin 3) 1) hσ).trans ?_
  rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), hmap]
  simp

/-- Collapsing cellular naturality witness on `Fin 3`: a vertex collapse kills the top
cellular basis vector of `Δ²`. -/
theorem cellularChainGroupMap_finThreeCollapseMap_topCell :
    let := realizationCWComplex (⊤ : _root_.AbstractSimplicialComplex (Fin 3))
    cellularChainGroupMap
        (univ : Set (Realization (⊤ : _root_.AbstractSimplicialComplex (Fin 3))))
        (univ : Set (Realization (⊤ : _root_.AbstractSimplicialComplex (Fin 3))))
        finThreeCollapseMap.isCellular_realizationMap (ModuleCat.of ℤ ℤ) 2
        (cellularChainBasis
          (univ : Set (Realization (⊤ : _root_.AbstractSimplicialComplex (Fin 3)))) ℤ 2
          ((realizationCellEquiv (⊤ : _root_.AbstractSimplicialComplex (Fin 3)) 2).symm
            finThreeTopCell)) = 0 := by
  let := realizationCWComplex (⊤ : _root_.AbstractSimplicialComplex (Fin 3))
  refine cellularChainGroupMap_realization_cellularChainBasis_of_not_injOn ℤ finThreeCollapseMap
    finThreeTopCell fun h ↦ ?_
  have heq : finThreeCollapseMap 0 = finThreeCollapseMap 1 := rfl
  have h01 := h (Finset.mem_univ 0) (Finset.mem_univ 1) heq
  exact absurd h01 (by decide)

end Witnesses

end AbstractSimplicialComplex
