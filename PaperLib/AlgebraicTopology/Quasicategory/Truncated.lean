/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Quasicategory.CategoricalFibration
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory

import PaperLib.AlgebraicTopology.Quasicategory.StrictSegal
import PaperLib.AlgebraicTopology.SimplicialSet.CoskeletalTower
import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

/-!
# Truncated Quasicategories, Coskeletality, Permanence, and Separation

This module develops the theory of `n`-truncated quasicategories
(`PaperLib.SSet.IsTruncatedQuasicategory X n`), defined as quasicategories in which every inner
horn `Λ[m, i] ⟶ X` (`0 < i < Fin.last m`) of dimension `m > n` admits a unique filler
`Δ[m] ⟶ X`. For `n ≥ 1`, this coincides with Lurie's notion of an `n`-category
(HTT Definition 2.3.4.1), since unique boundary extensions for `m > n + 1` follow automatically
(`PaperLib.SSet.IsTruncatedQuasicategory.isCoskeletal`). At `n = 0`, omitting the unique
boundary-extension condition causes `0`-truncated quasicategories to collapse to `1`-truncated
quasicategories (strict Segal simplicial sets) rather than `(0, 1)`-categories (preorders).

1. **Monotonicity and low-degree collapse**: `PaperLib.SSet.IsTruncatedQuasicategory.mono` shows
   monotonicity in `n`, and because `Δ[1]` possesses no inner horns, `0`-truncated and `1`-truncated
   quasicategories both coincide with strict Segal simplicial sets
   (`PaperLib.SSet.isTruncatedQuasicategory_zero_iff_one`,
   `PaperLib.SSet.isTruncatedQuasicategory_zero_iff_isStrictSegal`,
   `PaperLib.SSet.isTruncatedQuasicategory_one_iff_isStrictSegal`,
   `PaperLib.SSet.IsTruncatedQuasicategory.of_isStrictSegal`).
2. **Coskeletality for `1 ≤ n` and sharpness at `n = 0`**: every `n`-truncated quasicategory with
   `1 ≤ n` is `(n + 1)`-coskeletal (`PaperLib.SSet.IsTruncatedQuasicategory.isCoskeletal`), whereas
   the nerve of `ULift.{u} Limits.WalkingParallelPair` is a `0`-truncated quasicategory with two
   distinct vertices that is not `1`-coskeletal
   (`PaperLib.SSet.not_isCoskeletal_one_nerve_ulift_walkingParallelPair`).
3. **Permanence**: `n`-truncated quasicategories are stable under opposite (`X.op`), maximal Kan
   core (`(X.core : SSet.{u})`), full enhanced subcategories
   (`(X.fullEnhancedSubcategory P : SSet.{u})`), Cartesian products (`X ⊗ Y` and `Limits.prod X Y`),
   and functor simplicial sets (`(ihom K).obj X`).
4. **Separation**: `SSet.singReal` is a Kan complex of continuum vertex cardinality that is not a
   `1`-truncated quasicategory (`PaperLib.SSet.not_isTruncatedQuasicategory_one_singReal`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SSet.IsTruncatedQuasicategory`,
  `PaperLib.SSet.IsTruncatedQuasicategory.existsUnique_hornFilling`,
  `PaperLib.SSet.isTruncatedQuasicategory_iff`: `n`-truncated quasicategories and their defining
  characterization.

## Main results

* `PaperLib.SSet.IsTruncatedQuasicategory.hom_ext_of_innerHorn`,
  `PaperLib.SSet.IsTruncatedQuasicategory.of_iso`,
  `PaperLib.SSet.isTruncatedQuasicategory_iff_of_iso`: inner-horn extensionality and isomorphism
  invariance.
* `PaperLib.SSet.IsTruncatedQuasicategory.mono`,
  `PaperLib.SSet.isTruncatedQuasicategory_zero_iff_one`,
  `PaperLib.SSet.isTruncatedQuasicategory_zero_iff_isStrictSegal`,
  `PaperLib.SSet.isTruncatedQuasicategory_one_iff_isStrictSegal`,
  `PaperLib.SSet.IsTruncatedQuasicategory.of_isStrictSegal`,
  `PaperLib.SSet.instIsTruncatedQuasicategoryNerve`: monotonicity, collapse at `n = 0, 1`, and
  nerves of categories.
* `PaperLib.SSet.IsTruncatedQuasicategory.isCoskeletal`,
  `PaperLib.SSet.not_isCoskeletal_one_nerve_ulift_walkingParallelPair`: `(n + 1)`-coskeletality
  for `1 ≤ n` and sharpness at `n = 0`.
* `PaperLib.SSet.instIsTruncatedQuasicategoryOp`, `PaperLib.SSet.isTruncatedQuasicategory_op_iff`,
  `PaperLib.SSet.instIsTruncatedQuasicategoryCore`,
  `PaperLib.SSet.instIsTruncatedQuasicategoryFullEnhancedSubcategory`,
  `PaperLib.SSet.instIsTruncatedQuasicategoryTensor`,
  `PaperLib.SSet.instIsTruncatedQuasicategoryProd`,
  `PaperLib.SSet.instIsTruncatedQuasicategoryIhom`: permanence properties.
* `PaperLib.SSet.not_isTruncatedQuasicategory_one_singReal`,
  `PaperLib.SSet.not_isTruncatedQuasicategory_zero_singReal`: separation on `SSet.singReal`.

## References

* [J. Lurie, *Higher Topos Theory*][LurieHTT] (2009), Sections 1.2.11 and 2.3.4.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra **175** (2002),
  no. 1–3, 207–222.
* [S. Moss, *Another approach to the Kan-Quillen model structure*][moss-2020] (2020),
  J. Homotopy Relat. Struct. 15(1), 143–165, doi:10.1007/s40062-019-00247-y, MR4062882.
* [P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*][goerss-jardine-2009] (2009),
  Modern Birkhäuser Classics, Birkhäuser Verlag, Basel, Ch. I,
  doi:10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7, MR2840650.
* [E. Riehl and D. Verity, *Elements of ∞-Category Theory*][RiehlVerity2022] (2022), Cambridge
  Studies in Advanced Mathematics, Cambridge University Press, Ch. 1–2,
  doi:10.1017/9781108936880.

## Tags

quasicategory, truncated quasicategory, strict Segal, coskeletal, simplicial set, internal hom
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial SimplexCategory
open _root_.SSet

universe v u

namespace PaperLib.SSet

/-! ### Definition and Basic API of `n`-Truncated Quasicategories -/

/-- A simplicial set `X` is an `n`-truncated quasicategory (`n : ℕ`) if `X` is a quasicategory and
every inner horn `Λ[m, i] ⟶ X` (`0 < i`, `i < Fin.last m`) of dimension `m > n` extends uniquely to
an `m`-simplex `Δ[m] ⟶ X`.

For `n ≥ 1`, this agrees with Lurie's `n`-category condition (HTT Definition 2.3.4.1), since
unique boundary extensions for `m > n + 1` hold automatically
(`IsTruncatedQuasicategory.isCoskeletal`). At `n = 0`, it does not impose `1`-coskeletality and
coincides with `n = 1` (strict Segal simplicial sets) rather than `(0, 1)`-categories. -/
class IsTruncatedQuasicategory (X : _root_.SSet.{u}) (n : ℕ) : Prop extends Quasicategory X where
  /-- Every inner horn of dimension `m > n` extends uniquely to `Δ[m] ⟶ X`. -/
  existsUnique_hornFilling :
    ∀ ⦃m : ℕ⦄, n < m → ∀ (i : Fin (m + 1)), 0 < i → i < Fin.last m →
      ∀ σ₀ : (Λ[m, i] : _root_.SSet.{u}) ⟶ X, ∃! σ : Δ[m] ⟶ X, Λ[m, i].ι ≫ σ = σ₀

/-- Characterization of `PaperLib.SSet.IsTruncatedQuasicategory X n`. -/
theorem isTruncatedQuasicategory_iff (X : _root_.SSet.{u}) (n : ℕ) :
    IsTruncatedQuasicategory X n ↔ Quasicategory X ∧
      ∀ ⦃m : ℕ⦄, n < m → ∀ (i : Fin (m + 1)), 0 < i → i < Fin.last m →
        ∀ σ₀ : (Λ[m, i] : _root_.SSet.{u}) ⟶ X, ∃! σ : Δ[m] ⟶ X, Λ[m, i].ι ≫ σ = σ₀ :=
  ⟨fun h ↦ ⟨h.toQuasicategory, h.existsUnique_hornFilling⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsTruncatedQuasicategory.mk X n h₁ h₂⟩

namespace IsTruncatedQuasicategory

/-- Two `m`-simplices (`n < m`) of an `n`-truncated quasicategory agreeing on an inner horn
`Λ[m, i]` (`0 < i < Fin.last m`) are equal. -/
theorem hom_ext_of_innerHorn {X : _root_.SSet.{u}} {n m : ℕ} [IsTruncatedQuasicategory X n]
    (hnm : n < m) {i : Fin (m + 1)} (h0 : 0 < i) (hl : i < Fin.last m)
    {σ₁ σ₂ : Δ[m] ⟶ X} (h : Λ[m, i].ι ≫ σ₁ = Λ[m, i].ι ≫ σ₂) : σ₁ = σ₂ :=
  (existsUnique_hornFilling hnm i h0 hl (Λ[m, i].ι ≫ σ₁)).unique rfl h.symm

/-- Transfer of `PaperLib.SSet.IsTruncatedQuasicategory` along an isomorphism of simplicial
sets. -/
theorem of_iso {X Y : _root_.SSet.{u}} {n : ℕ} (e : X ≅ Y) [IsTruncatedQuasicategory X n] :
    IsTruncatedQuasicategory Y n where
  toQuasicategory := Quasicategory.of_retract { i := e.inv, r := e.hom, retract := e.inv_hom_id }
  existsUnique_hornFilling _ hnm i h0 hl σ₀ := by
    obtain ⟨σ, hσ, huniq⟩ := existsUnique_hornFilling hnm i h0 hl (σ₀ ≫ e.inv)
    refine ⟨σ ≫ e.hom, ?_, fun τ hτ ↦ ?_⟩
    · change Λ[_, i].ι ≫ σ ≫ e.hom = σ₀
      rw [← Category.assoc, hσ, Category.assoc, e.inv_hom_id, Category.comp_id]
    · have hτ' : Λ[_, i].ι ≫ (τ ≫ e.inv) = σ₀ ≫ e.inv := by rw [← Category.assoc, hτ]
      simpa [Category.assoc, e.inv_hom_id] using congrArg (· ≫ e.hom) (huniq (τ ≫ e.inv) hτ')

end IsTruncatedQuasicategory

/-- Isomorphism invariance of `PaperLib.SSet.IsTruncatedQuasicategory`. -/
theorem isTruncatedQuasicategory_iff_of_iso {X Y : _root_.SSet.{u}} (e : X ≅ Y) (n : ℕ) :
    IsTruncatedQuasicategory X n ↔ IsTruncatedQuasicategory Y n :=
  ⟨fun _ ↦ IsTruncatedQuasicategory.of_iso e, fun _ ↦ IsTruncatedQuasicategory.of_iso e.symm⟩

/-! ### Monotonicity and Low-Degree Collapse -/

/-- **Monotonicity**: if `n₁ ≤ n₂` and `X` is an `n₁`-truncated quasicategory, then `X` is an
`n₂`-truncated quasicategory. -/
theorem IsTruncatedQuasicategory.mono {X : _root_.SSet.{u}} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    [IsTruncatedQuasicategory X n₁] : IsTruncatedQuasicategory X n₂ where
  existsUnique_hornFilling _ hm := existsUnique_hornFilling (lt_of_le_of_lt hle hm)

private lemma quasicategory_of_existsUnique_innerHorn {X : _root_.SSet.{u}}
    (h : ∀ ⦃m : ℕ⦄ (i : Fin (m + 1)), 0 < i → i < Fin.last m →
      ∀ σ₀ : (Λ[m, i] : _root_.SSet.{u}) ⟶ X, ∃! σ : Δ[m] ⟶ X, Λ[m, i].ι ≫ σ = σ₀) :
    Quasicategory X :=
  ⟨fun _ i σ₀ h0 hl ↦ let ⟨g, hg, _⟩ := h i h0 hl σ₀; ⟨g, hg.symm⟩⟩

/-- A simplicial set `X` is a `0`-truncated quasicategory iff `X` is strict Segal. -/
theorem isTruncatedQuasicategory_zero_iff_isStrictSegal (X : _root_.SSet.{u}) :
    IsTruncatedQuasicategory X 0 ↔ X.IsStrictSegal := by
  rw [isTruncatedQuasicategory_iff, isStrictSegal_iff_existsUnique_innerHorn]
  refine ⟨fun ⟨_, h⟩ m i h0 hl σ₀ ↦ ?_,
    fun h ↦ ⟨quasicategory_of_existsUnique_innerHorn h, fun _ _ i h0 hl σ₀ ↦ h i h0 hl σ₀⟩⟩
  obtain _ | m' := m
  · exact absurd h0 (not_lt_of_ge (Fin.le_last i))
  · exact h (Nat.succ_pos m') i h0 hl σ₀

/-- A simplicial set `X` is a `1`-truncated quasicategory iff `X` is strict Segal. -/
theorem isTruncatedQuasicategory_one_iff_isStrictSegal (X : _root_.SSet.{u}) :
    IsTruncatedQuasicategory X 1 ↔ X.IsStrictSegal := by
  rw [isTruncatedQuasicategory_iff, isStrictSegal_iff_existsUnique_innerHorn]
  refine ⟨fun ⟨_, h⟩ m i h0 hl σ₀ ↦ ?_,
    fun h ↦ ⟨quasicategory_of_existsUnique_innerHorn h, fun _ _ i h0 hl σ₀ ↦ h i h0 hl σ₀⟩⟩
  obtain _ | _ | m' := m
  · exact absurd h0 (not_lt_of_ge (Fin.le_last i))
  · fin_cases i; exacts [absurd h0 (lt_irrefl _), absurd hl (lt_irrefl _)]
  · exact h (Nat.succ_lt_succ (Nat.succ_pos m')) i h0 hl σ₀

/-- Because `Δ[1]` possesses no inner horns, `X` is a `0`-truncated quasicategory iff `X` is a
`1`-truncated quasicategory. -/
theorem isTruncatedQuasicategory_zero_iff_one (X : _root_.SSet.{u}) :
    IsTruncatedQuasicategory X 0 ↔ IsTruncatedQuasicategory X 1 :=
  (isTruncatedQuasicategory_zero_iff_isStrictSegal X).trans
    (isTruncatedQuasicategory_one_iff_isStrictSegal X).symm

/-- Every strict Segal simplicial set is an `n`-truncated quasicategory for all `n : ℕ`. -/
theorem IsTruncatedQuasicategory.of_isStrictSegal (X : _root_.SSet.{u}) [X.IsStrictSegal] (n : ℕ) :
    IsTruncatedQuasicategory X n := by
  have : IsTruncatedQuasicategory X 0 :=
    (isTruncatedQuasicategory_zero_iff_isStrictSegal X).mpr ‹_›
  exact mono (Nat.zero_le n)

/-- Every nerve of a category is an `n`-truncated quasicategory for all `n : ℕ`. -/
instance instIsTruncatedQuasicategoryNerve (C : Type u) [Category.{v} C] (n : ℕ) :
    IsTruncatedQuasicategory (nerve C) n :=
  IsTruncatedQuasicategory.of_isStrictSegal (nerve C) n

/-! ### `(n + 1)`-Coskeletality for `1 ≤ n` and Sharpness at `n = 0` -/

section Coskeletality

private lemma horn_le_boundary {r : ℕ} (i : Fin (r + 1)) :
    (Λ[r, i] : (Δ[r] : _root_.SSet.{u}).Subcomplex) ≤ ∂Δ[r] := by
  rw [horn_eq_iSup, boundary_eq_iSup]
  exact iSup_le fun j ↦ le_iSup (fun k : Fin (r + 1) ↦ stdSimplex.face {k}ᶜ) j.1

private lemma coskAdj_unit_app_injective_of_existsUnique_boundary_extension
    {X : _root_.SSet.{u}} {k : ℕ}
    (h : ∀ ⦃r : ℕ⦄, k < r → ∀ β : (∂Δ[r] : _root_.SSet.{u}) ⟶ X,
      ∃! σ : Δ[r] ⟶ X, ∂Δ[r].ι ≫ σ = β)
    (r : ℕ) : Function.Injective (((coskAdj k).unit.app X).app (op ⦋r⦌)) := by
  induction r using Nat.strong_induction_on with | ind r ih =>
  by_cases hrk : r ≤ k
  · exact (bijective_coskAdj_unit_app_of_le hrk X).1
  · intro x y hxy
    let u : X ⟶ (cosk k).obj X := (coskAdj k).unit.app X
    let σ : Δ[r] ⟶ X := yonedaEquiv.symm x
    let τ : Δ[r] ⟶ X := yonedaEquiv.symm y
    have hστ : σ ≫ u = τ ≫ u := yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hxy)
    obtain _ | m := r
    · omega
    · have hbd : ∂Δ[m + 1].ι ≫ σ = ∂Δ[m + 1].ι ≫ τ := boundary.hom_ext fun j ↦
        yonedaEquiv.injective (ih m (Nat.lt_succ_self m) <| by
          have hface : (boundary.ι j ≫ ∂Δ[m + 1].ι ≫ σ) ≫ u =
              (boundary.ι j ≫ ∂Δ[m + 1].ι ≫ τ) ≫ u := by simp only [Category.assoc, hστ]
          simpa only [yonedaEquiv_comp] using congrArg yonedaEquiv hface)
      exact yonedaEquiv.symm.injective
        ((h (Nat.lt_of_not_ge hrk) (∂Δ[m + 1].ι ≫ σ)).unique rfl hbd.symm)

private lemma coskAdj_unit_app_surjective_of_existsUnique_boundary_extension
    {X : _root_.SSet.{u}} {k : ℕ}
    (h : ∀ ⦃r : ℕ⦄, k < r → ∀ β : (∂Δ[r] : _root_.SSet.{u}) ⟶ X,
      ∃! σ : Δ[r] ⟶ X, ∂Δ[r].ι ≫ σ = β)
    (r : ℕ) : Function.Surjective (((coskAdj k).unit.app X).app (op ⦋r⦌)) := by
  have hu_inj := coskAdj_unit_app_injective_of_existsUnique_boundary_extension h
  let u : X ⟶ (cosk k).obj X := (coskAdj k).unit.app X
  induction r using Nat.strong_induction_on with | ind r ih =>
  by_cases hrk : r ≤ k
  · exact (bijective_coskAdj_unit_app_of_le hrk X).2
  · intro y; obtain _ | m := r
    · omega
    · -- Step 1: Lift each `(m + 1)`-face along `u` and verify boundary compatibility in degree `m`.
      let b' : Δ[m + 1] ⟶ (cosk k).obj X := yonedaEquiv.symm y
      choose xj hxj using fun j : Fin (m + 2) ↦
        ih m (Nat.lt_succ_self m) (yonedaEquiv (boundary.ι j ≫ ∂Δ[m + 1].ι ≫ b'))
      let f : Fin (m + 2) → (Δ[m] ⟶ X) := fun j ↦ yonedaEquiv.symm (xj j)
      have hfj (j : Fin (m + 2)) : f j ≫ u = boundary.ι j ≫ ∂Δ[m + 1].ι ≫ b' := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hxj]
      have hf : boundary.IsCompatible f := by
        obtain _ | m' := m
        · simp
        · rw [boundary.isCompatible_iff]; intro j l hjl
          apply yonedaEquiv.injective; apply hu_inj m'
          have hcomp := (boundary.IsCompatible.of_hom (∂Δ[m' + 2].ι ≫ b')).δ_pred_comp j l hjl
          have h1 := congrArg yonedaEquiv
            (stdSimplex.δ (l.pred (Fin.ne_zero_of_lt hjl)) ≫= hfj j)
          have h2 := congrArg yonedaEquiv
            (stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjl)) ≫= hfj l)
          simp only [← Category.assoc, yonedaEquiv_comp] at h1 h2
          exact h1.trans ((congrArg yonedaEquiv hcomp).trans h2.symm)
      -- Step 2: Fill the lifted boundary in `X` and match `σ ≫ u = b'` in the `k`-coskeleton.
      obtain ⟨σ, hσ, -⟩ := h (Nat.lt_of_not_ge hrk) hf.desc
      refine ⟨yonedaEquiv σ, ?_⟩
      have hbd_eq : ∂Δ[m + 1].ι ≫ (σ ≫ u) = ∂Δ[m + 1].ι ≫ b' := by
        rw [← Category.assoc, hσ]; exact boundary.hom_ext fun j ↦ by
          rw [← Category.assoc, hf.ι_desc, hfj]
      have hσu : σ ≫ u = b' :=
        (existsUnique_boundary_extension_of_isCoskeletal (Y := (cosk k).obj X) (k := k)
          (Nat.lt_of_not_ge hrk) (∂Δ[m + 1].ι ≫ b')).unique hbd_eq rfl
      have hy := congrArg yonedaEquiv hσu
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at hy; exact hy

private lemma isCoskeletal_of_existsUnique_boundary_extension {X : _root_.SSet.{u}} {k : ℕ}
    (h : ∀ ⦃r : ℕ⦄, k < r → ∀ β : (∂Δ[r] : _root_.SSet.{u}) ⟶ X,
      ∃! σ : Δ[r] ⟶ X, ∂Δ[r].ι ≫ σ = β) :
    SimplicialObject.IsCoskeletal X k := by
  rw [SimplicialObject.isCoskeletal_iff_isIso]
  rw [NatTrans.isIso_iff_isIso_app]; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ r =>
  exact (isIso_iff_bijective _).mpr
    ⟨coskAdj_unit_app_injective_of_existsUnique_boundary_extension h r,
     coskAdj_unit_app_surjective_of_existsUnique_boundary_extension h r⟩

/-- **Coskeletality of Truncated Quasicategories**: for every `n ≥ 1`, every `n`-truncated
quasicategory `X` is `(n + 1)`-coskeletal. -/
theorem IsTruncatedQuasicategory.isCoskeletal {X : _root_.SSet.{u}} {n : ℕ} (hn : 1 ≤ n)
    [IsTruncatedQuasicategory X n] : SimplicialObject.IsCoskeletal X (n + 1) := by
  refine isCoskeletal_of_existsUnique_boundary_extension fun r hnr β ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 3 := ⟨r - 3, by omega⟩
  have hnm1 : n < m + 2 := by omega
  have hnm2 : n < m + 3 := by omega
  -- Step 1: Fill the inner horn `Λ[m + 3, 1]` obtained by restricting `β`.
  have hΛ : (Λ[m + 3, 1] : (Δ[m + 3] : _root_.SSet.{u}).Subcomplex) ≤ ∂Δ[m + 3] :=
    horn_le_boundary 1
  have h0_3 : (0 : Fin (m + 4)) < 1 := Fin.lt_def.mpr (by simp)
  have hl_3 : (1 : Fin (m + 4)) < Fin.last (m + 3) := Fin.lt_def.mpr (by simp)
  obtain ⟨σ, hσ, huniq⟩ := existsUnique_hornFilling hnm2 1 h0_3 hl_3 (Subcomplex.homOfLE hΛ ≫ β)
  refine ⟨σ, ?_, fun τ hτ ↦ huniq τ (by rw [← hτ, ← Category.assoc, Subcomplex.homOfLE_ι])⟩
  -- Step 2: Every face `j ≠ 1` agrees with `β` directly from `hσ`.
  have hface (j : Fin (m + 4)) (hj : j ≠ 1) : stdSimplex.δ j ≫ σ = boundary.ι j ≫ β := by
    have hij : horn.ι 1 j hj ≫ Subcomplex.homOfLE hΛ = boundary.ι j := by
      rw [← cancel_mono (∂Δ[m + 3]).ι]; simp
    rw [← horn.ι_ι_assoc 1 j hj, hσ, ← Category.assoc, hij]
  -- Step 3: For `j = 1`, verify agreement on `∂Δ[m + 2]` and conclude via `Λ[m + 2,
  -- 1]`-extensionality.
  refine boundary.hom_ext fun j ↦ ?_
  by_cases hj : j = 1
  · subst hj
    rw [boundary.ι_ι_assoc]
    have hΛ2 : (Λ[m + 2, 1] : (Δ[m + 2] : _root_.SSet.{u}).Subcomplex) ≤ ∂Δ[m + 2] :=
      horn_le_boundary 1
    refine hom_ext_of_innerHorn hnm1 (i := 1) (Fin.lt_def.mpr (by simp))
      (Fin.lt_def.mpr (by simp)) ?_
    rw [← Subcomplex.homOfLE_ι hΛ2, Category.assoc, Category.assoc]
    congr 1
    refine boundary.hom_ext fun k ↦ ?_
    rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc]
    obtain rfl | hk := eq_or_ne k 0
    · have hcompat := (boundary.IsCompatible.of_hom β).δ_pred_comp (0 : Fin (m + 4)) 1 h0_3
      simp only [Fin.castPred_zero,
        show (1 : Fin (m + 4)).pred (Fin.ne_zero_of_lt h0_3) = 0 from rfl] at hcompat
      have hδ0 : (stdSimplex.δ (0 : Fin (m + 3)) : (Δ[m + 1] : _root_.SSet.{u}) ⟶ Δ[m + 2]) ≫
          stdSimplex.δ 1 = stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
        (stdSimplex.δ_comp_δ_self (n := m + 1) (i := 0)).symm
      rw [← Category.assoc, hδ0, Category.assoc, hface 0 (by simp), hcompat]
    · obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero hk
      have h1k : (1 : Fin (m + 4)) < k'.succ.succ := Fin.lt_def.mpr (by simp)
      have hcompat := (boundary.IsCompatible.of_hom β).δ_pred_comp 1 k'.succ.succ h1k
      have hpred : k'.succ.succ.pred (Fin.ne_zero_of_lt h1k) = k'.succ := by ext; simp
      have hcast : (1 : Fin (m + 4)).castPred (Fin.ne_last_of_lt h1k) = 1 := by ext; simp
      rw [hpred, hcast] at hcompat
      have hδ : (stdSimplex.δ k'.succ : (Δ[m + 1] : _root_.SSet.{u}) ⟶ Δ[m + 2]) ≫
          stdSimplex.δ 1 = stdSimplex.δ 1 ≫ stdSimplex.δ k'.succ.succ :=
        (stdSimplex.δ_comp_δ (n := m + 1) (i := 1) (j := k'.succ) (Fin.le_def.mpr (by simp))).symm
      have hne1 : k'.succ.succ ≠ (1 : Fin (m + 4)) := fun heq ↦ by
        have hv := congrArg Fin.val heq
        simp only [Fin.val_succ, Fin.val_one] at hv; omega
      rw [← Category.assoc, hδ, Category.assoc, hface k'.succ.succ hne1, ← hcompat]
  · rw [boundary.ι_ι_assoc, hface j hj]

/-- The category structure on `ULift.{u} Limits.WalkingParallelPair` lifted from
`Limits.WalkingParallelPair`. -/
local instance instCategoryULiftWalkingParallelPair :
    Category.{0} (ULift.{u} Limits.WalkingParallelPair) :=
  uliftCategory Limits.WalkingParallelPair

/-- The nerve of `ULift.{u} Limits.WalkingParallelPair` has at least two distinct vertices. -/
local instance instNontrivialNerveULiftWalkingParallelPairObjZero :
    Nontrivial ((nerve (ULift.{u} Limits.WalkingParallelPair)) _⦋0⦌) :=
  ⟨nerveEquiv.symm ⟨.zero⟩, nerveEquiv.symm ⟨.one⟩, fun h ↦ by
    have h' := congrArg ULift.down (nerveEquiv.symm.injective h)
    cases h'⟩

/-- The nerve of `ULift.{u} Limits.WalkingParallelPair` is a `0`-truncated quasicategory. -/
local instance instIsTruncatedQuasicategoryZeroNerveULiftWalkingParallelPair :
    IsTruncatedQuasicategory (nerve (ULift.{u} Limits.WalkingParallelPair)) 0 :=
  IsTruncatedQuasicategory.of_isStrictSegal _ 0

/-- **Sharpness at `n = 0`**: the `0`-truncated quasicategory
`nerve (ULift.{u} Limits.WalkingParallelPair)` is not `1`-coskeletal, because the boundary
`∂Δ[2] ⟶ nerve (ULift WalkingParallelPair)` with faces `(id_1, right, left)` admits no `2`-simplex
filler. -/
theorem not_isCoskeletal_one_nerve_ulift_walkingParallelPair :
    ¬ SimplicialObject.IsCoskeletal (nerve (ULift.{u} Limits.WalkingParallelPair)) 1 := by
  intro hcosk
  let P := ULift.{u} Limits.WalkingParallelPair
  let v₀ : P := ⟨.zero⟩
  let v₁ : P := ⟨.one⟩
  let f₀₁ : v₀ ⟶ v₁ := Limits.WalkingParallelPairHom.left
  let g₀₁ : v₀ ⟶ v₁ := Limits.WalkingParallelPairHom.right
  let id₁ : v₁ ⟶ v₁ := 𝟙 v₁
  let e₀ : (nerve P) _⦋1⦌ := (nerve.edgeMk id₁).edge
  let e₁ : (nerve P) _⦋1⦌ := (nerve.edgeMk g₀₁).edge
  let e₂ : (nerve P) _⦋1⦌ := (nerve.edgeMk f₀₁).edge
  let faceMap : Fin 3 → (Δ[1] ⟶ nerve P) := fun j ↦ match j with
    | 0 => yonedaEquiv.symm e₀
    | 1 => yonedaEquiv.symm e₁
    | 2 => yonedaEquiv.symm e₂
  have hcompat : boundary.IsCompatible faceMap := by
    rw [boundary.isCompatible_iff]; intro j k hjk
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k
    all_goals first
      | exact absurd hjk (by decide)
      | (rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ComposableArrows.ext₀ rfl)
  obtain ⟨σ, hσ, -⟩ := existsUnique_boundary_extension_of_isCoskeletal (k := 1) (r := 2)
    (by omega) hcompat.desc
  have hface (j : Fin 3) : (nerve P).δ j (yonedaEquiv σ) = yonedaEquiv (faceMap j) := by
    have hj := congrArg yonedaEquiv (boundary.ι j ≫= hσ)
    rwa [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, hcompat.ι_desc] at hj
  have hd0 : (nerve P).δ 0 (yonedaEquiv σ) = e₀ :=
    (hface 0).trans (Equiv.apply_symm_apply yonedaEquiv e₀)
  have hd1 : (nerve P).δ 1 (yonedaEquiv σ) = e₁ :=
    (hface 1).trans (Equiv.apply_symm_apply yonedaEquiv e₁)
  have hd2 : (nerve P).δ 2 (yonedaEquiv σ) = e₂ :=
    (hface 2).trans (Equiv.apply_symm_apply yonedaEquiv e₂)
  have hcs : Edge.CompStruct (nerve.edgeMk f₀₁) (nerve.edgeMk id₁) (nerve.edgeMk g₀₁) :=
    Edge.CompStruct.mk (yonedaEquiv σ) hd2 hd0 hd1
  have heq : Limits.WalkingParallelPairHom.left = Limits.WalkingParallelPairHom.right := by
    have hcomp := (nerve.nonempty_compStruct_iff f₀₁ id₁ g₀₁).mp ⟨hcs⟩
    rwa [Category.comp_id] at hcomp
  cases heq

end Coskeletality

/-! ### Permanence of `n`-Truncated Quasicategories -/

section Permanence

/-- If `X` is an `n`-truncated quasicategory, then its opposite `X.op` is an `n`-truncated
quasicategory. -/
instance instIsTruncatedQuasicategoryOp (X : _root_.SSet.{u}) (n : ℕ)
    [IsTruncatedQuasicategory X n] :
    IsTruncatedQuasicategory X.op n where
  existsUnique_hornFilling m hnm i h0 hl σ₀ := by
    have h0_rev : 0 < i.rev := by rw [← Fin.rev_last, Fin.rev_lt_rev]; exact hl
    have hl_rev : i.rev < Fin.last m := by rw [← Fin.rev_zero, Fin.rev_lt_rev]; exact h0
    let eX : opFunctor.obj X.op ≅ X := opFunctorCompOpFunctorIso.app X
    let σ₀' : (Λ[m, i.rev] : _root_.SSet.{u}) ⟶ X :=
      (horn.opIso m i).inv ≫ opFunctor.map σ₀ ≫ eX.hom
    obtain ⟨g, hg, huniq⟩ :=
      IsTruncatedQuasicategory.existsUnique_hornFilling hnm i.rev h0_rev hl_rev σ₀'
    let τ : Δ[m] ⟶ X.op :=
      opFunctor.preimage ((stdSimplex.opIso ⦋m⦌).hom ≫ g ≫ eX.inv)
    have hmap_τ : opFunctor.map τ = (stdSimplex.opIso ⦋m⦌).hom ≫ g ≫ eX.inv :=
      opFunctor.map_preimage _
    refine ⟨τ, ?_, fun τ' hτ' ↦ ?_⟩
    · apply opFunctor.map_injective
      rw [opFunctor.map_comp, hmap_τ, ← Category.assoc, ← horn.opIso_hom_ι, Category.assoc,
        ← Category.assoc Λ[m, i.rev].ι, hg]
      dsimp [σ₀']
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    · have hg' :
          Λ[m, i.rev].ι ≫ ((stdSimplex.opIso ⦋m⦌).inv ≫ opFunctor.map τ' ≫ eX.hom) = σ₀' := by
        rw [← Category.assoc Λ[m, i.rev].ι, ← horn.opIso_inv_opFunctor_map_ι,
          Category.assoc (horn.opIso m i).inv, ← Category.assoc (opFunctor.map Λ[m, i].ι),
          ← opFunctor.map_comp, hτ']
      have heq := huniq _ hg'
      apply opFunctor.map_injective
      rw [hmap_τ, ← heq]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `X.op` is an `n`-truncated quasicategory iff `X` is an `n`-truncated quasicategory. -/
theorem isTruncatedQuasicategory_op_iff (X : _root_.SSet.{u}) (n : ℕ) :
    IsTruncatedQuasicategory X.op n ↔ IsTruncatedQuasicategory X n :=
  ⟨fun _ ↦ IsTruncatedQuasicategory.of_iso (opFunctorCompOpFunctorIso.app X) (X := X.op.op),
    fun _ ↦ inferInstance⟩

private lemma isTruncatedQuasicategory_of_mono {Y X : _root_.SSet.{u}} {n : ℕ} (j : Y ⟶ X)
    [Mono j] [Quasicategory Y] [IsTruncatedQuasicategory X n] : IsTruncatedQuasicategory Y n where
  existsUnique_hornFilling _ hnm i h0 hl σ₀ := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hl σ₀
    refine ⟨σ, hσ.symm, fun τ hτ ↦ (cancel_mono j).mp ?_⟩
    exact IsTruncatedQuasicategory.hom_ext_of_innerHorn hnm h0 hl
      (by rw [← Category.assoc, ← Category.assoc, hτ, ← hσ])

/-- The maximal Kan core `(X.core : SSet.{u})` of an `n`-truncated quasicategory is an
`n`-truncated quasicategory. -/
instance instIsTruncatedQuasicategoryCore (X : _root_.SSet.{u}) (n : ℕ)
    [IsTruncatedQuasicategory X n] :
    IsTruncatedQuasicategory (X.core : _root_.SSet.{u}) n :=
  isTruncatedQuasicategory_of_mono X.core.ι

/-- For any vertex predicate `P : X _⦋0⦌ → Prop`, the full enhanced subcategory
`(X.fullEnhancedSubcategory P : SSet.{u})` of an `n`-truncated quasicategory `X` is an
`n`-truncated quasicategory. -/
instance instIsTruncatedQuasicategoryFullEnhancedSubcategory (X : _root_.SSet.{u}) (n : ℕ)
    (P : X _⦋0⦌ → Prop) [IsTruncatedQuasicategory X n] :
    IsTruncatedQuasicategory (X.fullEnhancedSubcategory P : _root_.SSet.{u}) n :=
  isTruncatedQuasicategory_of_mono (X.fullEnhancedSubcategory P).ι

/-- The Cartesian monoidal product `X ⊗ Y` of two `n`-truncated quasicategories is an `n`-truncated
quasicategory. -/
instance instIsTruncatedQuasicategoryTensor (X Y : _root_.SSet.{u}) (n : ℕ)
    [IsTruncatedQuasicategory X n] [IsTruncatedQuasicategory Y n] :
    IsTruncatedQuasicategory (X ⊗ Y) n where
  existsUnique_hornFilling _ hnm i h0 hl σ₀ := by
    obtain ⟨σ₁, hσ₁, huniq₁⟩ :=
      IsTruncatedQuasicategory.existsUnique_hornFilling hnm i h0 hl (σ₀ ≫ fst X Y)
    obtain ⟨σ₂, hσ₂, huniq₂⟩ :=
      IsTruncatedQuasicategory.existsUnique_hornFilling hnm i h0 hl (σ₀ ≫ snd X Y)
    refine ⟨lift σ₁ σ₂, ?_, fun τ hτ ↦ ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hσ₁]
      · rw [Category.assoc, lift_snd, hσ₂]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
        exact huniq₁ (τ ≫ fst X Y) (by change Λ[_, i].ι ≫ τ ≫ _ = _; rw [← Category.assoc, hτ])
      · rw [lift_snd]
        exact huniq₂ (τ ≫ snd X Y) (by change Λ[_, i].ι ≫ τ ≫ _ = _; rw [← Category.assoc, hτ])

/-- The categorical binary product `Limits.prod X Y` of two `n`-truncated quasicategories is an
`n`-truncated quasicategory. -/
instance instIsTruncatedQuasicategoryProd (X Y : _root_.SSet.{u}) (n : ℕ)
    [IsTruncatedQuasicategory X n] [IsTruncatedQuasicategory Y n] :
    IsTruncatedQuasicategory (Limits.prod X Y) n where
  existsUnique_hornFilling _ hnm i h0 hl σ₀ := by
    obtain ⟨σ₁, hσ₁, huniq₁⟩ :=
      IsTruncatedQuasicategory.existsUnique_hornFilling hnm i h0 hl (σ₀ ≫ Limits.prod.fst)
    obtain ⟨σ₂, hσ₂, huniq₂⟩ :=
      IsTruncatedQuasicategory.existsUnique_hornFilling hnm i h0 hl (σ₀ ≫ Limits.prod.snd)
    refine ⟨Limits.prod.lift σ₁ σ₂, ?_, fun τ hτ ↦ ?_⟩
    · apply Limits.prod.hom_ext
      · rw [Category.assoc, Limits.prod.lift_fst, hσ₁]
      · rw [Category.assoc, Limits.prod.lift_snd, hσ₂]
    · apply Limits.prod.hom_ext
      · rw [Limits.prod.lift_fst]
        exact huniq₁ (τ ≫ Limits.prod.fst)
          (by change Λ[_, i].ι ≫ τ ≫ _ = _; rw [← Category.assoc, hτ])
      · rw [Limits.prod.lift_snd]
        exact huniq₂ (τ ≫ Limits.prod.snd)
          (by change Λ[_, i].ι ≫ τ ≫ _ = _; rw [← Category.assoc, hτ])

section InternalHomPermanence

private lemma extend_unique_along_finite_rankFunction {A_amb C : _root_.SSet.{u}}
    {A : A_amb.Subcomplex} {P : A.Pairing} [P.IsProper] [Finite P.II] (rf : P.RankFunction ℕ)
    (hcell : ∀ (j : ℕ) (c : rf.Cell j) (h₁ h₂ : Δ[c.dim + 1] ⟶ C),
      c.horn.ι ≫ h₁ = c.horn.ι ≫ h₂ → h₁ = h₂)
    {W₁ W₂ : A_amb ⟶ C} (hw : A.ι ≫ W₁ = A.ι ≫ W₂) : W₁ = W₂ := by
  -- Step 1: Propagate agreement of `W₁` and `W₂` inductively through all filtration stages.
  have hstep : ∀ k : ℕ, (rf.filtration k).ι ≫ W₁ = (rf.filtration k).ι ≫ W₂ := fun k ↦ by
    induction k with
    | zero =>
      let e₀ : (rf.filtration 0 : _root_.SSet.{u}) ≅ (A : _root_.SSet.{u}) :=
        Subcomplex.eqToIso rf.filtration_bot
      have hbot : e₀.inv ≫ (rf.filtration 0).ι = A.ι := by simp [e₀]
      apply (cancel_epi e₀.inv).mp
      rw [← Category.assoc, ← Category.assoc, hbot, hw]
    | succ k ih =>
      let g₁ : (rf.filtration (Order.succ k) : _root_.SSet.{u}) ⟶ C :=
        (rf.filtration (k + 1)).ι ≫ W₁
      let g₂ : (rf.filtration (Order.succ k) : _root_.SSet.{u}) ⟶ C :=
        (rf.filtration (k + 1)).ι ≫ W₂
      change g₁ = g₂
      refine (rf.isPushout k).hom_ext ?_ ?_
      · change Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) ≫
            (rf.filtration (k + 1)).ι ≫ W₁ =
          Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) ≫
            (rf.filtration (k + 1)).ι ≫ W₂
        rw [Subcomplex.homOfLE_ι_assoc, Subcomplex.homOfLE_ι_assoc, ih]
      · ext c : 1
        have hsq : c.horn.ι ≫ c.ιSigmaStdSimplex ≫ rf.b k =
            c.mapHorn ≫ Subcomplex.homOfLE (rf.filtration_monotone (Order.le_succ k)) := by
          rw [← Subcomplex.Pairing.RankFunction.Cell.ι_m_assoc, ← (rf.isPushout k).w,
            Subcomplex.Pairing.RankFunction.Cell.ι_t_assoc]
        have hhorn : c.horn.ι ≫ (c.ιSigmaStdSimplex ≫ rf.b k ≫ g₁) =
            c.horn.ι ≫ (c.ιSigmaStdSimplex ≫ rf.b k ≫ g₂) := by
          have h1 : (c.horn.ι ≫ c.ιSigmaStdSimplex ≫ rf.b k) ≫ g₁ =
              (c.horn.ι ≫ c.ιSigmaStdSimplex ≫ rf.b k) ≫ g₂ := by
            rw [hsq, Category.assoc, Category.assoc]
            change c.mapHorn ≫ Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) ≫
                (rf.filtration (k + 1)).ι ≫ W₁ =
              c.mapHorn ≫ Subcomplex.homOfLE (rf.filtration_monotone (Nat.le_succ k)) ≫
                (rf.filtration (k + 1)).ι ≫ W₂
            rw [Subcomplex.homOfLE_ι_assoc, Subcomplex.homOfLE_ι_assoc, ih]
          simpa only [Category.assoc] using h1
        exact hcell k c _ _ hhorn
  -- Step 2: By finiteness of `P.II`, the filtration reaches `⊤` at a finite stage `K`.
  let instFintypeII : Fintype P.II := Fintype.ofFinite P.II
  let K : ℕ := Finset.univ.sup rf.rank + 1
  have htop : rf.filtration K = ⊤ := by
    rw [← rf.iSup_filtration]
    refine le_antisymm (le_iSup rf.filtration K) (iSup_le fun i ↦ ?_)
    rw [rf.filtration_def]
    refine sup_le (rf.le_filtration K) (iSup₂_le fun j _ ↦ iSup_le fun c ↦ ?_)
    have hj : rf.rank c.s ≤ Finset.univ.sup rf.rank := Finset.le_sup (Finset.mem_univ c.s)
    have hcj : rf.rank c.s = j := c.rank_s
    exact rf.subcomplex_le_filtration c (by omega)
  let eTop := (Subcomplex.eqToIso htop).hom ≫ (Subcomplex.topIso A_amb).hom
  have hι : eTop = (rf.filtration K).ι := by simp [eTop]
  apply (cancel_epi eTop).mp
  rw [hι]
  exact hstep K

private lemma type₁_dim_ge {m : ℕ} (k : Fin (m + 1)) (r : ℕ)
    (s : prodStdSimplex.pairingCore.Type₁.{u} k r) : m ≤ s.d := by
  have hsurj : Function.Surjective
      ((s.x.cast s.hd).simplex.1 : Fin (s.d + 2) → Fin (m + 2)) := fun i ↦ by
    by_cases hi : i = k.castSucc
    · subst hi; exact ⟨s.index.castSucc, s.isIndex.simplex_fst_castSucc⟩
    · exact prodStdSimplex.pairingCore.mem_range_left s.x s.hd i hi
  have hcard : Fintype.card (Fin (m + 2)) ≤ Fintype.card (Fin (s.d + 2)) :=
    Fintype.card_le_of_surjective _ hsurj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma unionProd_hom_ext_of_isTruncatedQuasicategory {X : _root_.SSet.{u}} {n m : ℕ}
    [IsTruncatedQuasicategory X n] (hnm : n < m + 2) (k : Fin (m + 1)) (r : ℕ)
    {W₁ W₂ : (Δ[m + 2] : _root_.SSet.{u}) ⊗ Δ[r] ⟶ X}
    (hw : (Subcomplex.unionProd Λ[m + 2, k.succ.castSucc] ∂Δ[r]).ι ≫ W₁ =
      (Subcomplex.unionProd Λ[m + 2, k.succ.castSucc] ∂Δ[r]).ι ≫ W₂) : W₁ = W₂ := by
  let PC := prodStdSimplex.pairingCore.{u} k.succ r
  let P := PC.pairing
  have hfinN : Finite (Subcomplex.unionProd.{u} Λ[m + 2, k.succ.castSucc] ∂Δ[r]).N :=
    Finite.of_injective Subcomplex.N.toN fun _ _ h ↦ (Subcomplex.N.ext_iff _ _).2 h
  have hfinII : Finite P.II := Subtype.finite
  refine extend_unique_along_finite_rankFunction P.rankFunction (fun j c h₁ h₂ hh ↦ ?_) hw
  obtain ⟨s, hs_eq⟩ := PC.equivII.surjective c.s
  have hd_eq : c.dim = s.d := by change c.s.val.dim = s.d; rw [← hs_eq]; rfl
  have hm_le : m + 1 ≤ s.d := type₁_dim_ge k.succ r s
  have hnc : n < c.dim + 1 := by omega
  have h0 : 0 < c.index := Fin.pos_iff_ne_zero.mpr (Subcomplex.Pairing.IsInner.ne_zero c.s _)
  have hl : c.index < Fin.last (c.dim + 1) :=
    Fin.lt_last_iff_ne_last.mpr (Subcomplex.Pairing.IsInner.ne_last c.s _)
  exact IsTruncatedQuasicategory.hom_ext_of_innerHorn hnc h0 hl hh

private lemma hom_ext_of_stdSimplex {Y X : _root_.SSet.{u}} {f₁ f₂ : Y ⟶ X}
    (h : ∀ (r : ℕ) (κ : Δ[r] ⟶ Y), κ ≫ f₁ = κ ≫ f₂) : f₁ = f₂ := by
  refine _root_.SSet.hom_ext fun ⟨d⟩ ↦ ?_
  induction d using SimplexCategory.rec with | _ r =>
  ext y
  have hy := h r (yonedaEquiv.symm y)
  have h1 := congrArg (yonedaEquiv.{u} ·) hy
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1

private lemma hom_tensor_eq_lift_whiskerLeft {A B : _root_.SSet.{u}} {q : ℕ} (φ : Δ[q] ⟶ A ⊗ B) :
    φ = lift (φ ≫ fst A B) (𝟙 Δ[q]) ≫ (A ◁ (φ ≫ snd A B)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerLeft_fst, lift_fst]
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp]

private lemma tensor_hom_ext_of_stdSimplex {A K X : _root_.SSet.{u}} {W₁ W₂ : A ⊗ K ⟶ X}
    (h : ∀ (r : ℕ) (κ : Δ[r] ⟶ K), (A ◁ κ) ≫ W₁ = (A ◁ κ) ≫ W₂) : W₁ = W₂ := by
  refine hom_ext_of_stdSimplex fun r φ ↦ ?_
  rw [hom_tensor_eq_lift_whiskerLeft φ, Category.assoc, Category.assoc, h r (φ ≫ snd A K)]

private lemma whiskerLeft_stdSimplex_comp_eq_of_whiskerRight_horn
    {K X : _root_.SSet.{u}} {n m' : ℕ} [IsTruncatedQuasicategory X n]
    (hnm : n < m' + 2) (k : Fin (m' + 1)) {W₁ W₂ : (Δ[m' + 2] : _root_.SSet.{u}) ⊗ K ⟶ X}
    (hw_horn : (Λ[m' + 2, k.succ.castSucc].ι ▷ K) ≫ W₁ =
      (Λ[m' + 2, k.succ.castSucc].ι ▷ K) ≫ W₂) :
    ∀ (r : ℕ) (κ : Δ[r] ⟶ K),
      ((Δ[m' + 2] : _root_.SSet.{u}) ◁ κ) ≫ W₁ = ((Δ[m' + 2] : _root_.SSet.{u}) ◁ κ) ≫ W₂ := by
  intro r
  induction r with
  | zero =>
    -- Step 1: At `r = 0`, `∂Δ[0]` is empty, so agreement on the horn slice suffices.
    intro κ
    refine unionProd_hom_ext_of_isTruncatedQuasicategory hnm k 0 ?_
    refine (Subcomplex.unionProd.isPushout Λ[m' + 2, k.succ.castSucc] ∂Δ[0]).hom_ext ?_ ?_
    · rw [Subcomplex.unionProd.ι₁_ι_assoc, Subcomplex.unionProd.ι₁_ι_assoc]
      refine hom_ext_of_stdSimplex fun q φ ↦ ?_
      exfalso
      have hx := (yonedaEquiv (φ ≫ snd Δ[m' + 2] (∂Δ[0] : _root_.SSet.{u}))).2
      simp at hx
    · rw [Subcomplex.unionProd.ι₂_ι_assoc, Subcomplex.unionProd.ι₂_ι_assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc, hw_horn]
  | succ r ih =>
    -- Step 2: At `r + 1`, every simplex of `∂Δ[r + 1]` factors through a codimension-`1` face.
    intro κ
    refine unionProd_hom_ext_of_isTruncatedQuasicategory hnm k (r + 1) ?_
    refine (Subcomplex.unionProd.isPushout Λ[m' + 2, k.succ.castSucc] ∂Δ[r + 1]).hom_ext ?_ ?_
    · rw [Subcomplex.unionProd.ι₁_ι_assoc, Subcomplex.unionProd.ι₁_ι_assoc]
      refine hom_ext_of_stdSimplex fun q φ ↦ ?_
      let α : Δ[q] ⟶ Δ[m' + 2] := φ ≫ fst _ _
      let β : Δ[q] ⟶ (∂Δ[r + 1] : _root_.SSet.{u}) := φ ≫ snd _ _
      have hβ : ((Δ[m' + 2] : _root_.SSet.{u}) ◁ β) ≫
          ((Δ[m' + 2] : _root_.SSet.{u}) ◁ ∂Δ[r + 1].ι) ≫
          ((Δ[m' + 2] : _root_.SSet.{u}) ◁ κ) ≫ W₁ =
        ((Δ[m' + 2] : _root_.SSet.{u}) ◁ β) ≫
          ((Δ[m' + 2] : _root_.SSet.{u}) ◁ ∂Δ[r + 1].ι) ≫
          ((Δ[m' + 2] : _root_.SSet.{u}) ◁ κ) ≫ W₂ := by
        let b := yonedaEquiv β
        obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range b.1).mp b.2
        have hfac := SimplexCategory.factor_δ_spec (stdSimplex.objEquiv b.1) j
          (fun t ht ↦ hj ⟨t, ht⟩)
        let ψ : ⦋q⦌ ⟶ ⦋r⦌ := SimplexCategory.factor_δ (stdSimplex.objEquiv b.1) j
        have hβι : β ≫ ∂Δ[r + 1].ι = stdSimplex.map ψ ≫ stdSimplex.δ j := by
          apply yonedaEquiv.injective
          apply stdSimplex.objEquiv.injective
          have h1 : yonedaEquiv (β ≫ ∂Δ[r + 1].ι) = b.1 := (Subcomplex.yonedaEquiv_coe β).symm
          have h2 : yonedaEquiv (stdSimplex.{u}.map ψ ≫ stdSimplex.δ j) =
              stdSimplex.objEquiv.symm (ψ ≫ SimplexCategory.δ j) := by
            rw [show stdSimplex.{u}.δ j = stdSimplex.map (SimplexCategory.δ j) from rfl,
              ← stdSimplex.map_comp, yonedaEquiv_map]
          rw [h1, h2, Equiv.apply_symm_apply, hfac]
        have hfactor : ∀ W : (Δ[m' + 2] : _root_.SSet.{u}) ⊗ K ⟶ X,
            ((Δ[m' + 2] : _root_.SSet.{u}) ◁ β) ≫ ((Δ[m' + 2] : _root_.SSet.{u}) ◁ ∂Δ[r + 1].ι) ≫
              ((Δ[m' + 2] : _root_.SSet.{u}) ◁ κ) ≫ W =
            ((Δ[m' + 2] : _root_.SSet.{u}) ◁ stdSimplex.map ψ) ≫
              (((Δ[m' + 2] : _root_.SSet.{u}) ◁ (stdSimplex.δ j ≫ κ)) ≫ W) := fun W ↦ by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, hβι,
            ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
            MonoidalCategory.whiskerLeft_comp_assoc]
        rw [hfactor W₁, hfactor W₂, ih (stdSimplex.δ j ≫ κ)]
      rw [hom_tensor_eq_lift_whiskerLeft φ, Category.assoc, Category.assoc]
      exact lift α (𝟙 Δ[q]) ≫= hβ
    · rw [Subcomplex.unionProd.ι₂_ι_assoc, Subcomplex.unionProd.ι₂_ι_assoc,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc, hw_horn]

/-- For any simplicial set `K` and `n`-truncated quasicategory `X`, the functor simplicial set
`(ihom K).obj X` is an `n`-truncated quasicategory. -/
instance instIsTruncatedQuasicategoryIhom (K X : _root_.SSet.{u}) (n : ℕ)
    [IsTruncatedQuasicategory X n] : IsTruncatedQuasicategory ((ihom K).obj X) n where
  existsUnique_hornFilling m hnm i h0 hl σ₀ := by
    obtain _ | _ | m' := m
    · exact absurd h0 (not_lt_of_ge (Fin.le_last i))
    · fin_cases i; exacts [absurd h0 (lt_irrefl _), absurd hl (lt_irrefl _)]
    · obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hl σ₀
      refine ⟨σ, hσ.symm, fun τ hτ ↦ ?_⟩
      obtain ⟨i₁, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hl)
      obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero
        (Fin.ne_zero_of_lt (show 0 < i₁ from Fin.val_pos_iff.mp h0))
      have hcomm : Λ[m' + 2, k.succ.castSucc].ι ≫ τ = Λ[m' + 2, k.succ.castSucc].ι ≫ σ :=
        hτ.trans hσ
      apply uncurry_injective
      apply (cancel_epi (β_ (Δ[m' + 2] : _root_.SSet.{u}) K).hom).mp
      let W₁ : (Δ[m' + 2] : _root_.SSet.{u}) ⊗ K ⟶ X := (β_ _ K).hom ≫ uncurry τ
      let W₂ : (Δ[m' + 2] : _root_.SSet.{u}) ⊗ K ⟶ X := (β_ _ K).hom ≫ uncurry σ
      change W₁ = W₂
      let jh : (Λ[m' + 2, k.succ.castSucc] : _root_.SSet.{u}) ⟶ Δ[m' + 2] :=
        Λ[m' + 2, k.succ.castSucc].ι
      have hw_horn : (jh ▷ K) ≫ W₁ = (jh ▷ K) ≫ W₂ := by
        dsimp [W₁, W₂]
        rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_left,
          Category.assoc, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left, hcomm]
      exact tensor_hom_ext_of_stdSimplex
        (whiskerLeft_stdSimplex_comp_eq_of_whiskerRight_horn hnm k hw_horn)

end InternalHomPermanence

end Permanence

/-! ### Separation on `singReal` -/

/-- **Separation**: `SSet.singReal` is a Kan complex with continuum-many vertices that is not a
`1`-truncated quasicategory. -/
theorem not_isTruncatedQuasicategory_one_singReal : ¬ IsTruncatedQuasicategory singReal.{u} 1 := by
  rw [isTruncatedQuasicategory_one_iff_isStrictSegal]
  exact not_isStrictSegal_singReal

/-- `SSet.singReal` is not a `0`-truncated quasicategory. -/
theorem not_isTruncatedQuasicategory_zero_singReal : ¬ IsTruncatedQuasicategory singReal.{u} 0 := by
  rw [isTruncatedQuasicategory_zero_iff_isStrictSegal]
  exact not_isStrictSegal_singReal

end PaperLib.SSet
