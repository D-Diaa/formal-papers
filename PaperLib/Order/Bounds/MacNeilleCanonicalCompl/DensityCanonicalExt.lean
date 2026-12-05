module

public import PaperLib.Order.CompleteLattice.CanonicalExtension
public import PaperLib.Order.PartialOrder.DedekindMacNeilleSzpilrajn.MacNeilleSzpilrajn
public import PaperLib.Order.Lattice.CanonicalExtension.Defs
public import PaperLib.Order.Lattice.Orthoposet.Basic
public import Mathlib.Order.Heyting.Regular

import PaperLib.Logic.NonClassical.OrthomodularLattice
import PaperLib.Order.CompleteLattice.CompleteIrreducible
import PaperLib.Order.Lattice.CanonicalExtension.Basic
import PaperLib.Order.Lattice.MacNeilleCompletion
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.Atoms
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Lattice
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Join/Meet-Density, Completions of Heyting/Orthoposets, and Canonical Extension Smoothness

Developed under standard Lean axioms: (1) Banaschewski–Schmidt uniqueness,
`dedekindCut_principal_isLUB`, `dedekindCut_principal_isGLB`, and `DedekindCut L ≃o L`;
(2) scoped `dedekindCutFrame`, Glivenko equivalence, `FunayamaSublattice`, and orthoposets;
(3) Gehrke–Jónsson uniqueness, `CanonicalExt L ≃o CanonicalExtension L`, `(σ, π)`-smoothness,
and a non-smooth monotone counterexample.

## Main declarations

- **Banaschewski–Schmidt density**:
  `Order.PreorderRollerMacNeille.dedekindCutOrderIsoDedekindMacNeilleCut`,
  `dedekindCut_principal_isSupDense`, `dedekindCut_principal_isInfDense`,
  `dedekindCut_principal_isLUB`, `dedekindCut_principal_isGLB`,
  `macNeilleCompletion_uniqueJoinMeetDense_iso`, `dedekindCutOrderIsoSelf`.
- **Heyting, Funayama & orthoposets**: `dedekindCutHImp`, `dedekindCutFrame`,
  `dedekindCutRegularOrderIso`, `dedekindCutCompleteBooleanAlgebra`, `FunayamaSublattice`,
  `funayama_dedekindCut_not_distribLattice`, `dedekindCutOrthoCompl`, `dedekindCutOrtholattice`,
  `macNeilleCompletion_booleanIff_atomicOrOrthocomp`.
- **Canonical extension uniqueness & smoothness**: `jonssonTarski_canonicalExt_compactDenseUnique`,
  `canonicalExtOrderIsoCanonicalExtension`, `canonSigmaExt`, `canonPiExt`,
  `canonSigmaExt_eq_canonPiExt_of_supBotHom`, `canonSigmaExt_eq_canonPiExt_of_infTopHom`,
  `canonExtCompleteLatticeHom`, `RatUnitInterval`, `exists_nonSmooth_monotone_canonicalExt`.
-/

public section

open Set OrderDual

universe u v w

namespace Order.PreorderRollerMacNeille

/-! ### Section 1: Banaschewski–Schmidt Characterization of Dedekind–MacNeille Completion -/

section BanaschewskiSchmidt
section PartialOrderPart
variable {P : Type u} [PartialOrder P]

variable (P) in
/-- Order isomorphism bridging `DedekindCut P` and `DedekindMacNeilleCut P`. -/
@[expose] noncomputable def dedekindCutOrderIsoDedekindMacNeilleCut :
    DedekindCut P ≃o PaperLib.Order.CantorSuccMacNeille.DedekindMacNeilleCut P :=
  (PaperLib.Order.CantorSuccMacNeille.dedekindMacNeilleCutOrderIsoDedekindCut P).symm

/-- `dedekindCutOrderIsoDedekindMacNeilleCut` maps `principal x` to `macNeilleEmbedding P x`. -/
@[simp, grind =] theorem dedekindCutOrderIsoDedekindMacNeilleCut_principal (x : P) :
    dedekindCutOrderIsoDedekindMacNeilleCut P (DedekindCut.principal x) =
      PaperLib.Order.CantorSuccMacNeille.macNeilleEmbedding P x := by
  rw [dedekindCutOrderIsoDedekindMacNeilleCut, OrderIso.symm_apply_eq,
    PaperLib.Order.CantorSuccMacNeille.dedekindMacNeilleCutOrderIsoDedekindCut_macNeilleEmbedding]

/-- Inverse of `dedekindCutOrderIsoDedekindMacNeilleCut` on `macNeilleEmbedding P x`. -/
@[simp, grind =] theorem dedekindCutOrderIsoDedekindMacNeilleCut_symm_macNeilleEmbedding (x : P) :
    (dedekindCutOrderIsoDedekindMacNeilleCut P).symm
      (PaperLib.Order.CantorSuccMacNeille.macNeilleEmbedding P x) = DedekindCut.principal x :=
  PaperLib.Order.CantorSuccMacNeille.dedekindMacNeilleCutOrderIsoDedekindCut_macNeilleEmbedding x

variable (P) in
/-- Principal cuts are join-dense in `DedekindCut P`. -/
theorem dedekindCut_principal_isSupDense :
    IsSupDense (Set.range (DedekindCut.principal : P → DedekindCut P)) :=
  isSupDense_iff.mpr fun A ↦ ⟨DedekindCut.principal '' A.left, Set.image_subset_range _ _,
    by simpa [sSup_image] using (DedekindCut.biSup_left_principal A).symm⟩

variable (P) in
/-- Principal cuts are meet-dense in `DedekindCut P`. -/
theorem dedekindCut_principal_isInfDense :
    IsInfDense (Set.range (DedekindCut.principal : P → DedekindCut P)) :=
  isInfDense_iff.mpr fun A ↦ ⟨DedekindCut.principal '' A.right, Set.image_subset_range _ _,
    by simpa [sInf_image] using (DedekindCut.biInf_right_principal A).symm⟩

/-- `DedekindCut.principal` preserves all existing least upper bounds (`IsLUB`) in `P`. -/
theorem dedekindCut_principal_isLUB {S : Set P} {x : P} (h : IsLUB S x) :
    IsLUB (DedekindCut.principal '' S) (DedekindCut.principal x) :=
  DedekindCut.isLUB_image_principal h

/-- `DedekindCut.principal` preserves all existing greatest lower bounds (`IsGLB`) in `P`. -/
theorem dedekindCut_principal_isGLB {S : Set P} {x : P} (h : IsGLB S x) :
    IsGLB (DedekindCut.principal '' S) (DedekindCut.principal x) :=
  DedekindCut.isGLB_image_principal h

end PartialOrderPart

section JoinMeetDenseIso
variable {P : Type u} {C : Type v} [PartialOrder P] [CompleteLattice C]

/-- Banaschewski–Schmidt isomorphism extending a join- and meet-dense embedding `f : P ↪o C`. -/
noncomputable def dedekindCutOrderIsoOfJoinMeetDense (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) : DedekindCut P ≃o C :=
  (dedekindCutOrderIsoDedekindMacNeilleCut P).trans
    (PaperLib.Order.CantorSuccMacNeille.macNeilleOrderIsoOfJoinMeetDense f hSup hInf)

/-- Explicit supremum evaluation of `dedekindCutOrderIsoOfJoinMeetDense`. -/
theorem dedekindCutOrderIsoOfJoinMeetDense_apply (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) (A : DedekindCut P) :
    dedekindCutOrderIsoOfJoinMeetDense f hSup hInf A = sSup (f '' A.left) := by
  change PaperLib.Order.CantorSuccMacNeille.macNeilleOrderIsoOfJoinMeetDense f hSup hInf _ = _
  rw [PaperLib.Order.CantorSuccMacNeille.macNeilleOrderIsoOfJoinMeetDense_apply]; congr 1

/-- `dedekindCutOrderIsoOfJoinMeetDense` agrees with `f` on principal cuts. -/
@[simp, grind =] theorem dedekindCutOrderIsoOfJoinMeetDense_principal (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f)) (x : P) :
    dedekindCutOrderIsoOfJoinMeetDense f hSup hInf (DedekindCut.principal x) = f x := by
  simp [dedekindCutOrderIsoOfJoinMeetDense]

/-- Any two order isomorphisms `DedekindCut P ≃o C` agreeing on all principal cuts coincide. -/
theorem dedekindCut_orderIso_eq_of_comp_principal {e₁ e₂ : DedekindCut P ≃o C}
    (h : ∀ x : P, e₁ (DedekindCut.principal x) = e₂ (DedekindCut.principal x)) : e₁ = e₂ :=
  RelIso.ext fun A ↦ by
    have hb : (dedekindCutOrderIsoDedekindMacNeilleCut P).symm.trans e₁ =
        (dedekindCutOrderIsoDedekindMacNeilleCut P).symm.trans e₂ :=
      PaperLib.Order.CantorSuccMacNeille.orderIso_eq_of_comp_macNeilleEmbedding fun x ↦ by
        change e₁ _ = e₂ _; simpa using h x
    simpa using congrArg (· (dedekindCutOrderIsoDedekindMacNeilleCut P A)) hb

/-- **Banaschewski–Schmidt characterization** of the Dedekind–MacNeille completion. -/
theorem macNeilleCompletion_uniqueJoinMeetDense_iso (f : P ↪o C) :
    (IsSupDense (Set.range f) ∧ IsInfDense (Set.range f)) ↔
      ∃! e : DedekindCut P ≃o C, ∀ x : P, e (DedekindCut.principal x) = f x := by
  constructor
  · rintro ⟨hSup, hInf⟩
    exact ⟨dedekindCutOrderIsoOfJoinMeetDense f hSup hInf,
      dedekindCutOrderIsoOfJoinMeetDense_principal f hSup hInf, fun e he ↦
        dedekindCut_orderIso_eq_of_comp_principal fun x ↦ by
          rw [he x, dedekindCutOrderIsoOfJoinMeetDense_principal]⟩
  · rintro ⟨e, he, -⟩
    have himg (S : Set P) : e '' (DedekindCut.principal '' S) = f '' S := by
      rw [← Set.image_comp]; ext y; simp [he]
    refine ⟨isSupDense_iff.mpr fun c ↦ ?_, isInfDense_iff.mpr fun c ↦ ?_⟩
    · have hlub := (e.isLUB_image).mpr <| by
        simpa [sSup_image, DedekindCut.biSup_left_principal] using
          isLUB_sSup (DedekindCut.principal '' (e.symm c).left)
      rw [himg] at hlub; exact ⟨f '' (e.symm c).left, Set.image_subset_range _ _, hlub.sSup_eq.symm⟩
    · have hglb := (e.isGLB_image).mpr <| by
        simpa [sInf_image, DedekindCut.biInf_right_principal] using
          isGLB_sInf (DedekindCut.principal '' (e.symm c).right)
      rw [himg] at hglb; exact ⟨f '' (e.symm c).right, Set.image_subset_range _ _,
        hglb.sInf_eq.symm⟩

/-- Every join-dense and meet-dense order embedding `f : P ↪o C` preserves existing `IsLUB`. -/
theorem isLUB_image_of_joinMeetDense (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f))
    {S : Set P} {x : P} (h : IsLUB S x) : IsLUB (f '' S) (f x) := by
  let e := dedekindCutOrderIsoOfJoinMeetDense f hSup hInf
  simpa [← Set.image_comp, e] using
    (e.isLUB_image (s := DedekindCut.principal '' S) (x := f x)).mpr <| by
      rw [← dedekindCutOrderIsoOfJoinMeetDense_principal f hSup hInf x, e.symm_apply_apply]
      exact dedekindCut_principal_isLUB h

/-- Every join-dense and meet-dense order embedding `f : P ↪o C` preserves existing `IsGLB`. -/
theorem isGLB_image_of_joinMeetDense (f : P ↪o C)
    (hSup : IsSupDense (Set.range f)) (hInf : IsInfDense (Set.range f))
    {S : Set P} {x : P} (h : IsGLB S x) : IsGLB (f '' S) (f x) := by
  let e := dedekindCutOrderIsoOfJoinMeetDense f hSup hInf
  simpa [← Set.image_comp, e] using
    (e.isGLB_image (s := DedekindCut.principal '' S) (x := f x)).mpr <| by
      rw [← dedekindCutOrderIsoOfJoinMeetDense_principal f hSup hInf x, e.symm_apply_apply]
      exact dedekindCut_principal_isGLB h

end JoinMeetDenseIso

/-- Any complete lattice `L` is canonically order-isomorphic to `DedekindCut L`. -/
noncomputable def dedekindCutOrderIsoSelf (L : Type u) [CompleteLattice L] : DedekindCut L ≃o L :=
  (dedekindCutOrderIsoDedekindMacNeilleCut L).trans
    (PaperLib.Order.CantorSuccMacNeille.macNeilleOrderIsoSelf L)

/-- `dedekindCutOrderIsoSelf L` maps `DedekindCut.principal x` to `x`. -/
@[simp, grind =] theorem dedekindCutOrderIsoSelf_principal {L : Type u} [CompleteLattice L]
    (x : L) : dedekindCutOrderIsoSelf L (DedekindCut.principal x) = x := by
  change PaperLib.Order.CantorSuccMacNeille.macNeilleOrderIsoSelf L
      (dedekindCutOrderIsoDedekindMacNeilleCut L (DedekindCut.principal x)) = x
  rw [dedekindCutOrderIsoDedekindMacNeilleCut_principal]
  exact PaperLib.Order.CantorSuccMacNeille.macNeilleOrderIsoOfJoinMeetDense_macNeilleEmbedding
    (OrderEmbedding.id L) _ _ x

/-- The inverse of `dedekindCutOrderIsoSelf L` is `DedekindCut.principal`. -/
@[simp, grind =] theorem dedekindCutOrderIsoSelf_symm_apply {L : Type u} [CompleteLattice L]
    (x : L) : (dedekindCutOrderIsoSelf L).symm x = DedekindCut.principal x :=
  (dedekindCutOrderIsoSelf L).injective (by simp)

/-- `dedekindCutOrderIsoSelf L` coincides with Mathlib's `DedekindCut.principalIso.symm`. -/
theorem dedekindCutOrderIsoSelf_eq_principalIso_symm (L : Type u) [CompleteLattice L] :
    dedekindCutOrderIsoSelf L = (DedekindCut.principalIso (α := L)).symm :=
  dedekindCut_orderIso_eq_of_comp_principal fun x ↦
    (dedekindCutOrderIsoSelf_principal x).trans
      ((DedekindCut.principalIso (α := L)).symm_apply_apply x).symm

end BanaschewskiSchmidt

/-! ### Section 2: Heyting, Boolean, Funayama, and Orthoposet MacNeille Completions -/

section HeytingCompletion
variable {H : Type u} [HeytingAlgebra H]

/-- Heyting implication of Dedekind cuts on `H`. -/
@[expose] def dedekindCutHImp (A B : DedekindCut H) : DedekindCut H where
  extent := {x : H | ∀ a ∈ A.left, x ⊓ a ∈ B.left}
  intent := upperBounds {x : H | ∀ a ∈ A.left, x ⊓ a ∈ B.left}
  upperPolar_extent := rfl
  lowerPolar_intent := by
    let T := Set.image2 (· ⇨ ·) A.left B.right
    have heq : {x : H | ∀ a ∈ A.left, x ⊓ a ∈ B.left} = lowerBounds T := by
      ext x; simp only [mem_lowerBounds, T, Set.forall_mem_image2]
      exact ⟨fun h a ha b hb ↦ le_himp_iff.mpr ((B.lowerBounds_right ▸ h a ha) hb),
        fun h a ha ↦ B.lowerBounds_right ▸ fun b hb ↦ le_himp_iff.mp (h a ha b hb)⟩
    rw [heq]; exact Set.Subset.antisymm
      (lowerBounds_mono_set (subset_upperBounds_lowerBounds T)) (subset_lowerBounds_upperBounds _)

/-- Left set of `dedekindCutHImp A B`. -/
@[simp, grind =] theorem left_dedekindCutHImp (A B : DedekindCut H) :
    (dedekindCutHImp A B).left = {x : H | ∀ a ∈ A.left, x ⊓ a ∈ B.left} := rfl

/-- Frame structure on `DedekindCut H`, scoped to `Order.PreorderRollerMacNeille`. -/
scoped instance dedekindCutFrame : Order.Frame (DedekindCut H) where
  __ := (inferInstance : CompleteLattice (DedekindCut H))
  himp := dedekindCutHImp; compl A := dedekindCutHImp A ⊥; himp_bot _ := rfl
  le_himp_iff C A B := by
    rw [← DedekindCut.left_subset_left_iff, ← DedekindCut.left_subset_left_iff]
    change C.left ⊆ {x : H | ∀ a ∈ A.left, x ⊓ a ∈ B.left} ↔ C.left ∩ A.left ⊆ B.left
    exact ⟨fun h z hz ↦ by simpa only [inf_idem] using h hz.1 z hz.2,
      fun h x hx a ha ↦ h ⟨C.isLowerSet_left inf_le_left hx, A.isLowerSet_left inf_le_right ha⟩⟩

/-- Unfolding of Heyting implication in `dedekindCutFrame`. -/
theorem dedekindCutFrame_himp_def :
    (HImp.himp : DedekindCut H → DedekindCut H → DedekindCut H) = dedekindCutHImp := rfl

/-- Explicit left-set formula for `A ⇨ B` in `dedekindCutFrame`. -/
@[scoped simp, scoped grind =] theorem dedekindCutFrame_himp_left (A B : DedekindCut H) :
    (A ⇨ B).left = {x : H | ∀ a ∈ A.left, x ⊓ a ∈ B.left} := rfl

private lemma left_bot_eq_singleton_bot (P : Type u) [PartialOrder P] [OrderBot P] :
    (⊥ : DedekindCut P).left = {⊥} := by
  ext x; simp only [Set.mem_singleton_iff]; change (∀ y ∈ (Set.univ : Set P), x ≤ y) ↔ x = ⊥
  exact ⟨fun h ↦ le_bot_iff.mp (h ⊥ trivial), fun h y _ ↦ h ▸ bot_le⟩

/-- Explicit left-set formula for pseudocomplement `Aᶜ` in `dedekindCutFrame`. -/
@[scoped simp, scoped grind =] theorem dedekindCutFrame_compl_left (A : DedekindCut H) :
    (Aᶜ).left = {x : H | ∀ a ∈ A.left, x ⊓ a = ⊥} := by
  change (dedekindCutHImp A ⊥).left = _; ext x; simp [left_bot_eq_singleton_bot H]

/-- Orthogonality characterization of `(Aᶜ).left` in `dedekindCutFrame`. -/
theorem dedekindCutFrame_mem_left_compl_iff {A : DedekindCut H} {x : H} :
    x ∈ (Aᶜ).left ↔ ∀ a ∈ A.left, x ≤ aᶜ := by
  simp only [dedekindCutFrame_compl_left, Set.mem_ofPred_eq, le_compl_iff_disjoint_left,
    disjoint_iff, inf_comm]

/-- Frame distributivity in `dedekindCutFrame`. -/
theorem dedekindCutFrame_inf_sSup_eq (A : DedekindCut H) (𝒜 : Set (DedekindCut H)) :
    A ⊓ sSup 𝒜 = ⨆ B ∈ 𝒜, A ⊓ B := inf_sSup_eq

/-- `DedekindCut.principal` preserves Heyting implication. -/
@[scoped simp, scoped grind =] theorem dedekindCutFrame_principal_himp (a b : H) :
    DedekindCut.principal (a ⇨ b) = DedekindCut.principal a ⇨ DedekindCut.principal b := by
  apply DedekindCut.ext; ext x
  simp only [DedekindCut.left_principal, Set.mem_Iic, dedekindCutFrame_himp_left, Set.mem_ofPred_eq]
  exact ⟨fun h c hca ↦ (le_himp_iff.mp h).trans' (inf_le_inf_left x hca),
    fun h ↦ le_himp_iff.mpr (h a le_rfl)⟩

/-- `DedekindCut.principal` preserves Heyting pseudocomplements. -/
@[scoped simp, scoped grind =] theorem dedekindCutFrame_principal_compl (a : H) :
    DedekindCut.principal aᶜ = (DedekindCut.principal a)ᶜ := by
  rw [← himp_bot, ← himp_bot, dedekindCutFrame_principal_himp, DedekindCut.principal_bot]

end HeytingCompletion

section GlivenkoRegularAndBoolean

private lemma compl_compl_mem_left_compl_compl {H : Type u} [HeytingAlgebra H]
    {A : DedekindCut H} {a : H} (ha : a ∈ A.left) : aᶜᶜ ∈ (Aᶜᶜ).left :=
  dedekindCutFrame_mem_left_compl_iff.mpr fun _ hy ↦
    compl_le_compl ((dedekindCutFrame_mem_left_compl_iff.mp hy) a ha)

private lemma isRegular_preimage_coe_isExtent {H : Type u} [HeytingAlgebra H]
    (A : Heyting.Regular (DedekindCut H)) :
    lowerBounds (upperBounds {r : Heyting.Regular H | (r : H) ∈ (A : DedekindCut H).left}) =
      {r : Heyting.Regular H | (r : H) ∈ (A : DedekindCut H).left} :=
  Set.Subset.antisymm (fun _ hr ↦ by
    change (_ : H) ∈ (A : DedekindCut H).left; rw [← A.prop.eq, dedekindCutFrame_mem_left_compl_iff]
    exact fun y hy ↦ Heyting.Regular.coe_le_coe.mpr <| hr (a := ⟨yᶜ, Heyting.isRegular_compl y⟩)
      fun s hs ↦ Heyting.Regular.coe_le_coe.mp <| le_compl_compl.trans <| compl_le_compl <|
        (dedekindCutFrame_mem_left_compl_iff.mp hy) s hs) (subset_lowerBounds_upperBounds _)

private lemma toRegular_preimage_isExtent {H : Type u} [HeytingAlgebra H]
    (B : DedekindCut (Heyting.Regular H)) :
    lowerBounds (upperBounds {a : H | Heyting.Regular.toRegular a ∈ B.left}) =
      {a : H | Heyting.Regular.toRegular a ∈ B.left} := by
  let T : Set H := ((↑) : Heyting.Regular H → H) '' B.right
  have heq : {a : H | Heyting.Regular.toRegular a ∈ B.left} = lowerBounds T := by
    ext a; simp only [mem_lowerBounds, T, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]; change Heyting.Regular.toRegular a ∈ B.left ↔ ∀ u ∈ B.right,
      a ≤ (u : H)
    rw [← B.lowerBounds_right, mem_lowerBounds]; exact forall₂_congr fun _ _ ↦
      Heyting.Regular.gi.gc _ _
  rw [heq]; exact Set.Subset.antisymm
    (lowerBounds_mono_set (subset_upperBounds_lowerBounds T)) (subset_lowerBounds_upperBounds _)

private def regPreimageCut {H : Type u} [HeytingAlgebra H] (B : DedekindCut (Heyting.Regular H)) :
    DedekindCut H :=
  ⟨{a : H | Heyting.Regular.toRegular a ∈ B.left}, upperBounds _, rfl,
    toRegular_preimage_isExtent B⟩

private lemma regPreimageCut_isRegular {H : Type u} [HeytingAlgebra H]
    (B : DedekindCut (Heyting.Regular H)) : Heyting.IsRegular (regPreimageCut B) := by
  refine le_antisymm ?_ le_compl_compl; rw [← DedekindCut.left_subset_left_iff]; intro a ha
  change Heyting.Regular.toRegular a ∈ B.left; rw [← B.lowerBounds_right]; intro u hu
  have huc : (uᶜ : Heyting.Regular H).val ∈ (regPreimageCut B)ᶜ.left :=
    dedekindCutFrame_mem_left_compl_iff.mpr fun x hx ↦ by
      change Heyting.Regular.toRegular x ∈ B.left at hx; rw [← B.lowerBounds_right] at hx
      rw [Heyting.Regular.coe_compl]; exact le_compl_iff_disjoint_left.mpr <| disjoint_iff.mpr <|
        le_bot_iff.mp <| (inf_le_inf_right _ ((Heyting.Regular.gi.gc x u).mp (hx hu))).trans
          inf_compl_eq_bot.le
  have ha' := (dedekindCutFrame_mem_left_compl_iff.mp ha) _ huc
  rw [Heyting.Regular.coe_compl, u.prop.eq] at ha'; exact (Heyting.Regular.gi.gc a u).mpr ha'

/-- **Glivenko equivalence** between regular cuts on `H` and cuts on `Heyting.Regular H`. -/
def dedekindCutRegularOrderIso (H : Type u) [HeytingAlgebra H] :
    Heyting.Regular (DedekindCut H) ≃o DedekindCut (Heyting.Regular H) where
  toFun A := ⟨{r : Heyting.Regular H | (r : H) ∈ (A : DedekindCut H).left}, upperBounds _, rfl,
    isRegular_preimage_coe_isExtent A⟩
  invFun B := ⟨regPreimageCut B, regPreimageCut_isRegular B⟩
  left_inv A := Heyting.Regular.coe_injective <| DedekindCut.ext <| by
    ext a; change (Heyting.Regular.toRegular a : H) ∈ (A : DedekindCut H).left ↔
      a ∈ (A : DedekindCut H).left
    rw [Heyting.Regular.coe_toRegular]
    exact ⟨fun ha ↦ (A : DedekindCut H).isLowerSet_left le_compl_compl ha,
      fun ha ↦ A.prop.eq ▸ compl_compl_mem_left_compl_compl ha⟩
  right_inv B := DedekindCut.ext <| by
    ext r; change Heyting.Regular.toRegular (r : H) ∈ B.left ↔ r ∈ B.left
    rw [Heyting.Regular.toRegular_coe]
  map_rel_iff' {A₁ A₂} := by
    rw [← Heyting.Regular.coe_le_coe, ← DedekindCut.left_subset_left_iff,
      ← DedekindCut.left_subset_left_iff]
    refine ⟨fun h a ha ↦ ?_, fun h _ hr ↦ h hr⟩
    have ha₂ : (Heyting.Regular.toRegular a : H) ∈ (A₂ : DedekindCut H).left := h <| by
      change (Heyting.Regular.toRegular a : H) ∈ (A₁ : DedekindCut H).left
      rw [Heyting.Regular.coe_toRegular, ← A₁.prop.eq]; exact compl_compl_mem_left_compl_compl ha
    rw [Heyting.Regular.coe_toRegular] at ha₂
    exact (A₂ : DedekindCut H).isLowerSet_left le_compl_compl ha₂

/-- Membership in the left set of `dedekindCutRegularOrderIso H A`. -/
@[simp, grind =] theorem mem_left_dedekindCutRegularOrderIso_iff {H : Type u} [HeytingAlgebra H]
    (A : Heyting.Regular (DedekindCut H)) (r : Heyting.Regular H) :
    r ∈ (dedekindCutRegularOrderIso H A).left ↔ (r : H) ∈ (A : DedekindCut H).left := Iff.rfl

/-- `dedekindCutRegularOrderIso H` intertwines Glivenko regularization along `principal`. -/
theorem dedekindCutRegularOrderIso_toRegular_principal {H : Type u} [HeytingAlgebra H] (a : H) :
    dedekindCutRegularOrderIso H (Heyting.Regular.toRegular (DedekindCut.principal a)) =
      DedekindCut.principal (Heyting.Regular.toRegular a) := DedekindCut.ext <| by
  ext r; rw [mem_left_dedekindCutRegularOrderIso_iff, Heyting.Regular.coe_toRegular,
    ← dedekindCutFrame_principal_compl, ← dedekindCutFrame_principal_compl,
    DedekindCut.left_principal, DedekindCut.left_principal, Set.mem_Iic, Set.mem_Iic,
    ← Heyting.Regular.coe_toRegular a, Heyting.Regular.coe_le_coe]

/-- Every cut `A : DedekindCut B` over a Boolean algebra `B` is Heyting-regular. -/
theorem dedekindCut_isRegular_of_boolean {B : Type u} [BooleanAlgebra B] (A : DedekindCut B) :
    Heyting.IsRegular A := le_antisymm (DedekindCut.left_subset_left_iff.mp fun x hx ↦ by
  rw [← A.lowerBounds_right]; intro b hb
  have hbc : bᶜ ∈ (Aᶜ).left := dedekindCutFrame_mem_left_compl_iff.mpr fun _ ha ↦
    compl_le_compl ((A.upperBounds_left ▸ hb) ha)
  simpa using (dedekindCutFrame_mem_left_compl_iff.mp hx) bᶜ hbc) le_compl_compl

/-- `CompleteBooleanAlgebra` structure on `DedekindCut B` for any Boolean algebra `B`. -/
@[instance_reducible] def dedekindCutCompleteBooleanAlgebra (B : Type u) [BooleanAlgebra B] :
    CompleteBooleanAlgebra (DedekindCut B) :=
  { (inferInstance : CompleteLattice (DedekindCut B)), BooleanAlgebra.ofRegular
      (fun A : DedekindCut B ↦ dedekindCut_isRegular_of_boolean (A ⊔ Aᶜ)) with }

/-- Left set of Boolean complement `Aᶜ` in `dedekindCutCompleteBooleanAlgebra B`. -/
theorem dedekindCutCompleteBooleanAlgebra_compl_left {B : Type u} [BooleanAlgebra B]
    (A : DedekindCut B) :
    (@Compl.compl (DedekindCut B) (dedekindCutCompleteBooleanAlgebra B).toCompl A).left =
      Compl.compl ⁻¹' A.right := by
  ext x; change x ∈ (Aᶜ).left ↔ xᶜ ∈ A.right
  rw [dedekindCutFrame_mem_left_compl_iff, ← A.upperBounds_left, mem_upperBounds]
  exact forall₂_congr fun _ _ ↦ le_compl_iff_le_compl

end GlivenkoRegularAndBoolean

/-! ### Funayama Counterexample -/

section FunayamaCounterexample

/-- First summand copy $P_1 \subseteq \mathbb{N} \oplus \mathbb{N} \oplus \mathbb{N}$. -/
@[expose] def funayamaP1 : Set (ℕ ⊕ ℕ ⊕ ℕ) := Set.range Sum.inl

/-- Second summand copy $P_2 \subseteq \mathbb{N} \oplus \mathbb{N} \oplus \mathbb{N}$. -/
@[expose] def funayamaP2 : Set (ℕ ⊕ ℕ ⊕ ℕ) := Set.range (fun n : ℕ ↦ Sum.inr (Sum.inl n))

/-- Third summand copy $P_3 \subseteq \mathbb{N} \oplus \mathbb{N} \oplus \mathbb{N}$. -/
@[expose] def funayamaP3 : Set (ℕ ⊕ ℕ ⊕ ℕ) := Set.range (fun n : ℕ ↦ Sum.inr (Sum.inr n))

/-- Odd elements inside $P_1$. -/
@[expose] def funayamaOdd1 : Set (ℕ ⊕ ℕ ⊕ ℕ) := Sum.inl '' {n : ℕ | Odd n}

/-- Even elements inside $P_1$. -/
@[expose] def funayamaEven1 : Set (ℕ ⊕ ℕ ⊕ ℕ) := Sum.inl '' {n : ℕ | Even n}

/-- Funayama's sublattice predicate on `Set (ℕ ⊕ ℕ ⊕ ℕ)`. -/
@[expose] def IsFunayamaSet (S : Set (ℕ ⊕ ℕ ⊕ ℕ)) : Prop :=
  let S₁ := S ∩ funayamaP1; let S₂ := S ∩ funayamaP2; let S₃ := S ∩ funayamaP3
  (S₁ = ∅ ∨ (funayamaP1 \ S₁).Finite) ∧
    (S₂.Finite ∨ (S₂ = funayamaP2 ∧ funayamaOdd1 ⊆ S₁)) ∧
    (S₃.Finite ∨ (S₃ = funayamaP3 ∧ funayamaEven1 ⊆ S₁))

/-- Definitional unfolding of `IsFunayamaSet`. -/
theorem isFunayamaSet_def (S : Set (ℕ ⊕ ℕ ⊕ ℕ)) :
    IsFunayamaSet S = ((S ∩ funayamaP1 = ∅ ∨ (funayamaP1 \ (S ∩ funayamaP1)).Finite) ∧
      ((S ∩ funayamaP2).Finite ∨ (S ∩ funayamaP2 = funayamaP2 ∧ funayamaOdd1 ⊆ S ∩ funayamaP1)) ∧
      ((S ∩ funayamaP3).Finite ∨
        (S ∩ funayamaP3 = funayamaP3 ∧ funayamaEven1 ⊆ S ∩ funayamaP1))) := rfl

/-- Funayama's bounded distributive sublattice of `Set (ℕ ⊕ ℕ ⊕ ℕ)`. -/
@[ext] structure FunayamaSublattice where
  /-- Underlying subset of `ℕ ⊕ ℕ ⊕ ℕ`. -/
  val : Set (ℕ ⊕ ℕ ⊕ ℕ)
  /-- Funayama's three-component finiteness/cofiniteness condition. -/
  prop : IsFunayamaSet val

namespace FunayamaSublattice

/-- Inclusion partial order on `FunayamaSublattice`. -/
instance instPartialOrder : PartialOrder FunayamaSublattice where
  le A B := A.val ⊆ B.val; lt A B := A.val ⊂ B.val
  le_refl _ := Subset.rfl; le_trans _ _ _ := Subset.trans
  lt_iff_le_not_ge _ _ := ssubset_iff_subset_not_subset
  le_antisymm _ _ h₁ h₂ := FunayamaSublattice.ext (Subset.antisymm h₁ h₂)

/-- Distributive lattice structure on `FunayamaSublattice` given by set union and intersection. -/
instance instDistribLattice : DistribLattice FunayamaSublattice where
  sup A B := ⟨A.val ∪ B.val, by
    have hbr {P Q : Set (ℕ ⊕ ℕ ⊕ ℕ)}
        (h1 : (A.val ∩ P).Finite ∨ A.val ∩ P = P ∧ Q ⊆ A.val ∩ funayamaP1)
        (h2 : (B.val ∩ P).Finite ∨ B.val ∩ P = P ∧ Q ⊆ B.val ∩ funayamaP1) :
        ((A.val ∪ B.val) ∩ P).Finite ∨
          (A.val ∪ B.val) ∩ P = P ∧ Q ⊆ (A.val ∪ B.val) ∩ funayamaP1 :=
      h1.elim (fun h1 ↦ h2.elim
        (fun h2 ↦ Or.inl ((Set.union_inter_distrib_right _ _ P).symm ▸ h1.union h2))
        fun ⟨hBP, hBQ⟩ ↦ Or.inr ⟨Set.Subset.antisymm Set.inter_subset_right
          fun x hx ↦ ⟨Or.inr (hBP.symm ▸ hx).1, hx⟩,
          hBQ.trans (Set.inter_subset_inter_left _ Set.subset_union_right)⟩)
        fun ⟨hAP, hAQ⟩ ↦ Or.inr ⟨Set.Subset.antisymm Set.inter_subset_right
          fun x hx ↦ ⟨Or.inl (hAP.symm ▸ hx).1, hx⟩,
          hAQ.trans (Set.inter_subset_inter_left _ Set.subset_union_left)⟩
    refine ⟨A.prop.1.elim
      (fun hA ↦ B.prop.1.elim
        (fun hB ↦ Or.inl (by rw [Set.union_inter_distrib_right, hA, hB, Set.empty_union]))
        (fun hB ↦ Or.inr (hB.subset fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 ⟨Or.inr h.1, h.2⟩⟩)))
      (fun hA ↦ Or.inr (hA.subset fun x hx ↦ ⟨hx.1, fun h ↦ hx.2 ⟨Or.inl h.1, h.2⟩⟩)),
      hbr A.prop.2.1 B.prop.2.1, hbr A.prop.2.2 B.prop.2.2⟩⟩
  inf A B := ⟨A.val ∩ B.val, by
    have hbr {P Q : Set (ℕ ⊕ ℕ ⊕ ℕ)}
        (h1 : (A.val ∩ P).Finite ∨ A.val ∩ P = P ∧ Q ⊆ A.val ∩ funayamaP1)
        (h2 : (B.val ∩ P).Finite ∨ B.val ∩ P = P ∧ Q ⊆ B.val ∩ funayamaP1) :
        ((A.val ∩ B.val) ∩ P).Finite ∨
          (A.val ∩ B.val) ∩ P = P ∧ Q ⊆ (A.val ∩ B.val) ∩ funayamaP1 :=
      h1.elim (fun h1 ↦ Or.inl (h1.subset (Set.inter_subset_inter_left _ Set.inter_subset_left)))
        fun ⟨hAP, hAQ⟩ ↦ h2.elim
          (fun h2 ↦ Or.inl (h2.subset (Set.inter_subset_inter_left _ Set.inter_subset_right)))
          fun ⟨hBP, hBQ⟩ ↦ Or.inr ⟨Set.Subset.antisymm Set.inter_subset_right
            fun x hx ↦ ⟨⟨(hAP.symm ▸ hx).1, (hBP.symm ▸ hx).1⟩, hx⟩,
            fun x hx ↦ ⟨⟨(hAQ hx).1, (hBQ hx).1⟩, (hAQ hx).2⟩⟩
    refine ⟨A.prop.1.elim
      (fun hA ↦ Or.inl (Set.eq_empty_of_subset_empty
        (hA ▸ Set.inter_subset_inter_left _ Set.inter_subset_left)))
      fun hA ↦ B.prop.1.elim
        (fun hB ↦ Or.inl (Set.eq_empty_of_subset_empty
          (hB ▸ Set.inter_subset_inter_left _ Set.inter_subset_right)))
        fun hB ↦ Or.inr ((hA.union hB).subset fun x hx ↦ by_cases (fun hxA : x ∈ A.val ↦
          Or.inr ⟨hx.1, fun hxB ↦ hx.2 ⟨⟨hxA, hxB.1⟩, hxB.2⟩⟩) fun hxA ↦
          Or.inl ⟨hx.1, fun hxA' ↦ hxA hxA'.1⟩),
      hbr A.prop.2.1 B.prop.2.1, hbr A.prop.2.2 B.prop.2.2⟩⟩
  sup_le _ _ _ := Set.union_subset; le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right; le_inf _ _ _ := Set.subset_inter
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_sup_inf A B C := by
    change (A.val ∪ B.val) ∩ (A.val ∪ C.val) ⊆ A.val ∪ (B.val ∩ C.val)
    rw [← Set.union_inter_distrib_left]

/-- Bounded order structure on `FunayamaSublattice` with `⊥ = ∅` and `⊤ = Set.univ`. -/
instance instBoundedOrder : BoundedOrder FunayamaSublattice where
  top := ⟨Set.univ, ⟨Or.inr (by simp),
    Or.inr ⟨Set.univ_inter _, fun _ ⟨n, _, h⟩ ↦ h ▸ ⟨trivial, ⟨n, rfl⟩⟩⟩,
    Or.inr ⟨Set.univ_inter _, fun _ ⟨n, _, h⟩ ↦ h ▸ ⟨trivial, ⟨n, rfl⟩⟩⟩⟩⟩
  bot := ⟨∅, ⟨Or.inl (Set.empty_inter _), Or.inl (by simp), Or.inl (by simp)⟩⟩
  le_top A := Set.subset_univ A.val; bot_le A := Set.empty_subset A.val

@[simp] theorem val_bot : (⊥ : FunayamaSublattice).val = ∅ := rfl

@[simp] theorem val_top : (⊤ : FunayamaSublattice).val = Set.univ := rfl

@[simp] theorem val_sup (A B : FunayamaSublattice) : (A ⊔ B).val = A.val ∪ B.val := rfl

@[simp] theorem val_inf (A B : FunayamaSublattice) : (A ⊓ B).val = A.val ∩ B.val := rfl

@[simp] theorem le_iff_val_subset {A B : FunayamaSublattice} : A ≤ B ↔ A.val ⊆ B.val := Iff.rfl

end FunayamaSublattice

private def funayamaElemP1 : FunayamaSublattice :=
  ⟨funayamaP1, Or.inr (by simp),
    Or.inl ((by ext x; rcases x with m | (m | m) <;> simp [funayamaP1, funayamaP2] :
      funayamaP1 ∩ funayamaP2 = ∅) ▸ Set.finite_empty),
    Or.inl ((by ext x; rcases x with m | (m | m) <;> simp [funayamaP1, funayamaP3] :
      funayamaP1 ∩ funayamaP3 = ∅) ▸ Set.finite_empty)⟩

private def funayamaSingletonP23 (b : Bool) (n : ℕ) : FunayamaSublattice :=
  ⟨{if b then Sum.inr (Sum.inl n) else Sum.inr (Sum.inr n)},
    Or.inl (by cases b <;> ext x <;> rcases x with m | (m | m) <;> simp [funayamaP1]),
    Or.inl ((Set.finite_singleton _).inter_of_left _),
    Or.inl ((Set.finite_singleton _).inter_of_left _)⟩

private lemma funayama_compl_p1_fin (n : ℕ) {S : Set (ℕ ⊕ ℕ ⊕ ℕ)}
    (h1 : S ∩ funayamaP1 = funayamaP1 \ {Sum.inl n}) : (funayamaP1 \ (S ∩ funayamaP1)).Finite := by
  rw [h1]; exact (Set.finite_singleton _).subset fun _ ⟨h, hn⟩ ↦ by_contra fun c ↦ hn ⟨h, c⟩

private def funayamaComplUnion : Bool → ℕ → FunayamaSublattice
  | true, k => ⟨(funayamaP1 \ {Sum.inl (2 * k)}) ∪ funayamaP2, by
      have h1 : ((funayamaP1 \ {Sum.inl (2 * k)}) ∪ funayamaP2) ∩ funayamaP1 =
          funayamaP1 \ {Sum.inl (2 * k)} := by
        ext x; rcases x with m | (m | m) <;> simp [funayamaP1, funayamaP2]
      have h2 : ((funayamaP1 \ {Sum.inl (2 * k)}) ∪ funayamaP2) ∩ funayamaP2 = funayamaP2 := by
        ext x; rcases x with m | (m | m) <;> simp [funayamaP1, funayamaP2]
      have h3 : ((funayamaP1 \ {Sum.inl (2 * k)}) ∪ funayamaP2) ∩ funayamaP3 = ∅ := by
        ext x; rcases x with m | (m | m) <;> simp [funayamaP1, funayamaP2, funayamaP3]
      refine ⟨Or.inr (funayama_compl_p1_fin (2 * k) h1), Or.inr ⟨h2, ?_⟩,
        Or.inl (h3 ▸ Set.finite_empty)⟩
      rw [h1]; rintro _ ⟨n, hn, rfl⟩
      exact ⟨⟨n, rfl⟩, fun h ↦ (Nat.not_odd_iff_even.mpr ⟨k, by omega⟩) (Sum.inl.inj h ▸ hn)⟩⟩
  | false, k => ⟨(funayamaP1 \ {Sum.inl (2 * k + 1)}) ∪ funayamaP3, by
      have h1 : ((funayamaP1 \ {Sum.inl (2 * k + 1)}) ∪ funayamaP3) ∩ funayamaP1 =
          funayamaP1 \ {Sum.inl (2 * k + 1)} := by
        ext x; rcases x with m | (m | m) <;> simp [funayamaP1, funayamaP3]
      have h2 : ((funayamaP1 \ {Sum.inl (2 * k + 1)}) ∪ funayamaP3) ∩ funayamaP2 = ∅ := by
        ext x; rcases x with m | (m | m) <;> simp [funayamaP1, funayamaP2, funayamaP3]
      have h3 : ((funayamaP1 \ {Sum.inl (2 * k + 1)}) ∪ funayamaP3) ∩ funayamaP3 = funayamaP3 := by
        ext x; rcases x with m | (m | m) <;> simp [funayamaP1, funayamaP3]
      refine ⟨Or.inr (funayama_compl_p1_fin (2 * k + 1) h1), Or.inl (h2 ▸ Set.finite_empty),
        Or.inr ⟨h3, ?_⟩⟩
      rw [h1]; rintro _ ⟨n, hn, rfl⟩
      exact ⟨⟨n, rfl⟩, fun h ↦ (Nat.not_even_iff_odd.mpr ⟨k, by omega⟩) (Sum.inl.inj h ▸ hn)⟩⟩

private lemma funayama_p1_cut_collapse {X : DedekindCut FunayamaSublattice} (g : ℕ → ℕ)
    (hg : Function.Injective g) (hAvoid : ∀ k : ℕ, ∃ S ∈ X.right, Sum.inl (g k) ∉ S.val) :
    DedekindCut.principal funayamaElemP1 ⊓ X = ⊥ := by
  refine le_antisymm (DedekindCut.left_subset_left_iff.mp fun T hT ↦ ?_) bot_le
  have _hTZ : T ≤ funayamaElemP1 := by simpa [DedekindCut.left_principal] using hT.1
  have hP1inf : (funayamaP1 \ (T.val ∩ funayamaP1)).Infinite :=
    Set.infinite_of_injective_forall_mem (fun _ _ h ↦ hg (Sum.inl.inj h)) fun k ↦
      let ⟨S, hSX, hkS⟩ := hAvoid k
      ⟨⟨g k, rfl⟩, fun hm ↦ hkS ((X.upperBounds_left ▸ hSX) hT.2 hm.1)⟩
  have hTbot : T = ⊥ := FunayamaSublattice.ext <| Set.eq_empty_of_subset_empty fun x hx ↦
    False.elim <| (T.prop.1.elim (fun h ↦ by simp_all [funayamaElemP1])
      (fun hf ↦ hP1inf hf))
  rw [hTbot, left_bot_eq_singleton_bot]; exact Set.mem_singleton ⊥

/-- **Funayama's counterexample**: there exist three cuts in `DedekindCut FunayamaSublattice`
violating distributivity `A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)`. -/
theorem funayama_dedekindCut_not_distrib :
    ∃ A B C : DedekindCut FunayamaSublattice, A ⊓ (B ⊔ C) ≠ (A ⊓ B) ⊔ (A ⊓ C) := by
  let X := ⨆ n : ℕ, DedekindCut.principal (funayamaSingletonP23 true n)
  let Y := ⨆ n : ℕ, DedekindCut.principal (funayamaSingletonP23 false n)
  refine ⟨DedekindCut.principal funayamaElemP1, X, Y, ?_⟩
  have infP2 : funayamaP2.Infinite :=
    Set.infinite_of_injective_forall_mem (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)) fun n ↦ ⟨n, rfl⟩
  have infP3 : funayamaP3.Infinite :=
    Set.infinite_of_injective_forall_mem (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)) fun n ↦ ⟨n, rfl⟩
  have hXY : X ⊔ Y = ⊤ := le_antisymm le_top <| DedekindCut.right_subset_right_iff.mp fun S hS ↦ by
    have hP2 : funayamaP2 ⊆ S.val := fun _ ⟨n, hn⟩ ↦ hn ▸ (DedekindCut.principal_le_principal.mp
      ((le_iSup (fun m ↦ DedekindCut.principal (funayamaSingletonP23 true m)) n).trans
        (DedekindCut.le_principal_iff.mpr hS.1))) (Set.mem_singleton _)
    have hP3 : funayamaP3 ⊆ S.val := fun _ ⟨n, hn⟩ ↦ hn ▸ (DedekindCut.principal_le_principal.mp
      ((le_iSup (fun m ↦ DedekindCut.principal (funayamaSingletonP23 false m)) n).trans
        (DedekindCut.le_principal_iff.mpr hS.2))) (Set.mem_singleton _)
    have hStop : S = ⊤ := FunayamaSublattice.ext <| Set.eq_univ_of_forall fun x ↦ by
      rcases x with n | (n | n)
      · exact (Nat.even_or_odd n).elim
          (fun h ↦ ((S.prop.2.2.elim (fun hf ↦ (infP3 ((Set.inter_eq_right.mpr hP3) ▸ hf)).elim)
            (·.2)) ⟨n, h, rfl⟩).1)
          (fun h ↦ ((S.prop.2.1.elim (fun hf ↦ (infP2 ((Set.inter_eq_right.mpr hP2) ▸ hf)).elim)
            (·.2)) ⟨n, h, rfl⟩).1)
      · exact hP2 ⟨n, rfl⟩
      · exact hP3 ⟨n, rfl⟩
    rw [hStop]; exact fun _ _ ↦ le_top
  have hmemP23 (b : Bool) (k : ℕ) : funayamaComplUnion b k ∈
      (⨆ n : ℕ, DedekindCut.principal (funayamaSingletonP23 b n)).right :=
    DedekindCut.le_principal_iff.mp <| iSup_le fun n ↦ DedekindCut.principal_le_principal.mpr <|
      FunayamaSublattice.le_iff_val_subset.mpr fun _ hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]; cases b <;> exact Or.inr ⟨n, rfl⟩
  have hZX : DedekindCut.principal funayamaElemP1 ⊓ X = ⊥ :=
    funayama_p1_cut_collapse (2 * ·) (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left zero_lt_two h)
      fun k ↦ ⟨funayamaComplUnion true k, hmemP23 true k,
        by rintro (⟨_, hne⟩ | ⟨n, hn⟩); exacts [hne rfl, by dsimp only at hn; cases hn]⟩
  have hZY : DedekindCut.principal funayamaElemP1 ⊓ Y = ⊥ :=
    funayama_p1_cut_collapse (2 * · + 1) (fun _ _ h ↦ by dsimp only at h; omega) fun k ↦
      ⟨funayamaComplUnion false k, hmemP23 false k,
        by rintro (⟨_, hne⟩ | ⟨n, hn⟩); exacts [hne rfl, by dsimp only at hn; cases hn]⟩
  rw [hXY, inf_top_eq, hZX, hZY, bot_sup_eq]; intro hZbot
  have hmem : funayamaElemP1 = ⊥ := DedekindCut.principal_inj.mp
    (hZbot.trans (DedekindCut.principal_bot (P := FunayamaSublattice)).symm)
  exact (hmem ▸ ⟨0, rfl⟩ : Sum.inl 0 ∈ (⊥ : FunayamaSublattice).val)

/-- No `DistribLattice` structure on `DedekindCut FunayamaSublattice` shares the canonical order. -/
theorem funayama_dedekindCut_not_distribLattice :
    ¬ ∃ inst : DistribLattice (DedekindCut FunayamaSublattice),
      inst.toLattice = (inferInstance : Lattice (DedekindCut FunayamaSublattice)) := by
  rintro ⟨inst, hinst⟩; obtain ⟨A, B, C, hne⟩ := funayama_dedekindCut_not_distrib
  have hs (X Y : DedekindCut FunayamaSublattice) :
      @Max.max _ inst.toLattice.toSemilatticeSup.toMax X Y = X ⊔ Y := by
    congr 2; exact congrArg (@Lattice.toSemilatticeSup _) hinst
  have hi (X Y : DedekindCut FunayamaSublattice) :
      @Min.min _ inst.toLattice.toSemilatticeInf.toMin X Y = X ⊓ Y := by
    congr 2; exact congrArg (@Lattice.toSemilatticeInf _) hinst
  have hlaw := @inf_sup_left _ inst A B C; rw [hi, hs, hs, hi, hi] at hlaw; exact hne hlaw

end FunayamaCounterexample

/-! ### Orthoposet Completion and Booleanity Characterizations -/

section OrthoposetCompletion
section OrtholatticeConstruction
section
variable {P : Type u} [PaperLib.Orthoposet P]

/-- Orthocomplement of a Dedekind cut `A : DedekindCut P` over an orthoposet `P`. -/
@[expose] def dedekindCutOrthoCompl (A : DedekindCut P) : DedekindCut P where
  extent := Compl.compl ⁻¹' A.right
  intent := Compl.compl ⁻¹' A.left
  upperPolar_extent := by
    ext y; rw [Set.mem_preimage]
    exact ⟨fun hy ↦ A.lowerBounds_right ▸ fun z hz ↦
      PaperLib.Orthoposet.compl_le_iff_compl_le.mp <|
      hy (by change zᶜᶜ ∈ A.right; rw [PaperLib.Orthoposet.compl_compl]; exact hz),
      fun hy x hx ↦ PaperLib.Orthoposet.compl_le_compl_iff.mp ((A.upperBounds_left ▸ hx) hy)⟩
  lowerPolar_intent := by
    ext x; change (∀ y ∈ Compl.compl ⁻¹' A.left, x ≤ y) ↔ x ∈ Compl.compl ⁻¹' A.right
    rw [Set.mem_preimage, ← A.upperBounds_left, mem_upperBounds]
    exact ⟨fun hx a ha ↦ PaperLib.Orthoposet.le_compl_iff_le_compl.mp <|
      hx aᶜ (by change aᶜᶜ ∈ A.left; rw [PaperLib.Orthoposet.compl_compl]; exact ha),
      fun hx y hy ↦ PaperLib.Orthoposet.compl_le_compl_iff.mp (hx yᶜ hy)⟩

/-- Left set of `dedekindCutOrthoCompl A`. -/
@[simp, grind =] theorem left_dedekindCutOrthoCompl (A : DedekindCut P) :
    (dedekindCutOrthoCompl A).left = Compl.compl ⁻¹' A.right := rfl

/-- Membership characterization for `(dedekindCutOrthoCompl A).left`. -/
theorem mem_left_dedekindCutOrthoCompl_iff {A : DedekindCut P} {x : P} :
    x ∈ (dedekindCutOrthoCompl A).left ↔ ∀ a ∈ A.left, x ≤ aᶜ := by
  rw [left_dedekindCutOrthoCompl, Set.mem_preimage, ← A.upperBounds_left, mem_upperBounds]
  exact forall₂_congr fun _ _ ↦ PaperLib.Orthoposet.le_compl_iff_le_compl.symm

end

/-- Complete `Ortholattice` structure on `DedekindCut P` for any orthoposet `P`. -/
@[instance_reducible] def dedekindCutOrtholattice (P : Type u) [PaperLib.Orthoposet P] :
    Ortholattice (DedekindCut P) where
  __ := (inferInstance : CompleteLattice (DedekindCut P))
  compl := dedekindCutOrthoCompl
  compl_compl A := DedekindCut.ext <| by ext x; change xᶜᶜ ∈ A.left ↔ x ∈ A.left; simp
  compl_anti hAB := DedekindCut.left_subset_left_iff.mp fun _ hx ↦
    (DedekindCut.right_subset_right_iff.mpr hAB) hx
  inf_compl_eq_bot A := le_antisymm (DedekindCut.left_subset_left_iff.mp fun x hx ↦ by
    rw [left_bot_eq_singleton_bot P, Set.mem_singleton_iff]
    have hx2 : xᶜ ∈ A.right := hx.2; rw [← A.upperBounds_left] at hx2
    exact PaperLib.Orthoposet.le_compl_self_iff.mp (hx2 hx.1)) bot_le
  sup_compl_eq_top A := le_antisymm le_top (DedekindCut.right_subset_right_iff.mp fun x hx ↦ by
    have hx1 : x ∈ A.right := hx.1; rw [← A.upperBounds_left] at hx1
    have htop : x = ⊤ := PaperLib.Orthoposet.compl_le_self_iff.mp (hx1 hx.2)
    change x ∈ upperBounds (Set.univ : Set P); rw [htop]; exact fun _ _ ↦ le_top)

section
variable {P : Type u} [PaperLib.Orthoposet P]

/-- In `dedekindCutOrtholattice P`, `(Aᶜ).left = {x : P | ∀ a ∈ A.left, x ≤ aᶜ}`. -/
theorem dedekindCutOrtholattice_mem_left_compl_iff (A : DedekindCut P) (x : P) :
    x ∈ (@Compl.compl (DedekindCut P) (dedekindCutOrtholattice P).toCompl A).left ↔
      ∀ a ∈ A.left, x ≤ aᶜ := mem_left_dedekindCutOrthoCompl_iff

/-- `DedekindCut.principal` preserves orthocomplements into `dedekindCutOrtholattice P`. -/
theorem dedekindCutOrtholattice_principal_compl (x : P) :
    DedekindCut.principal xᶜ = @Compl.compl (DedekindCut P)
      (dedekindCutOrtholattice P).toCompl (DedekindCut.principal x) :=
  DedekindCut.ext <| by
    ext y; change y ≤ xᶜ ↔ x ≤ yᶜ; exact PaperLib.Orthoposet.le_compl_iff_le_compl

/-- Arbitrary De Morgan law `(sSup 𝒜)ᶜ = ⨅ A ∈ 𝒜, Aᶜ` for `dedekindCutOrthoCompl`. -/
theorem dedekindCutOrtholattice_compl_sSup (𝒜 : Set (DedekindCut P)) :
    dedekindCutOrthoCompl (sSup 𝒜) = ⨅ A ∈ 𝒜, dedekindCutOrthoCompl A :=
  le_antisymm (le_iInf₂ fun _ hA ↦ DedekindCut.left_subset_left_iff.mp fun _ hx ↦
    mem_left_dedekindCutOrthoCompl_iff.mpr fun a ha ↦ (mem_left_dedekindCutOrthoCompl_iff.mp hx) a
      (DedekindCut.left_subset_left_iff.mpr (le_sSup hA) ha))
    (DedekindCut.left_subset_left_iff.mp fun _ hx ↦ by
      change _ᶜ ∈ (sSup 𝒜).right; rw [← DedekindCut.le_principal_iff]
      refine sSup_le fun A hA ↦ DedekindCut.left_subset_left_iff.mp fun a ha ↦
        PaperLib.Orthoposet.le_compl_iff_le_compl.mp ((mem_left_dedekindCutOrthoCompl_iff.mp
          ((DedekindCut.left_subset_left_iff.mpr (iInf₂_le A hA)) hx)) a ha))

end
end OrtholatticeConstruction

section BooleanAndAtomic

/-- An ortholattice satisfying `u ⊓ v = ⊥ → u ≤ vᶜ` is distributive. -/
theorem ortholattice_distrib_of_inf_eq_bot_imp_le_compl {L : Type u} [Ortholattice L]
    (hdisj : ∀ u v : L, u ⊓ v = ⊥ → u ≤ vᶜ) (a b c : L) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  let d := (a ⊓ b) ⊔ (a ⊓ c); let w := a ⊓ (b ⊔ c) ⊓ dᶜ
  have hwb : w ⊓ b = ⊥ := le_bot_iff.mp <| (le_inf ((le_inf
    (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right).trans le_sup_left)
    (inf_le_left.trans inf_le_right)).trans (Ortholattice.inf_compl_eq_bot d).le
  have hwc : w ⊓ c = ⊥ := le_bot_iff.mp <| (le_inf ((le_inf
    (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right).trans le_sup_right)
    (inf_le_left.trans inf_le_right)).trans (Ortholattice.inf_compl_eq_bot d).le
  have hwbc : w ≤ (b ⊔ c)ᶜ := by
    rw [Ortholattice.compl_sup]; exact le_inf (hdisj w b hwb) (hdisj w c hwc)
  exact le_antisymm (by
    simpa only [Ortholattice.compl_compl] using hdisj (a ⊓ (b ⊔ c)) dᶜ <| le_bot_iff.mp <|
      (le_inf (inf_le_left.trans inf_le_right) hwbc).trans (Ortholattice.inf_compl_eq_bot _).le)
    (sup_le (inf_le_inf_left a le_sup_left) (inf_le_inf_left a le_sup_right))

/-- `DedekindCut P` is distributive iff disjoint elements of `P` are orthogonal. -/
theorem dedekindCut_distrib_iff_disjoint_imp_orthogonal (P : Type u) [PaperLib.Orthoposet P] :
    (∀ A B C : DedekindCut P, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) ↔
      ∀ x y : P, (∀ z : P, z ≤ x → z ≤ y → z = ⊥) → x ≤ yᶜ := by
  refine ⟨fun hdist x y hxy ↦ ?_, fun hP A B C ↦ @ortholattice_distrib_of_inf_eq_bot_imp_le_compl
    (DedekindCut P) (dedekindCutOrtholattice P) (fun U V hUV ↦ DedekindCut.left_subset_left_iff.mp
      fun x hx ↦ mem_left_dedekindCutOrthoCompl_iff.mpr fun y hy ↦ hP x y fun z hzx hzy ↦ by
        have hz : z ∈ (⊥ : DedekindCut P).left :=
          hUV ▸ ⟨U.isLowerSet_left hzx hx, V.isLowerSet_left hzy hy⟩
        simpa [left_bot_eq_singleton_bot P] using hz) A B C⟩
  have hinf : DedekindCut.principal x ⊓ DedekindCut.principal y = ⊥ := le_antisymm
    (DedekindCut.left_subset_left_iff.mp fun z hz ↦ by
      rw [left_bot_eq_singleton_bot P, Set.mem_singleton_iff]; exact hxy z hz.1 hz.2) bot_le
  have hsup : DedekindCut.principal y ⊔ dedekindCutOrthoCompl (DedekindCut.principal y) = ⊤ :=
    @Ortholattice.sup_compl_eq_top _ (dedekindCutOrtholattice P) (DedekindCut.principal y)
  have hle : DedekindCut.principal x ≤ dedekindCutOrthoCompl (DedekindCut.principal y) := by
    have h := hdist (DedekindCut.principal x) (DedekindCut.principal y)
      (dedekindCutOrthoCompl (DedekindCut.principal y))
    rw [hsup, inf_top_eq, hinf, bot_sup_eq] at h; exact h ▸ inf_le_right
  rw [← DedekindCut.principal_le_principal, dedekindCutOrtholattice_principal_compl y]; exact hle

private lemma cut_ne_bot_exists_mem {P : Type u} [PartialOrder P] [OrderBot P]
    {A : DedekindCut P} (hA : A ≠ ⊥) : ∃ b ∈ A.left, b ≠ ⊥ := by
  by_contra! hall; exact hA <| le_antisymm (DedekindCut.left_subset_left_iff.mp fun x hx ↦ by
    rw [left_bot_eq_singleton_bot P, Set.mem_singleton_iff]; exact hall x hx) bot_le

/-- In any partial order with bottom, `DedekindCut.principal a` is an atom iff `a` is an atom. -/
theorem isAtom_dedekindCut_principal_iff {P : Type u} [PartialOrder P] [OrderBot P] (a : P) :
    IsAtom (DedekindCut.principal a) ↔ IsAtom a :=
  ⟨fun ⟨hne, hat⟩ ↦ ⟨fun hbot ↦ hne (hbot ▸ DedekindCut.principal_bot), fun b hb ↦
    DedekindCut.principal_inj.mp ((hat _ (DedekindCut.principal_lt_principal.mpr hb)).trans
      DedekindCut.principal_bot.symm)⟩, fun ⟨hne, hat⟩ ↦
    ⟨fun hbot ↦ hne (DedekindCut.principal_inj.mp (hbot.trans DedekindCut.principal_bot.symm)),
      fun C hC ↦ le_antisymm (DedekindCut.left_subset_left_iff.mp fun x hx ↦ by
        rw [left_bot_eq_singleton_bot P, Set.mem_singleton_iff]
        exact hat x (lt_of_le_of_ne (DedekindCut.left_subset_left_iff.mpr hC.le hx) fun heq ↦
          hC.not_ge (DedekindCut.principal_le_iff.mpr (heq ▸ hx)))) bot_le⟩⟩

/-- Every atom of `DedekindCut P` is the principal cut of an atom of `P`. -/
theorem isAtom_dedekindCut_iff_exists_principal {P : Type u} [PartialOrder P] [OrderBot P]
    (A : DedekindCut P) : IsAtom A ↔ ∃ a : P, IsAtom a ∧ A = DedekindCut.principal a := by
  refine ⟨fun hA ↦ ?_, fun ⟨a, ha, he⟩ ↦ he ▸ (isAtom_dedekindCut_principal_iff a).mpr ha⟩
  obtain ⟨b, hbA, hbne⟩ := cut_ne_bot_exists_mem hA.1
  have hpeq : A = DedekindCut.principal b := by_contra fun hne ↦ hbne <|
    DedekindCut.principal_inj.mp ((hA.2 _ (lt_of_le_of_ne
      (DedekindCut.principal_le_iff.mpr hbA) (Ne.symm hne))).trans DedekindCut.principal_bot.symm)
  exact ⟨b, (isAtom_dedekindCut_principal_iff b).mp (hpeq ▸ hA), hpeq⟩

/-- For any Boolean algebra `B`, `DedekindCut B` is atomic iff `B` is atomic. -/
theorem dedekindCut_isAtomic_iff (B : Type u) [BooleanAlgebra B] :
    IsAtomic (DedekindCut B) ↔ IsAtomic B :=
  ⟨fun hAt ↦ ⟨fun b ↦ by
    by_cases hb : b = ⊥; · exact Or.inl hb
    obtain ⟨C, hC, hCb⟩ := (hAt.eq_bot_or_exists_atom_le (DedekindCut.principal b)).resolve_left
      fun hbot ↦ hb (DedekindCut.principal_inj.mp (hbot.trans DedekindCut.principal_bot.symm))
    obtain ⟨a, ha, rfl⟩ := (isAtom_dedekindCut_iff_exists_principal C).mp hC
    exact Or.inr ⟨a, ha, DedekindCut.principal_le_principal.mp hCb⟩⟩, fun hAt ↦ ⟨fun A ↦ by
    by_cases hA : A = ⊥; · exact Or.inl hA
    obtain ⟨b, hbA, hbne⟩ := cut_ne_bot_exists_mem hA
    obtain ⟨a, ha, hab⟩ := (hAt.eq_bot_or_exists_atom_le b).resolve_left hbne
    exact Or.inr ⟨DedekindCut.principal a, (isAtom_dedekindCut_principal_iff a).mpr ha,
      (DedekindCut.principal_le_principal.mpr hab).trans (DedekindCut.principal_le_iff.mpr hbA)⟩⟩⟩

/-- `CompleteAtomicBooleanAlgebra` on `DedekindCut B` for atomic `B`. -/
@[instance_reducible] def dedekindCutCompleteAtomicBooleanAlgebra (B : Type u) [BooleanAlgebra B]
    [IsAtomic B] : CompleteAtomicBooleanAlgebra (DedekindCut B) :=
  @CompleteBooleanAlgebra.toCompleteAtomicBooleanAlgebra _
    (dedekindCutCompleteBooleanAlgebra B) ((dedekindCut_isAtomic_iff B).mpr ‹IsAtomic B›)

/-- **Booleanity and atomicity of Dedekind–MacNeille completions**. -/
theorem macNeilleCompletion_booleanIff_atomicOrOrthocomp (P : Type u) [PaperLib.Orthoposet P]
    (B : Type v) [BooleanAlgebra B] :
    ((∀ A C D : DedekindCut P, A ⊓ (C ⊔ D) = (A ⊓ C) ⊔ (A ⊓ D)) ↔
      ∀ x y : P, (∀ z : P, z ≤ x → z ≤ y → z = ⊥) → x ≤ yᶜ) ∧
    (IsAtomic (DedekindCut B) ↔ IsAtomic B) :=
  ⟨dedekindCut_distrib_iff_disjoint_imp_orthogonal P, dedekindCut_isAtomic_iff B⟩

end BooleanAndAtomic
end OrthoposetCompletion

/-! ### Section 3: Jónsson–Tarski / Gehrke–Jónsson Canonical Extensions and Smoothness -/

section CanonicalExtensionUniquenessAndBridge

/-- **Gehrke–Jónsson uniqueness** of canonical extensions fixing `L`. -/
theorem jonssonTarski_canonicalExt_compactDenseUnique {L : Type u} {C₁ : Type v} {C₂ : Type w}
    [Lattice L] [BoundedOrder L] [CompleteLattice C₁] [CompleteLattice C₂]
    (e₁ : BoundedLatticeHom L C₁) (e₂ : BoundedLatticeHom L C₂)
    (he₁ : Order.IsCanonicalExtension e₁.toBoundedOrderHom.toOrderHom)
    (he₂ : Order.IsCanonicalExtension e₂.toBoundedOrderHom.toOrderHom) :
    ∃! φ : C₁ ≃o C₂, ∀ a : L, φ (e₁ a) = e₂ a :=
  ⟨Order.IsCanonicalExtension.orderIso he₁ he₂,
    Order.IsCanonicalExtension.orderIso_apply_emb he₁ he₂,
    Order.IsCanonicalExtension.orderIso_unique he₁ he₂⟩

section Bridge
variable (L : Type u) [PartialOrder L]

/-- `Order.CanonicalExtension L` satisfies `Order.IsCanonicalExtension`. -/
theorem canonicalExtension_isCanonicalExtension :
    Order.IsCanonicalExtension (Order.CanonicalExtension.emb (A := L)).toOrderHom where
  sSup_closed_le x := (congrArg sSup <| Set.ext fun k ↦ by
    simp [Order.isClosedElem_iff, Order.CanonicalExtension.isClosed_iff_exists_directed,
      sInf_image]).trans (Order.CanonicalExtension.eq_sSup_isClosed x).symm
  sInf_open_ge x := (congrArg sInf <| Set.ext fun o ↦ by
    simp [Order.isOpenElem_iff, Order.CanonicalExtension.isOpen_iff_exists_directed,
      sSup_image]).trans (Order.CanonicalExtension.eq_sInf_isOpen x).symm
  compact F I hFne hFdir hIne hIdir hle := (Order.CanonicalExtension.iInf_le_iSup_of_directed
    hFne hFdir hIne hIdir).mp (by simpa [sInf_image, sSup_image] using hle)

/-- Canonical `L`-fixing order isomorphism `Order.CanonicalExt L ≃o Order.CanonicalExtension L`. -/
noncomputable def canonicalExtOrderIsoCanonicalExtension :
    Order.CanonicalExt L ≃o Order.CanonicalExtension L :=
  Order.IsCanonicalExtension.orderIso
    (Order.CanonicalExt.isCanonicalExtension L) (canonicalExtension_isCanonicalExtension L)

/-- `canonicalExtOrderIsoCanonicalExtension L` sends `Order.CanonicalExt.emb L a` to `toCE a`. -/
@[simp, grind =] theorem canonicalExtOrderIsoCanonicalExtension_apply_emb (a : L) :
    canonicalExtOrderIsoCanonicalExtension L (Order.CanonicalExt.emb L a) =
      Order.CanonicalExtension.toCE a :=
  Order.IsCanonicalExtension.orderIso_apply_emb
    (Order.CanonicalExt.isCanonicalExtension L) (canonicalExtension_isCanonicalExtension L) a

/-- Inverse of `canonicalExtOrderIsoCanonicalExtension L` on `Order.CanonicalExtension.toCE a`. -/
@[simp, grind =] theorem canonicalExtOrderIsoCanonicalExtension_symm_toCE (a : L) :
    (canonicalExtOrderIsoCanonicalExtension L).symm (Order.CanonicalExtension.toCE a) =
      Order.CanonicalExt.emb L a :=
  Order.IsCanonicalExtension.orderIso_symm_apply_emb
    (Order.CanonicalExt.isCanonicalExtension L) (canonicalExtension_isCanonicalExtension L) a

end Bridge
end CanonicalExtensionUniquenessAndBridge

section UnaryExtensionsAndSmoothness
section Definitions
variable {L₁ : Type u} {L₂ : Type v} {C₁ : Type w} {C₂ : Type*}
  [PartialOrder L₁] [PartialOrder L₂] [CompleteLattice C₁] [CompleteLattice C₂]

/-- Lower (`σ`) canonical extension of a unary map `f : L₁ → L₂` along `e₁` and `e₂`. -/
@[expose] noncomputable def canonSigmaExt (e₁ : L₁ →o C₁) (e₂ : L₂ →o C₂) (f : L₁ → L₂)
    (u : C₁) : C₂ :=
  sSup {sInf {e₂ (f a) | (a : L₁) (_ : k ≤ e₁ a)} |
    (k : C₁) (_ : Order.IsClosedElem e₁ k) (_ : k ≤ u)}

/-- Upper (`π`) canonical extension of a unary map `f : L₁ → L₂` along `e₁` and `e₂`. -/
@[expose] noncomputable def canonPiExt (e₁ : L₁ →o C₁) (e₂ : L₂ →o C₂) (f : L₁ → L₂)
    (u : C₁) : C₂ :=
  sInf {sSup {e₂ (f a) | (a : L₁) (_ : e₁ a ≤ o)} |
    (o : C₁) (_ : Order.IsOpenElem e₁ o) (_ : u ≤ o)}

/-- Definitional unfolding of `canonSigmaExt`. -/
theorem canonSigmaExt_def (e₁ : L₁ →o C₁) (e₂ : L₂ →o C₂) (f : L₁ → L₂) :
    canonSigmaExt e₁ e₂ f = fun u ↦ sSup {sInf {e₂ (f a) | (a : L₁) (_ : k ≤ e₁ a)} |
      (k : C₁) (_ : Order.IsClosedElem e₁ k) (_ : k ≤ u)} := rfl

/-- Definitional unfolding of `canonPiExt`. -/
theorem canonPiExt_def (e₁ : L₁ →o C₁) (e₂ : L₂ →o C₂) (f : L₁ → L₂) :
    canonPiExt e₁ e₂ f = fun u ↦ sInf {sSup {e₂ (f a) | (a : L₁) (_ : e₁ a ≤ o)} |
      (o : C₁) (_ : Order.IsOpenElem e₁ o) (_ : u ≤ o)} := rfl

/-- On a shared canonical extension `(C, e)`, `canonSigmaExt e e f = Order.sigmaExt e (e ∘ f)`. -/
theorem canonSigmaExt_eq_sigmaExt {L : Type u} {C : Type v} [PartialOrder L] [CompleteLattice C]
    (e : L →o C) (f : L → L) : canonSigmaExt e e f = Order.sigmaExt e (e ∘ f) := by
  funext u; rw [Order.sigmaExt_eq_sSup_closed]; refine le_antisymm (sSup_le ?_) (sSup_le ?_) <;>
    · rintro _ ⟨k, hk, hku, rfl⟩; have h := Order.sigmaExt_of_isClosedElem e (e ∘ f) hk
      dsimp only [Function.comp_apply] at h; (first | rw [← h] | rw [h])
      exact le_sSup ⟨k, hk, hku, rfl⟩

/-- On a shared canonical extension `(C, e)`, `canonPiExt e e f = Order.piExt e (e ∘ f)`. -/
theorem canonPiExt_eq_piExt {L : Type u} {C : Type v} [PartialOrder L] [CompleteLattice C]
    (e : L →o C) (f : L → L) : canonPiExt e e f = Order.piExt e (e ∘ f) := by
  funext u; rw [Order.piExt_eq_sInf_open]; refine le_antisymm (le_sInf ?_) (le_sInf ?_) <;>
    · rintro _ ⟨o, ho, huo, rfl⟩; have h := Order.piExt_of_isOpenElem e (e ∘ f) ho
      dsimp only [Function.comp_apply] at h; (first | rw [h] | rw [← h])
      exact sInf_le ⟨o, ho, huo, rfl⟩

/-- `canonSigmaExt e₁ e₂ f` is monotone. -/
theorem canonSigmaExt_monotone (e₁ : L₁ →o C₁) (e₂ : L₂ →o C₂) (f : L₁ → L₂) :
    Monotone (canonSigmaExt e₁ e₂ f) := fun _ _ huv ↦
  sSup_le_sSup fun _ ⟨k, hk, hku, hk_eq⟩ ↦ ⟨k, hk, hku.trans huv, hk_eq⟩

/-- `canonPiExt e₁ e₂ f` is monotone. -/
theorem canonPiExt_monotone (e₁ : L₁ →o C₁) (e₂ : L₂ →o C₂) (f : L₁ → L₂) :
    Monotone (canonPiExt e₁ e₂ f) := fun _ _ huv ↦
  sInf_le_sInf fun _ ⟨o, ho, hvo, ho_eq⟩ ↦ ⟨o, ho, huv.trans hvo, ho_eq⟩

/-- Evaluation of `canonSigmaExt` on closed elements of `C₁`. -/
theorem canonSigmaExt_of_isClosedElem (e₁ : L₁ →o C₁) (e₂ : L₂ →o C₂) (f : L₁ → L₂)
    {k : C₁} (hk : Order.IsClosedElem e₁ k) :
    canonSigmaExt e₁ e₂ f k = sInf {e₂ (f a) | (a : L₁) (_ : k ≤ e₁ a)} :=
  le_antisymm (sSup_le fun _ ⟨_, _, hk'k, h⟩ ↦ h ▸ sInf_le_sInf fun _ ⟨a, hka, ha⟩ ↦
    ⟨a, hk'k.trans hka, ha⟩) (le_sSup ⟨k, hk, le_rfl, rfl⟩)

/-- Evaluation of `canonPiExt` on open elements of `C₁`. -/
theorem canonPiExt_of_isOpenElem (e₁ : L₁ →o C₁) (e₂ : L₂ →o C₂) (f : L₁ → L₂)
    {o : C₁} (ho : Order.IsOpenElem e₁ o) :
    canonPiExt e₁ e₂ f o = sSup {e₂ (f a) | (a : L₁) (_ : e₁ a ≤ o)} :=
  le_antisymm (sInf_le ⟨o, ho, le_rfl, rfl⟩) (le_sInf fun _ ⟨_, _, hoo', h⟩ ↦
    h ▸ sSup_le_sSup fun _ ⟨a, hao, ha⟩ ↦ ⟨a, hao.trans hoo', ha⟩)

/-- On embedded elements `e₁ a`, `canonSigmaExt e₁ e₂ f (e₁ a) = e₂ (f a)` for monotone `f`. -/
@[simp, grind =] theorem canonSigmaExt_emb {e₁ : L₁ →o C₁} (he₁ : Order.IsCanonicalExtension e₁)
    (e₂ : L₂ →o C₂) {f : L₁ → L₂} (hf : Monotone f) (a : L₁) :
    canonSigmaExt e₁ e₂ f (e₁ a) = e₂ (f a) := by
  rw [canonSigmaExt_of_isClosedElem e₁ e₂ f (Order.isClosedElem_emb e₁ a)]
  exact le_antisymm (sInf_le ⟨a, le_rfl, rfl⟩)
    (le_sInf fun _ ⟨_, hab, h⟩ ↦ h ▸ e₂.monotone (hf (he₁.le_iff_le.mp hab)))

/-- On embedded elements `e₁ a`, `canonPiExt e₁ e₂ f (e₁ a) = e₂ (f a)` for monotone `f`. -/
@[simp, grind =] theorem canonPiExt_emb {e₁ : L₁ →o C₁} (he₁ : Order.IsCanonicalExtension e₁)
    (e₂ : L₂ →o C₂) {f : L₁ → L₂} (hf : Monotone f) (a : L₁) :
    canonPiExt e₁ e₂ f (e₁ a) = e₂ (f a) := by
  rw [canonPiExt_of_isOpenElem e₁ e₂ f (Order.isOpenElem_emb e₁ a)]
  exact le_antisymm (sSup_le fun _ ⟨_, hba, h⟩ ↦ h ▸ e₂.monotone (hf (he₁.le_iff_le.mp hba)))
    (le_sSup ⟨a, le_rfl, rfl⟩)

/-- For any map `f : L₁ → L₂`, `canonSigmaExt e₁ e₂ f ≤ canonPiExt e₁ e₂ f`. -/
theorem canonSigmaExt_le_canonPiExt {e₁ : L₁ →o C₁} (he₁ : Order.IsCanonicalExtension e₁)
    (e₂ : L₂ →o C₂) (f : L₁ → L₂) (u : C₁) :
    canonSigmaExt e₁ e₂ f u ≤ canonPiExt e₁ e₂ f u := by
  refine sSup_le ?_; rintro _ ⟨k, hk, hku, rfl⟩; refine le_sInf ?_; rintro _ ⟨o, ho, huo, rfl⟩
  obtain ⟨a, hka, hao⟩ := he₁.exists_between_of_isClosedElem_le_isOpenElem hk ho (hku.trans huo)
  exact (sInf_le (s := {e₂ (f b) | (b : L₁) (_ : k ≤ e₁ b)}) ⟨a, hka, rfl⟩).trans
    (le_sSup ⟨a, hao, rfl⟩)

/-- On closed elements, `canonSigmaExt` and `canonPiExt` agree for every monotone `f`. -/
theorem canonSigmaExt_eq_canonPiExt_of_isClosedElem {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) (e₂ : L₂ →o C₂) {f : L₁ → L₂} (hf : Monotone f)
    {k : C₁} (hk : Order.IsClosedElem e₁ k) :
    canonSigmaExt e₁ e₂ f k = canonPiExt e₁ e₂ f k := by
  refine le_antisymm (canonSigmaExt_le_canonPiExt he₁ e₂ f k) ?_
  rw [canonSigmaExt_of_isClosedElem e₁ e₂ f hk]; refine le_sInf ?_; rintro _ ⟨a, hka, rfl⟩
  exact (canonPiExt_monotone e₁ e₂ f hka).trans_eq (canonPiExt_emb he₁ e₂ hf a)

/-- On open elements, `canonSigmaExt` and `canonPiExt` agree for every monotone `f`. -/
theorem canonSigmaExt_eq_canonPiExt_of_isOpenElem {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) (e₂ : L₂ →o C₂) {f : L₁ → L₂} (hf : Monotone f)
    {o : C₁} (ho : Order.IsOpenElem e₁ o) :
    canonSigmaExt e₁ e₂ f o = canonPiExt e₁ e₂ f o := by
  refine le_antisymm (canonSigmaExt_le_canonPiExt he₁ e₂ f o) ?_
  rw [canonPiExt_of_isOpenElem e₁ e₂ f ho]; refine sSup_le ?_; rintro _ ⟨a, hao, rfl⟩
  exact (canonSigmaExt_emb he₁ e₂ hf a).symm.trans_le (canonSigmaExt_monotone e₁ e₂ f hao)

end Definitions

section ArbitraryBoundedLatticeSmoothness
variable {L₁ : Type u} {L₂ : Type v} {C₁ : Type w} {C₂ : Type*}
  [Lattice L₁] [BoundedOrder L₁] [Lattice L₂] [BoundedOrder L₂]
  [CompleteLattice C₁] [CompleteLattice C₂]

private lemma canonSigmaExt_closed_le_open_witness {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) {e₂ : L₂ →o C₂} (he₂ : Order.IsCanonicalExtension e₂)
    (f : SupBotHom L₁ L₂) {u : C₁} {o₂ : C₂} (ho₂ : Order.IsOpenElem e₂ o₂)
    (hle : canonSigmaExt e₁ e₂ f u ≤ o₂) :
    u ≤ sSup (e₁ '' {a : L₁ | e₂ (f a) ≤ o₂}) ∧
      canonPiExt e₁ e₂ f (sSup (e₁ '' {a : L₁ | e₂ (f a) ≤ o₂})) ≤ o₂ := by
  let W : Set L₁ := {a : L₁ | e₂ (f a) ≤ o₂}
  have hWne : W.Nonempty := ⟨⊥, by simp [W, map_bot f, he₂.map_bot]⟩
  have hWdir : DirectedOn (· ≤ ·) W := fun a ha b hb ↦ ⟨a ⊔ b, by
    change e₂ (f (a ⊔ b)) ≤ o₂; rw [map_sup f, he₂.map_sup]; exact sup_le ha hb,
    le_sup_left, le_sup_right⟩
  refine ⟨?_, ?_⟩
  · rw [← he₁.sSup_closed_le u]; refine sSup_le ?_; rintro k ⟨hk, hku⟩
    obtain ⟨F, hFne, hFdir, rfl⟩ := Order.isClosedElem_iff.mp hk
    have hfFdir : DirectedOn (· ≥ ·) (f '' F) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; obtain ⟨c, hc, hca, hcb⟩ := hFdir a ha b hb
      exact ⟨f c, ⟨c, hc, rfl⟩, OrderHomClass.mono f hca, OrderHomClass.mono f hcb⟩
    have hinf_eq : sInf {e₂ (f a) | (a : L₁) (_ : sInf (e₁ '' F) ≤ e₁ a)} =
        sInf (e₂ '' (f '' F)) := le_antisymm
      (le_sInf fun _ ⟨_, ⟨c, hc, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ sInf_le
        (s := {e₂ (f a) | (a : L₁) (_ : sInf (e₁ '' F) ≤ e₁ a)})
        ⟨c, sInf_le (mem_image_of_mem e₁ hc), rfl⟩)
      (le_sInf fun _ ⟨a, ha, h⟩ ↦ by
        obtain ⟨c, hc, hca⟩ := (he₁.sInf_image_le_emb_iff hFne hFdir a).mp ha
        exact h ▸ (sInf_le (mem_image_of_mem e₂ (mem_image_of_mem f hc))).trans
          (e₂.monotone (OrderHomClass.mono f hca)))
    have hk_le : sInf {e₂ (f a) | (a : L₁) (_ : sInf (e₁ '' F) ≤ e₁ a)} ≤
        canonSigmaExt e₁ e₂ f u := le_sSup ⟨sInf (e₁ '' F), hk, hku, rfl⟩
    obtain ⟨I₂, hI₂ne, hI₂dir, rfl⟩ := Order.isOpenElem_iff.mp ho₂
    obtain ⟨_, ⟨a, haF, rfl⟩, y, hyI₂, hfy⟩ :=
      he₂.compact (f '' F) I₂ (hFne.image f) hfFdir hI₂ne hI₂dir (hinf_eq ▸ (hk_le.trans hle))
    exact (sInf_le (mem_image_of_mem e₁ haF)).trans (le_sSup (mem_image_of_mem e₁
      ((e₂.monotone hfy).trans (le_sSup (mem_image_of_mem e₂ hyI₂)))))
  · rw [canonPiExt_of_isOpenElem e₁ e₂ f (Order.isOpenElem_iff.mpr ⟨W, hWne, hWdir, rfl⟩)]
    refine sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, haW, hxa⟩ := (he₁.emb_le_sSup_image_iff hWne hWdir x).mp hx
    exact (e₂.monotone (OrderHomClass.mono f hxa)).trans haW

private lemma canonPiExt_open_ge_closed_witness {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) {e₂ : L₂ →o C₂} (he₂ : Order.IsCanonicalExtension e₂)
    (f : InfTopHom L₁ L₂) {u : C₁} {k₂ : C₂} (hk₂ : Order.IsClosedElem e₂ k₂)
    (hle : k₂ ≤ canonPiExt e₁ e₂ f u) :
    sInf (e₁ '' {a : L₁ | k₂ ≤ e₂ (f a)}) ≤ u ∧
      k₂ ≤ canonSigmaExt e₁ e₂ f (sInf (e₁ '' {a : L₁ | k₂ ≤ e₂ (f a)})) := by
  let D : Set L₁ := {a : L₁ | k₂ ≤ e₂ (f a)}
  have hDne : D.Nonempty := ⟨⊤, by simp [D, map_top f, he₂.map_top]⟩
  have hDdir : DirectedOn (· ≥ ·) D := fun a ha b hb ↦ ⟨a ⊓ b, by
    change k₂ ≤ e₂ (f (a ⊓ b)); rw [map_inf f, he₂.map_inf]; exact le_inf ha hb,
    inf_le_left, inf_le_right⟩
  refine ⟨?_, ?_⟩
  · rw [← he₁.sInf_open_ge u]; refine le_sInf ?_; rintro o ⟨ho, huo⟩
    obtain ⟨I, hIne, hIdir, rfl⟩ := Order.isOpenElem_iff.mp ho
    have hfIdir : DirectedOn (· ≤ ·) (f '' I) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; obtain ⟨c, hc, hac, hbc⟩ := hIdir a ha b hb
      exact ⟨f c, ⟨c, hc, rfl⟩, OrderHomClass.mono f hac, OrderHomClass.mono f hbc⟩
    have hsup_eq : sSup {e₂ (f a) | (a : L₁) (_ : e₁ a ≤ sSup (e₁ '' I))} =
        sSup (e₂ '' (f '' I)) := le_antisymm
      (sSup_le fun _ ⟨a, ha, h⟩ ↦ by
        obtain ⟨c, hc, hac⟩ := (he₁.emb_le_sSup_image_iff hIne hIdir a).mp ha
        exact h ▸ (e₂.monotone (OrderHomClass.mono f hac)).trans
          (le_sSup (mem_image_of_mem e₂ (mem_image_of_mem f hc))))
      (sSup_le fun _ ⟨_, ⟨c, hc, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ le_sSup
        (s := {e₂ (f a) | (a : L₁) (_ : e₁ a ≤ sSup (e₁ '' I))})
        ⟨c, le_sSup (mem_image_of_mem e₁ hc), rfl⟩)
    have hpi_le : canonPiExt e₁ e₂ f u ≤
        sSup {e₂ (f a) | (a : L₁) (_ : e₁ a ≤ sSup (e₁ '' I))} :=
      sInf_le ⟨sSup (e₁ '' I), ho, huo, rfl⟩
    obtain ⟨F₂, hF₂ne, hF₂dir, rfl⟩ := Order.isClosedElem_iff.mp hk₂
    obtain ⟨x, hxF₂, _, ⟨a, haI, rfl⟩, hxf⟩ :=
      he₂.compact F₂ (f '' I) hF₂ne hF₂dir (hIne.image f) hfIdir (hsup_eq ▸ (hle.trans hpi_le))
    exact (sInf_le (mem_image_of_mem e₁ ((sInf_le (mem_image_of_mem e₂ hxF₂)).trans
      (e₂.monotone hxf)))).trans (le_sSup (mem_image_of_mem e₁ haI))
  · rw [canonSigmaExt_of_isClosedElem e₁ e₂ f (Order.isClosedElem_iff.mpr ⟨D, hDne, hDdir, rfl⟩)]
    refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, haD, hax⟩ := (he₁.sInf_image_le_emb_iff hDne hDdir x).mp hx
    exact haD.trans (e₂.monotone (OrderHomClass.mono f hax))

/-- **(σ, π)-smoothness for join-preserving homomorphisms on arbitrary bounded lattices**. -/
theorem canonSigmaExt_eq_canonPiExt_of_supBotHom {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) {e₂ : L₂ →o C₂} (he₂ : Order.IsCanonicalExtension e₂)
    (f : SupBotHom L₁ L₂) : canonSigmaExt e₁ e₂ f = canonPiExt e₁ e₂ f := funext fun u ↦
  le_antisymm (canonSigmaExt_le_canonPiExt he₁ e₂ f u) <| he₂.le_iff_forall_open.mpr fun _ ho h ↦
    let ⟨hu, hpi⟩ := canonSigmaExt_closed_le_open_witness he₁ he₂ f ho h
    (canonPiExt_monotone e₁ e₂ f hu).trans hpi

/-- `canonSigmaExt e₁ e₂ f` preserves arbitrary suprema for `SupBotHom L₁ L₂`. -/
theorem canonSigmaExt_sSup_of_supBotHom {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) {e₂ : L₂ →o C₂} (he₂ : Order.IsCanonicalExtension e₂)
    (f : SupBotHom L₁ L₂) (S : Set C₁) :
    canonSigmaExt e₁ e₂ f (sSup S) = ⨆ u ∈ S, canonSigmaExt e₁ e₂ f u := by
  refine le_antisymm ?_ (iSup₂_le fun u hu ↦ canonSigmaExt_monotone e₁ e₂ f (le_sSup hu))
  refine he₂.le_iff_forall_open.mpr fun o₂ ho₂ hle ↦ ?_
  have hbot := canonSigmaExt_closed_le_open_witness he₁ he₂ f ho₂ (by
    rw [← he₁.map_bot, canonSigmaExt_emb he₁ e₂ (OrderHomClass.mono f) ⊥, map_bot f, he₂.map_bot]
    exact bot_le : canonSigmaExt e₁ e₂ f ⊥ ≤ o₂)
  exact (canonSigmaExt_le_canonPiExt he₁ e₂ f (sSup S)).trans ((canonPiExt_monotone e₁ e₂ f
    (sSup_le fun u hu ↦ (canonSigmaExt_closed_le_open_witness he₁ he₂ f ho₂
      ((le_iSup₂ u hu).trans hle)).1)).trans hbot.2)

/-- **(σ, π)-smoothness for meet-preserving homomorphisms on arbitrary bounded lattices**. -/
theorem canonSigmaExt_eq_canonPiExt_of_infTopHom {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) {e₂ : L₂ →o C₂} (he₂ : Order.IsCanonicalExtension e₂)
    (f : InfTopHom L₁ L₂) : canonSigmaExt e₁ e₂ f = canonPiExt e₁ e₂ f := funext fun u ↦
  le_antisymm (canonSigmaExt_le_canonPiExt he₁ e₂ f u) <| he₂.le_iff_forall_closed.mpr fun _ hk h ↦
    let ⟨hk', hsig⟩ := canonPiExt_open_ge_closed_witness he₁ he₂ f hk h
    hsig.trans (canonSigmaExt_monotone e₁ e₂ f hk')

/-- `canonPiExt e₁ e₂ f` preserves arbitrary infima for `InfTopHom L₁ L₂`. -/
theorem canonPiExt_sInf_of_infTopHom {e₁ : L₁ →o C₁} (he₁ : Order.IsCanonicalExtension e₁)
    {e₂ : L₂ →o C₂} (he₂ : Order.IsCanonicalExtension e₂) (f : InfTopHom L₁ L₂) (S : Set C₁) :
    canonPiExt e₁ e₂ f (sInf S) = ⨅ u ∈ S, canonPiExt e₁ e₂ f u := by
  refine le_antisymm (le_iInf₂ fun u hu ↦ canonPiExt_monotone e₁ e₂ f (sInf_le hu)) ?_
  refine he₂.le_iff_forall_closed.mpr fun k₂ hk₂ hle ↦ ?_
  have htop := canonPiExt_open_ge_closed_witness he₁ he₂ f hk₂ (by
    rw [← he₁.map_top, canonPiExt_emb he₁ e₂ (OrderHomClass.mono f) ⊤, map_top f, he₂.map_top]
    exact le_top : k₂ ≤ canonPiExt e₁ e₂ f ⊤)
  exact htop.2.trans ((canonSigmaExt_monotone e₁ e₂ f (le_sInf fun u hu ↦
    (canonPiExt_open_ge_closed_witness he₁ he₂ f hk₂ (hle.trans (iInf₂_le u hu))).1)).trans
    (canonSigmaExt_le_canonPiExt he₁ e₂ f (sInf S)))

/-- **(σ, π)-smoothness for bounded lattice homomorphisms on arbitrary bounded lattices**. -/
theorem canonSigmaExt_eq_canonPiExt_of_boundedLatticeHom {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) {e₂ : L₂ →o C₂} (he₂ : Order.IsCanonicalExtension e₂)
    (f : BoundedLatticeHom L₁ L₂) : canonSigmaExt e₁ e₂ f = canonPiExt e₁ e₂ f :=
  canonSigmaExt_eq_canonPiExt_of_supBotHom he₁ he₂ f.toSupBotHom

/-- The unique `CompleteLatticeHom C₁ C₂` induced by a `BoundedLatticeHom L₁ L₂`. -/
noncomputable def canonExtCompleteLatticeHom {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) {e₂ : L₂ →o C₂} (he₂ : Order.IsCanonicalExtension e₂)
    (f : BoundedLatticeHom L₁ L₂) : CompleteLatticeHom C₁ C₂ where
  toFun := canonSigmaExt e₁ e₂ f
  map_sSup' S := by
    simpa [sSup_image] using canonSigmaExt_sSup_of_supBotHom he₁ he₂ f.toSupBotHom S
  map_sInf' S := by
    rw [canonSigmaExt_eq_canonPiExt_of_boundedLatticeHom he₁ he₂ f]
    simpa [sInf_image] using canonPiExt_sInf_of_infTopHom he₁ he₂ f.toInfTopHom S

/-- Evaluation of `canonExtCompleteLatticeHom` on embedded elements `e₁ a`. -/
@[simp, grind =] theorem canonExtCompleteLatticeHom_emb {e₁ : L₁ →o C₁}
    (he₁ : Order.IsCanonicalExtension e₁) {e₂ : L₂ →o C₂} (he₂ : Order.IsCanonicalExtension e₂)
    (f : BoundedLatticeHom L₁ L₂) (a : L₁) :
    canonExtCompleteLatticeHom he₁ he₂ f (e₁ a) = e₂ (f a) :=
  canonSigmaExt_emb he₁ e₂ (OrderHomClass.mono f) a

end ArbitraryBoundedLatticeSmoothness

/-! ### Non-Smooth Monotone Map Counterexample on the Rational Unit Square -/

section NonSmoothCounterexample

/-- Closed rational unit interval $I = \{q \in \mathbb{Q} \mid 0 \le q \le 1\}$. -/
@[ext] structure RatUnitInterval where
  /-- Underlying rational coordinate. -/
  val : ℚ
  /-- Lower bound `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

namespace RatUnitInterval
/-- Linear order on `RatUnitInterval` induced by the underlying rational coordinate. -/
instance instLinearOrder : LinearOrder RatUnitInterval :=
  LinearOrder.lift' RatUnitInterval.val (fun _ _ ↦ RatUnitInterval.ext)

/-- Least element `0 : RatUnitInterval`. -/
instance instBot : Bot RatUnitInterval := ⟨⟨0, le_rfl, zero_le_one⟩⟩

/-- Greatest element `1 : RatUnitInterval`. -/
instance instTop : Top RatUnitInterval := ⟨⟨1, zero_le_one, le_rfl⟩⟩

/-- Bounded order on `RatUnitInterval` between `0` and `1`. -/
instance instBoundedOrder : BoundedOrder RatUnitInterval where
  le_top x := x.le_one; bot_le x := x.nonneg

@[simp] theorem val_bot : (⊥ : RatUnitInterval).val = 0 := rfl

@[simp] theorem val_top : (⊤ : RatUnitInterval).val = 1 := rfl

@[simp] theorem le_iff_val {x y : RatUnitInterval} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp] theorem val_sup (x y : RatUnitInterval) : (x ⊔ y).val = max x.val y.val := by
  rcases le_total x y with h | h <;>
    [rw [sup_of_le_right h, max_eq_right (le_iff_val.mp h)];
     rw [sup_of_le_left h, max_eq_left (le_iff_val.mp h)]]

@[simp] theorem val_inf (x y : RatUnitInterval) : (x ⊓ y).val = min x.val y.val := by
  rcases le_total x y with h | h <;>
    [rw [inf_of_le_left h, min_eq_left (le_iff_val.mp h)];
     rw [inf_of_le_right h, min_eq_right (le_iff_val.mp h)]]
end RatUnitInterval

/-- Map $f(x, y) = \mathrm{decide}(1 \le x + y)$ on $I \times I$. -/
@[expose] def nonSmoothThresholdMap : (RatUnitInterval × RatUnitInterval) →o Bool where
  toFun p := decide (1 ≤ p.1.val + p.2.val)
  monotone' p q hpq := by
    by_cases hp : 1 ≤ p.1.val + p.2.val
    · simp [hp, hp.trans (add_le_add (RatUnitInterval.le_iff_val.mp hpq.1)
        (RatUnitInterval.le_iff_val.mp hpq.2))]
    · simp [hp]

/-- Witness $u = (\bigvee_{q < 1/2} e(q, 1)) \wedge (\bigwedge_{r > 1/2} e(1, r))$. -/
noncomputable def nonSmoothWitnessElement :
    Order.CanonicalExt (RatUnitInterval × RatUnitInterval) :=
  (⨆ (q : RatUnitInterval) (_ : q.val < 1 / 2),
      Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval) (q, ⊤)) ⊓
    (⨅ (r : RatUnitInterval) (_ : (1 / 2 : ℚ) < r.val),
      Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval) (⊤, r))

/-- `OrderHom.id : Bool →o Bool` is a canonical extension of `Bool`. -/
theorem bool_id_isCanonicalExtension :
    Order.IsCanonicalExtension (OrderHom.id : Bool →o Bool) where
  sSup_closed_le x := le_antisymm (sSup_le fun _ h ↦ h.2)
    (le_sSup ⟨Order.isClosedElem_emb OrderHom.id x, le_rfl⟩)
  sInf_open_ge x := le_antisymm (sInf_le ⟨Order.isOpenElem_emb OrderHom.id x, le_rfl⟩)
    (le_sInf fun _ h ↦ h.2)
  compact F I hFne _ hIne _ hle := by
    have hF : sInf F ∈ F := by
      by_cases hf : false ∈ F; · exact (le_antisymm (sInf_le hf) bot_le) ▸ hf
      obtain ⟨b, hb⟩ := hFne; cases b; · exact absurd hb hf
      exact ((top_le_iff (a := sInf F)).mp (le_sInf fun c hc ↦
        by cases c <;> [exact absurd hc hf; rfl])) ▸ hb
    have hI : sSup I ∈ I := by
      by_cases ht : true ∈ I; · exact (le_antisymm le_top (le_sSup ht)) ▸ ht
      obtain ⟨b, hb⟩ := hIne; cases b; swap; · exact absurd hb ht
      exact ((le_bot_iff (a := sSup I)).mp (sSup_le fun c hc ↦
        by cases c <;> [rfl; exact absurd hc ht])) ▸ hb
    exact ⟨sInf F, hF, sSup I, hI, by simpa using hle⟩

private lemma nonSmooth_openSet_directed :
    ({p : RatUnitInterval × RatUnitInterval | p.1.val < 1 / 2 ∧ p.2 = ⊤}).Nonempty ∧
      DirectedOn (· ≤ ·)
        {p : RatUnitInterval × RatUnitInterval | p.1.val < 1 / 2 ∧ p.2 = ⊤} :=
  ⟨⟨(⊥, ⊤), by norm_num, rfl⟩, fun ⟨q₁, _⟩ ⟨hq₁, h1⟩ ⟨q₂, _⟩ ⟨hq₂, h2⟩ ↦
    ⟨(q₁ ⊔ q₂, ⊤), ⟨by rw [RatUnitInterval.val_sup]; exact max_lt hq₁ hq₂, rfl⟩,
      ⟨le_sup_left, h1 ▸ le_rfl⟩, ⟨le_sup_right, h2 ▸ le_rfl⟩⟩⟩

private lemma nonSmooth_openPart_eq_sSup :
    (⨆ (q : RatUnitInterval) (_ : q.val < 1 / 2),
      Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval) (q, ⊤)) =
      sSup (Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval) ''
        {p : RatUnitInterval × RatUnitInterval | p.1.val < 1 / 2 ∧ p.2 = ⊤}) := by
  refine le_antisymm (iSup₂_le fun q hq ↦ le_sSup (mem_image_of_mem _ ⟨hq, rfl⟩)) (sSup_le ?_)
  rintro _ ⟨⟨q, _⟩, ⟨hq, rfl⟩, rfl⟩; exact le_iSup_of_le q (le_iSup_of_le hq le_rfl)

private lemma nonSmooth_exists_r_le_open
    {o : Order.CanonicalExt (RatUnitInterval × RatUnitInterval)}
    (ho : Order.IsOpenElem (Order.CanonicalExt.emb _) o) (huo : nonSmoothWitnessElement ≤ o)
    (q : RatUnitInterval) (hq : q.val < 1 / 2) :
    ∃ r : RatUnitInterval, (1 / 2 : ℚ) < r.val ∧ Order.CanonicalExt.emb _ (q, r) ≤ o := by
  let A := RatUnitInterval × RatUnitInterval; let he := Order.CanonicalExt.isCanonicalExtension A
  let D : Set A := {p : A | p.1 = q ∧ (1 / 2 : ℚ) < p.2.val}
  have hDne : D.Nonempty := ⟨(q, ⊤), rfl, by norm_num⟩
  have hDdir : DirectedOn (· ≥ ·) D := fun ⟨x, r₁⟩ ⟨hx, hr₁⟩ ⟨y, r₂⟩ ⟨hy, hr₂⟩ ↦
    ⟨(q, r₁ ⊓ r₂), ⟨rfl, by rw [RatUnitInterval.val_inf]; exact lt_min hr₁ hr₂⟩,
      ⟨hx ▸ le_rfl, inf_le_left⟩, ⟨hy ▸ le_rfl, inf_le_right⟩⟩
  have hk_le_u : sInf (Order.CanonicalExt.emb A '' D) ≤ nonSmoothWitnessElement :=
    le_inf ((sInf_le (s := Order.CanonicalExt.emb A '' D)
        (mem_image_of_mem _ (x := (q, ⊤)) ⟨rfl, by norm_num⟩)).trans
        (le_iSup_of_le q (le_iSup_of_le hq le_rfl)))
      (le_iInf₂ fun r hr ↦ (sInf_le (s := Order.CanonicalExt.emb A '' D)
        (mem_image_of_mem _ (x := (q, r)) ⟨rfl, hr⟩)).trans
        ((Order.CanonicalExt.emb A).monotone ⟨le_top, le_rfl⟩))
  obtain ⟨b, hkb, hbo⟩ := he.exists_between_of_isClosedElem_le_isOpenElem
    (Order.isClosedElem_iff.mpr ⟨D, hDne, hDdir, rfl⟩) ho (hk_le_u.trans huo)
  obtain ⟨⟨_, r⟩, ⟨rfl, hr⟩, hxr⟩ := (he.sInf_image_le_emb_iff hDne hDdir b).mp hkb
  exact ⟨r, hr, ((Order.CanonicalExt.emb A).monotone hxr).trans hbo⟩

/-- On `nonSmoothWitnessElement`, the lower extension `canonSigmaExt` evaluates to `false`. -/
theorem nonSmooth_sigmaExt_eq_false :
    canonSigmaExt (Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval))
      (OrderHom.id : Bool →o Bool) nonSmoothThresholdMap nonSmoothWitnessElement = false := by
  let A := RatUnitInterval × RatUnitInterval; let he := Order.CanonicalExt.isCanonicalExtension A
  refine le_bot_iff.mp (sSup_le ?_); rintro _ ⟨k, hk, hku, rfl⟩
  have ho := Order.isOpenElem_iff.mpr
    ⟨_, nonSmooth_openSet_directed.1, nonSmooth_openSet_directed.2, nonSmooth_openPart_eq_sSup⟩
  obtain ⟨⟨x₁, y₁⟩, hkx₁, hx₁o⟩ :=
    he.exists_between_of_isClosedElem_le_isOpenElem hk ho (hku.trans inf_le_left)
  obtain ⟨⟨q, _⟩, ⟨hq, _⟩, hx₁q⟩ := (he.emb_le_sSup_image_iff nonSmooth_openSet_directed.1
    nonSmooth_openSet_directed.2 (x₁, y₁)).mp (nonSmooth_openPart_eq_sSup ▸ hx₁o)
  have hx₁_lt : x₁.val < 1 / 2 := lt_of_le_of_lt (RatUnitInterval.le_iff_val.mp hx₁q.1) hq
  let r : RatUnitInterval := ⟨1 / 2 + (1 / 2 - x₁.val) / 2,
    by linarith, by have := x₁.nonneg; linarith⟩
  have hr_half : (1 / 2 : ℚ) < r.val := by dsimp [r]; linarith
  have hf_false : nonSmoothThresholdMap ((x₁, y₁) ⊓ (⊤, r)) = false := by
    change decide (1 ≤ (x₁ ⊓ ⊤).val + (y₁ ⊓ r).val) = false
    rw [decide_eq_false_iff_not, RatUnitInterval.val_inf, RatUnitInterval.val_inf]
    have h1 := min_eq_left x₁.le_one; have h2 : min y₁.val r.val ≤ r.val := min_le_right _ _
    dsimp [r] at *; linarith
  exact (sInf_le (s := {nonSmoothThresholdMap a | (a : A) (_ : k ≤ Order.CanonicalExt.emb A a)})
    ⟨(x₁, y₁) ⊓ (⊤, r), by
      rw [he.map_inf]; exact le_inf hkx₁ (hku.trans (inf_le_right.trans (iInf₂_le r hr_half))),
      rfl⟩).trans_eq hf_false

/-- On `nonSmoothWitnessElement`, the upper extension `canonPiExt` evaluates to `true`. -/
theorem nonSmooth_piExt_eq_true :
    canonPiExt (Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval))
      (OrderHom.id : Bool →o Bool) nonSmoothThresholdMap nonSmoothWitnessElement = true := by
  let A := RatUnitInterval × RatUnitInterval; let he := Order.CanonicalExt.isCanonicalExtension A
  refine top_le_iff.mp (le_sInf ?_); rintro _ ⟨o, ho, huo, rfl⟩
  obtain ⟨r₁, hr₁, ho₁⟩ := nonSmooth_exists_r_le_open ho huo ⊥ (by norm_num)
  let q₂ : RatUnitInterval := ⟨1 - r₁.val, by linarith [r₁.le_one], by linarith [r₁.nonneg]⟩
  obtain ⟨r₂, _, ho₂⟩ := nonSmooth_exists_r_le_open ho huo q₂ (by dsimp [q₂]; linarith)
  have hf_true : nonSmoothThresholdMap ((⊥, r₁) ⊔ (q₂, r₂)) = true := by
    change decide (1 ≤ (⊥ ⊔ q₂).val + (r₁ ⊔ r₂).val) = true
    rw [decide_eq_true_iff, RatUnitInterval.val_sup, RatUnitInterval.val_sup]
    have h1 : q₂.val ≤ max (⊥ : RatUnitInterval).val q₂.val := le_max_right _ _
    have h2 : r₁.val ≤ max r₁.val r₂.val := le_max_left _ _; dsimp [q₂] at *; linarith
  exact hf_true.symm.trans_le <| le_sSup
    (s := {nonSmoothThresholdMap a | (a : A) (_ : Order.CanonicalExt.emb A a ≤ o)})
    ⟨(⊥, r₁) ⊔ (q₂, r₂), by rw [he.map_sup]; exact sup_le ho₁ ho₂, rfl⟩

/-- Smoothness fails for `nonSmoothThresholdMap` at `nonSmoothWitnessElement`. -/
theorem exists_nonSmooth_monotone_canonicalExt :
    canonSigmaExt (Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval))
      (OrderHom.id : Bool →o Bool) nonSmoothThresholdMap nonSmoothWitnessElement = false ∧
    canonPiExt (Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval))
      (OrderHom.id : Bool →o Bool) nonSmoothThresholdMap nonSmoothWitnessElement = true ∧
    canonSigmaExt (Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval))
      (OrderHom.id : Bool →o Bool) nonSmoothThresholdMap nonSmoothWitnessElement <
    canonPiExt (Order.CanonicalExt.emb (RatUnitInterval × RatUnitInterval))
      (OrderHom.id : Bool →o Bool) nonSmoothThresholdMap nonSmoothWitnessElement :=
  ⟨nonSmooth_sigmaExt_eq_false, nonSmooth_piExt_eq_true, by
    rw [nonSmooth_sigmaExt_eq_false, nonSmooth_piExt_eq_true]; decide⟩

end NonSmoothCounterexample
end UnaryExtensionsAndSmoothness
end Order.PreorderRollerMacNeille
end
