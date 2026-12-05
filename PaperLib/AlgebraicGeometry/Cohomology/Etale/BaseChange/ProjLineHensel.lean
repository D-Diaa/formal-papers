/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange.ProjLineEfface

import Mathlib.Data.ZMod.QuotientRing
import TauCeti.FieldTheory.IsSepClosed

/-!
# Strictly Henselian Roots-of-Unity Comparison, Base Change, and Noetherian Reduction on `ℙ¹`

Building on `ProjLineEfface`, this module establishes the strictly Henselian roots-of-unity
trivialization and twist-`0`-to-`1` comparison infrastructure for `f : ℙ¹_A → Spec A` over an
arbitrary strictly Henselian local ring `(A, 𝔪, k)` with `IsUnit (n : A)` (SGA 4, Exposé XII,
§5.1; Milne, *Étale Cohomology*, Ch. VI, §2.1; Stacks Project, Tags `0A3K`–`0A3N`):

1. **Chern-twist equivalence and unconditional degree-`2` surjectivity**: canonical degree-`2`
   Chern-twist equivalence (`projLineChernTwistAddEquiv`, `projLineChernTwistAddEquiv_apply`) and
   unconditional degree-`2` closed-fiber surjectivity
   (`projLine_closedFiber_pullback_two_surjective`).
2. **Unified all-degree proper base change and compatibilities**: all-degree and all-twist proper
   base change (`projLine_pbc_bijective_of_mu`), local-homomorphism functoriality
   (`projLine_pbc_localHom_of_mu`), and trivial `GL₂(A)`-action (`projLine_GL2_trivial_of_mu`).
3. **Noetherian reduction**: filtered-colimit reduction of full proper base change on `ℙ¹_A` to
   Noetherian strictly Henselian local rings (`projLine_pbc_of_noetherian`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 1–3 (LNM 269, 270, 305), Springer,
  1972–1973, Exposé VII §5.8 & Exposé XII §5.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter VI, §2.
* The Stacks Project Authors, *The Stacks Project*, Tags `09YQ`, `0A3K`–`0A3N`.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange

section HenselCore

attribute [local instance high]
  PaperLib.AlgebraicGeometry.Cohomology.instHasSheafifySmallEtaleAddCommGrpCat
  PaperLib.AlgebraicGeometry.Cohomology.instHasExtSheafSmallEtaleAddCommGrpCat
  PaperLib.AlgebraicGeometry.Cohomology.instEnoughInjectivesSmallEtaleAddCommGrpCat

private lemma subsingleton_of_inj_h {α β : Sort*} {f : α → β} (hf : Function.Injective f)
    (h : Subsingleton β) : Subsingleton α :=
  ⟨fun x y ↦ hf (h.elim (f x) (f y))⟩

private lemma bijective_of_subsingleton_h {α β : Type*} [Nonempty α]
    (hα : Subsingleton α) (hβ : Subsingleton β) (f : α → β) : Function.Bijective f :=
  ⟨fun _ _ _ ↦ hα.elim _ _, fun _ ↦ ⟨Classical.arbitrary α, hβ.elim _ _⟩⟩

private lemma sheafH_nonempty_h {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (q : ℕ) : Nonempty (F.H q) :=
  ⟨0⟩

private lemma isSepClosed_res_of_field_h (k : Type u) [Field k] [IsSepClosed k] :
    IsSepClosed (IsLocalRing.ResidueField k) :=
  IsSepClosed.of_ringEquiv <| RingEquiv.ofBijective (IsLocalRing.residue k)
    ⟨(IsLocalRing.residue k).injective, IsLocalRing.residue_surjective⟩

private lemma isUnit_nat_map_hom_h {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (hn : IsUnit (n : R)) : IsUnit (n : S) := by
  simpa only [map_natCast] using hn.map φ

private lemma neZero_of_isUnit_nat_h {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : IsUnit (n : R)) : NeZero n :=
  ⟨by rintro rfl; simp at hn⟩

private def sheafHAddEquiv_h {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ) :
    F.H q ≃+ G.H q :=
  ((Sheaf.functorH X.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv

private lemma sheafH_map_bijective_of_isIso_h {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) [IsIso φ] (q : ℕ) :
    Function.Bijective (Sheaf.H.map φ q) :=
  (sheafHAddEquiv_h (asIso φ) q).bijective

private lemma sheafH_iso_bijective_h {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ) :
    Function.Bijective (Sheaf.H.map e.hom q) :=
  sheafH_map_bijective_of_isIso_h e.hom q

private lemma sheafH_iso_inv_bijective_h {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G) (q : ℕ) :
    Function.Bijective (Sheaf.H.map e.inv q) :=
  sheafH_map_bijective_of_isIso_h e.inv q

private lemma map_nsmul_eq_h {X : Scheme.{u}} {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) (n q : ℕ) (x : F.H q) :
    Sheaf.H.map (n • φ) q x = n • Sheaf.H.map φ q x := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    exact congrArg (fun f : F.H q →+ G.H q ↦ f x) (congrArg AddCommGrpCat.Hom.hom
      ((Sheaf.functorH X.smallEtaleTopology q).map_zero (X := F) (Y := G)))
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    have hadd := congrArg (fun f : F.H q →+ G.H q ↦ f x) (congrArg AddCommGrpCat.Hom.hom
      ((Sheaf.functorH X.smallEtaleTopology q).map_add (f := m • φ) (g := φ)))
    exact hadd.trans (congrArg (· + Sheaf.H.map φ q x) ih)

-- Lightweight retyped bridges using local shortcut `HasSheafify`/`HasExt` instances.
private def pbFast {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ) :
    (smallEtaleMuTensor Y n r).H q →+ (smallEtaleMuTensor X n r).H q :=
  smallEtaleMuTensorCohomologyPullback f n r q

private def ctFast (R : Type u) [CommRing R] (n : ℕ)
    (hn : IsUnit (n : Γ(projectiveLine R, ⊤))) (s : ℕ) :
    muTensorGroup R n s →+ (smallEtaleMuTensor (projectiveLine R) n (s + 1)).H 2 :=
  chernTwistMap R n hn s

private def muH0Fast {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) (n r : ℕ) :
    muTensorGroup R n r →+ (smallEtaleMuTensor X n r).H 0 :=
  muTensorToH0 π n r

private lemma ctFast_pullback {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (hnR : IsUnit (n : Γ(projectiveLine R, ⊤))) (hnS : IsUnit (n : Γ(projectiveLine S, ⊤)))
    (s : ℕ) (a : muTensorGroup R n s) :
    pbFast (projectiveLineMap φ) n (s + 1) 2 (ctFast R n hnR s a) =
      ctFast S n hnS s (muTensorGroupMap φ n s a) :=
  chernTwistMap_pullback φ n hnR hnS s a

private lemma scheme_fast_bridges {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (∀ (n r q : ℕ) (P : ∀ {α β : Type u}, (α → β) → Prop),
      P (pbFast f n r q) ↔ P (smallEtaleMuTensorCohomologyPullback f n r q)) ∧
    (∀ {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
        (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R)),
        f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ) → ∀ (n r : ℕ) (a : muTensorGroup R n r),
        pbFast f n r 0 (muH0Fast πY n r a) = muH0Fast πX n r (muTensorGroupMap φ n r a)) ∧
    (∀ (g : X ⟶ X) (n r q : ℕ),
      (∀ x, pbFast g n r q x = x) ↔
        (∀ x, smallEtaleMuTensorCohomologyPullback g n r q x = x)) ∧
    (∀ (n : ℕ) (α : smallEtaleMuTensor Y n 0 ⟶ smallEtaleMuTensor Y n 1)
        (β : smallEtaleMuTensor X n 0 ⟶ smallEtaleMuTensor X n 1),
        α ≫ smallEtaleMuTensorPushHom f n 1 =
          smallEtaleMuTensorPushHom f n 0 ≫ (f.smallEtalePushforward AddCommGrpCat.{u}).map β →
        ∀ (q : ℕ) (x : (smallEtaleMuTensor Y n 0).H q),
          pbFast f n 1 q (Sheaf.H.map α q x) = Sheaf.H.map β q (pbFast f n 0 q x)) :=
  ⟨fun _ _ _ _ ↦ Iff.rfl,
   fun φ πX πY hsq n r a ↦ muTensorToH0_pullback φ f πX πY hsq n r a,
   fun _ _ _ _ ↦ Iff.rfl,
   fun _ α β hsq q x ↦ smallEtaleSheafCohomologyPullback_naturality f α β hsq q x⟩

private lemma muH0Fast_pullback {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) (n r : ℕ) (a : muTensorGroup R n r) :
    pbFast f n r 0 (muH0Fast πY n r a) = muH0Fast πX n r (muTensorGroupMap φ n r a) :=
  (scheme_fast_bridges f).2.1 φ πX πY hsq n r a

private lemma projLine_fast_bridges (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] :
    (∀ {n : ℕ}, IsUnit (n : A) → ∀ r : ℕ,
      Function.Bijective (muH0Fast (projectiveLine A ↘ Spec (.of A)) n r)) ∧
    (∀ {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ),
      Function.Injective (ctFast A n (isUnit_nat_projectiveLine hn) s)) ∧
    (∀ {n : ℕ} (hnk : IsUnit (n : IsLocalRing.ResidueField A)) (s : ℕ),
      Function.Bijective
        (ctFast (IsLocalRing.ResidueField A) n (isUnit_nat_projectiveLine hnk) s)) ∧
    (∀ {n : ℕ}, IsUnit (n : IsLocalRing.ResidueField A) → ∀ r d : ℕ,
      Subsingleton ((smallEtaleMuTensor (projectiveLine (IsLocalRing.ResidueField A)) n r).H
        (d + 3))) ∧
    (∀ {n : ℕ}, IsUnit (n : IsLocalRing.ResidueField A) → ∀ r : ℕ,
      Subsingleton ((smallEtaleMuTensor (projectiveLine (IsLocalRing.ResidueField A)) n r).H 1)) ∧
    (∀ {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ),
      Function.Bijective (ctFast A n (isUnit_nat_projectiveLine hn) s) ↔
        Function.Injective (pbFast (projectiveLineClosedFiber A) n 1 2)) ∧
    (∀ {n : ℕ}, IsUnit (n : A) → ∀ r : ℕ,
      Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H 1)) ∧
    (∀ (_ : ∃ c : (IsLocalRing.ResidueField A)ˣ, c ≠ 1) (n : ℕ)
        (hn : IsUnit (n : Γ(projectiveLine A, ⊤))) (s : ℕ) (a : muTensorGroup A n s)
        (g : Matrix.GeneralLinearGroup (Fin 2) A),
      pbFast (projectiveLineGL2Aut A g).asIso.hom n (s + 1) 2 (ctFast A n hn s a) =
        ctFast A n hn s a) ∧
    (∀ {n : ℕ}, IsUnit (n : A) → ∀ r q : ℕ,
      Subsingleton (((projectiveLine A).smallEtaleMu n).H (q + 3)) →
        Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H (q + 3))) := by
  have : IsSepClosed (IsLocalRing.ResidueField (IsLocalRing.ResidueField A)) :=
    isSepClosed_res_of_field_h (IsLocalRing.ResidueField A)
  refine ⟨fun hn r ↦ muTensorToH0_projectiveLine_bijective A hn r,
    fun hn s ↦ projLine_chernTwist_injective A hn s,
    fun hnk s ↦ projLine_chernTwist_bijective_of_isSepClosed (IsLocalRing.ResidueField A) hnk s,
    fun hnk r d ↦ projLine_H_add_three_muTensor_subsingleton_of_isSepClosed
      (IsLocalRing.ResidueField A) hnk r d,
    fun hnk r ↦ projLine_H1_muTensor_subsingleton (IsLocalRing.ResidueField A) hnk r,
    fun hn s ↦ projLine_chernTwist_bijective_iff_pullback_two_injective A hn s,
    fun hn r ↦ projLine_H1_muTensor_subsingleton A hn r,
    fun hcard n hn s a g ↦ projectiveLineGL2Aut_fixes_chernTwistMap A hcard n hn s a g,
    fun hn r q hvan ↦ projLine_H_add_three_muTensor_subsingleton_of_mu A hn r q hvan⟩

private lemma muH0Fast_bij (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective (muH0Fast (projectiveLine A ↘ Spec (.of A)) n r) :=
  (projLine_fast_bridges A).1 hn r

private lemma ctFast_inj (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ) :
    Function.Injective (ctFast A n (isUnit_nat_projectiveLine hn) s) :=
  (projLine_fast_bridges A).2.1 hn s

private lemma ctFast_bij_res (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hnk : IsUnit (n : IsLocalRing.ResidueField A)) (s : ℕ) :
    Function.Bijective (ctFast (IsLocalRing.ResidueField A) n (isUnit_nat_projectiveLine hnk) s) :=
  (projLine_fast_bridges A).2.2.1 hnk s

private lemma projLine_H_add_three_res_subsingleton (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hnk : IsUnit (n : IsLocalRing.ResidueField A)) (r d : ℕ) :
    Subsingleton ((smallEtaleMuTensor (projectiveLine (IsLocalRing.ResidueField A)) n r).H
      (d + 3)) :=
  (projLine_fast_bridges A).2.2.2.1 hnk r d

private lemma ctFast_bij_iff_pbFast (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ) :
    Function.Bijective (ctFast A n (isUnit_nat_projectiveLine hn) s) ↔
      Function.Injective (pbFast (projectiveLineClosedFiber A) n 1 2) :=
  (projLine_fast_bridges A).2.2.2.2.2.1 hn s

private lemma projLine_H1_subsingleton (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H 1) :=
  (projLine_fast_bridges A).2.2.2.2.2.2.1 hn r

private lemma projLine_H_add_three_muTensor_fast (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (hvan : Subsingleton (((projectiveLine A).smallEtaleMu n).H (q + 3))) :
    Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H (q + 3)) :=
  (projLine_fast_bridges A).2.2.2.2.2.2.2.2 hn r q hvan

private def zmodAddEquivRootsOfUnity_h {A : Type u} [CommRing A] [Nontrivial A] {n : ℕ}
    (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val))
    (hpow : ∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) :
    ZMod n ≃+ Additive (rootsOfUnity n A) :=
  have : NeZero n := neZero_of_isUnit_nat_h hn
  have : IsCyclic (rootsOfUnity n A) :=
    ⟨⟨ζ, fun u ↦ let ⟨i, hi⟩ := hpow u; ⟨i.val, by simp [hi]⟩⟩⟩
  (isPrimitiveRoot_of_sep hn ζ hsep).zmodEquivRootsOfUnity

private def smallEtaleMuTensorOneIsoConst_h {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) :
    smallEtaleMuTensor X n 1 ≅
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (.of (ULift.{u} (ZMod n))) :=
  have := isIso_smallEtaleMuTensorConstHom π hn 1
  let hζ := exists_primitiveRoot_of_strictlyHenselian A hn
  let e1 : muTensorGroup A n 1 ≃+ ULift.{u} (ZMod n) :=
    (ULift.ringEquiv.toAddEquiv.trans
      (zmodAddEquivRootsOfUnity_h hn hζ.choose hζ.choose_spec.1 hζ.choose_spec.2)).symm
  (asIso (smallEtaleMuTensorConstHom π n 1)).symm ≪≫
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso e1.toAddCommGrpIso

private def smallEtaleMuTensorZeroIsoMu {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) :
    smallEtaleMuTensor X n 0 ≅ X.smallEtaleMu n :=
  have := isIso_smallEtaleMuTensorConstHom π hn 0
  (asIso (smallEtaleMuTensorConstHom π n 0)).symm ≪≫
    (smallEtaleMuTensorOneIsoConst_h π hn).symm ≪≫
    smallEtaleMuTensorOneIso X n

private lemma inv_ΓSpecIso_comp_SpecMap_appTop {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of S)).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)

private lemma baseRing_comp_over {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
    {U V : X.Etaleᵒᵖ} (ψ : U ⟶ V) :
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (V.unop.hom ≫ π).appTop).hom =
      ψ.unop.left.appTop.hom.comp
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ π).appTop).hom :=
  congrArg CommRingCat.Hom.hom (by
    rw [← MorphismProperty.Over.w ψ.unop, Category.assoc, Scheme.Hom.comp_appTop,
      ← Category.assoc]; rfl)

private lemma baseRing_pushHom_comm {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) (U : Y.Etaleᵒᵖ) :
    ((smallEtaleStructPushHom f).hom.app U).hom.comp
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ πY).appTop).hom =
      ((Scheme.ΓSpecIso (.of S)).inv ≫
        ((f.smallEtaleBaseChange.obj U.unop).hom ≫ πX).appTop).hom.comp φ := by
  let eU : _ ≅ pullback U.unop.hom f :=
    Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)
  have hscheme : (eU.hom ≫ pullback.fst U.unop.hom f) ≫ (U.unop.hom ≫ πY) =
      ((f.smallEtaleBaseChange.obj U.unop).hom ≫ πX) ≫ Spec.map (CommRingCat.ofHom φ) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (eU.hom ≫ ·) (pullback.condition_assoc πY)).trans <|
      ((Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ f ≫ πY) (CategoryTheory.Over.w
          (f.smallEtaleBaseChangeCompForgetIso.hom.app U.unop)))).trans <|
      (congrArg (_ ≫ ·) hsq).trans (Category.assoc _ _ _).symm
  exact congrArg CommRingCat.Hom.hom <|
    (Category.assoc _ _ _).trans <|
      (congrArg ((Scheme.ΓSpecIso (.of R)).inv ≫ ·)
        ((Scheme.Hom.comp_appTop _ _).symm.trans <|
          (congrArg Scheme.Hom.appTop hscheme).trans (Scheme.Hom.comp_appTop _ _))).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (inv_ΓSpecIso_comp_SpecMap_appTop φ)).trans (Category.assoc _ _ _)

private def muZeroToOnePresheaf {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) {n : ℕ} (ζ : rootsOfUnity n R) :
    muTensorPresheaf X n 0 ⟶ muTensorPresheaf X n 1 where
  app U := AddCommGrpCat.ofHom
    { toFun (c : ULift.{u} (ZMod n)) :=
        c.down • (restrictRootsOfUnity
          ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ π).appTop).hom n).toAdditive
            (Additive.ofMul ζ)
      map_zero' := zero_smul (ZMod n) _
      map_add' (a b : ULift.{u} (ZMod n)) := add_smul a.down b.down _ }
  naturality {_ _} ψ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (c : ULift.{u} (ZMod n)) ↦ by
    refine (congrArg (c.down • ·) ?_).trans
      (ZMod.map_smul (restrictRootsOfUnity ψ.unop.left.appTop.hom n).toAdditive c.down _).symm
    apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
    exact congrArg (fun g ↦ g ((ζ : Rˣ) : R)) (baseRing_comp_over π ψ)

private def muZeroToOne {R : Type u} [CommRing R] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) {n : ℕ} (ζ : rootsOfUnity n R) :
    smallEtaleMuTensor X n 0 ⟶ smallEtaleMuTensor X n 1 :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (muZeroToOnePresheaf π ζ)

private lemma muZeroToOne_pushHom_sq {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) {n : ℕ} (ζ : rootsOfUnity n R) :
    muZeroToOne πY ζ ≫ smallEtaleMuTensorPushHom f n 1 =
      smallEtaleMuTensorPushHom f n 0 ≫
        (f.smallEtalePushforward AddCommGrpCat.{u}).map
          (muZeroToOne πX (restrictRootsOfUnity φ n ζ)) := by
  let J := X.smallEtaleTopology
  let adj := sheafificationAdjunction Y.smallEtaleTopology AddCommGrpCat.{u}
  apply (adj.homEquiv _ _).injective
  refine (adj.homEquiv_naturality_left (muZeroToOnePresheaf πY ζ) _).trans
    (Eq.trans ?_ (adj.homEquiv_naturality_right (smallEtaleMuTensorPushHom f n 0) _).symm)
  dsimp only [adj, muZeroToOne]
  rw [homEquiv_smallEtaleMuTensorPushHom, homEquiv_smallEtaleMuTensorPushHom]
  apply NatTrans.ext; funext U; let V := f.smallEtaleBaseChange.op.obj U
  change ((muZeroToOnePresheaf πY ζ).app U ≫ (muTensorPresheafPushHom f n 1).app U) ≫
      (toSheafify J (muTensorPresheaf X n 1)).app V =
    (muTensorPresheafPushHom f n 0).app U ≫
      ((toSheafify J (muTensorPresheaf X n 0)).app V ≫
        ((presheafToSheaf J AddCommGrpCat.{u}).map
          (muZeroToOnePresheaf πX (restrictRootsOfUnity φ n ζ))).hom.app V)
  have hnat : (toSheafify J (muTensorPresheaf X n 0)).app V ≫
      ((presheafToSheaf J AddCommGrpCat.{u}).map
        (muZeroToOnePresheaf πX (restrictRootsOfUnity φ n ζ))).hom.app V =
      (muZeroToOnePresheaf πX (restrictRootsOfUnity φ n ζ)).app V ≫
        (toSheafify J (muTensorPresheaf X n 1)).app V :=
    (NatTrans.congr_app (toSheafify_naturality J
      (muZeroToOnePresheaf πX (restrictRootsOfUnity φ n ζ))) V).symm
  refine (congrArg (· ≫ (toSheafify J (muTensorPresheaf X n 1)).app V) ?_).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat.symm))
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro (c : ULift.{u} (ZMod n))
  refine (ZMod.map_smul (restrictRootsOfUnity ((smallEtaleStructPushHom f).hom.app U).hom
    n).toAdditive c.down _).trans (congrArg (c.down • ·) ?_)
  apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
  exact congrArg (fun g ↦ g ((ζ : Rˣ) : R)) (baseRing_pushHom_comm φ f πX πY hsq U)

private lemma muZeroToOne_pullback {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) {n : ℕ} (ζ : rootsOfUnity n R) (q : ℕ)
    (x : (smallEtaleMuTensor Y n 0).H q) :
    pbFast f n 1 q (Sheaf.H.map (muZeroToOne πY ζ) q x) =
      Sheaf.H.map (muZeroToOne πX (restrictRootsOfUnity φ n ζ)) q (pbFast f n 0 q x) :=
  (scheme_fast_bridges f).2.2.2 n (muZeroToOne πY ζ)
    (muZeroToOne πX (restrictRootsOfUnity φ n ζ)) (muZeroToOne_pushHom_sq φ f πX πY hsq ζ) q x

private lemma isIso_muZeroToOne {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {X : Scheme.{u}} (π : X ⟶ Spec (.of A))
    {n : ℕ} (hn : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val))
    (hpow : ∀ u : rootsOfUnity n A, ∃ i : Fin n, u = ζ ^ i.val) :
    IsIso (muZeroToOne π ζ) := by
  have : NeZero n := neZero_of_isUnit_nat_h hn
  let e0 : muTensorGroup A n 0 ≃+ muTensorGroup A n 1 :=
    ULift.ringEquiv.toAddEquiv.trans (zmodAddEquivRootsOfUnity_h hn ζ hsep hpow)
  have := isIso_smallEtaleMuTensorConstHom π hn 0
  have := isIso_smallEtaleMuTensorConstHom π hn 1
  have hsq : smallEtaleMuTensorConstHom π n 0 ≫ muZeroToOne π ζ =
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map e0.toAddCommGrpIso.hom ≫
        smallEtaleMuTensorConstHom π n 1 := by
    change (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map _ ≫
        (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map _ =
      (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map _ ≫
        (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1; apply NatTrans.ext; funext U
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro (c : ULift.{u} (ZMod n))
    let ψ := ((Scheme.ΓSpecIso (.of A)).inv ≫ (U.unop.hom ≫ π).appTop).hom
    have : IsCyclic (rootsOfUnity n A) :=
      ⟨⟨ζ, fun u ↦ let ⟨i, hi⟩ := hpow u; ⟨i.val, by simp [hi]⟩⟩⟩
    have hprim := isPrimitiveRoot_of_sep hn ζ hsep
    refine (ZMod.map_smul (restrictRootsOfUnity ψ n).toAdditive c.down
      (Additive.ofMul ζ)).symm.trans (congrArg (restrictRootsOfUnity ψ n).toAdditive ?_)
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective c.down
    change c.down • Additive.ofMul ζ = hprim.zmodEquivRootsOfUnity c.down
    rw [← hk, Int.cast_smul_eq_zsmul]
    exact Additive.toMul.injective <| Subtype.ext
      (hprim.coe_zmodEquivRootsOfUnity_apply_intCast k).symm
  have : IsIso (smallEtaleMuTensorConstHom π n 0 ≫ muZeroToOne π ζ) := hsq ▸ inferInstance
  exact IsIso.of_isIso_comp_left (smallEtaleMuTensorConstHom π n 0) (muZeroToOne π ζ)

private lemma isIso_muZeroToOne_map {A B : Type u} [CommRing A] [CommRing B]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)] (ψ : A →+* B)
    {X : Scheme.{u}} (π : X ⟶ Spec (.of B)) {n : ℕ} (hnA : IsUnit (n : A)) (ζ : rootsOfUnity n A)
    (hsep : ∀ i j : Fin n, i ≠ j → IsUnit (((ζ : Aˣ) : A) ^ i.val - ((ζ : Aˣ) : A) ^ j.val)) :
    IsIso (muZeroToOne π (restrictRootsOfUnity ψ n ζ)) :=
  isIso_muZeroToOne π (isUnit_nat_map_hom_h ψ hnA) (restrictRootsOfUnity ψ n ζ)
    (fun i j hij ↦ by
      change IsUnit (ψ (((ζ : Aˣ) : A)) ^ i.val - ψ (((ζ : Aˣ) : A)) ^ j.val)
      rw [← map_pow, ← map_pow, ← map_sub]; exact (hsep i j hij).map ψ)
    (rootsOfUnity_eq_pow_of_isLocalRing ψ hnA ζ hsep)

private lemma muZeroToOne_pow {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
    {n : ℕ} (ζ : rootsOfUnity n R) (k : ℕ) :
    muZeroToOne π (ζ ^ k) = k • muZeroToOne π ζ := by
  have hpre : muZeroToOnePresheaf π (ζ ^ k) = k • muZeroToOnePresheaf π ζ := by
    apply NatTrans.ext; funext U; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
    intro (c : ULift.{u} (ZMod n))
    let ψ := ((Scheme.ΓSpecIso (.of R)).inv ≫ (U.unop.hom ≫ π).appTop).hom
    change c.down • (restrictRootsOfUnity ψ n).toAdditive (Additive.ofMul (ζ ^ k)) =
      k • (c.down • (restrictRootsOfUnity ψ n).toAdditive (Additive.ofMul ζ))
    rw [smul_comm]; congr 1
    apply Additive.toMul.injective; rw [toMul_nsmul]
    exact map_pow (restrictRootsOfUnity ψ n) ζ k
  change (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (muZeroToOnePresheaf π
    (ζ ^ k)) = k • (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
      (muZeroToOnePresheaf π ζ)
  rw [hpre]
  clear hpre
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul, Functor.map_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul, Functor.map_add, ih]

private lemma pbFast_surj_zero_of_one {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) {n q : ℕ} (ζ : rootsOfUnity n R)
    [IsIso (muZeroToOne πY ζ)] [IsIso (muZeroToOne πX (restrictRootsOfUnity φ n ζ))]
    (h1 : Function.Surjective (pbFast f n 1 q)) :
    Function.Surjective (pbFast f n 0 q) := fun y ↦ by
  obtain ⟨x₁, hx₁⟩ := h1 (Sheaf.H.map (muZeroToOne πX (restrictRootsOfUnity φ n ζ)) q y)
  obtain ⟨x₀, hx₀⟩ := (sheafH_map_bijective_of_isIso_h (muZeroToOne πY ζ) q).2 x₁
  exact ⟨x₀, (sheafH_map_bijective_of_isIso_h (muZeroToOne πX (restrictRootsOfUnity φ n ζ)) q).1 <|
    (muZeroToOne_pullback φ f πX πY hsq ζ q x₀).symm.trans
      ((congrArg (pbFast f n 1 q) hx₀).trans hx₁)⟩

private lemma pbFast_inj_zero_of_one {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) {n q : ℕ} (ζ : rootsOfUnity n R)
    [IsIso (muZeroToOne πY ζ)] (h1 : Function.Injective (pbFast f n 1 q)) :
    Function.Injective (pbFast f n 0 q) := fun x y hxy ↦
  (sheafH_map_bijective_of_isIso_h (muZeroToOne πY ζ) q).1 <| h1 <|
    (muZeroToOne_pullback φ f πX πY hsq ζ q x).trans <|
      (congrArg (Sheaf.H.map (muZeroToOne πX (restrictRootsOfUnity φ n ζ)) q) hxy).trans
        (muZeroToOne_pullback φ f πX πY hsq ζ q y).symm

private lemma pbFast_square_zero_of_one {R₁ R₂ S₁ S₂ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing S₁] [CommRing S₂] (φ₁ : R₁ →+* R₂) (φ₂ : R₂ →+* S₂) (ψ₁ : R₁ →+* S₁)
    (ψ₂ : S₁ →+* S₂) (hcomp : φ₂.comp φ₁ = ψ₂.comp ψ₁)
    {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (f₁ : X₂ ⟶ X₁) (f₂ : Y₂ ⟶ X₂) (g₁ : Y₁ ⟶ X₁) (g₂ : Y₂ ⟶ Y₁)
    (πX₁ : X₁ ⟶ Spec (.of R₁)) (πX₂ : X₂ ⟶ Spec (.of R₂))
    (πY₁ : Y₁ ⟶ Spec (.of S₁)) (πY₂ : Y₂ ⟶ Spec (.of S₂))
    (hf₁ : f₁ ≫ πX₁ = πX₂ ≫ Spec.map (CommRingCat.ofHom φ₁))
    (hf₂ : f₂ ≫ πX₂ = πY₂ ≫ Spec.map (CommRingCat.ofHom φ₂))
    (hg₁ : g₁ ≫ πX₁ = πY₁ ≫ Spec.map (CommRingCat.ofHom ψ₁))
    (hg₂ : g₂ ≫ πY₁ = πY₂ ≫ Spec.map (CommRingCat.ofHom ψ₂))
    {n q : ℕ} (ζ : rootsOfUnity n R₁)
    [IsIso (muZeroToOne πY₂ (restrictRootsOfUnity (ψ₂.comp ψ₁) n ζ))]
    (h1 : ∀ y : (smallEtaleMuTensor X₁ n 1).H q,
      pbFast f₂ n 1 q (pbFast f₁ n 1 q y) = pbFast g₂ n 1 q (pbFast g₁ n 1 q y))
    (x : (smallEtaleMuTensor X₁ n 0).H q) :
    pbFast f₂ n 0 q (pbFast f₁ n 0 q x) = pbFast g₂ n 0 q (pbFast g₁ n 0 q x) := by
  apply (sheafH_map_bijective_of_isIso_h
    (muZeroToOne πY₂ (restrictRootsOfUnity (ψ₂.comp ψ₁) n ζ)) q).1
  have hζL : restrictRootsOfUnity φ₂ n (restrictRootsOfUnity φ₁ n ζ) =
      restrictRootsOfUnity (ψ₂.comp ψ₁) n ζ :=
    Subtype.ext <| Units.ext <| congrArg (fun g ↦ g ((ζ : R₁ˣ) : R₁)) hcomp
  have hζR : restrictRootsOfUnity ψ₂ n (restrictRootsOfUnity ψ₁ n ζ) =
      restrictRootsOfUnity (ψ₂.comp ψ₁) n ζ :=
    Subtype.ext <| Units.ext rfl
  have hA := muZeroToOne_pullback φ₂ f₂ πY₂ πX₂ hf₂ (restrictRootsOfUnity φ₁ n ζ) q
    (pbFast f₁ n 0 q x)
  have hB := muZeroToOne_pullback φ₁ f₁ πX₂ πX₁ hf₁ ζ q x
  have hC := muZeroToOne_pullback ψ₁ g₁ πY₁ πX₁ hg₁ ζ q x
  have hD := muZeroToOne_pullback ψ₂ g₂ πY₂ πY₁ hg₂ (restrictRootsOfUnity ψ₁ n ζ) q
    (pbFast g₁ n 0 q x)
  rw [← hζL] at *; rw [← hA, ← hB, h1, hC, hD, hζR]

private lemma pbFast_id_zero_of_one {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ X)
    (π : X ⟶ Spec (.of R)) (hsq : f ≫ π = π ≫ Spec.map (CommRingCat.ofHom (RingHom.id R)))
    {n q : ℕ} (ζ : rootsOfUnity n R) [IsIso (muZeroToOne π ζ)]
    (h1 : ∀ y : (smallEtaleMuTensor X n 1).H q, pbFast f n 1 q y = y)
    (x : (smallEtaleMuTensor X n 0).H q) :
    pbFast f n 0 q x = x := by
  apply (sheafH_map_bijective_of_isIso_h (muZeroToOne π ζ) q).1
  have hζ : restrictRootsOfUnity (RingHom.id R) n ζ = ζ := Subtype.ext (Units.ext rfl)
  have hpb := muZeroToOne_pullback (RingHom.id R) f π π hsq ζ q x
  rw [hζ] at hpb
  exact hpb.symm.trans (h1 (Sheaf.H.map (muZeroToOne π ζ) q x))

private lemma subsingleton_of_pbFast_desc {X : Scheme.{u}} {n q : ℕ}
    (h : ∀ x : (smallEtaleMuTensor X n 0).H q,
      ∃ (Y : Scheme.{u}) (f : X ⟶ Y) (y : (smallEtaleMuTensor Y n 0).H q),
        Subsingleton ((smallEtaleMuTensor Y n 0).H q) ∧ pbFast f n 0 q y = x) :
    Subsingleton ((smallEtaleMuTensor X n 0).H q) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨_, f, y, hY, hy⟩ := h x
    exact hy.symm.trans ((congrArg (pbFast f n 0 q) (hY.elim y 0)).trans (map_zero _))

private lemma muZeroToOne_pullback_pow {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) {n : ℕ} (ζR : rootsOfUnity n R)
    (ζS : rootsOfUnity n S) (k : ℕ) (hk : ζS = restrictRootsOfUnity φ n ζR ^ k)
    (q : ℕ) (y₀ : (smallEtaleMuTensor Y n 0).H q) (x₀ : (smallEtaleMuTensor X n 0).H q)
    (hy₀ : pbFast f n 0 q y₀ = x₀) :
    k • pbFast f n 1 q (Sheaf.H.map (muZeroToOne πY ζR) q y₀) =
      Sheaf.H.map (muZeroToOne πX ζS) q x₀ := by
  have hpb := muZeroToOne_pullback φ f πX πY hsq ζR q y₀
  rw [hpb, hy₀, ← map_nsmul_eq_h, ← muZeroToOne_pow, ← hk]

private lemma ctFast_nsmul (R : Type u) [CommRing R] (n : ℕ)
    (hn : IsUnit (n : Γ(projectiveLine R, ⊤))) (s k : ℕ) (a : muTensorGroup R n s) :
    ctFast R n hn s (k • a) = k • ctFast R n hn s a :=
  map_nsmul (ctFast R n hn s) k a

private lemma exists_unit_ne_one_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k] :
    ∃ c : kˣ, c ≠ 1 := by
  by_cases h2 : (2 : k) = 0
  · have : NeZero (3 : k) := ⟨by
      rw [show (3 : k) = 2 + 1 by norm_num, h2, zero_add]; exact one_ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 3
    refine ⟨Units.mk0 ζ (hζ.ne_zero (by norm_num)), fun h ↦ ?_⟩
    have hζ1 : ζ = 1 := congrArg Units.val h
    exact (by norm_num : ¬ (3 ∣ 1)) (hζ.dvd_of_pow_eq_one 1 (by rw [pow_one, hζ1]))
  · refine ⟨-1, fun h ↦ h2 ?_⟩
    have h1 : (-1 : k) = 1 := by simpa using congrArg Units.val h
    linear_combination -h1

/-! ### Section 1: Fast Henselian Base-Change, Functoriality, `GL₂`, and Noetherian Cores -/

private lemma projLine_closedFiber_pbFast_two_surjective (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Surjective (pbFast (projectiveLineClosedFiber A) n r 2) := by
  have hnk : IsUnit (n : IsLocalRing.ResidueField A) :=
    isUnit_nat_map_hom_h (IsLocalRing.residue A) hn
  have hsucc (s : ℕ) : Function.Surjective (pbFast (projectiveLineClosedFiber A) n (s + 1) 2) := by
    intro y
    obtain ⟨b, hb⟩ := (ctFast_bij_res A hnk s).2 y
    obtain ⟨a, ha⟩ := (muTensorGroupResidueEquiv A hn s).surjective b
    refine ⟨ctFast A n (isUnit_nat_projectiveLine hn) s a, ?_⟩
    exact (ctFast_pullback (IsLocalRing.residue A) n (isUnit_nat_projectiveLine hn)
      (isUnit_nat_projectiveLine hnk) s a).trans
      ((congrArg (ctFast (IsLocalRing.ResidueField A) n (isUnit_nat_projectiveLine hnk) s)
        ha).trans hb)
  cases r with
  | succ s => exact hsucc s
  | zero =>
    have : IsSepClosed (IsLocalRing.ResidueField (IsLocalRing.ResidueField A)) :=
      isSepClosed_res_of_field_h (IsLocalRing.ResidueField A)
    obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
    have := isIso_muZeroToOne (projectiveLine A ↘ Spec (.of A)) hn ζ hsep hpow
    have := isIso_muZeroToOne_map (IsLocalRing.residue A)
      (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of (IsLocalRing.ResidueField A)))
      hn ζ hsep
    exact pbFast_surj_zero_of_one (IsLocalRing.residue A) (projectiveLineClosedFiber A)
      (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of (IsLocalRing.ResidueField A)))
      (projectiveLine A ↘ Spec (.of A))
      (projectiveLineMap_comp_over (IsLocalRing.residue A)) ζ (hsucc 0)

private lemma projLine_pbc_bijective_fast (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (hinj2 : Function.Injective (pbFast (projectiveLineClosedFiber A) n 1 2))
    (hvan : ∀ d : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3))) :
    Function.Bijective (pbFast (projectiveLineClosedFiber A) n r q) := by
  have hnk : IsUnit (n : IsLocalRing.ResidueField A) :=
    isUnit_nat_map_hom_h (IsLocalRing.residue A) hn
  have : IsSepClosed (IsLocalRing.ResidueField (IsLocalRing.ResidueField A)) :=
    isSepClosed_res_of_field_h (IsLocalRing.ResidueField A)
  match q with
  | 0 =>
    have hR := (muTensorGroupResidueEquiv A hn r).bijective
    have hA := muH0Fast_bij A hn r
    have hk := muH0Fast_bij (IsLocalRing.ResidueField A) hnk r
    have hcomp : pbFast (projectiveLineClosedFiber A) n r 0 ∘
        muH0Fast (projectiveLine A ↘ Spec (.of A)) n r =
        muH0Fast (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of _)) n r ∘
          muTensorGroupMap (IsLocalRing.residue A) n r :=
      funext fun a ↦ muH0Fast_pullback (IsLocalRing.residue A) (projectiveLineClosedFiber A)
        (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of _))
        (projectiveLine A ↘ Spec (.of A)) (projectiveLineMap_comp_over _) n r a
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hA.2 x; obtain ⟨b, rfl⟩ := hA.2 y
      exact congrArg _ (hR.1 (hk.1 ((congrFun hcomp a).symm.trans (hxy.trans (congrFun hcomp b)))))
    · obtain ⟨b, hb⟩ := hk.2 y; obtain ⟨a, ha⟩ := hR.2 b
      exact ⟨muH0Fast _ n r a, (congrFun hcomp a).trans ((congrArg _ ha).trans hb)⟩
  | 1 =>
    have := sheafH_nonempty_h (smallEtaleMuTensor (projectiveLine A) n r) 1
    exact bijective_of_subsingleton_h (projLine_H1_subsingleton A hn r)
      ((projLine_fast_bridges A).2.2.2.2.1 hnk r) _
  | 2 =>
    have hsucc (s : ℕ) : Function.Bijective (pbFast (projectiveLineClosedFiber A) n (s + 1) 2) := by
      have hA := (ctFast_bij_iff_pbFast A hn s).mpr hinj2
      have hk := ctFast_bij_res A hnk s
      have hR := (muTensorGroupResidueEquiv A hn s).bijective
      refine ⟨fun x y hxy ↦ ?_, projLine_closedFiber_pbFast_two_surjective A hn (s + 1)⟩
      obtain ⟨a, rfl⟩ := hA.2 x; obtain ⟨b, rfl⟩ := hA.2 y
      have hxy' : ctFast (IsLocalRing.ResidueField A) n (isUnit_nat_projectiveLine hnk) s
            (muTensorGroupMap (IsLocalRing.residue A) n s a) =
          ctFast (IsLocalRing.ResidueField A) n (isUnit_nat_projectiveLine hnk) s
            (muTensorGroupMap (IsLocalRing.residue A) n s b) :=
        (ctFast_pullback (IsLocalRing.residue A) n (isUnit_nat_projectiveLine hn)
            (isUnit_nat_projectiveLine hnk) s a).symm.trans <|
          hxy.trans <| ctFast_pullback (IsLocalRing.residue A) n (isUnit_nat_projectiveLine hn)
            (isUnit_nat_projectiveLine hnk) s b
      exact congrArg _ (hR.1 (hk.1 hxy'))
    cases r with
    | succ s => exact hsucc s
    | zero =>
      obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
      have := isIso_muZeroToOne (projectiveLine A ↘ Spec (.of A)) hn ζ hsep hpow
      have := isIso_muZeroToOne_map (IsLocalRing.residue A)
        (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of (IsLocalRing.ResidueField A)))
        hn ζ hsep
      exact ⟨pbFast_inj_zero_of_one (IsLocalRing.residue A) (projectiveLineClosedFiber A)
          (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of (IsLocalRing.ResidueField A)))
          (projectiveLine A ↘ Spec (.of A)) (projectiveLineMap_comp_over _) ζ (hsucc 0).1,
        projLine_closedFiber_pbFast_two_surjective A hn 0⟩
  | d + 3 =>
    have := sheafH_nonempty_h (smallEtaleMuTensor (projectiveLine A) n r) (d + 3)
    exact bijective_of_subsingleton_h (projLine_H_add_three_muTensor_fast A hn r d (hvan d))
      (projLine_H_add_three_res_subsingleton A hnk r d) _

/-- **Unified Proper Base Change for `ℙ¹_A → Spec A` (all `q ≥ 0`, all `r ≥ 0`)** from the two
characteristic-`p`-safe `μ_n` inputs (zero `h90`, zero integral `hBr`). -/
theorem projLine_pbc_bijective_of_mu (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (hinj2 : Function.Injective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2))
    (hvan : ∀ d : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3))) :
    Function.Bijective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q) :=
  ((scheme_fast_bridges _).1 n r q (@Function.Bijective)).mp
    (projLine_pbc_bijective_fast A hn r q
      (((scheme_fast_bridges _).1 n 1 2 (@Function.Injective)).mpr hinj2) hvan)

private lemma projLine_pbc_localHom_fast {A B : Type u} [CommRing A] [CommRing B]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (φ : A →+* B) [IsLocalHom φ] {n : ℕ} (hnA : IsUnit (n : A)) (r q : ℕ)
    (hinj2A' : Function.Injective (pbFast (projectiveLineClosedFiber A) n 1 2))
    (x : (smallEtaleMuTensor (projectiveLine A) n r).H q) :
    pbFast (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n r q
        (pbFast (projectiveLineClosedFiber A) n r q x) =
      pbFast (projectiveLineClosedFiber B) n r q (pbFast (projectiveLineMap φ) n r q x) := by
  have hnB : IsUnit (n : B) := isUnit_nat_map_hom_h φ hnA
  have hnkA : IsUnit (n : IsLocalRing.ResidueField A) :=
    isUnit_nat_map_hom_h (IsLocalRing.residue A) hnA
  have hnkB : IsUnit (n : IsLocalRing.ResidueField B) :=
    isUnit_nat_map_hom_h (IsLocalRing.residue B) hnB
  have hres : (IsLocalRing.ResidueField.map φ).comp (IsLocalRing.residue A) =
      (IsLocalRing.residue B).comp φ :=
    RingHom.ext fun a ↦ IsLocalRing.ResidueField.map_residue φ a
  match q with
  | 0 =>
    obtain ⟨a, rfl⟩ := (muH0Fast_bij A hnA r).2 x
    have hL := (congrArg (pbFast (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n r 0)
        (muH0Fast_pullback (IsLocalRing.residue A) (projectiveLineClosedFiber A)
          (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of _))
          (projectiveLine A ↘ Spec (.of A)) (projectiveLineMap_comp_over _) n r a)).trans
      (muH0Fast_pullback (IsLocalRing.ResidueField.map φ)
        (projectiveLineMap (IsLocalRing.ResidueField.map φ))
        (projectiveLine (IsLocalRing.ResidueField B) ↘ Spec (.of _))
        (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of _))
        (projectiveLineMap_comp_over _) n r _)
    have hR := (congrArg (pbFast (projectiveLineClosedFiber B) n r 0)
        (muH0Fast_pullback φ (projectiveLineMap φ)
          (projectiveLine B ↘ Spec (.of B)) (projectiveLine A ↘ Spec (.of A))
          (projectiveLineMap_comp_over _) n r a)).trans
      (muH0Fast_pullback (IsLocalRing.residue B) (projectiveLineClosedFiber B)
        (projectiveLine (IsLocalRing.ResidueField B) ↘ Spec (.of _))
        (projectiveLine B ↘ Spec (.of B)) (projectiveLineMap_comp_over _) n r _)
    exact hL.trans <| (congrArg (muH0Fast _ n r) <|
      ((DFunLike.congr_fun (muTensorGroupMap_comp _ _ n r) a).symm.trans
        (congrArg (fun g ↦ muTensorGroupMap g n r a) hres)).trans
        (DFunLike.congr_fun (muTensorGroupMap_comp _ _ n r) a)).trans hR.symm
  | 1 => exact @Subsingleton.elim _ ((projLine_fast_bridges B).2.2.2.2.1 hnkB r) _ _
  | 2 =>
    have hsucc (s : ℕ) (y : (smallEtaleMuTensor (projectiveLine A) n (s + 1)).H 2) :
        pbFast (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n (s + 1) 2
            (pbFast (projectiveLineClosedFiber A) n (s + 1) 2 y) =
          pbFast (projectiveLineClosedFiber B) n (s + 1) 2
            (pbFast (projectiveLineMap φ) n (s + 1) 2 y) := by
      obtain ⟨a, rfl⟩ := ((ctFast_bij_iff_pbFast A hnA s).mpr hinj2A').2 y
      have hL := (congrArg (pbFast (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n (s + 1) 2)
          (ctFast_pullback (IsLocalRing.residue A) n (isUnit_nat_projectiveLine hnA)
            (isUnit_nat_projectiveLine hnkA) s a)).trans
        (ctFast_pullback (IsLocalRing.ResidueField.map φ) n (isUnit_nat_projectiveLine hnkA)
          (isUnit_nat_projectiveLine hnkB) s _)
      have hR := (congrArg (pbFast (projectiveLineClosedFiber B) n (s + 1) 2)
          (ctFast_pullback φ n (isUnit_nat_projectiveLine hnA)
            (isUnit_nat_projectiveLine hnB) s a)).trans
        (ctFast_pullback (IsLocalRing.residue B) n (isUnit_nat_projectiveLine hnB)
          (isUnit_nat_projectiveLine hnkB) s _)
      exact hL.trans <| (congrArg (ctFast _ n (isUnit_nat_projectiveLine hnkB) s) <|
        ((DFunLike.congr_fun (muTensorGroupMap_comp _ _ n s) a).symm.trans
          (congrArg (fun g ↦ muTensorGroupMap g n s a) hres)).trans
          (DFunLike.congr_fun (muTensorGroupMap_comp _ _ n s) a)).trans hR.symm
    cases r with
    | succ s => exact hsucc s x
    | zero =>
      have : IsSepClosed (IsLocalRing.ResidueField (IsLocalRing.ResidueField B)) :=
        isSepClosed_res_of_field_h (IsLocalRing.ResidueField B)
      obtain ⟨ζ, hsep, _⟩ := exists_primitiveRoot_of_strictlyHenselian A hnA
      have := isIso_muZeroToOne_map ((IsLocalRing.residue B).comp φ)
        (projectiveLine (IsLocalRing.ResidueField B) ↘ Spec (.of (IsLocalRing.ResidueField B)))
        hnA ζ hsep
      exact pbFast_square_zero_of_one (IsLocalRing.residue A) (IsLocalRing.ResidueField.map φ)
        φ (IsLocalRing.residue B) hres (projectiveLineClosedFiber A)
        (projectiveLineMap (IsLocalRing.ResidueField.map φ)) (projectiveLineMap φ)
        (projectiveLineClosedFiber B) (projectiveLine A ↘ Spec (.of A))
        (projectiveLine (IsLocalRing.ResidueField A) ↘ Spec (.of _))
        (projectiveLine B ↘ Spec (.of B))
        (projectiveLine (IsLocalRing.ResidueField B) ↘ Spec (.of (IsLocalRing.ResidueField B)))
        (projectiveLineMap_comp_over _) (projectiveLineMap_comp_over _)
        (projectiveLineMap_comp_over _) (projectiveLineMap_comp_over _) ζ (hsucc 0) x
  | d + 3 =>
    exact @Subsingleton.elim _ (projLine_H_add_three_res_subsingleton B hnkB r d) _ _

private lemma projLine_GL2_trivial_fast (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin 2) A)
    (hinj2 : Function.Injective (pbFast (projectiveLineClosedFiber A) n 1 2))
    (hvan : ∀ d : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3)))
    (x : (smallEtaleMuTensor (projectiveLine A) n r).H q) :
    pbFast (projectiveLineGL2Aut A g).asIso.hom n r q x = x := by
  have hsq : (projectiveLineGL2Aut A g).asIso.hom ≫ (projectiveLine A ↘ Spec (.of A)) =
      (projectiveLine A ↘ Spec (.of A)) ≫ Spec.map (CommRingCat.ofHom (RingHom.id A)) := by
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    exact projectiveLineGL2Aut_comp_over A g
  have hcard := exists_unit_ne_one_of_isSepClosed (IsLocalRing.ResidueField A)
  match q with
  | 0 =>
    obtain ⟨a, rfl⟩ := (muH0Fast_bij A hn r).2 x
    exact (muH0Fast_pullback (RingHom.id A) _ _ _ hsq n r a).trans
      (congrArg (muH0Fast (projectiveLine A ↘ Spec (.of A)) n r)
        (DFunLike.congr_fun (muTensorGroupMap_id A n r) a))
  | 1 => exact @Subsingleton.elim _ (projLine_H1_subsingleton A hn r) _ _
  | 2 =>
    have hsucc (s : ℕ) (y : (smallEtaleMuTensor (projectiveLine A) n (s + 1)).H 2) :
        pbFast (projectiveLineGL2Aut A g).asIso.hom n (s + 1) 2 y = y := by
      obtain ⟨a, rfl⟩ := ((ctFast_bij_iff_pbFast A hn s).mpr hinj2).2 y
      exact (projLine_fast_bridges A).2.2.2.2.2.2.2.1 hcard n _ s a g
    cases r with
    | succ s => exact hsucc s x
    | zero =>
      obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
      have := isIso_muZeroToOne (projectiveLine A ↘ Spec (.of A)) hn ζ hsep hpow
      exact pbFast_id_zero_of_one (projectiveLineGL2Aut A g).asIso.hom
        (projectiveLine A ↘ Spec (.of A)) hsq ζ (hsucc 0) x
  | d + 3 =>
    exact @Subsingleton.elim _ (projLine_H_add_three_muTensor_fast A hn r d (hvan d)) _ _

private lemma projLine_noetherian_core (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A))
    (hdesc : ∀ (q : ℕ) (x : (smallEtaleMuTensor (projectiveLine A) n 0).H q),
      ∃ (B : Type u) (_ : CommRing B) (_ : HenselianLocalRing B)
        (_ : IsSepClosed (IsLocalRing.ResidueField B)) (_ : IsNoetherianRing B)
        (φ : B →+* A) (_ : IsLocalHom φ) (_ : IsUnit (n : B))
        (y : (smallEtaleMuTensor (projectiveLine B) n 0).H q),
        pbFast (projectiveLineMap φ) n 0 q y = x)
    (hnoeth : ∀ (B : Type u) [CommRing B] [HenselianLocalRing B]
      [IsSepClosed (IsLocalRing.ResidueField B)] [IsNoetherianRing B],
      IsUnit (n : B) →
        Function.Injective (pbFast (projectiveLineClosedFiber B) n 1 2) ∧
          ∀ d : ℕ, Subsingleton (((projectiveLine B).smallEtaleMu n).H (d + 3))) :
    Function.Injective (pbFast (projectiveLineClosedFiber A) n 1 2) ∧
      ∀ d : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3)) := by
  have hvan (d : ℕ) : Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3)) :=
    subsingleton_of_inj_h
      (sheafH_iso_inv_bijective_h
        (smallEtaleMuTensorZeroIsoMu (projectiveLine A ↘ Spec (.of A)) hn) (d + 3)).1 <|
      subsingleton_of_pbFast_desc fun x ↦ by
        obtain ⟨B, _, _, _, _, φ, _, hnB, y, hy⟩ := hdesc (d + 3) x
        exact ⟨projectiveLine B, projectiveLineMap φ, y,
          subsingleton_of_inj_h (sheafH_iso_bijective_h (smallEtaleMuTensorZeroIsoMu
            (projectiveLine B ↘ Spec (.of B)) hnB) (d + 3)).1 ((hnoeth B hnB).2 d), hy⟩
  have hsurj2 : Function.Surjective (ctFast A n (isUnit_nat_projectiveLine hn) 0) := by
    obtain ⟨ζA, hsepA, hpowA⟩ := exists_primitiveRoot_of_strictlyHenselian A hn
    have := isIso_muZeroToOne (projectiveLine A ↘ Spec (.of A)) hn ζA hsepA hpowA
    have hA := sheafH_map_bijective_of_isIso_h
      (muZeroToOne (projectiveLine A ↘ Spec (.of A)) ζA) 2
    intro x
    obtain ⟨x₀, hx₀⟩ := hA.2 x
    obtain ⟨B, _, _, _, _, φ, _, hnB, y₀, hy₀⟩ := hdesc 2 x₀
    obtain ⟨ζB, hsepB, _⟩ := exists_primitiveRoot_of_strictlyHenselian B hnB
    obtain ⟨b, hb⟩ := ((ctFast_bij_iff_pbFast B hnB 0).mpr (hnoeth B hnB).1).2
      (Sheaf.H.map (muZeroToOne (projectiveLine B ↘ Spec (.of B)) ζB) 2 y₀)
    obtain ⟨k, hk⟩ := rootsOfUnity_eq_pow_of_isLocalRing φ hnB ζB hsepB ζA
    refine ⟨k.val • muTensorGroupMap φ n 0 b, ?_⟩
    have h1 := (ctFast_nsmul A n (isUnit_nat_projectiveLine hn) 0 k.val _).trans <|
      congrArg (k.val • ·) <|
        (ctFast_pullback φ n (isUnit_nat_projectiveLine hnB) (isUnit_nat_projectiveLine hn) 0
          b).symm.trans (congrArg (pbFast (projectiveLineMap φ) n 1 2) hb)
    exact h1.trans ((muZeroToOne_pullback_pow φ (projectiveLineMap φ)
      (projectiveLine A ↘ Spec (.of A)) (projectiveLine B ↘ Spec (.of B))
      (projectiveLineMap_comp_over φ) ζB ζA k.val hk 2 y₀ x₀ hy₀).trans hx₀)
  exact ⟨(ctFast_bij_iff_pbFast A hn 0).mp ⟨ctFast_inj A hn 0, hsurj2⟩, hvan⟩

end HenselCore

/-! ### Section 2: Proper Base Change Consequences and Noetherian Reduction -/

section NoetherianReduction

/-- Degree-`2` Chern-twist isomorphism `muTensorGroup A n s ≃+ H²_ét(ℙ¹_A, μ_n^{⊗ (s + 1)})`
from degree-`2` closed-fiber injectivity on `μ_n` (zero `h90`, zero integral `hBr`). -/
@[expose] def projLineChernTwistAddEquiv (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ)
    (hinj2 : Function.Injective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2)) :
    muTensorGroup A n s ≃+ (smallEtaleMuTensor (projectiveLine A) n (s + 1)).H 2 :=
  (fun (M N : Type u) [AddZero M] [AddZero N]
      (f : M →+ N) (P : Prop) (hiff : Function.Bijective f ↔ P) (hp : P) ↦
    AddEquiv.mk (Equiv.ofBijective f (hiff.mpr hp)) f.map_add')
    _ _ (chernTwistMap A n (isUnit_nat_projectiveLine hn) s) _
    (projLine_chernTwist_bijective_iff_pullback_two_injective A hn s) hinj2

/-- Evaluation of `projLineChernTwistAddEquiv` agrees with `chernTwistMap`. -/
@[simp] theorem projLineChernTwistAddEquiv_apply (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (s : ℕ)
    (hinj2 : Function.Injective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2))
    (a : muTensorGroup A n s) :
    projLineChernTwistAddEquiv A hn s hinj2 a =
      chernTwistMap A n (isUnit_nat_projectiveLine hn) s a := rfl

/-- **Unconditional degree-`2` surjectivity of closed-fiber restriction on `ℙ¹_A`** for every
strictly Henselian local ring `A`, `hn : IsUnit (n : A)`, and every twist `r ≥ 0`. -/
theorem projLine_closedFiber_pullback_two_surjective (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Surjective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r 2) :=
  ((scheme_fast_bridges _).1 n r 2 (@Function.Surjective)).mp
    (projLine_closedFiber_pbFast_two_surjective A hn r)

/-- Functoriality of proper base change on `ℙ¹` under any local homomorphism `φ : A →+* B` of
strictly Henselian local rings (zero `h90`, zero integral `hBr`). -/
theorem projLine_pbc_localHom_of_mu {A B : Type u} [CommRing A] [CommRing B]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField B)]
    (φ : A →+* B) [IsLocalHom φ] {n : ℕ} (hnA : IsUnit (n : A)) (r q : ℕ)
    (hinj2A : Function.Injective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2))
    (x : (smallEtaleMuTensor (projectiveLine A) n r).H q) :
    smallEtaleMuTensorCohomologyPullback (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n r q
        (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q x) =
      smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber B) n r q
        (smallEtaleMuTensorCohomologyPullback (projectiveLineMap φ) n r q x) :=
  projLine_pbc_localHom_fast φ hnA r q
    (((scheme_fast_bridges _).1 n 1 2 (@Function.Injective)).mpr hinj2A) x

/-- Triviality of the `GL₂(A)`-action on `H^q_ét(ℙ¹_A, μ_n^{⊗ r})` for all `q, r ≥ 0` (zero
`h90`, zero integral `hBr`). -/
theorem projLine_GL2_trivial_of_mu (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin 2) A)
    (hinj2 : Function.Injective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n 1 2))
    (hvan : ∀ d : ℕ, Subsingleton (((projectiveLine A).smallEtaleMu n).H (d + 3)))
    (x : (smallEtaleMuTensor (projectiveLine A) n r).H q) :
    smallEtaleMuTensorCohomologyPullback (projectiveLineGL2Aut A g).asIso.hom n r q x = x :=
  ((scheme_fast_bridges (projectiveLineGL2Aut A g).asIso.hom).2.2.1 _ n r q).mp
    (projLine_GL2_trivial_fast A hn r q g
      (((scheme_fast_bridges _).1 n 1 2 (@Function.Injective)).mpr hinj2) hvan) x

/-- **Noetherian Reduction for Proper Base Change on `ℙ¹_A`**: given filtered-limit descent of
`H^q_ét(ℙ¹_A, μ_n^{⊗ 0})` to Noetherian strictly Henselian local stages (for which
`exists_noetherian_strictlyHenselian_filteredColimit` supplies the Noetherian strictly Henselian
filtered-colimit decomposition of `A`), if degree-`2` closed-fiber injectivity and higher vanishing
`H^{d+3}_ét(ℙ¹_B, μ_n) = 0` hold for every **Noetherian** strictly Henselian local ring `B : Type u`
with `IsUnit (n : B)`, then full proper base change holds for `ℙ¹_A → Spec A` in all degrees and
twists. -/
theorem projLine_pbc_of_noetherian (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A))
    (hdesc : ∀ (q : ℕ) (x : (smallEtaleMuTensor (projectiveLine A) n 0).H q),
      ∃ (B : Type u) (_ : CommRing B) (_ : HenselianLocalRing B)
        (_ : IsSepClosed (IsLocalRing.ResidueField B)) (_ : IsNoetherianRing B)
        (φ : B →+* A) (_ : IsLocalHom φ) (_ : IsUnit (n : B))
        (y : (smallEtaleMuTensor (projectiveLine B) n 0).H q),
        smallEtaleMuTensorCohomologyPullback (projectiveLineMap φ) n 0 q y = x)
    (hnoeth : ∀ (B : Type u) [CommRing B] [HenselianLocalRing B]
      [IsSepClosed (IsLocalRing.ResidueField B)] [IsNoetherianRing B],
      IsUnit (n : B) →
        Function.Injective
            (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber B) n 1 2) ∧
          ∀ d : ℕ, Subsingleton (((projectiveLine B).smallEtaleMu n).H (d + 3))) :
    (∀ s : ℕ, Function.Bijective (chernTwistMap A n (isUnit_nat_projectiveLine hn) s)) ∧
    (∀ r q : ℕ, Subsingleton ((smallEtaleMuTensor (projectiveLine A) n r).H (q + 3))) ∧
    (∀ r q : ℕ, Function.Bijective
      (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q)) :=
  have hcore := projLine_noetherian_core A hn hdesc hnoeth
  have hinj2 := ((scheme_fast_bridges _).1 n 1 2 (@Function.Injective)).mp hcore.1
  have hgm := (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn 0).mp
    ((projLine_chernTwist_bijective_iff_pullback_two_injective A hn 0).mpr hinj2)
  ⟨fun s ↦ (projLine_chernTwist_bijective_iff_gmH2_nTorsion A hn s).mpr hgm,
   fun r q ↦ projLine_H_add_three_muTensor_subsingleton_of_mu A hn r q (hcore.2 q),
   fun r q ↦ ((scheme_fast_bridges _).1 n r q (@Function.Bijective)).mp
     (projLine_pbc_bijective_fast A hn r q hcore.1 hcore.2)⟩

end NoetherianReduction

end PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange
