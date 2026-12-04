module

public import PaperLib.CategoryTheory.Exact.QuillenExact.ObscureAxiom
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import TauCeti.CategoryTheory.Preadditive.Yoneda

import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
import Mathlib.CategoryTheory.Sites.EpiMono
import TauCeti.Examples.CategoryTheory.Exact.AlmostSplit

/-!
# Deflation-Left-Exact Functors, Deflation Sheaves, and the Gabriel–Quillen Embedding

For a Quillen exact category `(C, E)`, this module defines `E`-deflation-left-exact contravariant
additive functors `Cᵒᵖ ⥤ AddCommGrpCat`, constructs the single-deflation coverage and Grothendieck
topology `deflationTopology E`, identifies additive `(deflationTopology E)`-sheaves with the
`E`-deflation-left-exact functors, and proves the Thomason–Bühler–Gabriel–Quillen embedding into the
abelian category `DeflationSheaf E := Sheaf (deflationTopology E) AddCommGrpCat`, along with its
essentially small transport and a `[Nontrivial]` separation witness over `ZMod 4`.

## Main declarations

All public declarations live in `PaperLib.CategoryTheory.Exact.ExactStructure`:

- `IsDeflationLeftExact`, `deflationCoverage`, `deflationTopology`, `DeflationSheaf`,
  `gabrielQuillenFunctor`: deflation-left-exactness, single-deflation site, and Gabriel–Quillen
  functor.
- `isDeflationLeftExact_preadditiveYoneda_obj`, `shortExact_map_preadditiveYoneda_iff`,
  `forall_isDeflationLeftExact_iff_eq_split`: representable left exactness and split conflation
  detection.
- `mem_deflationTopology_iff`, `isSheaf_deflationTopology_iff_isDeflationLeftExact`,
  `instSubcanonicalDeflationTopology`: covering sieves, sheaf equivalence, and subcanonicality.
- `isConflationExact_gabrielQuillenFunctor`, `reflectsConflations_gabrielQuillenFunctor`,
  `shortExact_map_gabrielQuillenFunctor_iff`,
  `exists_conflation_iso_of_shortExact_gabrielQuillenFunctor`,
  `isExtensionClosed_essImage_gabrielQuillenFunctor`,
  `exists_abelian_embedding_of_essentiallySmall`: full, faithful, conflation-exact,
  conflation-reflecting, extension-closed embedding.
- `exists_nontrivial_zmod_four_isDeflationLeftExact_separation`: `[Nontrivial]` separation witness
  over `ZMod 4`.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.ExactStructure

namespace PaperLib.CategoryTheory.Exact.ExactStructure

section PrivateHelpers

universe v v' u

private lemma additive_of_isKernel_presheaf {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {F₁ F₂ F₃ : Cᵒᵖ ⥤ AddCommGrpCat.{v'}}
    [F₁.Additive] [F₃.Additive] {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃} {hαβ : α ≫ β = 0}
    (hker : IsLimit (KernelFork.ofι α hαβ)) : F₂.Additive where
  map_add {U _ f g} := by
    have hker_at (W : Cᵒᵖ) :
        IsLimit (KernelFork.ofι (α.app W) (by rw [← NatTrans.comp_app, hαβ, NatTrans.app_zero])) :=
      KernelFork.mapIsLimit _ hker ((evaluation Cᵒᵖ AddCommGrpCat.{v'}).obj W)
    have hzero_map (W : Cᵒᵖ) : F₂.map (0 : W ⟶ W) = 0 := by
      have hw : F₂.map (0 : W ⟶ W) ≫ β.app W = 0 := by rw [β.naturality, F₃.map_zero, comp_zero]
      obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (hker_at W) (F₂.map (0 : W ⟶ W)) hw
      have hl' : l ≫ α.app W = F₂.map (0 : W ⟶ W) := hl
      rw [show F₂.map (0 : W ⟶ W) = F₂.map (0 : W ⟶ W) ≫ F₂.map (0 : W ⟶ W) by
        rw [← F₂.map_comp, zero_comp]]
      nth_rw 1 [← hl']
      rw [Category.assoc, ← α.naturality, F₁.map_zero, zero_comp, comp_zero]
    let B := U.unop
    let δ : F₂.obj (Opposite.op (B ⊞ B)) ⟶ F₂.obj (Opposite.op (B ⊞ B)) :=
      𝟙 _ - F₂.map (biprod.inl : B ⟶ B ⊞ B).op ≫ F₂.map (biprod.fst : B ⊞ B ⟶ B).op -
        F₂.map (biprod.inr : B ⟶ B ⊞ B).op ≫ F₂.map (biprod.snd : B ⊞ B ⟶ B).op
    have htot : (biprod.fst : B ⊞ B ⟶ B) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (B ⊞ B) :=
      biprod.total
    have hconj_β {P : C} (ι : P ⟶ B ⊞ B) (π : B ⊞ B ⟶ P) :
        (F₂.map ι.op ≫ F₂.map π.op) ≫ β.app (Opposite.op (B ⊞ B)) =
          β.app (Opposite.op (B ⊞ B)) ≫ F₃.map (π ≫ ι).op := by
      rw [Category.assoc, β.naturality, ← Category.assoc, β.naturality, Category.assoc,
        ← F₃.map_comp, ← op_comp]
    have hconj_α {P : C} (ι : P ⟶ B ⊞ B) (π : B ⊞ B ⟶ P) :
        α.app (Opposite.op (B ⊞ B)) ≫ (F₂.map ι.op ≫ F₂.map π.op) =
          F₁.map (π ≫ ι).op ≫ α.app (Opposite.op (B ⊞ B)) := by
      rw [← Category.assoc, ← α.naturality, Category.assoc, ← α.naturality, ← Category.assoc,
        ← F₁.map_comp, ← op_comp]
    have hδ_β : δ ≫ β.app (Opposite.op (B ⊞ B)) = 0 := by
      dsimp [δ]; rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.id_comp, hconj_β,
        hconj_β, sub_sub, ← Preadditive.comp_add, ← F₃.map_add, ← op_add, htot, op_id, F₃.map_id,
        Category.comp_id, sub_self]
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (hker_at (Opposite.op (B ⊞ B))) δ hδ_β
    have hl' : l ≫ α.app (Opposite.op (B ⊞ B)) = δ := hl
    have hzero_from (X Y : Cᵒᵖ) : F₂.map (0 : X ⟶ Y) = 0 := by
      rw [show (0 : X ⟶ Y) = (0 : X ⟶ X) ≫ (0 : X ⟶ Y) by simp, F₂.map_comp, hzero_map X,
        zero_comp]
    have hδ_inl : δ ≫ F₂.map (biprod.inl : B ⟶ B ⊞ B).op = 0 := by
      dsimp [δ]; rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc,
        ← F₂.map_comp, ← op_comp, biprod.inl_fst, op_id, F₂.map_id, Category.comp_id,
        Category.assoc, ← F₂.map_comp, ← op_comp, biprod.inl_snd, op_zero, hzero_from, comp_zero,
        sub_self, zero_sub, neg_zero]
    have hδ_inr : δ ≫ F₂.map (biprod.inr : B ⟶ B ⊞ B).op = 0 := by
      dsimp [δ]; rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc,
        ← F₂.map_comp, ← op_comp, biprod.inr_fst, op_zero, hzero_from, comp_zero, Category.assoc,
        ← F₂.map_comp, ← op_comp, biprod.inr_snd, op_id, F₂.map_id, Category.comp_id, sub_zero,
        sub_self]
    have hα_δ : α.app (Opposite.op (B ⊞ B)) ≫ δ = 0 := by
      dsimp [δ]; rw [Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id, hconj_α,
        hconj_α, sub_sub, ← Preadditive.add_comp, ← F₁.map_add, ← op_add, htot, op_id, F₁.map_id,
        Category.id_comp, sub_self]
    have hδ_eq_zero : δ = 0 := by
      have h1 : δ ≫ δ = δ := by
        dsimp [δ]; simp only [Preadditive.comp_sub]
        rw [Category.comp_id, ← Category.assoc δ, hδ_inl, zero_comp, sub_zero,
          ← Category.assoc δ, hδ_inr, zero_comp, sub_zero]
      have h2 : δ ≫ δ = 0 := by
        nth_rw 1 [← hl']; rw [Category.assoc, hα_δ, comp_zero]
      exact h1.symm.trans h2
    have h_id_B : F₂.map (biprod.inl : B ⟶ B ⊞ B).op ≫ F₂.map (biprod.fst : B ⊞ B ⟶ B).op +
        F₂.map (biprod.inr : B ⟶ B ⊞ B).op ≫ F₂.map (biprod.snd : B ⊞ B ⟶ B).op = 𝟙 _ := by
      have h0 : 𝟙 _ - (F₂.map (biprod.inl : B ⟶ B ⊞ B).op ≫ F₂.map (biprod.fst : B ⊞ B ⟶ B).op +
          F₂.map (biprod.inr : B ⟶ B ⊞ B).op ≫ F₂.map (biprod.snd : B ⊞ B ⟶ B).op) = δ := by
        dsimp [δ]; abel
      exact (sub_eq_zero.mp (h0.trans hδ_eq_zero)).symm
    have hfg : f + g = (biprod.lift f.unop g.unop ≫ biprod.desc (𝟙 B) (𝟙 B)).op := by
      rw [biprod.lift_desc, Category.comp_id, Category.comp_id, op_add, Quiver.Hom.op_unop,
        Quiver.Hom.op_unop]
    have hproj (ι : B ⟶ B ⊞ B) (π : B ⊞ B ⟶ B) (m : U ⟶ _)
        (hm : biprod.lift f.unop g.unop ≫ π = m.unop) (hι : ι ≫ biprod.desc (𝟙 B) (𝟙 B) = 𝟙 B) :
        F₂.map (biprod.desc (𝟙 B) (𝟙 B)).op ≫ F₂.map ι.op ≫ F₂.map π.op ≫
          F₂.map (biprod.lift f.unop g.unop).op = F₂.map m := by
      rw [← F₂.map_comp, ← F₂.map_comp, ← F₂.map_comp, ← op_comp, ← op_comp, ← op_comp,
        hm, Category.assoc, hι, Category.comp_id, Quiver.Hom.op_unop]
    rw [hfg, op_comp, F₂.map_comp, ← Category.id_comp (F₂.map (biprod.lift _ _).op), ← h_id_B,
      Preadditive.add_comp, Preadditive.comp_add]
    simp only [Category.assoc]
    rw [hproj _ _ f (biprod.lift_fst _ _) (biprod.inl_desc _ _),
      hproj _ _ g (biprod.lift_snd _ _) (biprod.inr_desc _ _)]

end PrivateHelpers

/-! ### Deflation-left-exact functors and the single-deflation site -/

section CokernelAdditive

universe v v' u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Pointwise cokernels of natural transformations into an additive functor `Cᵒᵖ ⥤ AddCommGrpCat`
remain additive functors. -/
instance instAdditiveCokernelPresheaf {F₁ F₂ : Cᵒᵖ ⥤ AddCommGrpCat.{v'}}
    [F₂.Additive] (φ : F₁ ⟶ F₂) :
    (cokernel φ).Additive where
  map_add {U _ a b} := by
    let π := cokernel.π φ
    have hepi : Epi (π.app U) :=
      (NatTrans.epi_iff_epi_app π).mp (inferInstance : Epi π) U
    rw [← cancel_epi (π.app U), ← π.naturality, Preadditive.comp_add, ← π.naturality,
      ← π.naturality, F₂.map_add, Preadditive.add_comp]

end CokernelAdditive

section DeflationSite

universe v v' u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- An additive contravariant functor `F : Cᵒᵖ ⥤ AddCommGrpCat.{v'}` on a Quillen exact category
`(C, E)` is *`E`-deflation-left-exact* if for every `E`-conflation `X ⟶ Y ⟶ Z`, the induced map
`F(p.op) : F(Z) ⟶ F(Y)` is a kernel of `F(i.op) : F(Y) ⟶ F(X)` in `AddCommGrpCat`. -/
def IsDeflationLeftExact (E : ExactStructure C) (F : Cᵒᵖ ⥤ AddCommGrpCat.{v'}) [F.Additive] :
    Prop :=
  ∀ ⦃S : ShortComplex C⦄, E.Conflation S →
    Nonempty (IsLimit (KernelFork.ofι (F.map S.g.op) (f := F.map S.f.op)
      (by rw [← F.map_comp, ← op_comp, S.zero, op_zero, F.map_zero])))

/-- Definitional unfolding of `IsDeflationLeftExact`. -/
@[grind =]
theorem isDeflationLeftExact_iff (E : ExactStructure C) (F : Cᵒᵖ ⥤ AddCommGrpCat.{v'})
    [F.Additive] :
    IsDeflationLeftExact E F ↔
      ∀ ⦃S : ShortComplex C⦄, E.Conflation S →
        Nonempty (IsLimit (KernelFork.ofι (F.map S.g.op) (f := F.map S.f.op)
          (by rw [← F.map_comp, ← op_comp, S.zero, op_zero, F.map_zero]))) := Iff.rfl

/-- The *single-deflation coverage* on a Quillen exact category `(C, E)`: the covering presieves on
`Z : C` are the singleton presieves `{p : Y ⟶ Z}` generated by `E`-deflations into `Z`, which are
stable under pullback along arbitrary morphisms by axiom `E2ᵒᵖ`. -/
@[expose]
def deflationCoverage (E : ExactStructure C) : Coverage C where
  coverings Z := { R | ∃ (Y : C) (p : Y ⟶ Z),
    R = Presieve.ofArrows (fun (_ : Unit) ↦ Y) (fun (_ : Unit) ↦ p) ∧ E.IsDeflation p }
  pullback := by
    rintro Z Z' f R ⟨Y, p, rfl, hp⟩
    have : HasPullback p f := E.hasPullbacks_deflations.hasPullback f hp
    have sq : IsPullback (pullback.fst p f) (pullback.snd p f) p f := IsPullback.of_hasPullback p f
    refine ⟨Presieve.ofArrows (fun (_ : Unit) ↦ pullback p f) (fun (_ : Unit) ↦ pullback.snd p f),
      ⟨pullback p f, pullback.snd p f, rfl,
        E.isStableUnderBaseChange_deflations.of_isPullback sq hp⟩, ?_⟩
    intro W g hg; cases hg
    exact ⟨Y, pullback.fst p f, p, Presieve.ofArrows.mk (), sq.w⟩

/-- Definitional unfolding of `deflationCoverage` on coverings. -/
theorem deflationCoverage_def (E : ExactStructure C) (Z : C) :
    deflationCoverage E Z = { R | ∃ (Y : C) (p : Y ⟶ Z),
      R = Presieve.ofArrows (fun (_ : Unit) ↦ Y) (fun (_ : Unit) ↦ p) ∧ E.IsDeflation p } := rfl

/-- A presieve `R` on `Z` belongs to `deflationCoverage E Z` if and only if it is the singleton
presieve generated by an `E`-deflation `p : Y ⟶ Z`. -/
@[grind =]
theorem mem_deflationCoverage_iff (E : ExactStructure C) {Z : C} (R : Presieve Z) :
    R ∈ deflationCoverage E Z ↔ ∃ (Y : C) (p : Y ⟶ Z),
      R = Presieve.ofArrows (fun (_ : Unit) ↦ Y) (fun (_ : Unit) ↦ p) ∧ E.IsDeflation p := Iff.rfl

/-- The *deflation Grothendieck topology* on `(C, E)` generated by `deflationCoverage E`. -/
@[expose]
def deflationTopology (E : ExactStructure C) : GrothendieckTopology C :=
  (deflationCoverage E).toGrothendieck

/-- Definitional unfolding of `deflationTopology`. -/
theorem deflationTopology_def (E : ExactStructure C) :
    deflationTopology E = (deflationCoverage E).toGrothendieck := rfl

/-! ### Representable left exactness and split conflation detection -/

/-- Every representable contravariant additive functor `preadditiveYoneda.obj W` on `(C, E)` is
`E`-deflation-left-exact. -/
theorem isDeflationLeftExact_preadditiveYoneda_obj (E : ExactStructure C) (W : C) :
    IsDeflationLeftExact E (preadditiveYoneda.obj W) := by
  intro S hS
  have hcokOp : IsLimit (KernelFork.ofι S.g.op (f := S.f.op)
      (by rw [← op_comp, S.zero, op_zero])) :=
    CokernelCofork.IsColimit.ofπOp S.g S.zero (E.isKernelCokernelPair S hS).gIsCokernel
  have : PreservesLimitsOfShape WalkingParallelPair (preadditiveYoneda.obj W) := by
    have : PreservesLimitsOfShape WalkingParallelPair
        (preadditiveYoneda.obj W ⋙ forget AddCommGrpCat) :=
      inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair (yoneda.obj W))
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget AddCommGrpCat)
  exact ⟨KernelFork.mapIsLimit _ hcokOp (preadditiveYoneda.obj W)⟩

/-- A short complex `S` in an additive category `C` maps under `preadditiveYoneda` to a short exact
sequence in `Cᵒᵖ ⥤ AddCommGrpCat` if and only if `S` splits
(`(ExactStructure.split C).Conflation S`). -/
theorem shortExact_map_preadditiveYoneda_iff (S : ShortComplex C) :
    (S.map preadditiveYoneda).ShortExact ↔ (ExactStructure.split C).Conflation S := by
  rw [split_conflation]
  refine ⟨fun hS ↦ ?_, fun ⟨s⟩ ↦ (s.map preadditiveYoneda).shortExact⟩
  have hepi : Epi ((preadditiveYoneda.map S.g).app (Opposite.op S.X₃)) :=
    (NatTrans.epi_iff_epi_app (preadditiveYoneda.map S.g)).mp hS.epi_g (Opposite.op S.X₃)
  obtain ⟨s₀, hs₀⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hepi (𝟙 S.X₃)
  let s : S.X₃ ⟶ S.X₂ := s₀
  have hs : s ≫ S.g = 𝟙 S.X₃ := hs₀
  have hf_ker : IsLimit (KernelFork.ofι S.f S.zero) :=
    isLimitOfReflects preadditiveYoneda
      ((isLimitMapConeForkEquiv' preadditiveYoneda S.zero).symm hS.fIsKernel)
  have hmono : Mono S.f := mono_of_isLimit_fork hf_ker
  obtain ⟨r, hr⟩ := KernelFork.IsLimit.lift' hf_ker (𝟙 S.X₂ - S.g ≫ s)
    (by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self])
  have hr' : r ≫ S.f = 𝟙 S.X₂ - S.g ≫ s := hr
  refine ⟨{ r := r, s := s, f_r := ?_, s_g := hs, id := by rw [hr', sub_add_cancel] }⟩
  rw [← cancel_mono S.f, Category.assoc, hr']; simp

/-- Every additive contravariant functor `F : Cᵒᵖ ⥤ AddCommGrpCat.{v'}` is deflation-left-exact with
respect to the split exact structure `ExactStructure.split C`. -/
theorem isDeflationLeftExact_split (F : Cᵒᵖ ⥤ AddCommGrpCat.{v'}) [F.Additive] :
    IsDeflationLeftExact (ExactStructure.split C) F := by
  intro S hS
  obtain ⟨s⟩ := (split_conflation S).mp hS
  exact ⟨(IsKernelCokernelPair.of_splitting (s.op.map F)).fIsKernel⟩

/-- If `S` is an `E`-conflation and the cokernel `cokernel (preadditiveYoneda.map S.f)` in
`Cᵒᵖ ⥤ AddCommGrpCat.{v}` is `E`-deflation-left-exact, then `S` splits in `C`. -/
theorem split_conflation_of_isDeflationLeftExact_cokernel (E : ExactStructure C)
    {S : ShortComplex C} (hS : E.Conflation S)
    (hF : IsDeflationLeftExact E (cokernel (preadditiveYoneda.map S.f))) :
    (ExactStructure.split C).Conflation S := by
  let F := cokernel (preadditiveYoneda.map S.f)
  obtain ⟨hker⟩ := hF hS
  let π : preadditiveYoneda.obj S.X₂ ⟶ F := cokernel.π (preadditiveYoneda.map S.f)
  let y₀ : F.obj (Opposite.op S.X₂) := π.app (Opposite.op S.X₂) (𝟙 S.X₂)
  have hy₀ : F.map S.f.op y₀ = 0 := by
    have h1 : F.map S.f.op y₀ = π.app (Opposite.op S.X₁) (S.f ≫ 𝟙 S.X₂) :=
      (ConcreteCategory.congr_hom (π.naturality S.f.op) (𝟙 S.X₂)).symm
    have hc : (preadditiveYoneda.map S.f ≫ π).app (Opposite.op S.X₁) = 0 := by
      rw [cokernel.condition, NatTrans.app_zero]
    rw [h1, show S.f ≫ 𝟙 S.X₂ = (preadditiveYoneda.map S.f).app (Opposite.op S.X₁) (𝟙 S.X₁) by
      simp]
    exact ConcreteCategory.congr_hom hc (𝟙 S.X₁)
  let SF := ShortComplex.mk (F.map S.g.op) (F.map S.f.op)
    (by rw [← F.map_comp, ← op_comp, S.zero, op_zero, F.map_zero])
  obtain ⟨z₀, hz₀⟩ := (ShortComplex.ab_exact_iff SF).mp (SF.exact_of_f_is_kernel hker) y₀ hy₀
  have hepi_πZ : Epi (π.app (Opposite.op S.X₃)) :=
    (NatTrans.epi_iff_epi_app π).mp (inferInstance : Epi π) (Opposite.op S.X₃)
  obtain ⟨s₀, hs₀⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hepi_πZ z₀
  let s : S.X₃ ⟶ S.X₂ := s₀
  have hπ_diff : π.app (Opposite.op S.X₂) (𝟙 S.X₂ - S.g ≫ s) = 0 := by
    let u₁ : (preadditiveYoneda.obj S.X₂).obj (Opposite.op S.X₂) := 𝟙 S.X₂
    let u₂ : (preadditiveYoneda.obj S.X₂).obj (Opposite.op S.X₂) := S.g ≫ s
    have hsub := map_sub (π.app (Opposite.op S.X₂)).hom u₁ u₂
    have hg_eq : (π.app (Opposite.op S.X₂)).hom u₂ = y₀ :=
      (ConcreteCategory.congr_hom (π.naturality S.g.op) s₀).trans
        ((congrArg (F.map S.g.op) hs₀).trans hz₀)
    exact hsub.trans ((congrArg (y₀ - ·) hg_eq).trans (sub_self y₀))
  obtain ⟨r, hr⟩ := (exact_preadditiveYoneda_map_iff S.f π (cokernel.condition _)).mp
    (ShortComplex.exact_cokernel (preadditiveYoneda.map S.f)) (𝟙 S.X₂ - S.g ≫ s) hπ_diff
  have hpair := E.isKernelCokernelPair S hS
  have hmono_f : Mono S.f := hpair.mono_f
  have hepi_g : Epi S.g := hpair.epi_g
  have hid : r ≫ S.f + S.g ≫ s = 𝟙 S.X₂ := by rw [hr, sub_add_cancel]
  have hfr : S.f ≫ r = 𝟙 S.X₁ := by
    rw [← cancel_mono S.f, Category.assoc, hr, Preadditive.comp_sub, Category.comp_id,
      reassoc_of% S.zero, zero_comp, sub_zero, Category.id_comp]
  have hsg : s ≫ S.g = 𝟙 S.X₃ := by
    rw [← cancel_epi S.g, Category.comp_id]
    calc S.g ≫ s ≫ S.g = r ≫ S.f ≫ S.g + S.g ≫ s ≫ S.g := by rw [S.zero, comp_zero, zero_add]
      _ = (r ≫ S.f + S.g ≫ s) ≫ S.g := by simp [Preadditive.add_comp, Category.assoc]
      _ = S.g := by rw [hid, Category.id_comp]
  exact (split_conflation S).mpr ⟨{ r := r, s := s, f_r := hfr, s_g := hsg, id := hid }⟩

/-- Every additive functor `F : Cᵒᵖ ⥤ AddCommGrpCat.{v}` is `E`-deflation-left-exact if and only if
`E` coincides with the split exact structure `ExactStructure.split C`. -/
theorem forall_isDeflationLeftExact_iff_eq_split (E : ExactStructure C) :
    (∀ (F : Cᵒᵖ ⥤ AddCommGrpCat.{v}) [F.Additive], IsDeflationLeftExact E F) ↔
      E = ExactStructure.split C := by
  refine ⟨fun h ↦ ?_, fun h F _ ↦ h ▸ isDeflationLeftExact_split F⟩
  ext S
  exact ⟨fun hS ↦ split_conflation_of_isDeflationLeftExact_cokernel E hS (h _),
    E.conflation_of_split_conflation⟩

/-! ### Covering sieves and sheaf characterization for `deflationTopology` -/

/-- Any sieve on `Z : C` containing an `E`-deflation belongs to `deflationTopology E Z`. -/
theorem mem_deflationTopology_of_hasDeflation (E : ExactStructure C) {Z : C} (S : Sieve Z)
    (h : ∃ (Y : C) (p : Y ⟶ Z), E.IsDeflation p ∧ S.arrows p) :
    S ∈ deflationTopology E Z := by
  obtain ⟨Y, p, hp, hpS⟩ := h
  refine (deflationCoverage E).mem_toGrothendieck_sieves_of_superset
    (R := Presieve.ofArrows (fun (_ : Unit) ↦ Y) (fun (_ : Unit) ↦ p)) ?_ ⟨Y, p, rfl, hp⟩
  intro _ _ hg; cases hg; exact hpS

/-- **Covering sieves of the deflation Grothendieck topology**: a sieve `S` on `Z : C` belongs to
`deflationTopology E Z` if and only if `S` contains an `E`-deflation `p : Y ⟶ Z`. -/
theorem mem_deflationTopology_iff (E : ExactStructure C) {Z : C} (S : Sieve Z) :
    S ∈ deflationTopology E Z ↔ ∃ (Y : C) (p : Y ⟶ Z), E.IsDeflation p ∧ S.arrows p := by
  refine ⟨fun h ↦ ?_, mem_deflationTopology_of_hasDeflation E S⟩
  induction h with
  | of X R hR =>
    obtain ⟨Y, p, rfl, hp⟩ := hR
    exact ⟨Y, p, hp, Y, 𝟙 Y, p, Presieve.ofArrows.mk (), Category.id_comp p⟩
  | top X => exact ⟨X, 𝟙 X, E.isDeflation_id X, trivial⟩
  | transitive X R S _ _ ihR ihS =>
    obtain ⟨Y, p, hp, hpR⟩ := ihR
    obtain ⟨W, q, hq, hqp⟩ := ihS hpR
    exact ⟨W, q ≫ p, E.isDeflation_comp q p hq hp, hqp⟩

/-- **Sheaf characterization of deflation-left-exact functors**: an additive contravariant functor
`F : Cᵒᵖ ⥤ AddCommGrpCat.{v'}` is a sheaf for `deflationTopology E` if and only if `F` is
`E`-deflation-left-exact. -/
theorem isSheaf_deflationTopology_iff_isDeflationLeftExact (E : ExactStructure C)
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{v'}) [F.Additive] :
    Presheaf.IsSheaf (deflationTopology E) F ↔ IsDeflationLeftExact E F := by
  rw [deflationTopology_def, Presheaf.isSheaf_iff_isLimit_coverage]
  constructor
  · intro hF S hS
    have hp : E.IsDeflation S.g := E.isDeflation_g hS
    have : HasPullback S.g S.g := E.hasPullbacks_deflations.hasPullback S.g hp
    have hlim := (regularTopology.equalizerConditionMap_iff_nonempty_isLimit F S.g).mpr
      (hF (Presieve.ofArrows (fun (_ : Unit) ↦ S.X₂) (fun (_ : Unit) ↦ S.g)) ⟨S.X₂, S.g, rfl, hp⟩)
    have sq : IsPullback (pullback.fst S.g S.g) (pullback.snd S.g S.g) S.g S.g :=
      IsPullback.of_hasPullback S.g S.g
    have hbc : E.Conflation (baseChange S sq) := E.conflation_baseChange hS sq
    rw [baseChange_def] at hbc
    have hpairB := E.isKernelCokernelPair _ hbc
    let Δ : S.X₂ ⟶ pullback S.g S.g := sq.lift (𝟙 S.X₂) (𝟙 S.X₂) rfl
    have hΔ₁ : Δ ≫ pullback.fst S.g S.g = 𝟙 S.X₂ := sq.lift_fst _ _ _
    have hΔ₂ : Δ ≫ pullback.snd S.g S.g = 𝟙 S.X₂ := sq.lift_snd _ _ _
    let splitB := hpairB.splittingOfSection Δ hΔ₂
    let r₀ : pullback S.g S.g ⟶ S.X₁ := splitB.r
    have hsplit_id : r₀ ≫ baseChangeι S sq + pullback.snd S.g S.g ≫ Δ = 𝟙 _ := by
      have hid := splitB.id; dsimp at hid
      rwa [hpairB.splittingOfSection_s Δ hΔ₂] at hid
    have hfst_decomp : pullback.fst S.g S.g = r₀ ≫ S.f + pullback.snd S.g S.g := by
      rw [← Category.id_comp (pullback.fst S.g S.g), ← hsplit_id]
      simp [Preadditive.add_comp, Category.assoc, hΔ₁]
    obtain ⟨hfork⟩ := hlim (PullbackCone.mk (pullback.fst S.g S.g) (pullback.snd S.g S.g) sq.w)
      sq.isLimit
    have hmono : Mono (F.map S.g.op) := mono_of_isLimit_fork hfork
    refine ⟨KernelFork.IsLimit.ofι' _ _ fun {A} k hk ↦ ?_⟩
    have hmap_fst : F.map (pullback.fst S.g S.g).op =
        F.map S.f.op ≫ F.map r₀.op + F.map (pullback.snd S.g S.g).op :=
      (congrArg (fun m ↦ F.map m.op) hfst_decomp).trans
        (by rw [op_add, F.map_add, op_comp, F.map_comp])
    exact Fork.IsLimit.lift' hfork k
      (by dsimp; rw [hmap_fst, Preadditive.comp_add, reassoc_of% hk, zero_comp, zero_add])
  · rintro hF Z R ⟨Y, p, rfl, hp⟩
    have : HasPullback p p := E.hasPullbacks_deflations.hasPullback p hp
    apply (regularTopology.equalizerConditionMap_iff_nonempty_isLimit F p).mp
    intro c hc
    obtain ⟨X, i, hip, hS⟩ := (ConflationClass.isDeflation_iff E.toConflationClass p).mp hp
    let S := ShortComplex.mk i p hip
    obtain ⟨hker⟩ := hF (show E.Conflation S from hS)
    have sq : IsPullback c.fst c.snd p p := IsPullback.of_isLimit hc
    have hmono_gop : Mono (F.map p.op) := mono_of_isLimit_fork hker
    refine ⟨Fork.IsLimit.mk' _ fun s ↦ ?_⟩
    have hs_kill : s.ι ≫ F.map i.op = 0 := by
      calc s.ι ≫ F.map i.op
          = s.ι ≫ F.map c.fst.op ≫ F.map (baseChangeι S sq).op := by
            rw [← F.map_comp, ← op_comp, baseChangeι_fst]
        _ = s.ι ≫ F.map c.snd.op ≫ F.map (baseChangeι S sq).op := by rw [reassoc_of% s.condition]
        _ = 0 := by rw [← F.map_comp, ← op_comp, baseChangeι_snd, op_zero, F.map_zero, comp_zero]
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hker s.ι hs_kill
    have hl' : l ≫ F.map p.op = s.ι := hl
    exact ⟨l, hl', fun {m} hm ↦ by
      have hm' : m ≫ F.map p.op = s.ι := hm
      rw [← cancel_mono (F.map p.op), hm', hl']⟩

/-- Every representable additive presheaf `preadditiveYoneda.obj W` is a sheaf for
`deflationTopology E`. -/
theorem isSheaf_deflationTopology_preadditiveYoneda_obj (E : ExactStructure C) (W : C) :
    Presheaf.IsSheaf (deflationTopology E) (preadditiveYoneda.obj W) :=
  (isSheaf_deflationTopology_iff_isDeflationLeftExact E (preadditiveYoneda.obj W)).mpr
    (isDeflationLeftExact_preadditiveYoneda_obj E W)

/-- The deflation Grothendieck topology `deflationTopology E` is subcanonical. -/
instance instSubcanonicalDeflationTopology (E : ExactStructure C) :
    (deflationTopology E).Subcanonical := by
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun W ↦ ?_
  rw [← isSheaf_iff_isSheaf_of_type]
  exact Presheaf.isSheaf_comp_of_isSheaf (deflationTopology E)
    (preadditiveYoneda.obj W) (forget AddCommGrpCat)
    (isSheaf_deflationTopology_preadditiveYoneda_obj E W)

end DeflationSite

/-! ### The Gabriel–Quillen embedding for small and essentially small exact categories -/

section GabrielQuillenSmall

universe u

variable {C : Type u} [SmallCategory C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The abelian category `Sheaf (deflationTopology E) AddCommGrpCat.{u}` on `(C, E)`. -/
abbrev DeflationSheaf (E : ExactStructure C) := Sheaf (deflationTopology E) AddCommGrpCat.{u}

/-- The *Gabriel–Quillen embedding* `C ⥤ DeflationSheaf E`, factoring `preadditiveYoneda` through
the full subcategory of `(deflationTopology E)`-sheaves. -/
@[expose]
noncomputable def gabrielQuillenFunctor (E : ExactStructure C) : C ⥤ DeflationSheaf E :=
  ObjectProperty.lift (Presheaf.IsSheaf (deflationTopology E)) preadditiveYoneda
    (isSheaf_deflationTopology_preadditiveYoneda_obj E)

/-- Definitional unfolding of `gabrielQuillenFunctor`. -/
theorem gabrielQuillenFunctor_def (E : ExactStructure C) :
    gabrielQuillenFunctor E =
      ObjectProperty.lift (Presheaf.IsSheaf (deflationTopology E)) preadditiveYoneda
        (isSheaf_deflationTopology_preadditiveYoneda_obj E) := rfl

/-- The underlying presheaf of `(gabrielQuillenFunctor E).obj X` is `preadditiveYoneda.obj X`. -/
@[simp, grind =]
theorem gabrielQuillenFunctor_obj_val (E : ExactStructure C) (X : C) :
    ((gabrielQuillenFunctor E).obj X).obj = preadditiveYoneda.obj X := rfl

/-- The underlying presheaf morphism of `(gabrielQuillenFunctor E).map f` is
`preadditiveYoneda.map f`. -/
@[simp, grind =]
theorem gabrielQuillenFunctor_map_hom (E : ExactStructure C) {X Y : C} (f : X ⟶ Y) :
    ((gabrielQuillenFunctor E).map f).hom = preadditiveYoneda.map f := rfl

/-- Natural isomorphism `gabrielQuillenFunctor E ⋙ sheafToPresheaf ... ≅ preadditiveYoneda`. -/
noncomputable def gabrielQuillenFunctorCompSheafToPresheafIso (E : ExactStructure C) :
    gabrielQuillenFunctor E ⋙ sheafToPresheaf (deflationTopology E) AddCommGrpCat.{u} ≅
      preadditiveYoneda := ObjectProperty.liftCompιIso _ _ _

/-- The underlying presheaf of `(gabrielQuillenFunctor E).obj X` is an additive functor. -/
instance instAdditiveGabrielQuillenObjVal (E : ExactStructure C) (X : C) :
    ((gabrielQuillenFunctor E).obj X).obj.Additive :=
  inferInstanceAs (preadditiveYoneda.obj X).Additive

/-- The Gabriel–Quillen functor `C ⥤ DeflationSheaf E` is full. -/
instance instFullGabrielQuillenFunctor (E : ExactStructure C) :
    (gabrielQuillenFunctor E).Full := by
  have : (gabrielQuillenFunctor E ⋙
      sheafToPresheaf (deflationTopology E) AddCommGrpCat.{u}).Full :=
    Functor.Full.of_iso (gabrielQuillenFunctorCompSheafToPresheafIso E).symm
  exact Functor.Full.of_comp_faithful (gabrielQuillenFunctor E)
    (sheafToPresheaf (deflationTopology E) AddCommGrpCat.{u})

/-- The Gabriel–Quillen functor `C ⥤ DeflationSheaf E` is faithful. -/
instance instFaithfulGabrielQuillenFunctor (E : ExactStructure C) :
    (gabrielQuillenFunctor E).Faithful :=
  Functor.Faithful.of_comp_iso (gabrielQuillenFunctorCompSheafToPresheafIso E)

/-- The Gabriel–Quillen functor `C ⥤ DeflationSheaf E` reflects isomorphisms. -/
instance instReflectsIsomorphismsGabrielQuillenFunctor (E : ExactStructure C) :
    (gabrielQuillenFunctor E).ReflectsIsomorphisms := inferInstance

/-- The Gabriel–Quillen functor `C ⥤ DeflationSheaf E` is additive. -/
instance instAdditiveGabrielQuillenFunctor (E : ExactStructure C) :
    (gabrielQuillenFunctor E).Additive where
  map_add {_ _ f g} := Sheaf.hom_ext <| by
    ext U x
    exact congr(($((preadditiveYoneda : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{u}).map_add
      (f := f) (g := g))).app U x)

/-- The Gabriel–Quillen functor `C ⥤ DeflationSheaf E` preserves all small limits. -/
instance instPreservesLimitsOfShapeGabrielQuillenFunctor (E : ExactStructure C)
    (J : Type*) [Category* J] [Small.{u} J] :
    PreservesLimitsOfShape J (gabrielQuillenFunctor E) := by
  have : PreservesLimitsOfShape J
      (gabrielQuillenFunctor E ⋙ sheafToPresheaf (deflationTopology E) AddCommGrpCat.{u}) :=
    preservesLimitsOfShape_of_natIso (gabrielQuillenFunctorCompSheafToPresheafIso E).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves (gabrielQuillenFunctor E)
    (sheafToPresheaf (deflationTopology E) AddCommGrpCat.{u})

/-- `gabrielQuillenFunctor E` sends every `E`-deflation to an epimorphism in
`DeflationSheaf E`. -/
theorem epi_gabrielQuillenFunctor_map_of_isDeflation (E : ExactStructure C) {Y Z : C}
    {p : Y ⟶ Z} (hp : E.IsDeflation p) :
    Epi ((gabrielQuillenFunctor E).map p) := by
  rw [← Sheaf.isLocallySurjective_iff_epi']
  refine ⟨fun {U} (u : U ⟶ Z) ↦ (mem_deflationTopology_iff E _).mpr ?_⟩
  have : HasPullback p u := E.hasPullbacks_deflations.hasPullback u hp
  have sq : IsPullback (pullback.fst p u) (pullback.snd p u) p u := IsPullback.of_hasPullback p u
  exact ⟨pullback p u, pullback.snd p u,
    E.isStableUnderBaseChange_deflations.of_isPullback sq hp, pullback.fst p u, sq.w⟩

/-- **Conflation-exactness of the Gabriel–Quillen embedding**: `gabrielQuillenFunctor E` sends every
`E`-conflation in `C` to a short exact sequence in the abelian category `DeflationSheaf E`. -/
theorem isConflationExact_gabrielQuillenFunctor (E : ExactStructure C) :
    E.IsConflationExact (ExactStructure.abelian (DeflationSheaf E))
      (gabrielQuillenFunctor E) where
  map_conflation {S} hS := by
    rw [abelian_conflation]
    have hker : IsLimit (KernelFork.ofι ((gabrielQuillenFunctor E).map S.f)
        (by rw [← (gabrielQuillenFunctor E).map_comp, S.zero,
              (gabrielQuillenFunctor E).map_zero])) :=
      KernelFork.mapIsLimit _ (E.isKernelCokernelPair S hS).fIsKernel (gabrielQuillenFunctor E)
    exact {
      exact := ShortComplex.exact_of_f_is_kernel (S.map (gabrielQuillenFunctor E)) hker
      mono_f := mono_of_isLimit_fork hker
      epi_g := epi_gabrielQuillenFunctor_map_of_isDeflation E (E.isDeflation_g hS)
    }

/-- **Conflation reflection of the Gabriel–Quillen embedding**: any short complex `S` in `C` whose
image under `gabrielQuillenFunctor E` is short exact in `DeflationSheaf E` is an
`E`-conflation. -/
theorem reflectsConflations_gabrielQuillenFunctor (E : ExactStructure C) :
    E.ReflectsConflations (ExactStructure.abelian (DeflationSheaf E))
      (gabrielQuillenFunctor E) where
  reflects_conflation {S} hS := by
    rw [abelian_conflation] at hS
    have hker : IsLimit (KernelFork.ofι S.f S.zero) :=
      isLimitOfReflects (gabrielQuillenFunctor E)
        ((isLimitMapConeForkEquiv' (gabrielQuillenFunctor E) S.zero).symm hS.fIsKernel)
    have hls : Sheaf.IsLocallySurjective ((gabrielQuillenFunctor E).map S.g) :=
      (Sheaf.isLocallySurjective_iff_epi' _ ((gabrielQuillenFunctor E).map S.g)).mpr hS.epi_g
    obtain ⟨W, q, hq, v, hv⟩ := (mem_deflationTopology_iff E _).mp
      (Presheaf.imageSieve_mem (deflationTopology E) ((gabrielQuillenFunctor E).map S.g).hom
        (U := Opposite.op S.X₃) (𝟙 S.X₃))
    have hv' : (v : W ⟶ S.X₂) ≫ S.g = q ≫ 𝟙 S.X₃ := hv
    rw [Category.comp_id] at hv'
    exact conflation_of_isLimit_of_isDeflation_comp E hker (hv'.symm ▸ hq)

/-- A short complex `S` in `C` is an `E`-conflation if and only if its image under
`gabrielQuillenFunctor E` is short exact in `DeflationSheaf E`. -/
@[simp, grind =]
theorem shortExact_map_gabrielQuillenFunctor_iff (E : ExactStructure C) (S : ShortComplex C) :
    (S.map (gabrielQuillenFunctor E)).ShortExact ↔ E.Conflation S := by
  rw [← abelian_conflation]
  exact conflation_map_iff (isConflationExact_gabrielQuillenFunctor E)
    (reflectsConflations_gabrielQuillenFunctor E) S

/-- **Extension lifting along the Gabriel–Quillen embedding**: for every short exact sequence
`0 ⟶ T.X₁ ⟶ T.X₂ ⟶ T.X₃ ⟶ 0` in `DeflationSheaf E` with `T.X₁ ≅ Υ(X)` and `T.X₃ ≅ Υ(Z)`, there
exists an `E`-conflation `X ⟶ Y ⟶ Z` in `C` and an isomorphism `T.X₂ ≅ Υ(Y)` compatible with both
morphisms of the sequence. -/
theorem exists_conflation_iso_of_shortExact_gabrielQuillenFunctor (E : ExactStructure C)
    {T : ShortComplex (DeflationSheaf E)} (hT : T.ShortExact)
    {X Z : C} (e₁ : T.X₁ ≅ (gabrielQuillenFunctor E).obj X)
    (e₃ : T.X₃ ≅ (gabrielQuillenFunctor E).obj Z) :
    ∃ (Y : C) (i : X ⟶ Y) (p : Y ⟶ Z) (hip : i ≫ p = 0)
      (e₂ : T.X₂ ≅ (gabrielQuillenFunctor E).obj Y),
      E.Conflation (ShortComplex.mk i p hip) ∧
        e₁.hom ≫ (gabrielQuillenFunctor E).map i = T.f ≫ e₂.hom ∧
        e₂.hom ≫ (gabrielQuillenFunctor E).map p = T.g ≫ e₃.hom := by
  let α : (gabrielQuillenFunctor E).obj X ⟶ T.X₂ := e₁.inv ≫ T.f
  let β : T.X₂ ⟶ (gabrielQuillenFunctor E).obj Z := T.g ≫ e₃.hom
  have hαβ : α ≫ β = 0 := by simp [α, β, reassoc_of% T.zero]
  let T' : ShortComplex (DeflationSheaf E) := ShortComplex.mk α β hαβ
  have hT' : T'.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk e₁ (Iso.refl _) e₃ (by simp [T', α]) (by simp [T', β])) hT
  have hker_α_sheaf : IsLimit (KernelFork.ofι α hαβ) := hT'.fIsKernel
  have hker_α_presh : IsLimit (KernelFork.ofι α.hom (congrArg (fun η ↦ η.hom) hαβ)) :=
    KernelFork.mapIsLimit _ hker_α_sheaf (sheafToPresheaf (deflationTopology E) AddCommGrpCat.{u})
  have : T.X₂.obj.Additive := additive_of_isKernel_presheaf hker_α_presh
  have hls : Sheaf.IsLocallySurjective β := (Sheaf.isLocallySurjective_iff_epi' _ β).mpr hT'.epi_g
  obtain ⟨W, q, hq, s₀, hs₀⟩ := (mem_deflationTopology_iff E _).mp
    (Presheaf.imageSieve_mem (deflationTopology E) β.hom (U := Opposite.op Z) (𝟙 Z))
  obtain ⟨K, k, hkq, hSK⟩ := (ConflationClass.isDeflation_iff E.toConflationClass q).mp hq
  let sHat : (gabrielQuillenFunctor E).obj W ⟶ T.X₂ :=
    { hom :=
        { app U := AddCommGrpCat.ofHom
            ({ toFun := fun (h : U.unop ⟶ W) ↦ T.X₂.obj.map h.op s₀
               map_zero' := by simp
               map_add' := fun a b ↦ by simp } : (U.unop ⟶ W) →+ T.X₂.obj.obj U)
          naturality _ _ h := by
            ext (a : _ ⟶ W); exact ConcreteCategory.congr_hom (T.X₂.obj.map_comp a.op h) s₀ } }
  have hsHat_β : sHat ≫ β = (gabrielQuillenFunctor E).map q := by
    apply Sheaf.hom_ext
    apply preadditiveYoneda_obj_hom_ext (Y := W) (F := preadditiveYoneda.obj Z)
    have h1 : (sHat.hom ≫ β.hom).app (Opposite.op W) (𝟙 W) = β.hom.app (Opposite.op W) s₀ := by
      change β.hom.app (Opposite.op W) (T.X₂.obj.map (𝟙 W).op s₀) = _
      rw [op_id, T.X₂.obj.map_id]; rfl
    have h2 : β.hom.app (Opposite.op W) s₀ = q ≫ 𝟙 Z := hs₀
    have h3 : (preadditiveYoneda.map q).app (Opposite.op W) (𝟙 W) = 𝟙 W ≫ q := rfl
    exact h1.trans (h2.trans ((Category.comp_id q).trans ((Category.id_comp q).symm.trans h3.symm)))
  obtain ⟨uHat, huHat⟩ := KernelFork.IsLimit.lift' hker_α_sheaf
    ((gabrielQuillenFunctor E).map k ≫ sHat)
    (by rw [Category.assoc, hsHat_β, ← (gabrielQuillenFunctor E).map_comp, hkq,
          (gabrielQuillenFunctor E).map_zero])
  have huHat' : uHat ≫ α = (gabrielQuillenFunctor E).map k ≫ sHat := huHat
  obtain ⟨u, rfl⟩ := (gabrielQuillenFunctor E).map_surjective uHat
  have : HasPushout k u := E.hasPushouts_inflations.hasPushout u (E.isInflation_f hSK)
  have sq : IsPushout k u (pushout.inl k u) (pushout.inr k u) := IsPushout.of_hasPushout k u
  let S_KWZ := ShortComplex.mk k q hkq
  have hSY : E.Conflation (cobaseChange S_KWZ sq) := E.conflation_cobaseChange hSK sq
  rw [cobaseChange_def] at hSY
  set Y := pushout k u
  set v : W ⟶ Y := pushout.inl k u
  set i : X ⟶ Y := pushout.inr k u
  set p : Y ⟶ Z := cobaseChangeπ S_KWZ sq
  have hip : i ≫ p = 0 := inr_cobaseChangeπ S_KWZ sq
  have hv_p : v ≫ p = q := inl_cobaseChangeπ S_KWZ sq
  let S_XYZ := ShortComplex.mk i p hip
  have hSY' : E.Conflation S_XYZ := hSY
  have hmap_KWZ := (isConflationExact_gabrielQuillenFunctor E).map_conflation hSK
  have hmap_XYZ := (isConflationExact_gabrielQuillenFunctor E).map_conflation hSY'
  let φ₁ : S_KWZ.map (gabrielQuillenFunctor E) ⟶ S_XYZ.map (gabrielQuillenFunctor E) :=
    ShortComplex.homMk ((gabrielQuillenFunctor E).map u) ((gabrielQuillenFunctor E).map v)
      (𝟙 ((gabrielQuillenFunctor E).obj Z))
      (by dsimp [S_KWZ, S_XYZ]
          rw [← (gabrielQuillenFunctor E).map_comp, ← (gabrielQuillenFunctor E).map_comp, sq.w])
      (by dsimp [S_KWZ, S_XYZ]
          rw [Category.comp_id, ← (gabrielQuillenFunctor E).map_comp, hv_p])
  let φ₂ : S_KWZ.map (gabrielQuillenFunctor E) ⟶ T' :=
    ShortComplex.homMk ((gabrielQuillenFunctor E).map u) sHat
      (𝟙 ((gabrielQuillenFunctor E).obj Z)) huHat'
      (by dsimp [S_KWZ, T']; rw [Category.comp_id, hsHat_β])
  have : IsIso φ₁.τ₃ := inferInstanceAs (IsIso (𝟙 ((gabrielQuillenFunctor E).obj Z)))
  have : IsIso φ₂.τ₃ := inferInstanceAs (IsIso (𝟙 ((gabrielQuillenFunctor E).obj Z)))
  have hpo₁ : IsPushout ((gabrielQuillenFunctor E).map k) ((gabrielQuillenFunctor E).map u)
      ((gabrielQuillenFunctor E).map v) ((gabrielQuillenFunctor E).map i) :=
    (ExactStructure.abelian (DeflationSheaf E)).isPushout_of_conflation_of_isIso₃
      φ₁ hmap_KWZ hmap_XYZ
  have hpo₂ : IsPushout ((gabrielQuillenFunctor E).map k) ((gabrielQuillenFunctor E).map u)
      sHat α :=
    (ExactStructure.abelian (DeflationSheaf E)).isPushout_of_conflation_of_isIso₃
      φ₂ hmap_KWZ ((abelian_conflation T').mpr hT')
  let e₂ : T.X₂ ≅ (gabrielQuillenFunctor E).obj Y := hpo₂.isoIsPushout _ _ hpo₁
  have he₂_α : α ≫ e₂.hom = (gabrielQuillenFunctor E).map i :=
    hpo₂.inr_isoIsPushout_hom _ _ hpo₁
  have he₂_sHat : sHat ≫ e₂.hom = (gabrielQuillenFunctor E).map v :=
    hpo₂.inl_isoIsPushout_hom _ _ hpo₁
  have he₂_p : e₂.hom ≫ (gabrielQuillenFunctor E).map p = β := by
    refine hpo₂.hom_ext ?_ ?_
    · rw [← Category.assoc, he₂_sHat, ← (gabrielQuillenFunctor E).map_comp, hv_p, hsHat_β]
    · rw [← Category.assoc, he₂_α, ← (gabrielQuillenFunctor E).map_comp, hip,
        (gabrielQuillenFunctor E).map_zero, hαβ]
  exact ⟨Y, i, p, hip, e₂, hSY', by rw [← he₂_α]; simp [α], he₂_p⟩

/-- **Extension closure of the essential image of the Gabriel–Quillen embedding**: the essential
image `(gabrielQuillenFunctor E).essImage` is closed under extensions in `DeflationSheaf E`. -/
theorem isExtensionClosed_essImage_gabrielQuillenFunctor (E : ExactStructure C) :
    (ExactStructure.abelian (DeflationSheaf E)).IsExtensionClosed
      (gabrielQuillenFunctor E).essImage where
  prop_X₂ {T} hT := fun ⟨X, ⟨e₁⟩⟩ ⟨Z, ⟨e₃⟩⟩ ↦ by
    obtain ⟨Y, _, _, _, e₂, -, -, -⟩ :=
      exists_conflation_iso_of_shortExact_gabrielQuillenFunctor E
        ((abelian_conflation T).mp hT) e₁.symm e₃.symm
    exact ⟨Y, ⟨e₂.symm⟩⟩

/-- `ObjectProperty.IsClosedUnderExtensions` instance for the essential image of
`gabrielQuillenFunctor E`. -/
instance instIsClosedUnderExtensionsEssImageGabrielQuillenFunctor (E : ExactStructure C) :
    ObjectProperty.IsClosedUnderExtensions (gabrielQuillenFunctor E).essImage :=
  (isExtensionClosed_abelian_iff (gabrielQuillenFunctor E).essImage).mp
    (isExtensionClosed_essImage_gabrielQuillenFunctor E)

end GabrielQuillenSmall

section GabrielQuillenEssentiallySmall

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- **The Gabriel–Quillen embedding for essentially small Quillen exact categories**: every
`w`-essentially small Quillen exact category `(C, E)` embeds via a full, faithful, additive,
conflation-exact, conflation-reflecting functor into an abelian category `A : Type (w + 1)` with
extension-closed essential image. -/
theorem exists_abelian_embedding_of_essentiallySmall [EssentiallySmall.{w} C]
    (E : ExactStructure C) :
    ∃ (A : Type (w + 1)) (_ : Category.{w} A) (_ : Abelian A) (Υ : C ⥤ A) (_ : Υ.Additive),
      Υ.Full ∧ Υ.Faithful ∧ E.IsConflationExact (ExactStructure.abelian A) Υ ∧
      E.ReflectsConflations (ExactStructure.abelian A) Υ ∧
      (ExactStructure.abelian A).IsExtensionClosed Υ.essImage := by
  let S := SmallModel.{w} C
  let e : C ≌ S := equivSmallModel.{w} C
  let _ : Preadditive S := Preadditive.ofFullyFaithful e.symm.fullyFaithfulFunctor
  let _ : e.functor.Additive := Equivalence.additive_inverse_of_FullyFaithful e.symm
  let _ : HasZeroObject S := Functor.hasZeroObject_of_additive e.functor
  have : HasLimitsOfShape (Discrete WalkingPair) S :=
    Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  let _ : HasBinaryBiproducts S := HasBinaryBiproducts.of_hasBinaryProducts
  let E₀ : ExactStructure S := E.transport e
  let Υ : C ⥤ DeflationSheaf E₀ := e.functor ⋙ gabrielQuillenFunctor E₀
  refine ⟨DeflationSheaf E₀, inferInstance, inferInstance, Υ, inferInstance,
    inferInstance, inferInstance,
    (E.isConflationExact_functor_transport e).comp (isConflationExact_gabrielQuillenFunctor E₀),
    (E.reflectsConflations_functor_transport e).comp (reflectsConflations_gabrielQuillenFunctor E₀),
    ?_⟩
  have hess : Υ.essImage = (gabrielQuillenFunctor E₀).essImage := by
    ext F
    exact ⟨fun ⟨X, ⟨i⟩⟩ ↦ ⟨e.functor.obj X, ⟨i⟩⟩,
      fun ⟨Y, ⟨i⟩⟩ ↦ ⟨e.inverse.obj Y,
        ⟨(gabrielQuillenFunctor E₀).mapIso (e.counitIso.app Y) ≪≫ i⟩⟩⟩
  rw [hess]
  exact isExtensionClosed_essImage_gabrielQuillenFunctor E₀

end GabrielQuillenEssentiallySmall

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private theorem exists_small_model_witness_of_nonSplit {C : Type 1} [Category.{0} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] [EssentiallySmall.{0} C] (E₀ : ExactStructure C)
    {T₀ : ShortComplex C} (hT₀_conf : E₀.Conflation T₀)
    (hT₀_nsplit : ¬ (ExactStructure.split C).Conflation T₀)
    {M₁ M₂ : C} (hnoiso : IsEmpty (M₁ ≅ M₂)) :
    ∃ (S : Type) (_ : SmallCategory S) (_ : Preadditive S) (_ : HasZeroObject S)
      (_ : HasBinaryBiproducts S) (E_S : ExactStructure S) (T : ShortComplex S),
      Nontrivial S ∧ E_S.Conflation T ∧ ¬ (ExactStructure.split S).Conflation T ∧
        (T.map (gabrielQuillenFunctor E_S)).ShortExact := by
  let S := SmallModel.{0} C
  let e : C ≌ S := equivSmallModel.{0} C
  let hPre : Preadditive S := Preadditive.ofFullyFaithful e.symm.fullyFaithfulFunctor
  let _ : e.functor.Additive := Equivalence.additive_inverse_of_FullyFaithful e.symm
  let hZero : HasZeroObject S := Functor.hasZeroObject_of_additive e.functor
  have : HasLimitsOfShape (Discrete WalkingPair) S :=
    Adjunction.hasLimitsOfShape_of_equivalence e.inverse
  let hBiprod : HasBinaryBiproducts S := HasBinaryBiproducts.of_hasBinaryProducts
  let E_S : ExactStructure S := E₀.transport e
  let T : ShortComplex S := T₀.map e.functor
  have hT_conf : E_S.Conflation T :=
    (E₀.isConflationExact_functor_transport e).map_conflation hT₀_conf
  have hT_nsplit : ¬ (ExactStructure.split S).Conflation T := by
    rw [split_conflation]; rintro ⟨s⟩
    exact hT₀_nsplit <| (ExactStructure.split C).conflation_of_iso
      (by simpa only [T, ShortComplex.map_comp, ShortComplex.map_id] using
        (T₀.mapNatIso e.unitIso).symm)
      ((split_conflation _).mpr ⟨s.map e.inverse⟩)
  have hntS : Nontrivial S :=
    ⟨e.functor.obj M₁, e.functor.obj M₂, fun heq ↦
      hnoiso.false (e.functor.preimageIso (eqToIso heq))⟩
  exact ⟨S, inferInstance, hPre, hZero, hBiprod, E_S, T, hntS, hT_conf, hT_nsplit,
    (shortExact_map_gabrielQuillenFunctor_iff E_S T).mpr hT_conf⟩

private theorem zmod_four_nonSplit_conflation :
    ∃ S₀ : ShortComplex (FGModuleCat.{0} (ZMod 4)),
      (ExactStructure.abelian (FGModuleCat.{0} (ZMod 4))).Conflation S₀ ∧
        ¬ (ExactStructure.split (FGModuleCat.{0} (ZMod 4))).Conflation S₀ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S₀ : ShortComplex (FGModuleCat.{0} (ZMod (2 ^ 2))) :=
    residueSequence (ZMod.maximalIdeal_prime_pow_eq_span 2 2) (by decide)
  have hS₀_ar : S₀.IsAlmostSplit := isAlmostSplit_zmod 2
  refine ⟨S₀, (abelian_conflation S₀).mpr hS₀_ar.shortExact, ?_⟩
  rw [split_conflation]; rintro ⟨s⟩
  exact hS₀_ar.isLeftAlmostSplit_f.not_isSplitMono ⟨⟨s.r, s.f_r⟩⟩

/-- **Concrete separation of deflation-left-exact functors and `J_E`-sheaves on
`FGModuleCat (ZMod 4)`**: over the `[Nontrivial]` ring `ZMod 4`, the canonical abelian exact
structure `E₀ = ExactStructure.abelian (FGModuleCat.{0} (ZMod 4))` admits both an additive
`E₀`-deflation-left-exact functor (a `(deflationTopology E₀)`-sheaf) and an additive functor (the
cokernel of `Hom(-, · 2 : ℤ/2ℤ ⟶ ℤ/4ℤ)`) that is neither `E₀`-deflation-left-exact nor a
`(deflationTopology E₀)`-sheaf. -/
theorem exists_nontrivial_zmod_four_isDeflationLeftExact_separation :
    let C₀ := FGModuleCat.{0} (ZMod 4)
    let E₀ := ExactStructure.abelian C₀
    Nontrivial (ZMod 4) ∧
      (∃ (F : C₀ᵒᵖ ⥤ AddCommGrpCat.{0}) (hF : F.Additive),
        @IsDeflationLeftExact C₀ _ _ _ _ E₀ F hF ∧ Presheaf.IsSheaf (deflationTopology E₀) F) ∧
      (∃ (G : C₀ᵒᵖ ⥤ AddCommGrpCat.{0}) (hG : G.Additive),
        ¬ @IsDeflationLeftExact C₀ _ _ _ _ E₀ G hG ∧
          ¬ Presheaf.IsSheaf (deflationTopology E₀) G) := by
  let C₀ := FGModuleCat.{0} (ZMod 4)
  let E₀ := ExactStructure.abelian C₀
  obtain ⟨S₀, hS₀_conf, hS₀_nsplit⟩ := zmod_four_nonSplit_conflation
  let F : C₀ᵒᵖ ⥤ AddCommGrpCat.{0} := preadditiveYoneda.obj S₀.X₂
  let G : C₀ᵒᵖ ⥤ AddCommGrpCat.{0} := cokernel (preadditiveYoneda.map S₀.f)
  have hG_not : ¬ IsDeflationLeftExact E₀ G :=
    fun hG ↦ hS₀_nsplit (split_conflation_of_isDeflationLeftExact_cokernel E₀ hS₀_conf hG)
  exact ⟨⟨0, 1, by decide⟩,
    ⟨F, inferInstance, isDeflationLeftExact_preadditiveYoneda_obj E₀ _,
      isSheaf_deflationTopology_preadditiveYoneda_obj E₀ _⟩,
    ⟨G, inferInstance, hG_not,
      (isSheaf_deflationTopology_iff_isDeflationLeftExact E₀ G).not.mpr hG_not⟩⟩

/-- **Concrete small-category realization of `gabrielQuillenFunctor` on a `[Nontrivial]` exact
category**: transporting `ExactStructure.abelian (FGModuleCat.{0} (ZMod 4))` to
`SmallModel.{0} (FGModuleCat.{0} (ZMod 4))` exhibits a small `[Nontrivial]` Quillen exact category
`(S, E_S)` with a non-split `E_S`-conflation sent by `gabrielQuillenFunctor E_S` to a short exact
sequence in `DeflationSheaf E_S`. -/
private theorem exists_nontrivial_small_gabrielQuillen_witness :
    ∃ (S : Type) (_ : SmallCategory S) (_ : Preadditive S) (_ : HasZeroObject S)
      (_ : HasBinaryBiproducts S) (E_S : ExactStructure S) (T : ShortComplex S),
      Nontrivial S ∧ E_S.Conflation T ∧ ¬ (ExactStructure.split S).Conflation T ∧
        (T.map (gabrielQuillenFunctor E_S)).ShortExact := by
  obtain ⟨T₀, hT₀_conf, hT₀_nsplit⟩ := zmod_four_nonSplit_conflation
  refine exists_small_model_witness_of_nonSplit
    (ExactStructure.abelian (FGModuleCat.{0} (ZMod 4))) hT₀_conf hT₀_nsplit
    (M₁ := FGModuleCat.of (ZMod 4) PUnit) (M₂ := FGModuleCat.of (ZMod 4) (ZMod 4)) ⟨fun hiso ↦ ?_⟩
  have hinj : Function.Injective hiso.inv.hom.hom := fun a b h ↦ by
    have ha := congr($(hiso.inv_hom_id).hom.hom a)
    have hb := congr($(hiso.inv_hom_id).hom.hom b)
    change hiso.hom.hom.hom (hiso.inv.hom.hom a) = a at ha
    change hiso.hom.hom.hom (hiso.inv.hom.hom b) = b at hb
    rw [← ha, ← hb, h]
  exact absurd (hinj (Subsingleton.elim (hiso.inv.hom.hom 0) (hiso.inv.hom.hom 1))) (by decide)

end Witnesses

end PaperLib.CategoryTheory.Exact.ExactStructure
