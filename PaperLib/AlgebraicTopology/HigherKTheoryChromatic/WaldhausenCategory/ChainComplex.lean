module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.WaldhausenCategory.Extension
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Bounded Projective Chain Complexes, Nilpotent-Kernel Ring Homomorphisms, and Truncated Polynomials

Building on `PaperLib.AlgebraicTopology.HigherKTheoryChromatic.WaldhausenCategory.Extension`,
this module constructs the principal algebraic examples of Waldhausen categories and nilpotent
extensions:

1. **Bounded projective chain complexes $\mathcal{P}^{\mathrm{ch}}(R)$**: the full subcategory
   `CategoryTheory.BoundedProjectiveChainCat R` of bounded chain complexes of finitely generated
   projective right $R$-modules (`IsBoundedProjectiveComplex`), endowed with the Waldhausen
   category structure `BoundedProjectiveChainCat.instWaldhausenCategory` (degreewise split
   monomorphisms as cofibrations, quasi-isomorphisms as weak equivalences) and `[Nontrivial]`
   witnesses over $\mathbb{Z}$ via `twoTermIntComplex`.
2. **Nilpotent-kernel ring homomorphisms**: `RingHom.HasNilpotentKernel`, equivalence with
   `IsNilpotent (RingHom.ker f)` over commutative rings, and positive/negative witnesses.
3. **Truncated polynomial rings $R[X]/(X^m)$**: `Polynomial.TruncatedPoly`, canonical quotient
   `mk`, constant inclusion `constIncl`, augmentation `augmentation` with nilpotent kernel of
   exponent $m$ (`hasNilpotentKernel_augmentation`), commutative ideal-quotient identification
   `quotientSpanXPowRingEquiv`, and nontriviality witness `mk_X_ne_zero_int_two`.

## Main declarations

- `CategoryTheory.IsBoundedProjectiveComplex`, `CategoryTheory.BoundedProjectiveChainCat`,
  `CategoryTheory.BoundedProjectiveChainCat.IsDegreewiseSplitMono`,
  `CategoryTheory.BoundedProjectiveChainCat.instCategoryWithCofibrations`,
  `CategoryTheory.BoundedProjectiveChainCat.instWaldhausenCategory`,
  `CategoryTheory.BoundedProjectiveChainCat.isCofiberSequence_id_zero`,
  `CategoryTheory.BoundedProjectiveChainCat.not_isCofiberSequence_zero_of_not_isZero`,
  `CategoryTheory.BoundedProjectiveChainCat.instNontrivialInt`,
  `CategoryTheory.twoTermIntComplex`,
  `CategoryTheory.exists_nontrivial_isDegreewiseSplitMono`,
  `CategoryTheory.exists_nontrivial_not_isDegreewiseSplitMono`,
  `CategoryTheory.exists_nontrivial_isCofiberSequence_and_not`,
  `CategoryTheory.exists_not_isBoundedProjectiveComplex`,
  `CategoryTheory.exists_nontrivial_isLatchingCofibration_and_not`.
- `RingHom.HasNilpotentKernel`, `RingHom.hasNilpotentKernel_iff`,
  `RingHom.hasNilpotentKernel_iff_isNilpotent_ker`,
  `RingHom.hasNilpotentKernel_zmod_four_to_two`,
  `RingHom.not_hasNilpotentKernel_fst_int`.
- `Polynomial.TruncatedPoly`, `Polynomial.TruncatedPoly.instRing`,
  `Polynomial.TruncatedPoly.mk`, `Polynomial.TruncatedPoly.constIncl`,
  `Polynomial.TruncatedPoly.constIncl_def`, `Polynomial.TruncatedPoly.instAlgebra`,
  `Polynomial.TruncatedPoly.augmentation`, `Polynomial.TruncatedPoly.augmentation_constIncl`,
  `Polynomial.TruncatedPoly.augmentation_comp_constIncl`,
  `Polynomial.TruncatedPoly.hasNilpotentKernel_augmentation`,
  `Polynomial.TruncatedPoly.quotientSpanXPowRingEquiv`,
  `Polynomial.TruncatedPoly.mk_X_ne_zero_int_two`.
-/

public section

namespace CategoryTheory
open Category Limits ZeroObject

universe u

/-! ### Bounded projective chain complexes $\mathcal{P}^{\mathrm{ch}}(R)$ -/

section BoundedProjectiveChainCatSection
open Preadditive

/-- Predicate characterizing bounded chain complexes of finitely generated projective right
$R$-modules (modeled as $R^{\mathrm{op}}$-modules in `ChainComplex (ModuleCat Rᵐᵒᵖ) ℤ`). -/
def IsBoundedProjectiveComplex (R : Type u) [Ring R]
    (P : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ) : Prop :=
  (∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero (P.X i)) ∧
    (∀ i : ℤ, Module.Projective Rᵐᵒᵖ (P.X i)) ∧ (∀ i : ℤ, Module.Finite Rᵐᵒᵖ (P.X i))

/-- Definitional characterization of `IsBoundedProjectiveComplex` via boundedness, degreewise
projectivity, and degreewise finiteness. -/
@[grind =] lemma isBoundedProjectiveComplex_iff (R : Type u) [Ring R]
    (P : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ) :
    IsBoundedProjectiveComplex R P ↔ (∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) → IsZero (P.X i)) ∧
      (∀ i : ℤ, Module.Projective Rᵐᵒᵖ (P.X i)) ∧ (∀ i : ℤ, Module.Finite Rᵐᵒᵖ (P.X i)) := by rfl

/-- The full subcategory $\mathcal{P}^{\mathrm{ch}}(R)$ of bounded chain complexes of finitely
generated projective right $R$-modules inside `ChainComplex (ModuleCat Rᵐᵒᵖ) ℤ`. -/
@[expose] def BoundedProjectiveChainCat (R : Type u) [Ring R] : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsBoundedProjectiveComplex R)

namespace BoundedProjectiveChainCat
variable {R : Type u} [Ring R]
/-- Induced category structure on $\mathcal{P}^{\mathrm{ch}}(R)$. -/
instance instCategory : Category.{u} (BoundedProjectiveChainCat R) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory (IsBoundedProjectiveComplex R)))

/-- Constructs an object of $\mathcal{P}^{\mathrm{ch}}(R)$. -/
@[expose] def mk (C : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ) (hC : IsBoundedProjectiveComplex R C) :
    BoundedProjectiveChainCat R := ⟨C, hC⟩

/-- Underlying chain complex of an object in $\mathcal{P}^{\mathrm{ch}}(R)$. -/
@[expose] def obj (P : BoundedProjectiveChainCat R) : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ :=
  ObjectProperty.FullSubcategory.obj P

/-- Every object of $\mathcal{P}^{\mathrm{ch}}(R)$ has a bounded projective underlying chain
complex. -/
lemma property (P : BoundedProjectiveChainCat R) : IsBoundedProjectiveComplex R P.obj :=
  ObjectProperty.FullSubcategory.property P

/-- Underlying chain-complex morphism of a morphism in $\mathcal{P}^{\mathrm{ch}}(R)$. -/
@[expose] def hom {P Q : BoundedProjectiveChainCat R} (f : P ⟶ Q) : P.obj ⟶ Q.obj :=
  InducedCategory.Hom.hom (C := ObjectProperty.FullSubcategory (IsBoundedProjectiveComplex R)) f

/-- Constructs a morphism in $\mathcal{P}^{\mathrm{ch}}(R)$ from a chain-complex morphism. -/
@[expose] def homMk {P Q : BoundedProjectiveChainCat R} (f : P.obj ⟶ Q.obj) : P ⟶ Q :=
  ObjectProperty.homMk (P := IsBoundedProjectiveComplex R) f

/-- Two morphisms in $\mathcal{P}^{\mathrm{ch}}(R)$ are equal if their underlying chain-complex
morphisms coincide. -/
lemma hom_ext {P Q : BoundedProjectiveChainCat R} {f g : P ⟶ Q} (h : hom f = hom g) : f = g :=
  ObjectProperty.hom_ext (IsBoundedProjectiveComplex R) h

/-- The underlying chain-complex morphism of an identity in $\mathcal{P}^{\mathrm{ch}}(R)$ is the
identity. -/
@[simp, grind =] lemma hom_id (P : BoundedProjectiveChainCat R) : hom (𝟙 P) = 𝟙 P.obj := rfl

/-- The underlying chain-complex morphism of a composite in $\mathcal{P}^{\mathrm{ch}}(R)$ is the
composite of underlying morphisms. -/
@[simp, grind =] lemma hom_comp {P Q M : BoundedProjectiveChainCat R} (f : P ⟶ Q) (g : Q ⟶ M) :
    hom (f ≫ g) = hom f ≫ hom g := rfl

/-- The underlying chain-complex morphism of `homMk f` is `f`. -/
@[simp, grind =] lemma hom_homMk {P Q : BoundedProjectiveChainCat R} (f : P.obj ⟶ Q.obj) :
    hom (homMk f : P ⟶ Q) = f := rfl

variable (R) in
/-- Full-subcategory inclusion $\mathcal{P}^{\mathrm{ch}}(R) \hookrightarrow
\mathrm{Ch}(\mathrm{Mod}\text{-}R)$. -/
@[expose] def inclusion : BoundedProjectiveChainCat R ⥤ ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ where
  obj := obj; map := hom

/-- Degreewise split monomorphism predicate in $\mathcal{P}^{\mathrm{ch}}(R)$. -/
@[expose] def IsDegreewiseSplitMono {P Q : BoundedProjectiveChainCat R} (f : P ⟶ Q) : Prop :=
  ∀ i : ℤ, IsSplitMono ((hom f).f i)

/-- Definitional characterization of `IsDegreewiseSplitMono` as degreewise split monomorphisms on
underlying chain-complex components. -/
@[grind =] lemma isDegreewiseSplitMono_iff {P Q : BoundedProjectiveChainCat R} (f : P ⟶ Q) :
    IsDegreewiseSplitMono f ↔ ∀ i : ℤ, IsSplitMono ((hom f).f i) := Iff.rfl

/-- The zero chain complex is a bounded projective chain complex. -/
lemma isBoundedProjectiveComplex_zero :
    IsBoundedProjectiveComplex R (0 : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ) := by
  have hZi : ∀ i : ℤ, IsZero ((0 : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ).X i) :=
    fun i ↦ (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
  refine ⟨⟨0, 0, fun i _ ↦ hZi i⟩, fun i ↦ (IsProjective.iff_projective _).2 (hZi i).projective,
    fun i ↦ ?_⟩
  have h0 := congrArg ModuleCat.Hom.hom ((hZi i).eq_of_src (𝟙 _) 0)
  have : Subsingleton ((0 : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ).X i) :=
    ⟨fun x y ↦ (by simpa using DFunLike.congr_fun h0 x : x = 0).trans
      (by simpa using DFunLike.congr_fun h0 y : y = 0).symm⟩
  infer_instance

variable (R) in
/-- The zero chain complex inside $\mathcal{P}^{\mathrm{ch}}(R)$. -/
@[expose] noncomputable def zeroObj : BoundedProjectiveChainCat R :=
  mk 0 isBoundedProjectiveComplex_zero

/-- The distinguished object `zeroObj R` is a zero object in $\mathcal{P}^{\mathrm{ch}}(R)$. -/
lemma isZero_zeroObj : IsZero (zeroObj R) :=
  ⟨fun _ ↦ ⟨⟨⟨homMk 0⟩, fun _ ↦ hom_ext ((isZero_zero _).eq_of_src _ _)⟩⟩,
   fun _ ↦ ⟨⟨⟨homMk 0⟩, fun _ ↦ hom_ext ((isZero_zero _).eq_of_tgt _ _)⟩⟩⟩

/-- Canonical zero-object instance on $\mathcal{P}^{\mathrm{ch}}(R)$. -/
noncomputable instance instHasZeroObject : HasZeroObject (BoundedProjectiveChainCat R) :=
  ⟨zeroObj R, isZero_zeroObj⟩

/-- Canonical zero morphisms on $\mathcal{P}^{\mathrm{ch}}(R)$. -/
noncomputable instance instHasZeroMorphisms : HasZeroMorphisms (BoundedProjectiveChainCat R) :=
  HasZeroObject.zeroMorphismsOfZeroObject

/-- The underlying chain-complex morphism of a zero morphism in $\mathcal{P}^{\mathrm{ch}}(R)$ is
zero. -/
@[simp, grind =] lemma hom_zero (P Q : BoundedProjectiveChainCat R) : hom (0 : P ⟶ Q) = 0 := by
  rw [show (0 : P ⟶ Q) = (0 : P ⟶ zeroObj R) ≫ (0 : zeroObj R ⟶ Q) by simp, hom_comp,
    show hom (0 : P ⟶ zeroObj R) = (0 : P.obj ⟶ (zeroObj R).obj) from
      (isZero_zero _).eq_of_tgt _ _, zero_comp]

private lemma splitRetract_of_isPushout {A B M W : ModuleCat.{u} Rᵐᵒᵖ} {f : A ⟶ B} {g : A ⟶ M}
    {inl : B ⟶ W} {inr : M ⟶ W} [IsSplitMono f] (sq : IsPushout f g inl inr) :
    IsSplitMono inr ∧ ∃ sec : W ⟶ B ⊞ M, sec ≫ biprod.desc inl inr = 𝟙 W := by
  refine ⟨⟨⟨{ retraction := sq.desc (retraction f ≫ g) (𝟙 M)
                (by rw [← assoc, IsSplitMono.id, id_comp, comp_id])
              id := sq.inr_desc _ _ _ }⟩⟩, ?_⟩
  let u : B ⟶ B ⊞ M := (𝟙 B - retraction f ≫ f) ≫ biprod.inl + retraction f ≫ g ≫ biprod.inr
  refine ⟨sq.desc u biprod.inr (by
    rw [comp_add, ← assoc, ← assoc, comp_sub, comp_id, ← assoc, IsSplitMono.id, id_comp, sub_self,
      zero_comp, zero_add, id_comp]), sq.hom_ext ?_ ?_⟩
  · rw [← assoc, sq.inl_desc, comp_id, add_comp, assoc, biprod.inl_desc, assoc, assoc,
      biprod.inr_desc, sub_comp, id_comp, assoc, sq.w, sub_add_cancel]
  · rw [← assoc, sq.inr_desc, biprod.inr_desc, comp_id]

/-- The pushout of two bounded projective chain complexes along a degreewise split monomorphism
is bounded projective, and the cobase change is again a degreewise split monomorphism. -/
lemma isBoundedProjectiveComplex_of_isPushout
    {A B M W : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ} {f : A ⟶ B} {g : A ⟶ M}
    {inl : B ⟶ W} {inr : M ⟶ W} (hB : IsBoundedProjectiveComplex R B)
    (hM : IsBoundedProjectiveComplex R M) (hf : ∀ i : ℤ, IsSplitMono (f.f i))
    (sq : IsPushout f g inl inr) :
    IsBoundedProjectiveComplex R W ∧ ∀ i : ℤ, IsSplitMono (inr.f i) := by
  have hsr : ∀ i : ℤ, IsSplitMono (inr.f i) ∧
      ∃ sec : W.X i ⟶ B.X i ⊞ M.X i, sec ≫ biprod.desc (inl.f i) (inr.f i) = 𝟙 (W.X i) :=
    fun i ↦ by
      have : IsSplitMono ((HomologicalComplex.eval (ModuleCat.{u} Rᵐᵒᵖ)
        (ComplexShape.down ℤ) i).map f) := hf i
      exact splitRetract_of_isPushout
        (sq.map (HomologicalComplex.eval (ModuleCat.{u} Rᵐᵒᵖ) (ComplexShape.down ℤ) i))
  rcases hB with ⟨⟨a₁, b₁, hb₁⟩, hp₁, hfin₁⟩; rcases hM with ⟨⟨a₂, b₂, hb₂⟩, hp₂, hfin₂⟩
  refine ⟨⟨⟨min a₁ a₂, max b₁ b₂, fun i hi ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ (hsr i).1⟩
  · obtain ⟨sec, hsec⟩ := (hsr i).2
    have hZ₁ := hb₁ i (hi.imp (fun h ↦ lt_of_lt_of_le h (min_le_left _ _))
      (fun h ↦ lt_of_le_of_lt (le_max_left _ _) h))
    have hZ₂ := hb₂ i (hi.imp (fun h ↦ lt_of_lt_of_le h (min_le_right _ _))
      (fun h ↦ lt_of_le_of_lt (le_max_right _ _) h))
    have hZE : IsZero (B.X i ⊞ M.X i) := (IsZero.iff_id_eq_zero _).2
      (biprod.hom_ext' _ _ (hZ₁.eq_of_src _ _) (hZ₂.eq_of_src _ _))
    exact (IsZero.iff_id_eq_zero _).2 (by rw [← hsec, hZE.eq_of_tgt sec 0, zero_comp])
  · obtain ⟨sec, hsec⟩ := (hsr i).2; have h1 := hp₁ i; have h2 := hp₂ i
    have hPB : Projective (B.X i ⊞ M.X i) := Projective.of_iso
      (ModuleCat.biprodIsoProd (B.X i) (M.X i)).symm
      ((IsProjective.iff_projective (B.X i × M.X i)).1 inferInstance)
    exact (IsProjective.iff_projective (W.X i)).2 ⟨fun u v _ ↦ by
      obtain ⟨w, hw⟩ := Projective.factors (biprod.desc (inl.f i) (inr.f i) ≫ u) v
      exact ⟨sec ≫ w, by rw [assoc, hw, reassoc_of% hsec]⟩⟩
  · obtain ⟨sec, hsec⟩ := (hsr i).2; have h1 := hfin₁ i; have h2 := hfin₂ i
    refine Module.Finite.of_fg_top ?_
    convert (Module.Finite.fg_top.map (inl.f i).hom).sup (Module.Finite.fg_top.map (inr.f i).hom)
    symm; rw [eq_top_iff]; intro w _
    have heq : (sec ≫ biprod.fst ≫ inl.f i) + (sec ≫ biprod.snd ≫ inr.f i) = 𝟙 (W.X i) := by
      rw [← hsec, ← id_comp (biprod.desc _ _), ← biprod.total, add_comp, comp_add, assoc, assoc,
        biprod.inl_desc, biprod.inr_desc]
    rw [← show ((sec ≫ biprod.fst ≫ inl.f i) + (sec ≫ biprod.snd ≫ inr.f i)).hom w = w by
      simpa using DFunLike.congr_fun (congrArg ModuleCat.Hom.hom heq) w]
    exact Submodule.add_mem_sup ⟨(sec ≫ biprod.fst).hom w, trivial, rfl⟩
      ⟨(sec ≫ biprod.snd).hom w, trivial, rfl⟩

/-- Explicit pushout object in $\mathcal{P}^{\mathrm{ch}}(R)$ along a degreewise split
monomorphism. -/
@[expose] noncomputable def pushoutMk {P Q M : BoundedProjectiveChainCat R} (f : P ⟶ Q) (g : P ⟶ M)
    (hf : IsDegreewiseSplitMono f) : BoundedProjectiveChainCat R :=
  mk (pushout (hom f) (hom g))
    (isBoundedProjectiveComplex_of_isPushout Q.property M.property hf
      (IsPushout.of_hasPushout (hom f) (hom g))).1

/-- The canonical pushout inclusions exhibit `pushoutMk f g hf` as the pushout of $f$ and $g$ in
$\mathcal{P}^{\mathrm{ch}}(R)$. -/
lemma isPushout_pushoutMk {P Q M : BoundedProjectiveChainCat R} (f : P ⟶ Q) (g : P ⟶ M)
    (hf : IsDegreewiseSplitMono f) :
    IsPushout f g
      (homMk (P := Q) (Q := pushoutMk f g hf) (pushout.inl (hom f) (hom g)))
      (homMk (P := M) (Q := pushoutMk f g hf) (pushout.inr (hom f) (hom g))) := by
  let sq₀ := IsPushout.of_hasPushout (hom f) (hom g)
  exact { w := hom_ext pushout.condition, isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ homMk (P := pushoutMk f g hf) (Q := s.pt)
      (sq₀.desc (hom s.inl) (hom s.inr) (congrArg hom s.condition)))
    (fun _ ↦ hom_ext (sq₀.inl_desc _ _ _)) (fun _ ↦ hom_ext (sq₀.inr_desc _ _ _))
    (fun _ _ h₁ h₂ ↦ hom_ext (sq₀.hom_ext
      ((congrArg hom h₁).trans (sq₀.inl_desc _ _ _).symm)
      ((congrArg hom h₂).trans (sq₀.inr_desc _ _ _).symm)))⟩ }

/-- Every pushout square in $\mathcal{P}^{\mathrm{ch}}(R)$ along a degreewise split monomorphism
remains a pushout square in the ambient category of chain complexes. -/
lemma isPushout_ambient {P Q M W : BoundedProjectiveChainCat R}
    {f : P ⟶ Q} {g : P ⟶ M} {inl : Q ⟶ W} {inr : M ⟶ W} (hf : IsDegreewiseSplitMono f)
    (sq : IsPushout f g inl inr) : IsPushout (hom f) (hom g) (hom inl) (hom inr) := by
  let sq₀ := isPushout_pushoutMk f g hf
  exact (IsPushout.of_hasPushout (hom f) (hom g)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((inclusion R).mapIso (sq₀.isoIsPushout Q M sq)) (by simp) (by simp)
    (by exact congrArg hom (sq₀.inl_isoIsPushout_hom Q M sq))
    (by exact congrArg hom (sq₀.inr_isoIsPushout_hom Q M sq))

private lemma quasiIso_biprod_map {B₁ M₁ B₂ M₂ : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ}
    (b : B₁ ⟶ B₂) (x : M₁ ⟶ M₂) [QuasiIso b] [QuasiIso x] : QuasiIso (biprod.map b x) := by
  rw [quasiIso_iff]; intro i; rw [quasiIsoAt_iff_isIso_homologyMap]
  have hb : IsIso (HomologicalComplex.homologyMap b i) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]; infer_instance
  have hx : IsIso (HomologicalComplex.homologyMap x i) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]; infer_instance
  refine ⟨⟨HomologicalComplex.homologyMap (biprod.fst : B₂ ⊞ M₂ ⟶ B₂) i ≫
      inv (HomologicalComplex.homologyMap b i) ≫
        HomologicalComplex.homologyMap (biprod.inl : B₁ ⟶ B₁ ⊞ M₁) i +
    HomologicalComplex.homologyMap (biprod.snd : B₂ ⊞ M₂ ⟶ M₂) i ≫
      inv (HomologicalComplex.homologyMap x i) ≫
        HomologicalComplex.homologyMap (biprod.inr : M₁ ⟶ B₁ ⊞ M₁) i, ?_, ?_⟩⟩
  · rw [comp_add, ← HomologicalComplex.homologyMap_comp_assoc, biprod.map_fst,
      HomologicalComplex.homologyMap_comp_assoc, IsIso.hom_inv_id_assoc,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp_assoc,
      biprod.map_snd, HomologicalComplex.homologyMap_comp_assoc, IsIso.hom_inv_id_assoc,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_add,
      biprod.total, HomologicalComplex.homologyMap_id]
  · have hterm : ∀ {X₁ X₂ : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ} (u : X₁ ⟶ X₂)
        (p : B₂ ⊞ M₂ ⟶ X₂) (ι₁ : X₁ ⟶ B₁ ⊞ M₁) (ι₂ : X₂ ⟶ B₂ ⊞ M₂)
        [IsIso (HomologicalComplex.homologyMap u i)], ι₁ ≫ biprod.map b x = u ≫ ι₂ →
        (HomologicalComplex.homologyMap p i ≫ inv (HomologicalComplex.homologyMap u i) ≫
          HomologicalComplex.homologyMap ι₁ i) ≫ HomologicalComplex.homologyMap (biprod.map b x) i =
          HomologicalComplex.homologyMap (p ≫ ι₂) i := fun u p ι₁ ι₂ _ hu ↦ by
      rw [assoc, assoc, ← HomologicalComplex.homologyMap_comp, hu,
        HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id_assoc,
        ← HomologicalComplex.homologyMap_comp]
    rw [add_comp, hterm b biprod.fst biprod.inl biprod.inl (biprod.inl_map b x),
      hterm x biprod.snd biprod.inr biprod.inr (biprod.inr_map b x),
      ← HomologicalComplex.homologyMap_add, biprod.total, HomologicalComplex.homologyMap_id]

/-- Gluing lemma for quasi-isomorphisms of chain complexes: in a commutative cube whose front and
back faces are pushouts along degreewise split monomorphisms, if the three span morphisms are
quasi-isomorphisms then the induced pushout morphism is a quasi-isomorphism. -/
lemma quasiIso_of_cube {A B M W A' B' M' W' : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ}
    {f : A ⟶ B} {g : A ⟶ M} {inl : B ⟶ W} {inr : M ⟶ W}
    {f' : A' ⟶ B'} {g' : A' ⟶ M'} {inl' : B' ⟶ W'} {inr' : M' ⟶ W'}
    (hf : ∀ i : ℤ, IsSplitMono (f.f i)) (hf' : ∀ i : ℤ, IsSplitMono (f'.f i))
    (sq : IsPushout f g inl inr) (sq' : IsPushout f' g' inl' inr')
    (a : A ⟶ A') (b : B ⟶ B') (x : M ⟶ M') (y : W ⟶ W')
    (h₁ : f ≫ b = a ≫ f') (h₂ : g ≫ x = a ≫ g')
    (h₃ : inl ≫ y = b ≫ inl') (h₄ : inr ≫ y = x ≫ inr')
    [ha : QuasiIso a] [QuasiIso b] [QuasiIso x] : QuasiIso y := by
  have mkSE : ∀ {A₀ B₀ M₀ W₀ : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ}
      {f₀ : A₀ ⟶ B₀} {g₀ : A₀ ⟶ M₀} {inl₀ : B₀ ⟶ W₀} {inr₀ : M₀ ⟶ W₀},
      (∀ i : ℤ, IsSplitMono (f₀.f i)) → (sq₀ : IsPushout f₀ g₀ inl₀ inr₀) →
      sq₀.shortComplex.ShortExact := fun {A₀ B₀ M₀ W₀ f₀ g₀ inl₀ inr₀} hf₀ sq₀ ↦
    { exact := sq₀.exact_shortComplex
      mono_f := @mono_of_mono_fac _ _ _ _ _ _ _ _
        (HomologicalComplex.mono_of_mono_f f₀ fun i ↦ by have := hf₀ i; infer_instance)
        (biprod.lift_fst f₀ (-g₀))
      epi_g := sq₀.epi_shortComplex_g }
  let φ : sq.shortComplex ⟶ sq'.shortComplex :=
    { τ₁ := a, τ₂ := biprod.map b x, τ₃ := y
      comm₁₂ := by dsimp only [CommSq.shortComplex]; apply biprod.hom_ext <;> simp [h₁, h₂]
      comm₂₃ := by
        dsimp only [CommSq.shortComplex]; exact biprod.hom_ext' _ _ (by simp [h₃]) (by simp [h₄]) }
  have hq₂ : QuasiIso φ.τ₂ := quasiIso_biprod_map b x
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ (mkSE hf sq) (mkSE hf' sq') ha hq₂

/-- Category-with-cofibrations structure on $\mathcal{P}^{\mathrm{ch}}(R)$ with degreewise split
monomorphisms as cofibrations. -/
noncomputable instance instCategoryWithCofibrations :
    CategoryWithCofibrations (BoundedProjectiveChainCat R) where
  zero := ⟨zeroObj R, isZero_zeroObj⟩
  cofibrations _ _ f := IsDegreewiseSplitMono f
  isMultiplicative_cofibrations :=
    { id_mem := fun _ i ↦ by rw [hom_id, HomologicalComplex.id_f]; infer_instance
      comp_mem := fun _ _ hf hg i ↦ by
        have h1 := hf i; have h2 := hg i; rw [hom_comp, HomologicalComplex.comp_f]; infer_instance }
  isomorphisms_le_cofibrations _ _ f (_ : IsIso f) i := by
    have h1 : IsIso (hom f) := inferInstanceAs (IsIso ((inclusion R).map f))
    have h2 : IsIso ((hom f).f i) := inferInstanceAs
      (IsIso ((HomologicalComplex.eval (ModuleCat.{u} Rᵐᵒᵖ) (ComplexShape.down ℤ) i).map (hom f)))
    infer_instance
  cofibration_of_isZero {Z _} hZ _ i := by
    have hid := congrArg hom (hZ.eq_of_src (𝟙 Z) 0); rw [hom_id, hom_zero] at hid
    exact ⟨⟨{ retraction := 0
              id := ((IsZero.iff_id_eq_zero _).2 (congrArg (fun φ ↦ φ.f i) hid)).eq_of_src _ _ }⟩⟩
  hasPushout_of_cofibration f g hf := (isPushout_pushoutMk f g hf).hasPushout
  isStableUnderCobaseChange_cofibrations := ⟨fun {A A' B _ f _ _ _} sq hf ↦
    (isBoundedProjectiveComplex_of_isPushout A'.property B.property hf
      (isPushout_ambient hf sq.flip)).2⟩

/-- A morphism in $\mathcal{P}^{\mathrm{ch}}(R)$ is a cofibration if and only if it is a degreewise
split monomorphism. -/
@[simp] lemma cofibration_iff_isDegreewiseSplitMono {P Q : BoundedProjectiveChainCat R}
    (f : P ⟶ Q) : CategoryWithCofibrations.cofibrations f ↔ IsDegreewiseSplitMono f := by rfl

/-- Waldhausen category structure on $\mathcal{P}^{\mathrm{ch}}(R)$ with degreewise split
monomorphisms as cofibrations and quasi-isomorphisms as weak equivalences. -/
noncomputable instance instWaldhausenCategory :
    WaldhausenCategory (BoundedProjectiveChainCat R) where
  weakEquivalences _ _ f := QuasiIso (hom f)
  isMultiplicative_weakEquivalences :=
    { id_mem := fun _ ↦ by rw [hom_id]; infer_instance
      comp_mem := fun _ _ hf hg ↦ by rw [hom_comp]; infer_instance }
  isomorphisms_le_weakEquivalences _ _ f (_ : IsIso f) := by
    have : IsIso (hom f) := inferInstanceAs (IsIso ((inclusion R).map f)); infer_instance
  gluing sq sq' hi hi' a b c y h₁ h₂ h₃ h₄ ha hb hc := by
    rw [cofibration_iff_isDegreewiseSplitMono] at hi hi'
    exact quasiIso_of_cube hi hi' (isPushout_ambient hi sq) (isPushout_ambient hi' sq')
      (hom a) (hom b) (hom c) (hom y) (congrArg hom h₁) (congrArg hom h₂)
      (congrArg hom h₃) (congrArg hom h₄)

/-- A morphism in $\mathcal{P}^{\mathrm{ch}}(R)$ is a weak equivalence if and only if its
underlying chain-complex morphism is a quasi-isomorphism. -/
@[simp] lemma weakEquivalence_iff_quasiIso {P Q : BoundedProjectiveChainCat R} (f : P ⟶ Q) :
    WaldhausenCategory.weakEquivalences f ↔ QuasiIso (hom f) := by rfl

/-- In $\mathcal{P}^{\mathrm{ch}}(R)$, the sequence $P \xrightarrow{\mathrm{id}} P \to 0$ is a
cofiber sequence for every object $P$. -/
theorem isCofiberSequence_id_zero (P : BoundedProjectiveChainCat R) :
    WaldhausenCategory.IsCofiberSequence (𝟙 P) ((isZero_zero _).from_ P) :=
  ⟨CategoryWithCofibrations.cofibration_id P,
    IsPushout.of_horiz_isIso ⟨by rw [id_comp]; exact (isZero_zero _).eq_of_tgt _ _⟩⟩

/-- In $\mathcal{P}^{\mathrm{ch}}(R)$, if $P$ is not a zero object then
$P \xrightarrow{0} P \to 0$ is not a cofiber sequence. -/
theorem not_isCofiberSequence_zero_of_not_isZero {P : BoundedProjectiveChainCat R}
    (hP : ¬ IsZero P) :
    ¬ WaldhausenCategory.IsCofiberSequence (0 : P ⟶ P) ((isZero_zero _).from_ P) := by
  intro h
  have hsplit : IsDegreewiseSplitMono (0 : P ⟶ P) :=
    (cofibration_iff_isDegreewiseSplitMono _).1 h.1
  apply hP
  have hid : hom (𝟙 P) = hom (0 : P ⟶ P) := by
    ext i
    rcases hsplit i with ⟨⟨r, hr⟩⟩
    rw [hom_zero, HomologicalComplex.zero_f_apply, zero_comp] at hr
    rw [hom_id, HomologicalComplex.id_f, hom_zero, HomologicalComplex.zero_f_apply, ← hr]
  exact (IsZero.iff_id_eq_zero P).2 (hom_ext hid)
end BoundedProjectiveChainCat

/-- Two-term bounded projective chain complex $\mathbb{Z} \xrightarrow{\mathrm{id}} \mathbb{Z}$
concentrated in degrees $1$ and $0$. -/
noncomputable def twoTermIntComplex : ChainComplex (ModuleCat.{0} ℤᵐᵒᵖ) ℤ where
  X i := if i = 1 ∨ i = 0 then ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ
    else (0 : ChainComplex (ModuleCat.{0} ℤᵐᵒᵖ) ℤ).X 0
  d i j := if hi : i = 1 then if hj : j = 0 then
      eqToHom (by simp [hi]) ≫ 𝟙 (ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ) ≫ eqToHom (by simp [hj])
    else 0 else 0
  shape i j hij := by
    have hne : j + 1 ≠ i := hij
    by_cases hi : i = 1
    · by_cases hj : j = 0 <;> [omega; simp [hi, hj]]
    · simp [hi]
  d_comp_d' i j k hij hjk := by
    have h1 : j + 1 = i := hij; have h2 : k + 1 = j := hjk
    by_cases hi : i = 1
    · have hj1 : j ≠ 1 := by omega
      simp [hi, hj1]
    · simp [hi]

/-- The two-term complex `twoTermIntComplex` is a bounded projective chain complex over
$\mathbb{Z}$. -/
lemma isBoundedProjectiveComplex_twoTermIntComplex :
    IsBoundedProjectiveComplex ℤ twoTermIntComplex := by
  let M : ModuleCat.{0} ℤᵐᵒᵖ := ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ
  let Z : ModuleCat.{0} ℤᵐᵒᵖ := (0 : ChainComplex (ModuleCat.{0} ℤᵐᵒᵖ) ℤ).X 0
  have hP0 := (BoundedProjectiveChainCat.isBoundedProjectiveComplex_zero (R := ℤ)).2
  have hX : ∀ i : ℤ, twoTermIntComplex.X i = M ∨ twoTermIntComplex.X i = Z := fun i ↦ by
    by_cases hi : i = 1 ∨ i = 0
    · exact Or.inl (ite_eq_left_iff.2 fun h ↦ (h hi).elim)
    · exact Or.inr (ite_eq_right_iff.2 fun h ↦ (hi h).elim)
  refine ⟨⟨0, 1, fun i hi ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [show twoTermIntComplex.X i = Z from ite_eq_right_iff.2 fun h ↦ by omega]
    exact (HomologicalComplex.eval _ _ 0).map_isZero (isZero_zero _)
  · rcases hX i with h | h
    · rw [h]; infer_instance
    · rw [h]; exact hP0.1 0
  · rcases hX i with h | h
    · rw [h]; infer_instance
    · rw [h]; exact hP0.2 0

private lemma id_ne_zero_intMod :
    (𝟙 (ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ) : ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ ⟶ _) ≠ 0 := fun h ↦
  absurd (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ℤᵐᵒᵖ)) (by decide)

/-- The differential $d_{1,0}$ of `twoTermIntComplex` is nonzero. -/
lemma d_twoTermIntComplex_ne_zero : twoTermIntComplex.d 1 0 ≠ 0 := fun hd ↦ by
  dsimp [twoTermIntComplex] at hd; exact id_ne_zero_intMod hd

private noncomputable def twoTermIntObj : BoundedProjectiveChainCat ℤ :=
  BoundedProjectiveChainCat.mk twoTermIntComplex isBoundedProjectiveComplex_twoTermIntComplex

private lemma not_isZero_twoTermIntObj : ¬ IsZero twoTermIntObj := fun hZP ↦ by
  have h10 := congrArg BoundedProjectiveChainCat.hom (hZP.eq_of_src (𝟙 twoTermIntObj) 0)
  rw [BoundedProjectiveChainCat.hom_id, BoundedProjectiveChainCat.hom_zero] at h10
  exact id_ne_zero_intMod (congrArg (fun φ : twoTermIntComplex ⟶ twoTermIntComplex ↦ φ.f 0) h10)

private lemma not_isDegreewiseSplitMono_zero_twoTermIntObj :
    ¬ BoundedProjectiveChainCat.IsDegreewiseSplitMono (0 : twoTermIntObj ⟶ twoTermIntObj) :=
  fun hf ↦ by
    rcases hf 0 with ⟨⟨_, hr⟩⟩
    rw [BoundedProjectiveChainCat.hom_zero, HomologicalComplex.zero_f_apply, zero_comp] at hr
    exact id_ne_zero_intMod hr.symm

namespace BoundedProjectiveChainCat

/-- The Waldhausen category $\mathcal{P}^{\mathrm{ch}}(\mathbb{Z})$ is nontrivial, witnessed by
`zeroObj ℤ` and `twoTermIntComplex`. -/
scoped instance instNontrivialInt : Nontrivial (BoundedProjectiveChainCat ℤ) :=
  ⟨⟨zeroObj ℤ, twoTermIntObj, fun h ↦
    not_isZero_twoTermIntObj (isZero_zeroObj.of_iso (eqToIso h.symm))⟩⟩

end BoundedProjectiveChainCat

/-- Positive `[Nontrivial]` witness for `BoundedProjectiveChainCat` and
`BoundedProjectiveChainCat.IsDegreewiseSplitMono` over $\mathbb{Z}$ via `twoTermIntComplex`. -/
theorem exists_nontrivial_isDegreewiseSplitMono :
    Nontrivial (BoundedProjectiveChainCat ℤ) ∧
      ∃ (P : BoundedProjectiveChainCat ℤ), ¬ IsZero P ∧ (∃ i j : ℤ, P.obj.d i j ≠ 0) ∧
        ∃ (f : P ⟶ P), f ≠ 𝟙 P ∧ BoundedProjectiveChainCat.IsDegreewiseSplitMono f := by
  let f : twoTermIntObj ⟶ twoTermIntObj := BoundedProjectiveChainCat.homMk (-𝟙 twoTermIntComplex)
  have hfne : f ≠ 𝟙 twoTermIntObj := fun hf ↦ by
    have h0 : (-𝟙 (ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ) : ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ ⟶ _) =
        𝟙 (ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ) :=
      congrArg (fun φ : twoTermIntComplex ⟶ twoTermIntComplex ↦ φ.f 0)
        (congrArg BoundedProjectiveChainCat.hom hf)
    exact absurd (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h0) (1 : ℤᵐᵒᵖ)) (by decide)
  exact ⟨BoundedProjectiveChainCat.instNontrivialInt, twoTermIntObj, not_isZero_twoTermIntObj,
    ⟨1, 0, d_twoTermIntComplex_ne_zero⟩, f, hfne, fun i ↦ ⟨⟨{
      retraction := -(𝟙 (twoTermIntObj.obj.X i))
      id := by
        rw [show (BoundedProjectiveChainCat.hom f).f i = -(𝟙 (twoTermIntObj.obj.X i)) from rfl]
        simp }⟩⟩⟩

/-- Negative `[Nontrivial]` witness for `BoundedProjectiveChainCat.IsDegreewiseSplitMono`. -/
theorem exists_nontrivial_not_isDegreewiseSplitMono :
    Nontrivial (BoundedProjectiveChainCat ℤ) ∧
      ∃ (P : BoundedProjectiveChainCat ℤ), (∃ i j : ℤ, P.obj.d i j ≠ 0) ∧
        ∃ (f : P ⟶ P), ¬ BoundedProjectiveChainCat.IsDegreewiseSplitMono f :=
  ⟨BoundedProjectiveChainCat.instNontrivialInt, twoTermIntObj, ⟨1, 0, d_twoTermIntComplex_ne_zero⟩,
    0, not_isDegreewiseSplitMono_zero_twoTermIntObj⟩

/-- Positive and negative `[Nontrivial]` witnesses for `WaldhausenCategory.IsCofiberSequence` in
$\mathcal{P}^{\mathrm{ch}}(\mathbb{Z})$. -/
theorem exists_nontrivial_isCofiberSequence_and_not :
    ∃ (P : BoundedProjectiveChainCat ℤ), ¬ IsZero P ∧
      WaldhausenCategory.IsCofiberSequence (𝟙 P) ((isZero_zero _).from_ P) ∧
      ¬ WaldhausenCategory.IsCofiberSequence (0 : P ⟶ P) ((isZero_zero _).from_ P) :=
  ⟨twoTermIntObj, not_isZero_twoTermIntObj,
    BoundedProjectiveChainCat.isCofiberSequence_id_zero twoTermIntObj,
    BoundedProjectiveChainCat.not_isCofiberSequence_zero_of_not_isZero not_isZero_twoTermIntObj⟩

/-- Non-tautology witness for `IsBoundedProjectiveComplex` via the unbounded zero-differential
complex with $\mathbb{Z}$ in every degree. -/
theorem exists_not_isBoundedProjectiveComplex :
    ∃ (C : ChainComplex (ModuleCat.{0} ℤᵐᵒᵖ) ℤ), ¬ IsBoundedProjectiveComplex ℤ C := by
  let M : ModuleCat.{0} ℤᵐᵒᵖ := ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ
  let C : ChainComplex (ModuleCat.{0} ℤᵐᵒᵖ) ℤ :=
    { X := fun _ ↦ M, d := fun _ _ ↦ 0, shape := fun _ _ _ ↦ rfl,
      d_comp_d' := fun _ _ _ _ _ ↦ by simp }
  exact ⟨C, fun ⟨⟨a, b, hb⟩, _, _⟩ ↦
    id_ne_zero_intMod ((hb (max a b + 1) (Or.inr (by omega))).eq_of_src (𝟙 M) 0)⟩

/-- Positive and negative `[Nontrivial]` witnesses for `WaldhausenCategory.IsLatchingCofibration`
inside $E(\mathcal{P}^{\mathrm{ch}}(\mathbb{Z}))$. -/
theorem exists_nontrivial_isLatchingCofibration_and_not :
    Nontrivial (WaldhausenCategory.ExtensionObj (BoundedProjectiveChainCat ℤ)) ∧
      ∃ (X : WaldhausenCategory.ExtensionObj (BoundedProjectiveChainCat ℤ)) (f g : X ⟶ X),
        WaldhausenCategory.IsLatchingCofibration f ∧
          ¬ WaldhausenCategory.IsLatchingCofibration g := by
  let X : WaldhausenCategory.ExtensionObj (BoundedProjectiveChainCat ℤ) :=
    ⟨twoTermIntObj, twoTermIntObj, 0, 𝟙 twoTermIntObj, (isZero_zero _).from_ twoTermIntObj,
      BoundedProjectiveChainCat.isCofiberSequence_id_zero twoTermIntObj⟩
  have hnt : Nontrivial (WaldhausenCategory.ExtensionObj (BoundedProjectiveChainCat ℤ)) :=
    ⟨⟨WaldhausenCategory.ExtensionObj.zeroObj (BoundedProjectiveChainCat ℤ), X, fun h ↦
      not_isZero_twoTermIntObj ((isZero_zero _).of_iso
        (eqToIso (congrArg WaldhausenCategory.ExtensionObj.sub h.symm)))⟩⟩
  exact ⟨hnt, X, 𝟙 X, ⟨0, 0, 0, by simp, by simp⟩,
    (WaldhausenCategory.cofibration_extensionObj_iff (𝟙 X)).1
      (CategoryWithCofibrations.cofibration_id X),
    fun hg ↦ not_isDegreewiseSplitMono_zero_twoTermIntObj
      ((BoundedProjectiveChainCat.cofibration_iff_isDegreewiseSplitMono _).1 hg.1)⟩
end BoundedProjectiveChainCatSection
end CategoryTheory

/-! ### Nilpotent-kernel ring homomorphisms -/

namespace RingHom
/-- Nilpotency of the two-sided kernel ideal $\ker(f) \subset R$ of $f : R \to S$: there exists
$k \ge 1$ such that every product of $k$ elements of $\ker(f)$ vanishes. -/
def HasNilpotentKernel {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ x : Fin k → R, (∀ i : Fin k, x i ∈ TwoSidedIdeal.ker f) →
    (List.ofFn x).prod = 0

/-- Definitional characterization of `RingHom.HasNilpotentKernel` via vanishing of $k$-fold
products in `TwoSidedIdeal.ker f`. -/
@[grind =] lemma hasNilpotentKernel_iff {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    HasNilpotentKernel f ↔ ∃ k : ℕ, 1 ≤ k ∧
      ∀ x : Fin k → R, (∀ i : Fin k, x i ∈ TwoSidedIdeal.ker f) → (List.ofFn x).prod = 0 := by rfl

private lemma list_ofFn_prod_mem_pow {R : Type*} [CommRing R] (I : Ideal R) :
    ∀ {k : ℕ} (x : Fin k → R), (∀ i : Fin k, x i ∈ I) → (List.ofFn x).prod ∈ I ^ k
  | 0, _, _ => by simp [Ideal.one_eq_top]
  | _ + 1, x, hx => by
      rw [List.ofFn_succ, List.prod_cons, pow_succ']
      exact Submodule.mul_mem_mul (hx 0)
        (list_ofFn_prod_mem_pow I (fun i ↦ x i.succ) (fun i ↦ hx i.succ))

/-- Over commutative rings, `RingHom.HasNilpotentKernel` agrees with `IsNilpotent` on
`RingHom.ker`. -/
theorem hasNilpotentKernel_iff_isNilpotent_ker {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : HasNilpotentKernel f ↔ IsNilpotent (RingHom.ker f) := by
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨k, ((Submodule.eq_bot_iff _).2 fun z hz ↦ ?_).trans Submodule.zero_eq_bot.symm⟩
    suffices h : ∀ (m : ℕ) (x : Fin m → R), (∀ j, x j ∈ RingHom.ker f) → k + m = k →
        z * (List.ofFn x).prod = 0 by
      simpa using h 0 Fin.elim0 (fun j ↦ Fin.elim0 j) (Nat.add_zero k)
    exact Submodule.pow_induction_on_left' (RingHom.ker f)
      (C := fun n y _ ↦ ∀ (m : ℕ) (x : Fin m → R), (∀ j, x j ∈ RingHom.ker f) →
        n + m = k → y * (List.ofFn x).prod = 0)
      (fun _ _ x hx hm ↦ by
        rw [Nat.zero_add] at hm; subst hm
        rw [hk x fun j ↦ (TwoSidedIdeal.mem_ker f).2 (RingHom.mem_ker.1 (hx j)), mul_zero])
      (fun _ _ _ _ _ ha hb m x hx hm ↦ by rw [add_mul, ha m x hx hm, hb m x hx hm, add_zero])
      (fun c hc _ y _ ih m x hx hm ↦ by
        have heq : (c * y) * (List.ofFn x).prod = y * (List.ofFn (Fin.cons c x)).prod := by
          rw [List.ofFn_succ, List.prod_cons]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
        rw [heq]; exact ih (m + 1) (Fin.cons c x) (Fin.cases hc hx) (by omega)) hz
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), fun x hx ↦ ?_⟩
    have hmem := list_ofFn_prod_mem_pow (RingHom.ker f) x
      (fun i ↦ RingHom.mem_ker.2 ((TwoSidedIdeal.mem_ker f).1 (hx i)))
    rwa [pow_succ, hk, zero_mul, Submodule.zero_eq_bot, Submodule.mem_bot] at hmem

/-- Positive `[Nontrivial]` witness for `RingHom.HasNilpotentKernel` on
$\mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$. -/
theorem hasNilpotentKernel_zmod_four_to_two :
    HasNilpotentKernel (ZMod.castHom (n := 4) ⟨2, rfl⟩ (ZMod 2)) := by
  have hfin : ∀ a b : ZMod 4, ZMod.castHom (n := 4) ⟨2, rfl⟩ (ZMod 2) a = 0 →
      ZMod.castHom (n := 4) ⟨2, rfl⟩ (ZMod 2) b = 0 → a * b = 0 := by decide
  refine ⟨2, by decide, fun x hx ↦ ?_⟩
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one]
  exact hfin (x 0) (x 1) ((TwoSidedIdeal.mem_ker _).1 (hx 0)) ((TwoSidedIdeal.mem_ker _).1 (hx 1))

/-- Negative `[Nontrivial]` witness for `RingHom.HasNilpotentKernel` on
$\mathbb{Z} \times \mathbb{Z} \to \mathbb{Z}$. -/
theorem not_hasNilpotentKernel_fst_int : ¬ HasNilpotentKernel (RingHom.fst ℤ ℤ) := by
  rintro ⟨k, hk1, hk⟩
  have h2 : ∀ n : ℕ, (List.ofFn fun _ : Fin (n + 1) ↦ ((0 : ℤ), (1 : ℤ))).prod.2 = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ _ ih => rw [List.ofFn_succ, List.prod_cons, Prod.snd_mul, ih, one_mul]
  rcases k with _ | n
  · omega
  · exact one_ne_zero ((h2 n).symm.trans (congrArg Prod.snd (hk (fun _ ↦ (0, 1))
      (fun _ ↦ (TwoSidedIdeal.mem_ker _).2 rfl))))
end RingHom

/-! ### Truncated polynomial rings $R[X]/(X^m)$ -/

namespace Polynomial
/-- Truncated polynomial ring $R[X]/(X^m)$ over an associative unital ring $R$, constructed as the
quotient of `Polynomial R` by the two-sided ideal generated by $X^m$. -/
@[expose] noncomputable def TruncatedPoly (R : Type*) [Ring R] (m : ℕ) : Type _ :=
  (TwoSidedIdeal.span {(X : Polynomial R) ^ m}).ringCon.Quotient

namespace TruncatedPoly
/-- Associative unital ring structure on $R[X]/(X^m)$. -/
noncomputable instance instRing (R : Type*) [Ring R] (m : ℕ) : Ring (TruncatedPoly R m) :=
  inferInstanceAs (Ring (TwoSidedIdeal.span {(X : Polynomial R) ^ m}).ringCon.Quotient)

/-- Canonical quotient ring homomorphism $R[X] \to R[X]/(X^m)$. -/
noncomputable def mk (R : Type*) [Ring R] (m : ℕ) : Polynomial R →+* TruncatedPoly R m :=
  (TwoSidedIdeal.span {(X : Polynomial R) ^ m}).ringCon.mk'

/-- The canonical quotient ring homomorphism $R[X] \to R[X]/(X^m)$ is surjective. -/
lemma surjective_mk (R : Type*) [Ring R] (m : ℕ) : Function.Surjective (mk R m) :=
  Quotient.mk''_surjective

/-- Constant-polynomial inclusion $\iota : R \hookrightarrow R[X]/(X^m)$. -/
noncomputable def constIncl (R : Type*) [Ring R] (m : ℕ) : R →+* TruncatedPoly R m :=
  (mk R m).comp C

/-- Definitional formula for the constant-polynomial inclusion `constIncl R m`. -/
lemma constIncl_def (R : Type*) [Ring R] (m : ℕ) : constIncl R m = (mk R m).comp C := by rfl

/-- Canonical $k$-algebra structure on $R[X]/(X^m)$ over a commutative base ring $k$. -/
noncomputable instance instAlgebra (k R : Type*) [CommRing k] [Ring R] [Algebra k R] (m : ℕ) :
    Algebra k (TruncatedPoly R m) :=
  RingHom.toAlgebra' ((constIncl R m).comp (algebraMap k R)) fun c x ↦ by
    obtain ⟨p, rfl⟩ := surjective_mk R m x
    simp only [RingHom.comp_apply, constIncl]
    rw [← map_mul, ← map_mul]; congr 1; ext n
    simp only [coeff_C_mul, coeff_mul_C, Algebra.commutes]

/-- The image of $X^m$ in $R[X]/(X^m)$ is zero. -/
lemma mk_X_pow (R : Type*) [Ring R] (m : ℕ) : mk R m (X ^ m) = 0 := by
  change (TwoSidedIdeal.span {(X : Polynomial R) ^ m}).ringCon.mk' _ = 0
  exact (TwoSidedIdeal.mem_ker _).1 <| by
    rw [TwoSidedIdeal.ker_ringCon_mk']; exact TwoSidedIdeal.subset_span (Set.mem_singleton _)

/-- The $m$-th power of the image of $X$ in $R[X]/(X^m)$ is zero. -/
@[simp] lemma mk_X_pow_eq_zero (R : Type*) [Ring R] (m : ℕ) : mk R m X ^ m = 0 := by
  rw [← map_pow, mk_X_pow]

private noncomputable def liftOfXPow {R S : Type*} [Ring R] [Ring S] (m : ℕ)
    (f : Polynomial R →+* S) (hf : f (X ^ m) = 0) : TruncatedPoly R m →+* S :=
  RingCon.lift _ f fun x y hxy ↦ sub_eq_zero.1 <| by
    have hle : TwoSidedIdeal.span {(X : Polynomial R) ^ m} ≤ TwoSidedIdeal.ker f := by
      rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      exact hf
    rw [← map_sub]
    exact (TwoSidedIdeal.mem_ker _).1 (hle (((TwoSidedIdeal.span _).rel_iff x y).1 hxy))

/-- Augmentation homomorphism $\varepsilon : R[X]/(X^m) \to R$ ($X \mapsto 0$) for $m \ge 1$. -/
noncomputable def augmentation (R : Type*) [Ring R] (m : ℕ) (hm : 1 ≤ m) :
    TruncatedPoly R m →+* R :=
  liftOfXPow m constantCoeff <| by
    rcases m with _ | n
    · omega
    · rw [map_pow, pow_succ, (constantCoeff_apply _).trans coeff_X_zero, mul_zero]

/-- The augmentation $\varepsilon : R[X]/(X^m) \to R$ sends the class of a polynomial to its
constant term. -/
@[simp] lemma augmentation_mk {R : Type*} [Ring R] {m : ℕ} (hm : 1 ≤ m) (p : Polynomial R) :
    augmentation R m hm (mk R m p) = constantCoeff p := by rfl

/-- Pointwise section identity $\varepsilon(\iota(r)) = r$ for the augmentation and constant
inclusion on $R[X]/(X^m)$. -/
@[simp] theorem augmentation_constIncl (R : Type*) [Ring R] (m : ℕ) (hm : 1 ≤ m) (r : R) :
    augmentation R m hm (constIncl R m r) = r := by
  simp [constIncl_def]

/-- The constant inclusion $\iota$ is a right inverse to the augmentation $\varepsilon$. -/
@[simp] theorem augmentation_comp_constIncl (R : Type*) [Ring R] (m : ℕ) (hm : 1 ≤ m) :
    (augmentation R m hm).comp (constIncl R m) = RingHom.id R := by ext r; simp

/-- The augmentation $\varepsilon : R[X]/(X^m) \to R$ is surjective for every $m \ge 1$. -/
theorem surjective_augmentation (R : Type*) [Ring R] (m : ℕ) (hm : 1 ≤ m) :
    Function.Surjective (augmentation R m hm) :=
  fun r ↦ ⟨constIncl R m r, augmentation_constIncl R m hm r⟩

private lemma prod_ofFn_X_mul_eq {R : Type*} [Ring R] : ∀ {k : ℕ} (q : Fin k → Polynomial R),
    (List.ofFn fun i ↦ X * q i).prod = X ^ k * (List.ofFn q).prod
  | 0, _ => by simp
  | _ + 1, q => by
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
        prod_ofFn_X_mul_eq (fun i ↦ q i.succ), ← mul_assoc, mul_assoc X (q 0),
        ← X_pow_mul, ← mul_assoc, ← pow_succ', mul_assoc]

/-- The kernel $(X)/(X^m) \subset R[X]/(X^m)$ of $\varepsilon$ is nilpotent of exponent $m$. -/
theorem hasNilpotentKernel_augmentation (R : Type*) [Ring R] (m : ℕ) (hm : 1 ≤ m) :
    (augmentation R m hm).HasNilpotentKernel := by
  refine ⟨m, hm, fun x hx ↦ ?_⟩
  choose p hp using fun i : Fin m ↦ surjective_mk R m (x i)
  have hxeq : x = (mk R m) ∘ fun i ↦ X * (p i).divX := funext fun i ↦ (hp i).symm.trans
    (congrArg (mk R m) <| by
      have hc0 : (p i).coeff 0 = 0 := by
        have := (TwoSidedIdeal.mem_ker _).1 (hx i)
        rwa [← hp i, augmentation_mk, constantCoeff_apply] at this
      simpa [hc0] using (X_mul_divX_add (p i)).symm)
  rw [hxeq, ← List.map_ofFn, ← map_list_prod, prod_ofFn_X_mul_eq, map_mul, mk_X_pow, zero_mul]

/-- Over a commutative ring $R$, `Polynomial.TruncatedPoly` is isomorphic to
`Polynomial R ⧸ Ideal.span {X ^ m}`. -/
noncomputable def quotientSpanXPowRingEquiv (R : Type*) [CommRing R] (m : ℕ) :
    (Polynomial R ⧸ Ideal.span {(X : Polynomial R) ^ m}) ≃+* TruncatedPoly R m :=
  let I := Ideal.span {(X : Polynomial R) ^ m}
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift I (mk R m) fun _ hp ↦ by
      rcases Ideal.mem_span_singleton.1 hp with ⟨_, rfl⟩; rw [map_mul, mk_X_pow, zero_mul])
    (liftOfXPow m (Ideal.Quotient.mk I)
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))))
    (RingCon.Quotient.hom_ext (RingHom.ext fun _ ↦ rfl))
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl))

/-- Evaluation of `quotientSpanXPowRingEquiv R m` on a coset in $R[X]/(X^m)$. -/
@[simp] lemma quotientSpanXPowRingEquiv_mk (R : Type*) [CommRing R] (m : ℕ) (p : Polynomial R) :
    quotientSpanXPowRingEquiv R m (Ideal.Quotient.mk _ p) = mk R m p := by rfl

/-- Evaluation of `(quotientSpanXPowRingEquiv R m).symm` on an element `mk R m p`. -/
@[simp] lemma quotientSpanXPowRingEquiv_symm_mk (R : Type*) [CommRing R] (m : ℕ)
    (p : Polynomial R) :
    (quotientSpanXPowRingEquiv R m).symm (mk R m p) = Ideal.Quotient.mk _ p := by rfl

/-- Non-triviality witness: the image of $X$ in $\mathbb{Z}[X]/(X^2)$ is nonzero, so the
augmentation $\mathbb{Z}[X]/(X^2) \to \mathbb{Z}$ is not injective. -/
theorem mk_X_ne_zero_int_two : mk ℤ 2 X ≠ 0 := fun hx0 ↦ by
  rcases Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
      ((quotientSpanXPowRingEquiv_symm_mk ℤ 2 X).symm.trans (by rw [hx0, map_zero]))) with ⟨q, hq⟩
  by_cases hq0 : q = 0
  · simp [hq0] at hq
  · have hdeg := congrArg natDegree hq
    rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hq0, natDegree_X_pow, natDegree_X] at hdeg; omega
end TruncatedPoly
end Polynomial
