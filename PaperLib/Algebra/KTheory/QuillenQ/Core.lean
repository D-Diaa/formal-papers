module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import TauCeti.CategoryTheory.Exact.Admissible
public import TauCeti.CategoryTheory.Exact.AdmissibleBaseChange
public import TauCeti.CategoryTheory.Exact.BaseChange
public import TauCeti.CategoryTheory.GrothendieckGroup.Exact

/-!
# Roofs, Pullback Gluing, and the Quillen `Q`-Category

Given an additive category `C` with a Quillen exact structure `E : TauCeti.ExactStructure C`,
this module constructs Quillen's `Q`-category `Algebra.KTheory.QuillenQ E`
(Quillen 1973, §1–2; Srinivas 1996, Ch. 2; Weibel 2013, Ch. IV, §6):

* `QuillenRoof E X Y`: explicit roofs `X ↞ M ↣ Y` consisting of an intermediate object `M : C`, a
  deflation `defl : M ⟶ X`, and an inflation `infl : M ⟶ Y`, together with roof isomorphisms
  `QuillenRoof.Iso`, uniqueness of roof isomorphisms (`instSubsingletonQuillenRoofIso`), and the
  roof equivalence relation `QuillenRoof.setoid`.
* `isInflation_fst_of_isPullback_deflation_inflation` and
  `isDeflation_snd_of_isPullback_deflation_inflation`: base change of an inflation along a deflation
  yields a pullback square whose opposite legs remain an inflation and a deflation.
* `QuillenRoof.compOfPullback` and `QuillenRoof.comp`: pullback composition of roofs, canonical
  independence of the chosen pullback square, left/right unitality, and associativity via pullback
  pasting.
* `QuillenQ E`: the Quillen `Q`-category equipped with `Category (QuillenQ E)`, covariant inflation
  embedding `QuillenQ.inflationHom`, contravariant deflation embedding `QuillenQ.deflationHom`,
  canonical roof factorization `QuillenQ.homMk_eq_deflationHom_comp_inflationHom`, canonical zero
  morphisms `QuillenQ.zeroInflationHom` and `QuillenQ.zeroDeflationHom`, simplicial nerve
  `QuillenQ.nerve`, and fundamental group `QuillenQ.Pi1`.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

section RoofsAndPullbacks

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- In a Quillen exact structure `E`, pulling back a deflation `p : M₂ ⟶ Y` along an inflation
`i : M₁ ⟶ Y` produces a deflation `snd : P ⟶ M₁` on the base-changed leg. -/
theorem isDeflation_snd_of_isPullback_deflation_inflation {E : TauCeti.ExactStructure C}
    {M₁ M₂ Y P : C} {i : M₁ ⟶ Y} {p : M₂ ⟶ Y} {fst : P ⟶ M₂} {snd : P ⟶ M₁}
    (hp : E.IsDeflation p) (_hi : E.IsInflation i) (sq : IsPullback fst snd p i) :
    E.IsDeflation snd :=
  E.isStableUnderBaseChange_deflations.of_isPullback sq hp

/-- In a Quillen exact structure `E`, pulling back a deflation `p : M₂ ⟶ Y` along an inflation
`i : M₁ ⟶ Y` produces an inflation `fst : P ⟶ M₂` on the pullback of `i` along `p`. -/
theorem isInflation_fst_of_isPullback_deflation_inflation {E : TauCeti.ExactStructure C}
    {M₁ M₂ Y P : C} {i : M₁ ⟶ Y} {p : M₂ ⟶ Y} {fst : P ⟶ M₂} {snd : P ⟶ M₁}
    (hp : E.IsDeflation p) (hi : E.IsInflation i) (sq : IsPullback fst snd p i) :
    E.IsInflation fst := by
  obtain ⟨Z, q, hq, h₁⟩ :=
    (TauCeti.ConflationClass.isInflation_iff E.toConflationClass i).mp hi
  obtain ⟨K, k, hk, h₂⟩ :=
    (TauCeti.ConflationClass.isDeflation_iff E.toConflationClass p).mp hp
  have hconf := E.conflation_comp_of_isPullback h₁ h₂ sq
  exact E.toConflationClass.isInflation_f hconf

/-- An explicit Quillen roof `X ↞ mid ↣ Y` in an exact structure `E : TauCeti.ExactStructure C`,
consisting of an intermediate object `mid : C`, an `E`-deflation `defl : mid ⟶ X`, and an
`E`-inflation `infl : mid ⟶ Y`. -/
structure QuillenRoof (E : TauCeti.ExactStructure C) (X Y : C) : Type (max u v) where
  /-- Intermediate apex object of the roof. -/
  mid : C
  /-- Left leg `mid ↠ X`, required to be an `E`-deflation. -/
  defl : mid ⟶ X
  /-- Right leg `mid ↣ Y`, required to be an `E`-inflation. -/
  infl : mid ⟶ Y
  /-- Proof that `defl` is an `E`-deflation. -/
  isDeflation_defl : E.IsDeflation defl
  /-- Proof that `infl` is an `E`-inflation. -/
  isInflation_infl : E.IsInflation infl

namespace QuillenRoof

variable {E : TauCeti.ExactStructure C}

/-- The identity roof `X ↞ X ↣ X` with apex `X` and identity legs. -/
@[simps -isSimp]
abbrev id (E : TauCeti.ExactStructure C) (X : C) : QuillenRoof E X X where
  mid := X
  defl := 𝟙 X
  infl := 𝟙 X
  isDeflation_defl := E.isDeflation_id X
  isInflation_infl := E.isInflation_id X

/-- Covariant roof `X ↞ X ↣ Y` attached to an inflation `i : X ⟶ Y`. -/
@[simps -isSimp]
abbrev ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) : QuillenRoof E X Y where
  mid := X
  defl := 𝟙 X
  infl := i
  isDeflation_defl := E.isDeflation_id X
  isInflation_infl := hi

/-- Contravariant roof `X ↞ Y ↣ Y` attached to a deflation `p : Y ⟶ X`. -/
@[simps -isSimp]
abbrev ofDeflation {X Y : C} (p : Y ⟶ X) (hp : E.IsDeflation p) : QuillenRoof E X Y where
  mid := Y
  defl := p
  infl := 𝟙 Y
  isDeflation_defl := hp
  isInflation_infl := E.isInflation_id Y

/-- An isomorphism between two Quillen roofs `R₁, R₂ : QuillenRoof E X Y` is an isomorphism
`iso : R₁.mid ≅ R₂.mid` compatible with both the deflation and inflation legs. -/
structure Iso {X Y : C} (R₁ R₂ : QuillenRoof E X Y) : Type v where
  /-- Underlying isomorphism between intermediate objects. -/
  iso : R₁.mid ≅ R₂.mid
  /-- Compatibility with the deflation legs `mid ↠ X`. -/
  defl_comm : iso.hom ≫ R₂.defl = R₁.defl
  /-- Compatibility with the inflation legs `mid ↣ Y`. -/
  infl_comm : iso.hom ≫ R₂.infl = R₁.infl

namespace Iso

/-- Because `R₂.infl` is a monomorphism, at most one roof isomorphism exists between `R₁` and
`R₂`. -/
instance instSubsingletonQuillenRoofIso {X Y : C} (R₁ R₂ : QuillenRoof E X Y) :
    Subsingleton (Iso R₁ R₂) := by
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  have hmono : Mono R₂.infl := R₂.isInflation_infl.mono
  have hhom : e₁.iso.hom = e₂.iso.hom := by
    rw [← cancel_mono R₂.infl, e₁.infl_comm, e₂.infl_comm]
  have hiso : e₁.iso = e₂.iso := CategoryTheory.Iso.ext hhom
  cases e₁
  cases e₂
  simp only [mk.injEq]
  exact hiso

/-- Reflexive roof isomorphism on `R`. -/
@[expose] def refl {X Y : C} (R : QuillenRoof E X Y) : Iso R R where
  iso := CategoryTheory.Iso.refl R.mid
  defl_comm := Category.id_comp R.defl
  infl_comm := Category.id_comp R.infl

/-- Symmetric inverse of a roof isomorphism. -/
@[expose] def symm {X Y : C} {R₁ R₂ : QuillenRoof E X Y} (e : Iso R₁ R₂) : Iso R₂ R₁ where
  iso := e.iso.symm
  defl_comm := by
    rw [CategoryTheory.Iso.symm_hom, ← e.defl_comm, CategoryTheory.Iso.inv_hom_id_assoc]
  infl_comm := by
    rw [CategoryTheory.Iso.symm_hom, ← e.infl_comm, CategoryTheory.Iso.inv_hom_id_assoc]

/-- Transitive composition of roof isomorphisms. -/
@[expose] def trans {X Y : C} {R₁ R₂ R₃ : QuillenRoof E X Y}
    (e₁₂ : Iso R₁ R₂) (e₂₃ : Iso R₂ R₃) : Iso R₁ R₃ where
  iso := e₁₂.iso ≪≫ e₂₃.iso
  defl_comm := by
    rw [CategoryTheory.Iso.trans_hom, Category.assoc, e₂₃.defl_comm, e₁₂.defl_comm]
  infl_comm := by
    rw [CategoryTheory.Iso.trans_hom, Category.assoc, e₂₃.infl_comm, e₁₂.infl_comm]

end Iso

/-- Equivalence relation on `QuillenRoof E X Y` given by non-emptiness of `QuillenRoof.Iso`. -/
@[expose] def setoid (E : TauCeti.ExactStructure C) (X Y : C) : Setoid (QuillenRoof E X Y) where
  r R₁ R₂ := Nonempty (Iso R₁ R₂)
  iseqv :=
    { refl := fun R ↦ ⟨Iso.refl R⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Composite roof `X ↞ P ↣ Z` obtained from `R₁ : QuillenRoof E X Y`, `R₂ : QuillenRoof E Y Z`,
and any explicit pullback square `sq : IsPullback fst snd R₂.defl R₁.infl`. -/
@[simps -isSimp]
abbrev compOfPullback {X Y Z : C} (R₁ : QuillenRoof E X Y) (R₂ : QuillenRoof E Y Z)
    {P : C} {fst : P ⟶ R₂.mid} {snd : P ⟶ R₁.mid}
    (sq : IsPullback fst snd R₂.defl R₁.infl) : QuillenRoof E X Z where
  mid := P
  defl := snd ≫ R₁.defl
  infl := fst ≫ R₂.infl
  isDeflation_defl :=
    E.isDeflation_comp snd R₁.defl
      (isDeflation_snd_of_isPullback_deflation_inflation R₂.isDeflation_defl R₁.isInflation_infl sq)
      R₁.isDeflation_defl
  isInflation_infl :=
    E.isInflation_comp fst R₂.infl
      (isInflation_fst_of_isPullback_deflation_inflation R₂.isDeflation_defl R₁.isInflation_infl sq)
      R₂.isInflation_infl

/-- Any two pullback squares for `(R₁, R₂)` and `(R₁', R₂')` compatible with roof isomorphisms
`e₁ : Iso R₁ R₁'` and `e₂ : Iso R₂ R₂'` yield canonically isomorphic composite roofs. -/
def compOfPullbackCongr {X Y Z : C}
    {R₁ R₁' : QuillenRoof E X Y} {R₂ R₂' : QuillenRoof E Y Z}
    (e₁ : Iso R₁ R₁') (e₂ : Iso R₂ R₂')
    {P : C} {fst : P ⟶ R₂.mid} {snd : P ⟶ R₁.mid}
    (sq : IsPullback fst snd R₂.defl R₁.infl)
    {P' : C} {fst' : P' ⟶ R₂'.mid} {snd' : P' ⟶ R₁'.mid}
    (sq' : IsPullback fst' snd' R₂'.defl R₁'.infl) :
    Iso (compOfPullback R₁ R₂ sq) (compOfPullback R₁' R₂' sq') := by
  have hw₁ : (fst ≫ e₂.iso.hom) ≫ R₂'.defl = (snd ≫ e₁.iso.hom) ≫ R₁'.infl := by
    rw [Category.assoc, e₂.defl_comm, sq.w, Category.assoc, e₁.infl_comm]
  have h₂inv : e₂.iso.inv ≫ R₂.defl = R₂'.defl := by
    rw [← e₂.defl_comm, CategoryTheory.Iso.inv_hom_id_assoc]
  have h₁inv : e₁.iso.inv ≫ R₁.infl = R₁'.infl := by
    rw [← e₁.infl_comm, CategoryTheory.Iso.inv_hom_id_assoc]
  have hw₂ : (fst' ≫ e₂.iso.inv) ≫ R₂.defl = (snd' ≫ e₁.iso.inv) ≫ R₁.infl := by
    rw [Category.assoc, h₂inv, sq'.w, Category.assoc, h₁inv]
  let φ : P ⟶ P' := sq'.lift (fst ≫ e₂.iso.hom) (snd ≫ e₁.iso.hom) hw₁
  let ψ : P' ⟶ P := sq.lift (fst' ≫ e₂.iso.inv) (snd' ≫ e₁.iso.inv) hw₂
  have hφψ : φ ≫ ψ = 𝟙 P := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.id_comp, Category.assoc, IsPullback.lift_fst,
        ← Category.assoc φ, IsPullback.lift_fst, Category.assoc,
        CategoryTheory.Iso.hom_inv_id, Category.comp_id]
    · rw [Category.id_comp, Category.assoc, IsPullback.lift_snd,
        ← Category.assoc φ, IsPullback.lift_snd, Category.assoc,
        CategoryTheory.Iso.hom_inv_id, Category.comp_id]
  have hψφ : ψ ≫ φ = 𝟙 P' := by
    refine sq'.hom_ext ?_ ?_
    · rw [Category.id_comp, Category.assoc, IsPullback.lift_fst,
        ← Category.assoc ψ, IsPullback.lift_fst, Category.assoc,
        CategoryTheory.Iso.inv_hom_id, Category.comp_id]
    · rw [Category.id_comp, Category.assoc, IsPullback.lift_snd,
        ← Category.assoc ψ, IsPullback.lift_snd, Category.assoc,
        CategoryTheory.Iso.inv_hom_id, Category.comp_id]
  refine
    { iso := { hom := φ, inv := ψ, hom_inv_id := hφψ, inv_hom_id := hψφ }
      defl_comm := ?_
      infl_comm := ?_ }
  · dsimp [compOfPullback, φ]
    rw [← Category.assoc, IsPullback.lift_snd, Category.assoc, e₁.defl_comm]
  · dsimp [compOfPullback, φ]
    rw [← Category.assoc, IsPullback.lift_fst, Category.assoc, e₂.infl_comm]

/-- Canonical pullback composition of Quillen roofs using `E.hasPullbacks_deflations`. -/
@[expose]
def comp {X Y Z : C} (R₁ : QuillenRoof E X Y) (R₂ : QuillenRoof E Y Z) : QuillenRoof E X Z :=
  let _ : HasPullback R₂.defl R₁.infl :=
    E.hasPullbacks_deflations.hasPullback R₁.infl R₂.isDeflation_defl
  compOfPullback R₁ R₂ (IsPullback.of_hasPullback R₂.defl R₁.infl)

/-- Canonical roof isomorphism between `comp R₁ R₂` and `compOfPullback R₁ R₂ sq` for any pullback
square `sq : IsPullback fst snd R₂.defl R₁.infl`. -/
def compIsoOfPullback {X Y Z : C} (R₁ : QuillenRoof E X Y) (R₂ : QuillenRoof E Y Z)
    {P : C} {fst : P ⟶ R₂.mid} {snd : P ⟶ R₁.mid}
    (sq : IsPullback fst snd R₂.defl R₁.infl) :
    Iso (comp R₁ R₂) (compOfPullback R₁ R₂ sq) := by
  let _ : HasPullback R₂.defl R₁.infl :=
    E.hasPullbacks_deflations.hasPullback R₁.infl R₂.isDeflation_defl
  exact compOfPullbackCongr (Iso.refl R₁) (Iso.refl R₂)
    (IsPullback.of_hasPullback R₂.defl R₁.infl) sq

/-- Left identity roof isomorphism `comp (id E X) R ≅ R`. -/
def idCompIso {X Y : C} (R : QuillenRoof E X Y) : Iso (comp (id E X) R) R := by
  have sq : IsPullback (𝟙 R.mid) R.defl R.defl (𝟙 X) := IsPullback.of_id_fst
  refine (compIsoOfPullback (id E X) R sq).trans ?_
  exact
    { iso := CategoryTheory.Iso.refl R.mid
      defl_comm := by simp [compOfPullback, id]
      infl_comm := by simp [compOfPullback] }

/-- Right identity roof isomorphism `comp R (id E Y) ≅ R`. -/
def compIdIso {X Y : C} (R : QuillenRoof E X Y) : Iso (comp R (id E Y)) R := by
  have sq : IsPullback R.infl (𝟙 R.mid) (𝟙 Y) R.infl := IsPullback.of_id_snd
  refine (compIsoOfPullback R (id E Y) sq).trans ?_
  exact
    { iso := CategoryTheory.Iso.refl R.mid
      defl_comm := by simp [compOfPullback]
      infl_comm := by simp [compOfPullback, id] }

/-- Associativity roof isomorphism `comp (comp R₁ R₂) R₃ ≅ comp R₁ (comp R₂ R₃)` constructed by
pasting pullback squares. -/
def assocIso {W X Y Z : C}
    (R₁ : QuillenRoof E W X) (R₂ : QuillenRoof E X Y) (R₃ : QuillenRoof E Y Z) :
    Iso (comp (comp R₁ R₂) R₃) (comp R₁ (comp R₂ R₃)) := by
  let _ : HasPullback R₂.defl R₁.infl :=
    E.hasPullbacks_deflations.hasPullback R₁.infl R₂.isDeflation_defl
  let P₁₂ := pullback R₂.defl R₁.infl
  let f₁₂ : P₁₂ ⟶ R₂.mid := pullback.fst R₂.defl R₁.infl
  let s₁₂ : P₁₂ ⟶ R₁.mid := pullback.snd R₂.defl R₁.infl
  have sq₁₂ : IsPullback f₁₂ s₁₂ R₂.defl R₁.infl := IsPullback.of_hasPullback R₂.defl R₁.infl
  let _ : HasPullback R₃.defl R₂.infl :=
    E.hasPullbacks_deflations.hasPullback R₂.infl R₃.isDeflation_defl
  let P₂₃ := pullback R₃.defl R₂.infl
  let f₂₃ : P₂₃ ⟶ R₃.mid := pullback.fst R₃.defl R₂.infl
  let s₂₃ : P₂₃ ⟶ R₂.mid := pullback.snd R₃.defl R₂.infl
  have sq₂₃ : IsPullback f₂₃ s₂₃ R₃.defl R₂.infl := IsPullback.of_hasPullback R₃.defl R₂.infl
  have hs₂₃ : E.IsDeflation s₂₃ :=
    isDeflation_snd_of_isPullback_deflation_inflation R₃.isDeflation_defl R₂.isInflation_infl sq₂₃
  let _ : HasPullback s₂₃ f₁₂ := E.hasPullbacks_deflations.hasPullback f₁₂ hs₂₃
  let Q := pullback s₂₃ f₁₂
  let u : Q ⟶ P₂₃ := pullback.fst s₂₃ f₁₂
  let v : Q ⟶ P₁₂ := pullback.snd s₂₃ f₁₂
  have sqQ : IsPullback u v s₂₃ f₁₂ := IsPullback.of_hasPullback s₂₃ f₁₂
  have sqLeft : IsPullback (u ≫ f₂₃) v R₃.defl (f₁₂ ≫ R₂.infl) := sqQ.paste_horiz sq₂₃
  have sqRight : IsPullback u (v ≫ s₁₂) (s₂₃ ≫ R₂.defl) R₁.infl := sqQ.paste_vert sq₁₂
  have eLeft : Iso (comp (comp R₁ R₂) R₃) (compOfPullback (comp R₁ R₂) R₃ sqLeft) :=
    compIsoOfPullback (comp R₁ R₂) R₃ sqLeft
  have eRight : Iso (comp R₁ (comp R₂ R₃)) (compOfPullback R₁ (comp R₂ R₃) sqRight) :=
    compIsoOfPullback R₁ (comp R₂ R₃) sqRight
  have eMid : Iso (compOfPullback (comp R₁ R₂) R₃ sqLeft)
      (compOfPullback R₁ (comp R₂ R₃) sqRight) :=
    { iso := CategoryTheory.Iso.refl Q
      defl_comm := by simp [compOfPullback, comp, s₁₂]
      infl_comm := by simp [compOfPullback, comp, f₂₃] }
  exact (eLeft.trans eMid).trans eRight.symm

end QuillenRoof

/-- **Quillen's `Q`-category** `QuillenQ E` attached to an exact structure
`E : TauCeti.ExactStructure C`: objects are objects of `C`, and morphisms `X ⟶ Y` are isomorphism
classes of Quillen roofs `X ↞ M ↣ Y`. -/
structure QuillenQ (E : TauCeti.ExactStructure C) : Type u where
  /-- Underlying object in `C`. -/
  obj : C

namespace QuillenQ

/-- Construct an object of `QuillenQ E` from an object of `C`. -/
@[expose] def mkObj (E : TauCeti.ExactStructure C) (X : C) : QuillenQ E := ⟨X⟩

/-- Morphisms in `QuillenQ E` from `X` to `Y`: quotient of `QuillenRoof E X.obj Y.obj` by roof
isomorphism. -/
@[expose] def Hom {E : TauCeti.ExactStructure C} (X Y : QuillenQ E) : Type (max u v) :=
  Quotient (QuillenRoof.setoid E X.obj Y.obj)

/-- Pullback composition on `QuillenQ.Hom`, descended from `QuillenRoof.comp`. -/
def homComp {E : TauCeti.ExactStructure C} {X Y Z : QuillenQ E}
    (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.liftOn₂ f g
    (fun R₁ R₂ ↦ Quotient.mk (QuillenRoof.setoid E X.obj Z.obj) (QuillenRoof.comp R₁ R₂))
    (fun R₁ R₂ R₁' R₂' ⟨e₁⟩ ⟨e₂⟩ ↦
      Quotient.sound
        ⟨QuillenRoof.compOfPullbackCongr e₁ e₂
          (let _ : HasPullback R₂.defl R₁.infl :=
            E.hasPullbacks_deflations.hasPullback R₁.infl R₂.isDeflation_defl
           IsPullback.of_hasPullback R₂.defl R₁.infl)
          (let _ : HasPullback R₂'.defl R₁'.infl :=
            E.hasPullbacks_deflations.hasPullback R₁'.infl R₂'.isDeflation_defl
           IsPullback.of_hasPullback R₂'.defl R₁'.infl)⟩)

end QuillenQ

/-- Category structure on `QuillenQ E` via roof isomorphism classes and pullback gluing. -/
instance instCategoryQuillenQ (E : TauCeti.ExactStructure C) :
    Category.{max u v} (QuillenQ E) where
  Hom := QuillenQ.Hom
  id X := Quotient.mk (QuillenRoof.setoid E X.obj X.obj) (QuillenRoof.id E X.obj)
  comp := QuillenQ.homComp
  id_comp {X Y} f := by
    refine Quotient.inductionOn f fun R ↦ ?_
    exact Quotient.sound ⟨QuillenRoof.idCompIso R⟩
  comp_id {X Y} f := by
    refine Quotient.inductionOn f fun R ↦ ?_
    exact Quotient.sound ⟨QuillenRoof.compIdIso R⟩
  assoc {W X Y Z} f g h := by
    refine Quotient.inductionOn₃ f g h fun R₁ R₂ R₃ ↦ ?_
    exact Quotient.sound ⟨QuillenRoof.assocIso R₁ R₂ R₃⟩

namespace QuillenQ

variable {E : TauCeti.ExactStructure C}

/-- Equivalence class of a roof `R : QuillenRoof E X Y` as a categorical morphism
`mkObj E X ⟶ mkObj E Y` in `QuillenQ E`. -/
@[expose] def homMk {X Y : C} (R : QuillenRoof E X Y) : mkObj E X ⟶ mkObj E Y :=
  Quotient.mk (QuillenRoof.setoid E X Y) R

/-- Two roofs represent the same morphism in `QuillenQ E` if and only if they are isomorphic as
roofs. -/
theorem homMk_eq_homMk_iff {X Y : C} (R₁ R₂ : QuillenRoof E X Y) :
    homMk R₁ = homMk R₂ ↔ Nonempty (QuillenRoof.Iso R₁ R₂) :=
  Quotient.eq (r := QuillenRoof.setoid E X Y)

/-- Evaluating composition in `QuillenQ E` on roof representatives with an explicit pullback
square `sq : IsPullback fst snd R₂.defl R₁.infl`. -/
theorem homMk_comp_homMk_of_isPullback {X Y Z : C}
    (R₁ : QuillenRoof E X Y) (R₂ : QuillenRoof E Y Z)
    {P : C} {fst : P ⟶ R₂.mid} {snd : P ⟶ R₁.mid}
    (sq : IsPullback fst snd R₂.defl R₁.infl) :
    homMk R₁ ≫ homMk R₂ = homMk (QuillenRoof.compOfPullback R₁ R₂ sq) :=
  Quotient.sound ⟨QuillenRoof.compIsoOfPullback R₁ R₂ sq⟩

/-- Evaluating composition in `QuillenQ E` on `homMk`. -/
theorem homMk_comp_homMk {X Y Z : C} (R₁ : QuillenRoof E X Y) (R₂ : QuillenRoof E Y Z) :
    homMk R₁ ≫ homMk R₂ = homMk (QuillenRoof.comp R₁ R₂) := by
  rfl

/-- Elimination principle for morphisms in `QuillenQ E`. -/
theorem hom_induction {X Y : C} {motive : (mkObj E X ⟶ mkObj E Y) → Prop}
    (h : ∀ R : QuillenRoof E X Y, motive (homMk R)) (f : mkObj E X ⟶ mkObj E Y) :
    motive f :=
  Quotient.inductionOn f h

/-- Covariant morphism `i_! : mkObj E X ⟶ mkObj E Y` in `QuillenQ E` attached to an inflation
`i : X ⟶ Y`. -/
@[expose] def inflationHom {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) : mkObj E X ⟶ mkObj E Y :=
  homMk (QuillenRoof.ofInflation i hi)

/-- Contravariant morphism `p^! : mkObj E X ⟶ mkObj E Y` in `QuillenQ E` attached to a deflation
`p : Y ⟶ X`. -/
@[expose] def deflationHom {X Y : C} (p : Y ⟶ X) (hp : E.IsDeflation p) : mkObj E X ⟶ mkObj E Y :=
  homMk (QuillenRoof.ofDeflation p hp)

/-- The identity inflation induces the identity morphism in `QuillenQ E`. -/
@[simp]
theorem inflationHom_id (X : C) :
    inflationHom (𝟙 X) (E.isInflation_id X) = 𝟙 (mkObj E X) := by
  rfl

/-- The identity deflation induces the identity morphism in `QuillenQ E`. -/
@[simp]
theorem deflationHom_id (X : C) :
    deflationHom (𝟙 X) (E.isDeflation_id X) = 𝟙 (mkObj E X) := by
  rfl

/-- Covariant functoriality of `inflationHom` on composable inflations:
`(i ≫ j)_! = i_! ≫ j_!`. -/
theorem inflationHom_comp {X Y Z : C} {i : X ⟶ Y} {j : Y ⟶ Z}
    (hi : E.IsInflation i) (hj : E.IsInflation j) :
    inflationHom (i ≫ j) (E.isInflation_comp i j hi hj) =
      inflationHom i hi ≫ inflationHom j hj := by
  have sq : IsPullback i (𝟙 X) (𝟙 Y) i := IsPullback.of_id_snd
  rw [inflationHom, inflationHom, inflationHom,
    homMk_comp_homMk_of_isPullback _ _ sq, homMk_eq_homMk_iff]
  refine ⟨{ iso := CategoryTheory.Iso.refl X, defl_comm := ?_, infl_comm := ?_ }⟩
  · simp [QuillenRoof.ofInflation, QuillenRoof.compOfPullback]
  · simp [QuillenRoof.ofInflation, QuillenRoof.compOfPullback]

/-- Contravariant functoriality of `deflationHom` on composable deflations:
for `q : Z ⟶ Y` and `p : Y ⟶ X`, `(q ≫ p)^! = p^! ≫ q^!`. -/
theorem deflationHom_comp {X Y Z : C} {p : Y ⟶ X} {q : Z ⟶ Y}
    (hp : E.IsDeflation p) (hq : E.IsDeflation q) :
    deflationHom (q ≫ p) (E.isDeflation_comp q p hq hp) =
      deflationHom p hp ≫ deflationHom q hq := by
  have sq : IsPullback (𝟙 Z) q q (𝟙 Y) := IsPullback.of_id_fst
  rw [deflationHom, deflationHom, deflationHom,
    homMk_comp_homMk_of_isPullback _ _ sq, homMk_eq_homMk_iff]
  refine ⟨{ iso := CategoryTheory.Iso.refl Z, defl_comm := ?_, infl_comm := ?_ }⟩
  · simp [QuillenRoof.ofDeflation, QuillenRoof.compOfPullback]
  · simp [QuillenRoof.ofDeflation, QuillenRoof.compOfPullback]

/-- Canonical factorization of every roof class `[X ↞ M ↣ Y]` in `QuillenQ E` as `p^! ≫ i_!`. -/
theorem homMk_eq_deflationHom_comp_inflationHom {X Y : C} (R : QuillenRoof E X Y) :
    homMk R =
      deflationHom R.defl R.isDeflation_defl ≫ inflationHom R.infl R.isInflation_infl := by
  have sq : IsPullback (𝟙 R.mid) (𝟙 R.mid) (𝟙 R.mid) (𝟙 R.mid) := IsPullback.of_id_fst
  rw [deflationHom, inflationHom, homMk_comp_homMk_of_isPullback _ _ sq, homMk_eq_homMk_iff]
  refine ⟨{ iso := CategoryTheory.Iso.refl R.mid, defl_comm := ?_, infl_comm := ?_ }⟩
  · simp [QuillenRoof.ofDeflation, QuillenRoof.compOfPullback]
  · simp [QuillenRoof.ofInflation, QuillenRoof.compOfPullback]

/-- In any exact structure `E`, the zero morphism `0 : (0 : C) ⟶ X` is an inflation. -/
theorem isInflation_zero_to (E : TauCeti.ExactStructure C) (X : C) :
    E.IsInflation (0 : (0 : C) ⟶ X) :=
  E.toConflationClass.isInflation_f (E.conflation_zero_id X)

/-- In any exact structure `E`, the zero morphism `0 : X ⟶ (0 : C)` is a deflation. -/
theorem isDeflation_to_zero (E : TauCeti.ExactStructure C) (X : C) :
    E.IsDeflation (0 : X ⟶ (0 : C)) :=
  E.toConflationClass.isDeflation_g (E.conflation_id_zero X)

/-- Canonical zero-inflation morphism `u_X = (0 ↣ X)_! : mkObj E 0 ⟶ mkObj E X` in `QuillenQ E`. -/
@[expose] def zeroInflationHom (E : TauCeti.ExactStructure C) (X : C) :
    mkObj E (0 : C) ⟶ mkObj E X :=
  inflationHom (0 : (0 : C) ⟶ X) (isInflation_zero_to E X)

/-- Unfolding characterization of `zeroInflationHom E X` as `inflationHom 0`. -/
theorem zeroInflationHom_def (E : TauCeti.ExactStructure C) (X : C) :
    zeroInflationHom E X = inflationHom (0 : (0 : C) ⟶ X) (isInflation_zero_to E X) := by
  rfl

/-- Canonical zero-deflation morphism `v_X = (X ↠ 0)^! : mkObj E 0 ⟶ mkObj E X` in `QuillenQ E`. -/
@[expose] def zeroDeflationHom (E : TauCeti.ExactStructure C) (X : C) :
    mkObj E (0 : C) ⟶ mkObj E X :=
  deflationHom (0 : X ⟶ (0 : C)) (isDeflation_to_zero E X)

/-- Unfolding characterization of `zeroDeflationHom E X` as `deflationHom 0`. -/
theorem zeroDeflationHom_def (E : TauCeti.ExactStructure C) (X : C) :
    zeroDeflationHom E X = deflationHom (0 : X ⟶ (0 : C)) (isDeflation_to_zero E X) := by
  rfl

/-- At `0 : C`, `zeroInflationHom E 0` equals the identity morphism in `QuillenQ E`. -/
@[simp]
theorem zeroInflationHom_zero (E : TauCeti.ExactStructure C) :
    zeroInflationHom E (0 : C) = 𝟙 (mkObj E (0 : C)) := by
  have h0 : (0 : (0 : C) ⟶ (0 : C)) = 𝟙 (0 : C) := Subsingleton.elim _ _
  rw [zeroInflationHom]
  simp only [h0, inflationHom_id]

/-- At `0 : C`, `zeroDeflationHom E 0` equals the identity morphism in `QuillenQ E`. -/
@[simp]
theorem zeroDeflationHom_zero (E : TauCeti.ExactStructure C) :
    zeroDeflationHom E (0 : C) = 𝟙 (mkObj E (0 : C)) := by
  have h0 : (0 : (0 : C) ⟶ (0 : C)) = 𝟙 (0 : C) := Subsingleton.elim _ _
  rw [zeroDeflationHom]
  simp only [h0, deflationHom_id]

/-- Composing `zeroInflationHom E X` with `inflationHom i hi` yields `zeroInflationHom E Y`. -/
@[simp]
theorem zeroInflationHom_comp_inflationHom {X Y : C} {i : X ⟶ Y} (hi : E.IsInflation i) :
    zeroInflationHom E X ≫ inflationHom i hi = zeroInflationHom E Y := by
  rw [zeroInflationHom, ← inflationHom_comp]
  have h0 : (0 : (0 : C) ⟶ X) ≫ i = 0 := Limits.zero_comp
  congr 1

/-- Composing `zeroDeflationHom E X` with `deflationHom p hp` yields `zeroDeflationHom E Y`. -/
@[simp]
theorem zeroDeflationHom_comp_deflationHom {X Y : C} {p : Y ⟶ X} (hp : E.IsDeflation p) :
    zeroDeflationHom E X ≫ deflationHom p hp = zeroDeflationHom E Y := by
  rw [zeroDeflationHom, ← deflationHom_comp]
  have h0 : p ≫ (0 : X ⟶ (0 : C)) = 0 := Limits.comp_zero
  congr 1

/-- The classifying simplicial nerve `BQ(E) = CategoryTheory.nerve (QuillenQ E)` of an exact
structure `E`. -/
@[expose] def nerve (E : TauCeti.ExactStructure C) : SSet.{max u v} :=
  CategoryTheory.nerve (QuillenQ E)

/-- Basepoint `0` in the fundamental groupoid `FreeGroupoid (QuillenQ E)`. -/
@[expose] def basepoint (E : TauCeti.ExactStructure C) : FreeGroupoid (QuillenQ E) :=
  FreeGroupoid.mk (mkObj E (0 : C))

/-- Fundamental group `π₁(BQ(E), 0)` realized as the vertex group at `basepoint E` of the free
groupoid `FreeGroupoid (QuillenQ E)`. -/
@[expose] def Pi1 (E : TauCeti.ExactStructure C) : Type (max u v) :=
  basepoint E ⟶ basepoint E

/-- Group structure on `QuillenQ.Pi1 E` inherited from `CategoryTheory.Groupoid.vertexGroup`. -/
instance instGroupPi1 (E : TauCeti.ExactStructure C) : Group (Pi1 E) :=
  CategoryTheory.Groupoid.vertexGroup (basepoint E)

end QuillenQ

end RoofsAndPullbacks

end PaperLib.Algebra.KTheory
