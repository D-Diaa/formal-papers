module

public import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
public import PaperLib.Algebra.KTheory.QuillenQ.Core
public import Mathlib.CategoryTheory.SingleObj

/-!
# Fundamental Group of `BQ(E)` and Agreement with `K₀(E)`

Given an additive category `C` equipped with a Quillen exact structure
`E : TauCeti.ExactStructure C`, this module proves Quillen's Fundamental Group Theorem
(Quillen 1973, §2, Theorem 1; Srinivas 1996, Ch. 2, Theorem 2.1; Weibel 2013, Ch. IV, Theorem 6.1)
identifying the fundamental group `QuillenQ.Pi1 E` of the classifying nerve `BQ(E)` at the zero
basepoint with the exact Grothendieck group `TauCeti.ExactK0 E`:

1. **Conflation pullback and path identity in `QuillenQ E`**:
   * Every `E`-conflation `S : X₁ ↣ X₂ ↠ X₃` fits into a pullback square
     `isPullback_conflation_zero` of `S.g` along `0 : 0 ⟶ X₃`, yielding the fundamental relation
     `u_{X₃} ≫ g^! = v_{X₁} ≫ f_!` in `QuillenQ E` (`zeroInflationHom_comp_deflationHom_eq`).
2. **Fundamental loops, conflation multiplicativity, commutativity, and loop generation**:
   * The canonical paths `zeroInflationPath E X` and `zeroDeflationPath E X` in
     `FreeGroupoid (QuillenQ E)` define the fundamental loop
     `fundamentalLoop E X = vPath X ≫ (uPath X)⁻¹ ∈ QuillenQ.Pi1 E`.
   * Fundamental loops satisfy `fundamentalLoop E 0 = 1`, isomorphism invariance
     `fundamentalLoop_congr`, pairwise commutativity `fundamentalLoop_mul_comm` (via biproduct
     conflations and braiding), conflation multiplicativity `fundamentalLoop_conflation`, roof
     spanning-tree conjugation `zeroInflationPath_conj_homMk`, full generation
     `closure_range_fundamentalLoop`, and commutativity of `QuillenQ.Pi1 E` (`pi1_mul_comm`,
     `commGroupPi1`).
3. **Isomorphism `QuillenQ.Pi1 E ≃* Multiplicative (TauCeti.ExactK0 E)` and concrete witnesses**:
   * When `C` is essentially small, the difference functor `quillenQToK0SingleObj E` sending a roof
     `X ↞ M ↣ Y` to `[M] - [X] ∈ ExactK0 E` induces `pi1ToExactK0MulHom E`, inverse to
     `exactK0ToPi1MulHom E` constructed via `TauCeti.ExactK0.lift`, assembling into
     `pi1MulEquivMultiplicativeExactK0` and `additivePi1EquivExactK0`.
   * Concrete instantiations over local commutative rings (`pi1LocalRingMulEquiv`), `ℚ`
     (`pi1RatMulEquiv`, `nontrivial_pi1_finiteProjectiveModules_rat`), and `ℤ` (`pi1IntMulEquiv`,
     `nontrivial_pi1_finiteProjectiveModules_int`).

## Main declarations

* `Algebra.KTheory.FundamentalGroup.isPullback_conflation_zero`,
  `Algebra.KTheory.FundamentalGroup.zeroInflationHom_comp_deflationHom_eq`
* `Algebra.KTheory.FundamentalGroup.zeroInflationPath`,
  `Algebra.KTheory.FundamentalGroup.zeroDeflationPath`,
  `Algebra.KTheory.FundamentalGroup.fundamentalLoop`
* `Algebra.KTheory.FundamentalGroup.fundamentalLoop_zero`,
  `Algebra.KTheory.FundamentalGroup.fundamentalLoop_conflation_rev`,
  `Algebra.KTheory.FundamentalGroup.fundamentalLoop_congr`,
  `Algebra.KTheory.FundamentalGroup.fundamentalLoop_biprod`,
  `Algebra.KTheory.FundamentalGroup.fundamentalLoop_mul_comm`,
  `Algebra.KTheory.FundamentalGroup.fundamentalLoop_conflation`,
  `Algebra.KTheory.FundamentalGroup.zeroInflationPath_conj_homMk`,
  `Algebra.KTheory.FundamentalGroup.closure_range_fundamentalLoop`,
  `Algebra.KTheory.FundamentalGroup.pi1_mul_comm`,
  `Algebra.KTheory.FundamentalGroup.commGroupPi1`
* `Algebra.KTheory.FundamentalGroup.singleObjHomVal`,
  `Algebra.KTheory.FundamentalGroup.quillenQToK0SingleObj`,
  `Algebra.KTheory.FundamentalGroup.pi1ToExactK0MulHom`,
  `Algebra.KTheory.FundamentalGroup.exactK0ToAdditivePi1AddHom`,
  `Algebra.KTheory.FundamentalGroup.exactK0ToPi1MulHom`,
  `Algebra.KTheory.FundamentalGroup.pi1MulEquivMultiplicativeExactK0`,
  `Algebra.KTheory.FundamentalGroup.additivePi1EquivExactK0`
* `Algebra.KTheory.FundamentalGroup.pi1LocalRingMulEquiv`,
  `Algebra.KTheory.FundamentalGroup.pi1RatMulEquiv`,
  `Algebra.KTheory.FundamentalGroup.pi1IntMulEquiv`,
  `Algebra.KTheory.FundamentalGroup.fundamentalLoop_freeUnitObj_ne_one_rat`,
  `Algebra.KTheory.FundamentalGroup.nontrivial_pi1_finiteProjectiveModules_rat`,
  `Algebra.KTheory.FundamentalGroup.nontrivial_pi1_finiteProjectiveModules_int`
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.FundamentalGroup

open CategoryTheory CategoryTheory.Limits ZeroObject Algebra.KTheory

universe w v u

/-! ### 1. Conflation Pullback Square and Path Identity in `QuillenQ E` -/

section ConflationAndLoops

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- For every `E`-conflation `S : X₁ ↣ X₂ ↠ X₃`, the kernel property of `S.f` exhibits `S.X₁` as
a pullback of `S.g : S.X₂ ⟶ S.X₃` along `0 : (0 : C) ⟶ S.X₃`. -/
theorem isPullback_conflation_zero (E : TauCeti.ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) :
    IsPullback S.f (0 : S.X₁ ⟶ (0 : C)) S.g (0 : (0 : C) ⟶ S.X₃) := by
  have hpair : TauCeti.IsKernelCokernelPair S := E.isKernelCokernelPair S hS
  have hcomm : S.f ≫ S.g = (0 : S.X₁ ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ S.X₃) := by
    rw [S.zero, Limits.zero_comp]
  refine IsPullback.of_isLimit' ⟨hcomm⟩ ?_
  exact PullbackCone.IsLimit.mk hcomm
    (fun s ↦ hpair.lift s.fst (by rw [s.condition, Limits.comp_zero]))
    (fun s ↦ hpair.lift_f s.fst _)
    (fun _ ↦ (isZero_zero C).eq_of_tgt _ _)
    (fun s m h₁ _ ↦ hpair.eq_lift s.fst _ m h₁)

/-- **Conflation relation in `QuillenQ E`**: for any `E`-conflation `S : X₁ ↣ X₂ ↠ X₃`,
`u_{X₃} ≫ g^! = v_{X₁} ≫ f_!` as morphisms `mkObj E 0 ⟶ mkObj E S.X₂`. -/
theorem zeroInflationHom_comp_deflationHom_eq (E : TauCeti.ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) :
    QuillenQ.zeroInflationHom E S.X₃ ≫
        QuillenQ.deflationHom S.g (E.toConflationClass.isDeflation_g hS) =
      QuillenQ.zeroDeflationHom E S.X₁ ≫
        QuillenQ.inflationHom S.f (E.toConflationClass.isInflation_f hS) := by
  let R₁ : QuillenRoof E (0 : C) S.X₃ :=
    QuillenRoof.ofInflation (0 : (0 : C) ⟶ S.X₃) (QuillenQ.isInflation_zero_to E S.X₃)
  let R₂ : QuillenRoof E S.X₃ S.X₂ :=
    QuillenRoof.ofDeflation S.g (E.toConflationClass.isDeflation_g hS)
  let RS : QuillenRoof E (0 : C) S.X₂ :=
    { mid := S.X₁
      defl := (0 : S.X₁ ⟶ (0 : C))
      infl := S.f
      isDeflation_defl := QuillenQ.isDeflation_to_zero E S.X₁
      isInflation_infl := E.toConflationClass.isInflation_f hS }
  have hcomp : QuillenQ.homMk R₁ ≫ QuillenQ.homMk R₂ = QuillenQ.homMk RS := by
    rw [QuillenQ.homMk_comp_homMk_of_isPullback R₁ R₂ (isPullback_conflation_zero E hS),
      QuillenQ.homMk_eq_homMk_iff]
    refine ⟨{ iso := Iso.refl S.X₁, defl_comm := ?_, infl_comm := ?_ }⟩
    · change 𝟙 S.X₁ ≫ (0 : S.X₁ ⟶ (0 : C)) = (0 : S.X₁ ⟶ (0 : C)) ≫ 𝟙 (0 : C)
      simp
    · change 𝟙 S.X₁ ≫ S.f = S.f ≫ 𝟙 S.X₂
      simp
  have hfac : QuillenQ.homMk RS =
      QuillenQ.zeroDeflationHom E S.X₁ ≫
        QuillenQ.inflationHom S.f (E.toConflationClass.isInflation_f hS) :=
    QuillenQ.homMk_eq_deflationHom_comp_inflationHom RS
  exact hcomp.trans hfac

/-! ### 2. Fundamental Loops, Multiplicativity, Commutativity, and Loop Generation -/

/-- Canonical zero-inflation path `0 ⟶ X` in `FreeGroupoid (QuillenQ E)` induced by
`QuillenQ.zeroInflationHom E X`. -/
@[expose]
def zeroInflationPath (E : TauCeti.ExactStructure C) (X : C) :
    QuillenQ.basepoint E ⟶ FreeGroupoid.mk (QuillenQ.mkObj E X) :=
  FreeGroupoid.homMk (QuillenQ.zeroInflationHom E X)

/-- Canonical zero-deflation path `0 ⟶ X` in `FreeGroupoid (QuillenQ E)` induced by
`QuillenQ.zeroDeflationHom E X`. -/
@[expose]
def zeroDeflationPath (E : TauCeti.ExactStructure C) (X : C) :
    QuillenQ.basepoint E ⟶ FreeGroupoid.mk (QuillenQ.mkObj E X) :=
  FreeGroupoid.homMk (QuillenQ.zeroDeflationHom E X)

/-- Fundamental loop `ℓ(X) = vPath X ≫ (uPath X)⁻¹ ∈ QuillenQ.Pi1 E` attached to an object
`X : C`. -/
@[expose]
def fundamentalLoop (E : TauCeti.ExactStructure C) (X : C) : QuillenQ.Pi1 E :=
  zeroDeflationPath E X ≫ Groupoid.inv (zeroInflationPath E X)

/-- At `0 : C`, `zeroInflationPath E 0` equals the identity morphism at the basepoint. -/
@[simp]
theorem zeroInflationPath_zero (E : TauCeti.ExactStructure C) :
    (zeroInflationPath E (0 : C) : QuillenQ.basepoint E ⟶ QuillenQ.basepoint E) =
      𝟙 (QuillenQ.basepoint E) :=
  (congrArg FreeGroupoid.homMk (QuillenQ.zeroInflationHom_zero E)).trans
    ((FreeGroupoid.of (QuillenQ E)).map_id (QuillenQ.mkObj E (0 : C)))

/-- At `0 : C`, `zeroDeflationPath E 0` equals the identity morphism at the basepoint. -/
@[simp]
theorem zeroDeflationPath_zero (E : TauCeti.ExactStructure C) :
    (zeroDeflationPath E (0 : C) : QuillenQ.basepoint E ⟶ QuillenQ.basepoint E) =
      𝟙 (QuillenQ.basepoint E) :=
  (congrArg FreeGroupoid.homMk (QuillenQ.zeroDeflationHom_zero E)).trans
    ((FreeGroupoid.of (QuillenQ E)).map_id (QuillenQ.mkObj E (0 : C)))

/-- The fundamental loop of the zero object is the group identity `1 ∈ QuillenQ.Pi1 E`. -/
@[simp]
theorem fundamentalLoop_zero (E : TauCeti.ExactStructure C) :
    fundamentalLoop E (0 : C) = 1 := by
  have heq : zeroDeflationPath E (0 : C) = zeroInflationPath E (0 : C) :=
    congrArg FreeGroupoid.homMk
      ((QuillenQ.zeroDeflationHom_zero E).trans (QuillenQ.zeroInflationHom_zero E).symm)
  exact (congrArg (· ≫ Groupoid.inv (zeroInflationPath E (0 : C))) heq).trans
    (Groupoid.comp_inv (zeroInflationPath E (0 : C)))

private lemma zeroInflationPath_comp_inflationHom {E : TauCeti.ExactStructure C} {X Y : C}
    {i : X ⟶ Y} (hi : E.IsInflation i) :
    zeroInflationPath E X ≫ FreeGroupoid.homMk (QuillenQ.inflationHom i hi) =
      zeroInflationPath E Y :=
  ((FreeGroupoid.of (QuillenQ E)).map_comp _ _).symm.trans
    (congrArg FreeGroupoid.homMk (QuillenQ.zeroInflationHom_comp_inflationHom hi))

private lemma zeroDeflationPath_comp_deflationHom {E : TauCeti.ExactStructure C} {X Y : C}
    {p : Y ⟶ X} (hp : E.IsDeflation p) :
    zeroDeflationPath E X ≫ FreeGroupoid.homMk (QuillenQ.deflationHom p hp) =
      zeroDeflationPath E Y :=
  ((FreeGroupoid.of (QuillenQ E)).map_comp _ _).symm.trans
    (congrArg FreeGroupoid.homMk (QuillenQ.zeroDeflationHom_comp_deflationHom hp))

private lemma homMk_inflationHom_eq {E : TauCeti.ExactStructure C} {X Y : C} {i : X ⟶ Y}
    (hi : E.IsInflation i) :
    FreeGroupoid.homMk (QuillenQ.inflationHom i hi) =
      Groupoid.inv (zeroInflationPath E X) ≫ zeroInflationPath E Y := by
  rw [← zeroInflationPath_comp_inflationHom hi, ← Category.assoc, Groupoid.inv_comp,
    Category.id_comp]

private lemma homMk_deflationHom_eq {E : TauCeti.ExactStructure C} {X Y : C} {p : Y ⟶ X}
    (hp : E.IsDeflation p) :
    FreeGroupoid.homMk (QuillenQ.deflationHom p hp) =
      Groupoid.inv (zeroDeflationPath E X) ≫ zeroDeflationPath E Y := by
  rw [← zeroDeflationPath_comp_deflationHom hp, ← Category.assoc, Groupoid.inv_comp,
    Category.id_comp]

private lemma fundamentalLoop_inv_eq (E : TauCeti.ExactStructure C) (X : C) :
    (fundamentalLoop E X)⁻¹ =
      (zeroInflationPath E X ≫ Groupoid.inv (zeroDeflationPath E X) : QuillenQ.Pi1 E) := by
  symm
  apply mul_eq_one_iff_eq_inv.mp
  change (zeroInflationPath E X ≫ Groupoid.inv (zeroDeflationPath E X)) ≫
    (zeroDeflationPath E X ≫ Groupoid.inv (zeroInflationPath E X)) = 𝟙 (QuillenQ.basepoint E)
  rw [Category.assoc, ← Category.assoc (Groupoid.inv (zeroDeflationPath E X)),
    Groupoid.inv_comp, Category.id_comp, Groupoid.comp_inv]

/-- Pre-abelian conflation identity: for every `E`-conflation `S : X₁ ↣ X₂ ↠ X₃`,
`fundamentalLoop E S.X₂ = fundamentalLoop E S.X₃ * fundamentalLoop E S.X₁` before establishing
commutativity of `QuillenQ.Pi1 E`. -/
theorem fundamentalLoop_conflation_rev (E : TauCeti.ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) :
    fundamentalLoop E S.X₂ = fundamentalLoop E S.X₃ * fundamentalLoop E S.X₁ := by
  have hrel : zeroInflationPath E S.X₃ ≫
        FreeGroupoid.homMk (QuillenQ.deflationHom S.g (E.toConflationClass.isDeflation_g hS)) =
      zeroDeflationPath E S.X₁ ≫
        FreeGroupoid.homMk (QuillenQ.inflationHom S.f (E.toConflationClass.isInflation_f hS)) := by
    have hmap := congrArg FreeGroupoid.homMk (zeroInflationHom_comp_deflationHom_eq E hS)
    exact (((FreeGroupoid.of (QuillenQ E)).map_comp _ _).symm.trans hmap).trans
      ((FreeGroupoid.of (QuillenQ E)).map_comp _ _)
  rw [homMk_deflationHom_eq, homMk_inflationHom_eq] at hrel
  have hrel' := hrel =≫ Groupoid.inv (zeroInflationPath E S.X₂)
  simp only [Category.assoc, Groupoid.comp_inv, Category.comp_id] at hrel'
  have hmul : (fundamentalLoop E S.X₃)⁻¹ * fundamentalLoop E S.X₂ = fundamentalLoop E S.X₁ := by
    rw [fundamentalLoop_inv_eq]
    change (zeroInflationPath E S.X₃ ≫ Groupoid.inv (zeroDeflationPath E S.X₃)) ≫
      (zeroDeflationPath E S.X₂ ≫ Groupoid.inv (zeroInflationPath E S.X₂)) =
      zeroDeflationPath E S.X₁ ≫ Groupoid.inv (zeroInflationPath E S.X₁)
    simpa only [Category.assoc] using hrel'
  rw [← hmul, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Isomorphic objects of `C` define equal fundamental loops in `QuillenQ.Pi1 E`. -/
theorem fundamentalLoop_congr (E : TauCeti.ExactStructure C) {X Y : C} (e : X ≅ Y) :
    fundamentalLoop E X = fundamentalLoop E Y := by
  have hS : E.Conflation (ShortComplex.mk e.hom (0 : Y ⟶ (0 : C)) Limits.comp_zero) :=
    E.conflation_of_splitting
      (ShortComplex.Splitting.ofIsIsoOfIsZero _ inferInstance (isZero_zero C))
  have h : fundamentalLoop E Y = fundamentalLoop E (0 : C) * fundamentalLoop E X :=
    fundamentalLoop_conflation_rev E hS
  rw [fundamentalLoop_zero, one_mul] at h
  exact h.symm

/-- Pairwise commutativity of fundamental loops: for all `X, Z : C`,
`fundamentalLoop E X * fundamentalLoop E Z = fundamentalLoop E Z * fundamentalLoop E X`. -/
theorem fundamentalLoop_mul_comm (E : TauCeti.ExactStructure C) (X Z : C) :
    fundamentalLoop E X * fundamentalLoop E Z = fundamentalLoop E Z * fundamentalLoop E X := by
  have hXZ : fundamentalLoop E (X ⊞ Z) = fundamentalLoop E Z * fundamentalLoop E X :=
    fundamentalLoop_conflation_rev E (E.conflation_biprodShortComplex X Z)
  have hZX : fundamentalLoop E (Z ⊞ X) = fundamentalLoop E X * fundamentalLoop E Z :=
    fundamentalLoop_conflation_rev E (E.conflation_biprodShortComplex Z X)
  have hbr : fundamentalLoop E (X ⊞ Z) = fundamentalLoop E (Z ⊞ X) :=
    fundamentalLoop_congr E (biprod.braiding X Z)
  exact hZX.symm.trans (hbr.symm.trans hXZ)

/-- Biproduct multiplicativity of fundamental loops. -/
@[simp]
theorem fundamentalLoop_biprod (E : TauCeti.ExactStructure C) (X Z : C) :
    fundamentalLoop E (X ⊞ Z) = fundamentalLoop E X * fundamentalLoop E Z := by
  rw [fundamentalLoop_conflation_rev E (E.conflation_biprodShortComplex X Z),
    fundamentalLoop_mul_comm]

/-- **Conflation multiplicativity of fundamental loops**: for every `E`-conflation
`S : X₁ ↣ X₂ ↠ X₃`, `fundamentalLoop E S.X₂ = fundamentalLoop E S.X₁ * fundamentalLoop E S.X₃`. -/
theorem fundamentalLoop_conflation (E : TauCeti.ExactStructure C) {S : ShortComplex C}
    (hS : E.Conflation S) :
    fundamentalLoop E S.X₂ = fundamentalLoop E S.X₁ * fundamentalLoop E S.X₃ := by
  rw [fundamentalLoop_conflation_rev E hS, fundamentalLoop_mul_comm]

/-- Conjugating a localized roof morphism `FreeGroupoid.homMk (QuillenQ.homMk R)` by the spanning
tree `{zeroInflationPath E Z}` produces `(fundamentalLoop E X)⁻¹ * fundamentalLoop E R.mid`. -/
theorem zeroInflationPath_conj_homMk (E : TauCeti.ExactStructure C) {X Y : C}
    (R : QuillenRoof E X Y) :
    (zeroInflationPath E X ≫ FreeGroupoid.homMk (QuillenQ.homMk R) ≫
        Groupoid.inv (zeroInflationPath E Y) : QuillenQ.Pi1 E) =
      (fundamentalLoop E X)⁻¹ * fundamentalLoop E R.mid := by
  have hR : FreeGroupoid.homMk (QuillenQ.homMk R) =
      (Groupoid.inv (zeroDeflationPath E X) ≫ zeroDeflationPath E R.mid) ≫
        (Groupoid.inv (zeroInflationPath E R.mid) ≫ zeroInflationPath E Y) :=
    ((congrArg FreeGroupoid.homMk (QuillenQ.homMk_eq_deflationHom_comp_inflationHom R)).trans
      ((FreeGroupoid.of (QuillenQ E)).map_comp _ _)).trans
      (congrArg₂ CategoryStruct.comp (homMk_deflationHom_eq R.isDeflation_defl)
        (homMk_inflationHom_eq R.isInflation_infl))
  rw [fundamentalLoop_inv_eq]
  change zeroInflationPath E X ≫ FreeGroupoid.homMk (QuillenQ.homMk R) ≫
      Groupoid.inv (zeroInflationPath E Y) =
    (zeroInflationPath E X ≫ Groupoid.inv (zeroDeflationPath E X)) ≫
      (zeroDeflationPath E R.mid ≫ Groupoid.inv (zeroInflationPath E R.mid))
  rw [hR]
  simp only [Category.assoc, Groupoid.comp_inv, Category.comp_id]

private def spanningPath (E : TauCeti.ExactStructure C) (x : FreeGroupoid (QuillenQ E)) :
    QuillenQ.basepoint E ⟶ x :=
  zeroInflationPath E x.as.as.obj

private def conjLoop (E : TauCeti.ExactStructure C) {x y : FreeGroupoid (QuillenQ E)}
    (f : x ⟶ y) : QuillenQ.Pi1 E :=
  spanningPath E x ≫ f ≫ Groupoid.inv (spanningPath E y)

private lemma conjLoop_comp (E : TauCeti.ExactStructure C)
    {x y z : FreeGroupoid (QuillenQ E)} (f : x ⟶ y) (g : y ⟶ z) :
    conjLoop E (f ≫ g) = conjLoop E f * conjLoop E g := by
  symm
  change (spanningPath E x ≫ f ≫ Groupoid.inv (spanningPath E y)) ≫
      (spanningPath E y ≫ g ≫ Groupoid.inv (spanningPath E z)) =
    spanningPath E x ≫ (f ≫ g) ≫ Groupoid.inv (spanningPath E z)
  rw [Category.assoc, Category.assoc,
    ← Category.assoc (Groupoid.inv (spanningPath E y)),
    Groupoid.inv_comp, Category.id_comp, Category.assoc]

private lemma conjLoop_inv (E : TauCeti.ExactStructure C)
    {x y : FreeGroupoid (QuillenQ E)} (f : x ⟶ y) :
    conjLoop E (CategoryTheory.inv f) = (conjLoop E f)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  change (spanningPath E y ≫ CategoryTheory.inv f ≫ Groupoid.inv (spanningPath E x)) ≫
      (spanningPath E x ≫ f ≫ Groupoid.inv (spanningPath E y)) =
    𝟙 (QuillenQ.basepoint E)
  rw [Category.assoc, Category.assoc,
    ← Category.assoc (Groupoid.inv (spanningPath E x)),
    Groupoid.inv_comp, Category.id_comp,
    ← Category.assoc (CategoryTheory.inv f), IsIso.inv_hom_id, Category.id_comp,
    Groupoid.comp_inv]

private lemma conjLoop_mem_closure (E : TauCeti.ExactStructure C)
    {x y : FreeGroupoid (QuillenQ E)} (f : x ⟶ y) :
    conjLoop E f ∈ Subgroup.closure (Set.range (fundamentalLoop E)) := by
  induction f using FreeGroupoid.hom_rec with
  | homMk g =>
    rename_i x₀ y₀
    cases x₀ with | mk X =>
    cases y₀ with | mk Y =>
    refine QuillenQ.hom_induction
      (motive := fun h : QuillenQ.mkObj E X ⟶ QuillenQ.mkObj E Y ↦
        conjLoop E (FreeGroupoid.homMk h) ∈ Subgroup.closure (Set.range (fundamentalLoop E)))
      (fun R ↦ ?_) g
    have hconj : conjLoop E (FreeGroupoid.homMk (QuillenQ.homMk R)) =
        (fundamentalLoop E X)⁻¹ * fundamentalLoop E R.mid :=
      zeroInflationPath_conj_homMk E R
    rw [hconj]
    exact mul_mem (inv_mem (Subgroup.subset_closure ⟨X, rfl⟩))
      (Subgroup.subset_closure ⟨R.mid, rfl⟩)
  | inv f hf =>
    rw [conjLoop_inv]
    exact inv_mem hf
  | comp f g hf hg =>
    rw [conjLoop_comp]
    exact mul_mem hf hg

/-- **Loop generation of `π₁(BQ(E), 0)`**: the fundamental loops `{fundamentalLoop E X | X : C}`
generate the entire vertex group `QuillenQ.Pi1 E`. -/
theorem closure_range_fundamentalLoop (E : TauCeti.ExactStructure C) :
    Subgroup.closure (Set.range (fundamentalLoop E)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro γ
  have hmem := conjLoop_mem_closure E (x := QuillenQ.basepoint E) (y := QuillenQ.basepoint E) γ
  have hγ : conjLoop E (x := QuillenQ.basepoint E) (y := QuillenQ.basepoint E) γ = γ := by
    let γ' : QuillenQ.basepoint E ⟶ QuillenQ.basepoint E := γ
    change spanningPath E (QuillenQ.basepoint E) ≫ γ' ≫
        Groupoid.inv (spanningPath E (QuillenQ.basepoint E)) = γ'
    have hbase : spanningPath E (QuillenQ.basepoint E) = 𝟙 (QuillenQ.basepoint E) :=
      zeroInflationPath_zero E
    have hinv_id : Groupoid.inv (𝟙 (QuillenQ.basepoint E)) = 𝟙 (QuillenQ.basepoint E) := by
      rw [← Category.comp_id (Groupoid.inv (𝟙 (QuillenQ.basepoint E))), Groupoid.inv_comp]
    rw [hbase, Category.id_comp, hinv_id, Category.comp_id]
  rwa [hγ] at hmem

private def centralizerSubgroup {G : Type*} [Group G] (g : G) : Subgroup G where
  carrier := {x | g * x = x * g}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change g * (a * b) = (a * b) * g
    rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  inv_mem' {a} ha := by
    change g * a⁻¹ = a⁻¹ * g
    have h1 : a⁻¹ * (g * a) * a⁻¹ = a⁻¹ * (a * g) * a⁻¹ := by rw [ha]
    have h2 : a⁻¹ * g = g * a⁻¹ := by simpa [mul_assoc] using h1
    exact h2.symm

/-- Every two elements of `QuillenQ.Pi1 E` commute. -/
theorem pi1_mul_comm (E : TauCeti.ExactStructure C) (α β : QuillenQ.Pi1 E) :
    α * β = β * α := by
  have hgen_comm : ∀ (X : C) (γ : QuillenQ.Pi1 E),
      fundamentalLoop E X * γ = γ * fundamentalLoop E X := by
    intro X γ
    have hle : Subgroup.closure (Set.range (fundamentalLoop E)) ≤
        centralizerSubgroup (fundamentalLoop E X) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨Z, rfl⟩
      exact fundamentalLoop_mul_comm E X Z
    rw [closure_range_fundamentalLoop E] at hle
    exact hle (Subgroup.mem_top γ)
  have hle_β : Subgroup.closure (Set.range (fundamentalLoop E)) ≤ centralizerSubgroup β := by
    rw [Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    exact (hgen_comm X β).symm
  rw [closure_range_fundamentalLoop E] at hle_β
  exact (hle_β (Subgroup.mem_top α)).symm

/-- Canonical `CommGroup` structure on `QuillenQ.Pi1 E` extending `QuillenQ.instGroupPi1 E`. -/
@[instance_reducible]
def commGroupPi1 (E : TauCeti.ExactStructure C) : CommGroup (QuillenQ.Pi1 E) :=
  { QuillenQ.instGroupPi1 E with mul_comm := pi1_mul_comm E }

end ConflationAndLoops

/-! ### 3. Difference Functor `Q(E) ⥤ SingleObj K₀(E)` and Fundamental Group Isomorphism -/

section ExactK0Equivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

/-- The difference functor `QuillenQ E ⥤ SingleObj (Multiplicative (TauCeti.ExactK0 E))` sending
every object to `SingleObj.star _` and every roof class `[X ↞ M ↣ Y]` to
`Multiplicative.ofAdd ([M] - [X])`. -/
def quillenQToK0SingleObj (E : TauCeti.ExactStructure C) :
    QuillenQ E ⥤ CategoryTheory.SingleObj (Multiplicative (TauCeti.ExactK0 E)) where
  obj _ := CategoryTheory.SingleObj.star (Multiplicative (TauCeti.ExactK0 E))
  map {X Y} f :=
    Quotient.lift
      (fun R : QuillenRoof E X.obj Y.obj ↦
        Multiplicative.ofAdd ((TauCeti.ExactK0.of R.mid : TauCeti.ExactK0 E) -
          TauCeti.ExactK0.of X.obj))
      (fun R₁ R₂ h ↦ by
        obtain ⟨e⟩ := h
        simp only [TauCeti.ExactK0.of_congr e.iso])
      f
  map_id X := by
    cases X with | mk X₀ =>
    change Multiplicative.ofAdd
        ((TauCeti.ExactK0.of (QuillenRoof.id E X₀).mid : TauCeti.ExactK0 E) -
          TauCeti.ExactK0.of X₀) =
      (1 : Multiplicative (TauCeti.ExactK0 E))
    rw [QuillenRoof.id_mid, sub_self, ofAdd_zero]
  map_comp {X Y Z} f g := by
    cases X with | mk X₀ =>
    cases Y with | mk Y₀ =>
    cases Z with | mk Z₀ =>
    let mapFn : ∀ {A B : C}, (QuillenQ.mkObj E A ⟶ QuillenQ.mkObj E B) →
        Multiplicative (TauCeti.ExactK0 E) := fun {A B} h ↦
      Quotient.lift
        (fun R : QuillenRoof E A B ↦
          Multiplicative.ofAdd ((TauCeti.ExactK0.of R.mid : TauCeti.ExactK0 E) -
            TauCeti.ExactK0.of A))
        (fun R₁ R₂ hr ↦ by
          obtain ⟨e⟩ := hr
          simp only [TauCeti.ExactK0.of_congr e.iso])
        h
    change mapFn (f ≫ g) = mapFn g * mapFn f
    refine QuillenQ.hom_induction
      (motive := fun f' : QuillenQ.mkObj E X₀ ⟶ QuillenQ.mkObj E Y₀ ↦
        mapFn (f' ≫ g) = mapFn g * mapFn f')
      (fun R₁ ↦ ?_) f
    refine QuillenQ.hom_induction
      (motive := fun g' : QuillenQ.mkObj E Y₀ ⟶ QuillenQ.mkObj E Z₀ ↦
        mapFn (QuillenQ.homMk R₁ ≫ g') = mapFn g' * mapFn (QuillenQ.homMk R₁))
      (fun R₂ ↦ ?_) g
    let hpb : HasPullback R₂.defl R₁.infl :=
      E.hasPullbacks_deflations.hasPullback R₁.infl R₂.isDeflation_defl
    let sq : IsPullback (pullback.fst R₂.defl R₁.infl) (pullback.snd R₂.defl R₁.infl)
        R₂.defl R₁.infl :=
      IsPullback.of_hasPullback R₂.defl R₁.infl
    rw [QuillenQ.homMk_comp_homMk_of_isPullback R₁ R₂ sq]
    obtain ⟨K₂, k₂, hk₂, hS₂⟩ :=
      (TauCeti.ConflationClass.isDeflation_iff E.toConflationClass R₂.defl).mp R₂.isDeflation_defl
    have hbase : E.Conflation (TauCeti.baseChange (ShortComplex.mk k₂ R₂.defl hk₂) sq) :=
      E.conflation_baseChange hS₂ sq
    have hR₂ : (TauCeti.ExactK0.of R₂.mid : TauCeti.ExactK0 E) =
        TauCeti.ExactK0.of K₂ + TauCeti.ExactK0.of Y₀ :=
      TauCeti.ExactK0.of_conflation hS₂
    have hP : (TauCeti.ExactK0.of (pullback R₂.defl R₁.infl) : TauCeti.ExactK0 E) =
        TauCeti.ExactK0.of K₂ + TauCeti.ExactK0.of R₁.mid := by
      simpa only [TauCeti.baseChange_X₁, TauCeti.baseChange_X₂, TauCeti.baseChange_X₃] using
        (TauCeti.ExactK0.of_conflation hbase : (_ : TauCeti.ExactK0 E) = _)
    change Multiplicative.ofAdd
        ((TauCeti.ExactK0.of (pullback R₂.defl R₁.infl) : TauCeti.ExactK0 E) -
          TauCeti.ExactK0.of X₀) =
      Multiplicative.ofAdd
          ((TauCeti.ExactK0.of R₂.mid : TauCeti.ExactK0 E) - TauCeti.ExactK0.of Y₀) *
        Multiplicative.ofAdd
          ((TauCeti.ExactK0.of R₁.mid : TauCeti.ExactK0 E) - TauCeti.ExactK0.of X₀)
    rw [← ofAdd_add, hP, hR₂, add_sub_cancel_right, add_sub_assoc]

/-- Underlying monoid element of any morphism `f : x ⟶ y` in `CategoryTheory.SingleObj M`. -/
def singleObjHomVal {M : Type*} {x y : CategoryTheory.SingleObj M} (f : x ⟶ y) : M :=
  f

/-- Identity morphism in `CategoryTheory.SingleObj M` has underlying value `1 : M`. -/
@[simp]
theorem singleObjHomVal_id {M : Type*} [Monoid M] (x : CategoryTheory.SingleObj M) :
    singleObjHomVal (𝟙 x) = (1 : M) := by
  rfl

/-- Composition in `CategoryTheory.SingleObj M` multiplies underlying values in reverse order. -/
@[simp]
theorem singleObjHomVal_comp {M : Type*} [Monoid M] {x y z : CategoryTheory.SingleObj M}
    (f : x ⟶ y) (g : y ⟶ z) :
    singleObjHomVal (f ≫ g) = singleObjHomVal g * singleObjHomVal f := by
  rfl

/-- Evaluating `quillenQToK0SingleObj E` on `QuillenQ.homMk R` returns
`Multiplicative.ofAdd ([R.mid] - [X])`. -/
@[simp]
theorem singleObjHomVal_quillenQToK0SingleObj_map_homMk (E : TauCeti.ExactStructure C) {X Y : C}
    (R : QuillenRoof E X Y) :
    singleObjHomVal ((quillenQToK0SingleObj E).map (QuillenQ.homMk R)) =
      Multiplicative.ofAdd
        ((TauCeti.ExactK0.of R.mid : TauCeti.ExactK0 E) - TauCeti.ExactK0.of X) := by
  rfl

/-- Canonical group homomorphism `QuillenQ.Pi1 E →* Multiplicative (TauCeti.ExactK0 E)` obtained
by lifting `quillenQToK0SingleObj E` to `FreeGroupoid (QuillenQ E)` and restricting to the vertex
group at `QuillenQ.basepoint E`. -/
@[expose]
def pi1ToExactK0MulHom (E : TauCeti.ExactStructure C) :
    QuillenQ.Pi1 E →* Multiplicative (TauCeti.ExactK0 E) where
  toFun γ := singleObjHomVal ((FreeGroupoid.lift (quillenQToK0SingleObj E)).map γ)
  map_one' := by
    change singleObjHomVal ((FreeGroupoid.lift (quillenQToK0SingleObj E)).map
      (𝟙 (QuillenQ.basepoint E))) = 1
    rw [(FreeGroupoid.lift (quillenQToK0SingleObj E)).map_id, singleObjHomVal_id]
  map_mul' α β := by
    let L := FreeGroupoid.lift (quillenQToK0SingleObj E)
    let α' : QuillenQ.basepoint E ⟶ QuillenQ.basepoint E := α
    let β' : QuillenQ.basepoint E ⟶ QuillenQ.basepoint E := β
    change singleObjHomVal (L.map (α' ≫ β')) =
      singleObjHomVal (L.map α') * singleObjHomVal (L.map β')
    rw [L.map_comp, singleObjHomVal_comp, mul_comm]

/-- On the fundamental loop of any object `X : C`, `pi1ToExactK0MulHom E` recovers the
Grothendieck class `Multiplicative.ofAdd (TauCeti.ExactK0.of X)`. -/
@[simp]
theorem pi1ToExactK0MulHom_fundamentalLoop (E : TauCeti.ExactStructure C) (X : C) :
    pi1ToExactK0MulHom E (fundamentalLoop E X) =
      Multiplicative.ofAdd (TauCeti.ExactK0.of X) := by
  let L := FreeGroupoid.lift (quillenQToK0SingleObj E)
  let ℓ : QuillenQ.basepoint E ⟶ QuillenQ.basepoint E := fundamentalLoop E X
  have hloop : ℓ ≫ zeroInflationPath E X = zeroDeflationPath E X := by
    change (zeroDeflationPath E X ≫ Groupoid.inv (zeroInflationPath E X)) ≫
      zeroInflationPath E X = zeroDeflationPath E X
    rw [Category.assoc, Groupoid.inv_comp, Category.comp_id]
  have hmap : singleObjHomVal (L.map (zeroInflationPath E X)) *
      pi1ToExactK0MulHom E (fundamentalLoop E X) =
      singleObjHomVal (L.map (zeroDeflationPath E X)) := by
    have h1 := congrArg (fun p ↦ singleObjHomVal (L.map p)) hloop
    rwa [L.map_comp, singleObjHomVal_comp] at h1
  have hu : singleObjHomVal (L.map (zeroInflationPath E X)) = 1 := by
    have hlift : singleObjHomVal (L.map (zeroInflationPath E X)) =
        singleObjHomVal ((quillenQToK0SingleObj E).map (QuillenQ.zeroInflationHom E X)) :=
      congrArg singleObjHomVal
        (FreeGroupoid.lift_map_homMk (quillenQToK0SingleObj E) (QuillenQ.zeroInflationHom E X))
    rw [hlift]
    change singleObjHomVal ((quillenQToK0SingleObj E).map
        (QuillenQ.homMk (QuillenRoof.ofInflation (0 : (0 : C) ⟶ X)
          (QuillenQ.isInflation_zero_to E X)))) = 1
    rw [singleObjHomVal_quillenQToK0SingleObj_map_homMk, QuillenRoof.ofInflation_mid,
      sub_self, ofAdd_zero]
  have hv : singleObjHomVal (L.map (zeroDeflationPath E X)) =
      Multiplicative.ofAdd (TauCeti.ExactK0.of X) := by
    have hlift : singleObjHomVal (L.map (zeroDeflationPath E X)) =
        singleObjHomVal ((quillenQToK0SingleObj E).map (QuillenQ.zeroDeflationHom E X)) :=
      congrArg singleObjHomVal
        (FreeGroupoid.lift_map_homMk (quillenQToK0SingleObj E) (QuillenQ.zeroDeflationHom E X))
    rw [hlift]
    change singleObjHomVal ((quillenQToK0SingleObj E).map
        (QuillenQ.homMk (QuillenRoof.ofDeflation (0 : X ⟶ (0 : C))
          (QuillenQ.isDeflation_to_zero E X)))) = _
    rw [singleObjHomVal_quillenQToK0SingleObj_map_homMk, QuillenRoof.ofDeflation_mid,
      TauCeti.ExactK0.of_zero, sub_zero]
  rw [hu, one_mul, hv] at hmap
  exact hmap

section InverseLift

attribute [local instance] commGroupPi1

/-- Universal additive homomorphism `TauCeti.ExactK0 E →+ Additive (QuillenQ.Pi1 E)` sending
`[X]` to `Additive.ofMul (fundamentalLoop E X)`. -/
def exactK0ToAdditivePi1AddHom (E : TauCeti.ExactStructure C) :
    TauCeti.ExactK0 E →+ Additive (QuillenQ.Pi1 E) :=
  TauCeti.ExactK0.lift
    { obj := fun X ↦ Additive.ofMul (fundamentalLoop E X)
      map_conflation := fun {_} hS ↦ by
        rw [fundamentalLoop_conflation E hS, ofMul_mul] }

/-- Evaluating `exactK0ToAdditivePi1AddHom E` on `[X]` returns
`Additive.ofMul (fundamentalLoop E X)`. -/
@[simp]
theorem exactK0ToAdditivePi1AddHom_of (E : TauCeti.ExactStructure C) (X : C) :
    exactK0ToAdditivePi1AddHom E (TauCeti.ExactK0.of X) =
      Additive.ofMul (fundamentalLoop E X) :=
  TauCeti.ExactK0.lift_of _ X

end InverseLift

/-- Multiplicative homomorphism `Multiplicative (TauCeti.ExactK0 E) →* QuillenQ.Pi1 E` sending
`Multiplicative.ofAdd [X]` to `fundamentalLoop E X`. -/
def exactK0ToPi1MulHom (E : TauCeti.ExactStructure C) :
    Multiplicative (TauCeti.ExactK0 E) →* QuillenQ.Pi1 E where
  toFun z := Additive.toMul (exactK0ToAdditivePi1AddHom E (Multiplicative.toAdd z))
  map_one' := by
    rw [toAdd_one, map_zero, toMul_zero]
  map_mul' x y := by
    rw [toAdd_mul, map_add, toMul_add]

/-- Evaluating `exactK0ToPi1MulHom E` on `Multiplicative.ofAdd (TauCeti.ExactK0.of X)` returns
`fundamentalLoop E X`. -/
@[simp]
theorem exactK0ToPi1MulHom_ofAdd_of (E : TauCeti.ExactStructure C) (X : C) :
    exactK0ToPi1MulHom E (Multiplicative.ofAdd (TauCeti.ExactK0.of X)) =
      fundamentalLoop E X := by
  change Additive.toMul (exactK0ToAdditivePi1AddHom E (TauCeti.ExactK0.of X)) = _
  rw [exactK0ToAdditivePi1AddHom_of, toMul_ofMul]

/-- `exactK0ToPi1MulHom E` is a left inverse to `pi1ToExactK0MulHom E` on `QuillenQ.Pi1 E`. -/
@[simp]
theorem exactK0ToPi1MulHom_pi1ToExactK0MulHom (E : TauCeti.ExactStructure C)
    (γ : QuillenQ.Pi1 E) :
    exactK0ToPi1MulHom E (pi1ToExactK0MulHom E γ) = γ := by
  let φ : QuillenQ.Pi1 E →* QuillenQ.Pi1 E :=
    (exactK0ToPi1MulHom E).comp (pi1ToExactK0MulHom E)
  let eqSub : Subgroup (QuillenQ.Pi1 E) :=
    { carrier := {x | φ x = x}
      one_mem' := map_one φ
      mul_mem' := fun {a b} ha hb ↦ by
        change φ (a * b) = a * b
        rw [map_mul, ha, hb]
      inv_mem' := fun {a} ha ↦ by
        change φ a⁻¹ = a⁻¹
        rw [map_inv, ha] }
  have hle : Subgroup.closure (Set.range (fundamentalLoop E)) ≤ eqSub := by
    rw [Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    change exactK0ToPi1MulHom E (pi1ToExactK0MulHom E (fundamentalLoop E X)) =
      fundamentalLoop E X
    rw [pi1ToExactK0MulHom_fundamentalLoop, exactK0ToPi1MulHom_ofAdd_of]
  rw [closure_range_fundamentalLoop E] at hle
  exact hle (Subgroup.mem_top γ)

/-- `exactK0ToPi1MulHom E` is a right inverse to `pi1ToExactK0MulHom E` on
`Multiplicative (TauCeti.ExactK0 E)`. -/
@[simp]
theorem pi1ToExactK0MulHom_exactK0ToPi1MulHom (E : TauCeti.ExactStructure C)
    (z : Multiplicative (TauCeti.ExactK0 E)) :
    pi1ToExactK0MulHom E (exactK0ToPi1MulHom E z) = z := by
  let ψ : TauCeti.ExactK0 E →+ TauCeti.ExactK0 E :=
    { toFun := fun x ↦
        Multiplicative.toAdd (pi1ToExactK0MulHom E (exactK0ToPi1MulHom E (Multiplicative.ofAdd x)))
      map_zero' := by
        rw [ofAdd_zero, map_one, map_one, toAdd_one]
      map_add' := fun x y ↦ by
        rw [ofAdd_add, map_mul, map_mul, toAdd_mul] }
  have hψ : ψ = AddMonoidHom.id (TauCeti.ExactK0 E) := by
    refine TauCeti.ExactK0.hom_ext fun X ↦ ?_
    change Multiplicative.toAdd
        (pi1ToExactK0MulHom E (exactK0ToPi1MulHom E
          (Multiplicative.ofAdd (TauCeti.ExactK0.of X)))) =
      TauCeti.ExactK0.of X
    rw [exactK0ToPi1MulHom_ofAdd_of, pi1ToExactK0MulHom_fundamentalLoop, toAdd_ofAdd]
  have hz := DFunLike.congr_fun hψ (Multiplicative.toAdd z)
  exact Multiplicative.toAdd.injective hz

/-- **Quillen's Fundamental Group Theorem (multiplicative form)**: for every essentially small
exact category `(C, E)`, `pi1ToExactK0MulHom E` and `exactK0ToPi1MulHom E` form a canonical
group isomorphism `QuillenQ.Pi1 E ≃* Multiplicative (TauCeti.ExactK0 E)`. -/
@[expose]
def pi1MulEquivMultiplicativeExactK0 (E : TauCeti.ExactStructure C) :
    QuillenQ.Pi1 E ≃* Multiplicative (TauCeti.ExactK0 E) where
  toFun := pi1ToExactK0MulHom E
  invFun := exactK0ToPi1MulHom E
  left_inv := exactK0ToPi1MulHom_pi1ToExactK0MulHom E
  right_inv := pi1ToExactK0MulHom_exactK0ToPi1MulHom E
  map_mul' := map_mul (pi1ToExactK0MulHom E)

/-- Applying `pi1MulEquivMultiplicativeExactK0 E` evaluates `pi1ToExactK0MulHom E`. -/
@[simp]
theorem pi1MulEquivMultiplicativeExactK0_apply (E : TauCeti.ExactStructure C)
    (γ : QuillenQ.Pi1 E) :
    pi1MulEquivMultiplicativeExactK0 E γ = pi1ToExactK0MulHom E γ := by
  rfl

/-- Applying `(pi1MulEquivMultiplicativeExactK0 E).symm` evaluates `exactK0ToPi1MulHom E`. -/
@[simp]
theorem pi1MulEquivMultiplicativeExactK0_symm_apply (E : TauCeti.ExactStructure C)
    (z : Multiplicative (TauCeti.ExactK0 E)) :
    (pi1MulEquivMultiplicativeExactK0 E).symm z = exactK0ToPi1MulHom E z := by
  rfl

/-- **Quillen's Fundamental Group Theorem (additive form)**: canonical additive group isomorphism
`Additive (QuillenQ.Pi1 E) ≃+ TauCeti.ExactK0 E` sending `Additive.ofMul (fundamentalLoop E X)`
to `TauCeti.ExactK0.of X`. -/
@[expose]
def additivePi1EquivExactK0 (E : TauCeti.ExactStructure C) :
    Additive (QuillenQ.Pi1 E) ≃+ TauCeti.ExactK0 E where
  toFun a := Multiplicative.toAdd (pi1MulEquivMultiplicativeExactK0 E (Additive.toMul a))
  invFun x := Additive.ofMul ((pi1MulEquivMultiplicativeExactK0 E).symm (Multiplicative.ofAdd x))
  left_inv a := by simp
  right_inv x := by simp
  map_add' a b := by
    change Multiplicative.toAdd
      (pi1MulEquivMultiplicativeExactK0 E (Additive.toMul a * Additive.toMul b)) = _
    rw [map_mul, toAdd_mul]

/-- Evaluating `additivePi1EquivExactK0 E` on `Additive.ofMul (fundamentalLoop E X)` returns
`TauCeti.ExactK0.of X`. -/
@[simp]
theorem additivePi1EquivExactK0_ofMul_fundamentalLoop (E : TauCeti.ExactStructure C) (X : C) :
    additivePi1EquivExactK0 E (Additive.ofMul (fundamentalLoop E X)) =
      TauCeti.ExactK0.of X := by
  change Multiplicative.toAdd
    (pi1ToExactK0MulHom E (fundamentalLoop E X)) = _
  rw [pi1ToExactK0MulHom_fundamentalLoop, toAdd_ofAdd]

/-- Evaluating `(additivePi1EquivExactK0 E).symm` on `TauCeti.ExactK0.of X` returns
`Additive.ofMul (fundamentalLoop E X)`. -/
@[simp]
theorem additivePi1EquivExactK0_symm_of (E : TauCeti.ExactStructure C) (X : C) :
    (additivePi1EquivExactK0 E).symm (TauCeti.ExactK0.of X) =
      Additive.ofMul (fundamentalLoop E X) := by
  change Additive.ofMul
    (exactK0ToPi1MulHom E (Multiplicative.ofAdd (TauCeti.ExactK0.of X))) = _
  rw [exactK0ToPi1MulHom_ofAdd_of]

end ExactK0Equivalence

/-! ### 4. Concrete Instantiations over Local Rings, `ℚ`, and `ℤ` -/

section ConcreteRings

/-- Over any local commutative ring `S`, Quillen's fundamental group of finitely generated
projective `S`-modules is canonically isomorphic to `Multiplicative ℤ` via module rank. -/
def pi1LocalRingMulEquiv (S : Type u) [CommRing S] [IsLocalRing S] :
    QuillenQ.Pi1 (TauCeti.finiteProjectiveModulesExactStructure S) ≃* Multiplicative ℤ :=
  (pi1MulEquivMultiplicativeExactK0.{u, u, u + 1}
      (TauCeti.finiteProjectiveModulesExactStructure S)).trans
    (AddEquiv.toMultiplicative (TauCeti.projectiveFinrankEquivOfLocalRing S))

/-- `pi1LocalRingMulEquiv S` sends the fundamental loop of the rank-one free module
`TauCeti.freeUnitObj S` to `Multiplicative.ofAdd 1`. -/
@[simp]
theorem pi1LocalRingMulEquiv_fundamentalLoop_freeUnitObj (S : Type u) [CommRing S]
    [IsLocalRing S] :
    pi1LocalRingMulEquiv S
        (fundamentalLoop (TauCeti.finiteProjectiveModulesExactStructure S)
          (TauCeti.freeUnitObj S)) =
      Multiplicative.ofAdd (1 : ℤ) := by
  have hrank : TauCeti.projectiveFinrankEquivOfLocalRing S
      (TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj S)) = 1 := by
    have hsymm := (TauCeti.projectiveFinrankEquivOfLocalRing S).apply_symm_apply 1
    rwa [TauCeti.projectiveFinrankEquivOfLocalRing_symm_apply, TauCeti.freeClassHom_one] at hsymm
  change AddEquiv.toMultiplicative (TauCeti.projectiveFinrankEquivOfLocalRing S)
      (pi1ToExactK0MulHom.{u, u, u + 1} (TauCeti.finiteProjectiveModulesExactStructure S)
        (fundamentalLoop (TauCeti.finiteProjectiveModulesExactStructure S)
          (TauCeti.freeUnitObj S))) =
    Multiplicative.ofAdd (1 : ℤ)
  rw [pi1ToExactK0MulHom_fundamentalLoop]
  exact congrArg Multiplicative.ofAdd hrank

/-- Concrete fundamental group isomorphism `π₁(BQ(Proj(ℚ)), 0) ≃* Multiplicative ℤ`. -/
def pi1RatMulEquiv :
    QuillenQ.Pi1 (TauCeti.finiteProjectiveModulesExactStructure ℚ) ≃* Multiplicative ℤ :=
  pi1LocalRingMulEquiv ℚ

/-- Concrete fundamental group isomorphism `π₁(BQ(Proj(ℤ)), 0) ≃* Multiplicative ℤ`. -/
def pi1IntMulEquiv :
    QuillenQ.Pi1 (TauCeti.finiteProjectiveModulesExactStructure ℤ) ≃* Multiplicative ℤ :=
  (pi1MulEquivMultiplicativeExactK0.{0, 0, 1}
      (TauCeti.finiteProjectiveModulesExactStructure ℤ)).trans
    (AddEquiv.toMultiplicative TauCeti.intProjectiveK0Equiv)

/-- Over `ℚ`, the fundamental loop of the rank-one vector space `ℚ` in
`QuillenQ.Pi1 (TauCeti.finiteProjectiveModulesExactStructure ℚ)` is nontrivial (`≠ 1`). -/
theorem fundamentalLoop_freeUnitObj_ne_one_rat :
    fundamentalLoop (TauCeti.finiteProjectiveModulesExactStructure ℚ)
        (TauCeti.freeUnitObj ℚ) ≠ 1 := by
  intro h
  have h1 : pi1LocalRingMulEquiv ℚ
      (fundamentalLoop (TauCeti.finiteProjectiveModulesExactStructure ℚ)
        (TauCeti.freeUnitObj ℚ)) =
    pi1LocalRingMulEquiv ℚ 1 :=
    congrArg (pi1LocalRingMulEquiv ℚ) h
  rw [pi1LocalRingMulEquiv_fundamentalLoop_freeUnitObj, map_one (pi1LocalRingMulEquiv ℚ),
    ← ofAdd_zero] at h1
  have h0 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective h1
  omega

/-- Concrete `Nontrivial` witness for `π₁(BQ(Proj(ℚ)), 0)`. -/
theorem nontrivial_pi1_finiteProjectiveModules_rat :
    Nontrivial (QuillenQ.Pi1 (TauCeti.finiteProjectiveModulesExactStructure ℚ)) :=
  ⟨⟨fundamentalLoop (TauCeti.finiteProjectiveModulesExactStructure ℚ) (TauCeti.freeUnitObj ℚ),
    1, fundamentalLoop_freeUnitObj_ne_one_rat⟩⟩

/-- Concrete `Nontrivial` witness for `π₁(BQ(Proj(ℤ)), 0)`. -/
theorem nontrivial_pi1_finiteProjectiveModules_int :
    Nontrivial (QuillenQ.Pi1 (TauCeti.finiteProjectiveModulesExactStructure ℤ)) :=
  pi1IntMulEquiv.symm.injective.nontrivial

end ConcreteRings

end PaperLib.Algebra.KTheory.FundamentalGroup
