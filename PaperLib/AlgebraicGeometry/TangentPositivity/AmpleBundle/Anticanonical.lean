module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Numerical Anticanonical Bounds, Twisted Exterior Tangent Sections, and Concrete Witnesses

This module defines numerical anticanonical inequalities and twisted exterior tangent section
predicates together with (under standard Lean axioms) positive and negative witnesses on
$\mathbb{P}^1_K$,
$\mathbb{A}^1_K$, and elliptic Weierstrass curves $W.\mathrm{projModel}$:

1. **Numerical anticanonical bounds and twisted exterior tangent sections**
   (`AlgebraicGeometry.Scheme.NumericalAnticanonicalGeMul`,
   `AlgebraicGeometry.Scheme.NumericalAnticanonicalEqMul`,
   `AlgebraicGeometry.Scheme.HasNonzeroTwistedExteriorTangentSection`):
   curve-intersection anticanonical bounds bridging Picard-level Fano roots, and nonzero morphisms
   $\mathcal{L}^{\otimes p} \to \bigwedge^p \mathcal{T}_{X/K}$ with base cases $p = 0, 1$.
2. **Concrete witnesses under standard Lean axioms**
   (`AlgebraicGeometry.mono_of_ne_zero_invertible`,
   `AlgebraicGeometry.isAmple_relativeTangentSheaf_projectiveLine`,
   `AlgebraicGeometry.not_isAmple_relativeTangentSheaf_projModel`,
   `AlgebraicGeometry.isAmple_relativeTangentSheaf_mvPolynomial_one`,
   `AlgebraicGeometry.nonempty_mono_twistingOne_relativeTangentSheaf_projectiveLine`):
   faithfulness of invertible tensoring, ampleness and non-ampleness of tangent sheaves on
   $\mathbb{P}^1_K$, $\mathbb{A}^1_K$, and elliptic curves, numerical anticanonical bounds, and
   explicit twisted exterior tangent sections on $\mathbb{P}^1_K$.

## Main declarations

- `AlgebraicGeometry.Scheme.NumericalAnticanonicalGeMul`,
  `AlgebraicGeometry.Scheme.numericalAnticanonicalGeMul_def`,
  `AlgebraicGeometry.Scheme.numericalAnticanonicalGeMul_iff`,
  `AlgebraicGeometry.Scheme.NumericalAnticanonicalEqMul`,
  `AlgebraicGeometry.Scheme.numericalAnticanonicalEqMul_def`,
  `AlgebraicGeometry.Scheme.numericalAnticanonicalEqMul_iff`,
  `AlgebraicGeometry.Scheme.NumericalAnticanonicalEqMul.ge`,
  `AlgebraicGeometry.Scheme.numericalAnticanonicalEqMul_of_anticanonicalClass_eq_pow`,
  `AlgebraicGeometry.Scheme.HasNonzeroTwistedExteriorTangentSection`,
  `AlgebraicGeometry.Scheme.hasNonzeroTwistedExteriorTangentSection_def`,
  `AlgebraicGeometry.Scheme.hasNonzeroTwistedExteriorTangentSection_iff`,
  `AlgebraicGeometry.Scheme.hasNonzeroTwistedExteriorTangentSection_zero`,
  `AlgebraicGeometry.Scheme.hasNonzeroTwistedExteriorTangentSection_one_of_ne_zero`.
- `AlgebraicGeometry.mono_of_ne_zero_invertible`,
  `AlgebraicGeometry.isAmple_relativeTangentSheaf_projectiveLine`,
  `AlgebraicGeometry.not_isAmple_relativeTangentSheaf_projModel`,
  `AlgebraicGeometry.isAmple_relativeTangentSheaf_mvPolynomial_one`,
  `AlgebraicGeometry.numericalAnticanonicalGeMul_two_projectiveLine`,
  `AlgebraicGeometry.numericalAnticanonicalEqMul_one_projectiveLine`,
  `AlgebraicGeometry.not_numericalAnticanonicalGeMul_pos_projModel`,
  `AlgebraicGeometry.not_numericalAnticanonicalEqMul_pos_projModel`,
  `AlgebraicGeometry.hasNonzeroTwistedExteriorTangentSection_one_projectiveLine_anticanonical`,
  `AlgebraicGeometry.nonempty_mono_twistingOne_relativeTangentSheaf_projectiveLine`,
  `AlgebraicGeometry.hasNonzeroTwistedExteriorTangentSection_one_projectiveLine_twistingOne`,
  `AlgebraicGeometry.not_hasNonzeroTwistedExteriorTangentSection_one_projModel`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace Scheme

variable (K : Type u) [Field K]

/-! ### 1. Numerical Anticanonical Bounds and Twisted Exterior Tangent Sections -/

/-- Numerical anticanonical lower bound $-K_X \ge m \cdot a$: on every smooth proper integral
curve $\iota : C \to X$ over $K$, $m (a \cdot C) \le (-K_X \cdot C)$. -/
def NumericalAnticanonicalGeMul (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (m : ℤ) (a : LineBundleClass X) : Prop :=
  ∀ (C : Scheme.{u}) [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    (ι : C ⟶ X) [ι.IsOver (Spec (.of K))],
    m * LineBundleClass.intersectionNumber K ι a ≤
      LineBundleClass.intersectionNumber K ι (anticanonicalClass K X)

/-- Definitional equality unfolding `AlgebraicGeometry.Scheme.NumericalAnticanonicalGeMul`. -/
theorem numericalAnticanonicalGeMul_def (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (m : ℤ) (a : LineBundleClass X) :
    X.NumericalAnticanonicalGeMul K m a =
      (∀ (C : Scheme.{u}) [C.Over (Spec (.of K))] [C.IsCurveOver K]
        [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
        (ι : C ⟶ X) [ι.IsOver (Spec (.of K))],
        m * LineBundleClass.intersectionNumber K ι a ≤
          LineBundleClass.intersectionNumber K ι (anticanonicalClass K X)) := rfl

/-- Curve-intersection characterization of
`AlgebraicGeometry.Scheme.NumericalAnticanonicalGeMul`. -/
@[grind =]
theorem numericalAnticanonicalGeMul_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] {m : ℤ} {a : LineBundleClass X} :
    X.NumericalAnticanonicalGeMul K m a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of K))] [C.IsCurveOver K]
        [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
        (ι : C ⟶ X) [ι.IsOver (Spec (.of K))],
        m * LineBundleClass.intersectionNumber K ι a ≤
          LineBundleClass.intersectionNumber K ι (anticanonicalClass K X) := Iff.rfl

/-- Numerical anticanonical equality $-K_X \equiv m \cdot a$: on every smooth proper integral
curve $\iota : C \to X$ over $K$, $(-K_X \cdot C) = m (a \cdot C)$. -/
def NumericalAnticanonicalEqMul (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (m : ℤ) (a : LineBundleClass X) : Prop :=
  ∀ (C : Scheme.{u}) [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    (ι : C ⟶ X) [ι.IsOver (Spec (.of K))],
    LineBundleClass.intersectionNumber K ι (anticanonicalClass K X) =
      m * LineBundleClass.intersectionNumber K ι a

/-- Definitional equality unfolding `AlgebraicGeometry.Scheme.NumericalAnticanonicalEqMul`. -/
theorem numericalAnticanonicalEqMul_def (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (m : ℤ) (a : LineBundleClass X) :
    X.NumericalAnticanonicalEqMul K m a =
      (∀ (C : Scheme.{u}) [C.Over (Spec (.of K))] [C.IsCurveOver K]
        [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
        (ι : C ⟶ X) [ι.IsOver (Spec (.of K))],
        LineBundleClass.intersectionNumber K ι (anticanonicalClass K X) =
          m * LineBundleClass.intersectionNumber K ι a) := rfl

/-- Curve-intersection characterization of
`AlgebraicGeometry.Scheme.NumericalAnticanonicalEqMul`. -/
@[grind =]
theorem numericalAnticanonicalEqMul_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] {m : ℤ} {a : LineBundleClass X} :
    X.NumericalAnticanonicalEqMul K m a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of K))] [C.IsCurveOver K]
        [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
        (ι : C ⟶ X) [ι.IsOver (Spec (.of K))],
        LineBundleClass.intersectionNumber K ι (anticanonicalClass K X) =
          m * LineBundleClass.intersectionNumber K ι a := Iff.rfl

/-- Numerical equality $-K_X \equiv m \cdot a$ implies the numerical lower bound
$-K_X \ge m \cdot a$. -/
theorem NumericalAnticanonicalEqMul.ge {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] {m : ℤ} {a : LineBundleClass X}
    (h : X.NumericalAnticanonicalEqMul K m a) : X.NumericalAnticanonicalGeMul K m a :=
  fun C _ _ _ ι _ ↦ (h C ι).ge

/-- A Picard identity $\alpha_{X/K} = a^r$ implies numerical equality $-K_X \equiv r \cdot a$ on
every smooth proper integral curve mapping to $X$. -/
theorem numericalAnticanonicalEqMul_of_anticanonicalClass_eq_pow {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {r : ℕ} {a : LineBundleClass X}
    (h : anticanonicalClass K X = a ^ r) : X.NumericalAnticanonicalEqMul K r a := by
  intro C _ _ _ ι _
  have : Smooth (C ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : ∀ y : CodimensionOnePoint C,
      IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := C) K
  have : Fact (∀ x : C, Order.coheight x ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := K)⟩
  rw [h, LineBundleClass.intersectionNumber_pow]

/-- Existence of a nonzero twisted exterior tangent section
$H^0(X, \bigwedge^p \mathcal{T}_{X/K} \otimes \mathcal{L}^{\otimes (-p)}) \neq 0$, expressed
canonically as a nonzero $\mathcal{O}_X$-module morphism
$\mathcal{L}^{\otimes p} \to \bigwedge^p \mathcal{T}_{X/K}$. -/
def HasNonzeroTwistedExteriorTangentSection (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (p : ℕ) (L : InvertibleSheaf X) : Prop :=
  ∃ φ : (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.npow L p) ⟶
    (FiniteLocallyFreeSheaf.exteriorPower X p).obj (relativeTangentSheaf K X), φ ≠ 0

/-- Definitional equality unfolding
`AlgebraicGeometry.Scheme.HasNonzeroTwistedExteriorTangentSection`. -/
theorem hasNonzeroTwistedExteriorTangentSection_def (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (p : ℕ) (L : InvertibleSheaf X) :
    X.HasNonzeroTwistedExteriorTangentSection K p L =
      (∃ φ : (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.npow L p) ⟶
        (FiniteLocallyFreeSheaf.exteriorPower X p).obj (relativeTangentSheaf K X), φ ≠ 0) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.HasNonzeroTwistedExteriorTangentSection` by the
existence of a nonzero morphism $\mathcal{L}^{\otimes p} \to \bigwedge^p \mathcal{T}_{X/K}$. -/
@[grind =]
theorem hasNonzeroTwistedExteriorTangentSection_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] {p : ℕ} {L : InvertibleSheaf X} :
    X.HasNonzeroTwistedExteriorTangentSection K p L ↔
      ∃ φ : (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.npow L p) ⟶
        (FiniteLocallyFreeSheaf.exteriorPower X p).obj (relativeTangentSheaf K X), φ ≠ 0 :=
  Iff.rfl

/-- For $p = 0$, every nonempty smooth $K$-scheme $X$ and every invertible sheaf $\mathcal{L}$ on
$X$ satisfy `HasNonzeroTwistedExteriorTangentSection K X 0 L`, witnessed by the canonical
isomorphism $\mathcal{O}_X \cong \bigwedge^0 \mathcal{T}_{X/K}$. -/
@[simp]
theorem hasNonzeroTwistedExteriorTangentSection_zero {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] [Nonempty X] (L : InvertibleSheaf X) :
    X.HasNonzeroTwistedExteriorTangentSection K 0 L := by
  let e : (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.npow L 0) ≅
      (FiniteLocallyFreeSheaf.exteriorPower X 0).obj (relativeTangentSheaf K X) :=
    ObjectProperty.isoMk _
      (InvertibleSheaf.trivialObjIsoUnit X ≪≫
        ((SheafOfModules.exteriorPowerZeroIso X.sheaf).app (relativeTangentSheaf K X).obj).symm ≪≫
        eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj 0 _).symm)
  refine ⟨e.hom, fun h0 ↦ ?_⟩
  have hid : (𝟙 ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.npow L 0))) = 0 := by
    calc 𝟙 _ = e.hom ≫ e.inv := e.hom_inv_id.symm
      _ = 0 ≫ e.inv := by rw [h0]
      _ = 0 := zero_comp
  have hunit : (𝟙 (𝟙_ X.Modules) : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) = 0 := by
    let isoU := InvertibleSheaf.trivialObjIsoUnit X
    have htriv : (𝟙 (InvertibleSheaf.trivial X).obj : (InvertibleSheaf.trivial X).obj ⟶ _) = 0 :=
      congrArg (fun f : (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.npow L 0) ⟶ _ ↦
        f.hom) hid
    calc 𝟙 _ = isoU.inv ≫ isoU.hom := isoU.inv_hom_id.symm
      _ = isoU.inv ≫ 𝟙 (InvertibleSheaf.trivial X).obj ≫ isoU.hom := by simp
      _ = isoU.inv ≫ 0 ≫ isoU.hom := by rw [htriv]
      _ = 0 := by simp
  have h10 : (1 : Γ(X, ⊤)) = 0 := by
    have happ := congrArg (fun f : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules ↦ f.app ⊤ (1 : Γ(X, ⊤))) hunit
    exact happ
  have hne : Nontrivial Γ(X, ⊤) := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact RingHom.domain_nontrivial (X.presheaf.germ ⊤ x trivial).hom
  exact zero_ne_one h10.symm

/-- For $p = 1$, a nonzero morphism $\mathcal{L} \to \mathcal{T}_{X/K}$ gives
`HasNonzeroTwistedExteriorTangentSection K X 1 L`. -/
theorem hasNonzeroTwistedExteriorTangentSection_one_of_ne_zero {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {L : InvertibleSheaf X}
    (φ : (InvertibleSheaf.toFiniteLocallyFree X).obj L ⟶ relativeTangentSheaf K X)
    (hφ : φ ≠ 0) :
    X.HasNonzeroTwistedExteriorTangentSection K 1 L := by
  let eL : (InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.npow L 1) ≅
      (InvertibleSheaf.toFiniteLocallyFree X).obj L :=
    ObjectProperty.isoMk _
      (InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.trivial X) L ≪≫
        whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) L.obj ≪≫ λ_ L.obj)
  let eT : relativeTangentSheaf K X ≅
      (FiniteLocallyFreeSheaf.exteriorPower X 1).obj (relativeTangentSheaf K X) :=
    ObjectProperty.isoMk _
      (((SheafOfModules.exteriorPowerOneIso X.sheaf).app (relativeTangentSheaf K X).obj).symm ≪≫
        eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj 1 _).symm)
  refine ⟨eL.hom ≫ φ ≫ eT.hom, fun h0 ↦ hφ ?_⟩
  calc φ = eL.inv ≫ (eL.hom ≫ φ ≫ eT.hom) ≫ eT.inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
    _ = eL.inv ≫ 0 ≫ eT.inv := by rw [h0]
    _ = 0 := by rw [Limits.zero_comp, Limits.comp_zero]

end Scheme

/-! ### 2. Concrete Witnesses (under standard Lean axioms) on $\mathbb{P}^1_K$, $\mathbb{A}^1_K$,
  and
Elliptic Curves -/

section ConcreteWitnesses

variable (K : Type u) [Field K]

/-- On any scheme $X$, right tensoring by an invertible sheaf $M$ is faithful:
$f \triangleright M = g \triangleright M \implies f = g$. -/
private theorem whiskerRight_invertible_cancel {X : Scheme.{u}} (M : InvertibleSheaf X)
    {A B : X.Modules} {f g : A ⟶ B} (hfg : f ▷ M.obj = g ▷ M.obj) : f = g := by
  let eMM : M.obj ⊗ M.dual.obj ≅ 𝟙_ X.Modules :=
    (InvertibleSheaf.tensorProductObjIso M M.dual).symm ≪≫
      InvertibleSheaf.tensorDualIsoSheaf M ≪≫ InvertibleSheaf.trivialObjIsoUnit X
  have h1 : (f ▷ M.obj) ▷ M.dual.obj = (g ▷ M.obj) ▷ M.dual.obj :=
    congrArg (· ▷ M.dual.obj) hfg
  have h2 : (α_ A M.obj M.dual.obj).hom ≫ (f ▷ (M.obj ⊗ M.dual.obj)) ≫
      (α_ B M.obj M.dual.obj).inv =
      (α_ A M.obj M.dual.obj).hom ≫ (g ▷ (M.obj ⊗ M.dual.obj)) ≫
      (α_ B M.obj M.dual.obj).inv := by
    calc (α_ A M.obj M.dual.obj).hom ≫ (f ▷ (M.obj ⊗ M.dual.obj)) ≫
          (α_ B M.obj M.dual.obj).inv
        = ((f ▷ M.obj) ▷ M.dual.obj) ≫ (α_ B M.obj M.dual.obj).hom ≫
          (α_ B M.obj M.dual.obj).inv := by rw [associator_naturality_left_assoc]
      _ = (f ▷ M.obj) ▷ M.dual.obj := by rw [Iso.hom_inv_id, Category.comp_id]
      _ = (g ▷ M.obj) ▷ M.dual.obj := h1
      _ = ((g ▷ M.obj) ▷ M.dual.obj) ≫ (α_ B M.obj M.dual.obj).hom ≫
          (α_ B M.obj M.dual.obj).inv := by rw [Iso.hom_inv_id, Category.comp_id]
      _ = (α_ A M.obj M.dual.obj).hom ≫ (g ▷ (M.obj ⊗ M.dual.obj)) ≫
          (α_ B M.obj M.dual.obj).inv := by rw [associator_naturality_left_assoc]
  have h3 : f ▷ (M.obj ⊗ M.dual.obj) = g ▷ (M.obj ⊗ M.dual.obj) := by
    have h2' := (cancel_epi (α_ A M.obj M.dual.obj).hom).mp h2
    exact (cancel_mono (α_ B M.obj M.dual.obj).inv).mp h2'
  have h4 : f ▷ (𝟙_ X.Modules) = g ▷ (𝟙_ X.Modules) := by
    have hL : ∀ h : A ⟶ B, (A ◁ eMM.inv) ≫ (h ▷ (M.obj ⊗ M.dual.obj)) ≫ (B ◁ eMM.hom) =
        h ▷ (𝟙_ X.Modules) := fun h ↦ by
      rw [← Category.assoc, whisker_exchange, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [← hL f, ← hL g, h3]
  have hR : ∀ h : A ⟶ B, (ρ_ A).inv ≫ (h ▷ (𝟙_ X.Modules)) ≫ (ρ_ B).hom = h := fun h ↦ by
    rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [← hR f, ← hR g, h4]

private theorem zero_whiskerRight_modules {X : Scheme.{u}} {A B M : X.Modules} :
    (0 : A ⟶ B) ▷ M = 0 := by
  have hL : M ◁ (0 : A ⟶ B) = 0 := by
    apply ((ihom.adjunction M).homEquiv A (M ⊗ B)).injective
    have h1 := (ihom.adjunction M).homEquiv_naturality_left (0 : A ⟶ B) (𝟙 (M ⊗ B))
    have h2 := (ihom.adjunction M).homEquiv_naturality_left (0 : A ⟶ B) (0 : M ⊗ B ⟶ M ⊗ B)
    simp only [zero_comp, comp_zero] at h1 h2
    exact h1.trans h2.symm
  calc (0 : A ⟶ B) ▷ M
      = (β_ A M).hom ≫ (M ◁ (0 : A ⟶ B)) ≫ (β_ M B).hom := by
          rw [← BraidedCategory.braiding_naturality_left_assoc,
            SymmetricCategory.symmetry, Category.comp_id]
    _ = 0 := by rw [hL, zero_comp, comp_zero]

/-- On an integral scheme $X$, any nonzero $\mathcal{O}_X$-module morphism between invertible
sheaves is a monomorphism. -/
theorem mono_of_ne_zero_invertible {X : Scheme.{u}} [IsIntegral X]
    (L M : InvertibleSheaf X) (φ : L.obj ⟶ M.obj) (hφ : φ ≠ 0) : Mono φ := by
  let eMM : M.obj ⊗ M.dual.obj ≅ 𝟙_ X.Modules :=
    (InvertibleSheaf.tensorProductObjIso M M.dual).symm ≪≫
      InvertibleSheaf.tensorDualIsoSheaf M ≪≫ InvertibleSheaf.trivialObjIsoUnit X
  let θ : (InvertibleSheaf.tensorProduct L M.dual).obj ⟶ 𝟙_ X.Modules :=
    (InvertibleSheaf.tensorProductObjIso L M.dual).hom ≫ (φ ▷ M.dual.obj) ≫ eMM.hom
  have hθ : θ ≠ 0 := by
    intro h0
    have hw : φ ▷ M.dual.obj = 0 := by
      have h0' : (InvertibleSheaf.tensorProductObjIso L M.dual).hom ≫
          ((φ ▷ M.dual.obj) ≫ eMM.hom) = 0 := h0
      have h1 : (φ ▷ M.dual.obj) ≫ eMM.hom = 0 :=
        (cancel_epi (InvertibleSheaf.tensorProductObjIso L M.dual).hom).mp
          (h0'.trans (comp_zero).symm)
      exact (cancel_mono eMM.hom).mp (h1.trans (zero_comp).symm)
    exact hφ (whiskerRight_invertible_cancel M.dual (hw.trans zero_whiskerRight_modules.symm))
  have hMonoθ : Mono θ := InvertibleSheaf.mono_of_ne_zero_to_unit _ θ hθ
  have hMonoW : Mono (φ ▷ M.dual.obj) := by
    refine ⟨fun {Z} f g hfg ↦ ?_⟩
    have hfg' : (f ≫ (InvertibleSheaf.tensorProductObjIso L M.dual).inv) ≫ θ =
        (g ≫ (InvertibleSheaf.tensorProductObjIso L M.dual).inv) ≫ θ := by
      simp only [θ, Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% hfg]
    have hcancelθ := (cancel_mono θ).mp hfg'
    exact (cancel_mono (InvertibleSheaf.tensorProductObjIso L M.dual).inv).mp hcancelθ
  refine ⟨fun {Z} f g hfg ↦ whiskerRight_invertible_cancel M.dual ?_⟩
  exact (cancel_mono (φ ▷ M.dual.obj)).mp (by
    rw [← comp_whiskerRight, ← comp_whiskerRight, hfg])

/-- On $\mathbb{P}^1_K$ over any field $K$, the tangent sheaf $\mathcal{T}_{\mathbb{P}^1_K/K}
\cong \mathcal{O}_{\mathbb{P}^1_K}(2)$ is ample. -/
theorem isAmple_relativeTangentSheaf_projectiveLine :
    (relativeTangentSheaf K (projectiveLine K)).IsAmple := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
  let L2 : InvertibleSheaf (projectiveLine K) := ⟨Proj.twistingSheaf 𝒜 2, inferInstance⟩
  have hL2 : L2.IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, projectiveLine.isAmple_twistingSheaf_iff]
    norm_num
  exact FiniteLocallyFreeSheaf.isAmple_of_iso_invertible
    (relativeTangentSheafProjectiveLineIso K) hL2

/-- On an elliptic Weierstrass curve $W / K$, the tangent sheaf
$\mathcal{T}_{W.\mathrm{projModel}/K}$ is **not** ample (having Euler degree $0$). -/
theorem not_isAmple_relativeTangentSheaf_projModel (W : WeierstrassCurve K) [W.IsElliptic] :
    ¬ (relativeTangentSheaf K W.projModel).IsAmple := by
  have hL : ¬ (anticanonicalSheaf K W.projModel).IsAmple := by
    intro hA
    exact not_isSmoothFanoOver_projModel K W
      ((Scheme.isSmoothFanoOver_iff_of_smooth K W.projModel).mpr
        ⟨inferInstance, inferInstance, InvertibleSheaf.isAmple_iff.mp hA⟩)
  exact FiniteLocallyFreeSheaf.not_isAmple_of_iso_invertible
    (relativeTangentSheafIsoAnticanonicalSheaf K W.projModel) hL

/-- On the affine line $\mathbb{A}^1_K = \mathrm{Spec}(K[T_0])$, the tangent sheaf is ample. -/
theorem isAmple_relativeTangentSheaf_mvPolynomial_one :
    (relativeTangentSheaf K (Spec (.of (MvPolynomial (Fin 1) K)))).IsAmple := by
  have hL : (anticanonicalSheaf K (Spec (.of (MvPolynomial (Fin 1) K)))).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, mk_anticanonicalSheaf]
    exact isAmple_anticanonicalClass_mvPolynomial K 1
  exact FiniteLocallyFreeSheaf.isAmple_of_iso_invertible
    (relativeTangentSheafIsoAnticanonicalSheaf K (Spec (.of (MvPolynomial (Fin 1) K)))) hL

/-- On $\mathbb{P}^1_K$, $-K_{\mathbb{P}^1_K} \ge 2 [\mathcal{O}_{\mathbb{P}^1_K}(1)]$ numerically
on every smooth proper integral curve. -/
theorem numericalAnticanonicalGeMul_two_projectiveLine :
    (projectiveLine K).NumericalAnticanonicalGeMul K 2
      (LineBundleClass.mk (symTwistingOne K (Fin 2 → K))) :=
  (Scheme.numericalAnticanonicalEqMul_of_anticanonicalClass_eq_pow K
    (anticanonicalClass_projectiveLine_eq_sq K)).ge

/-- On $\mathbb{P}^1_K$, $-K_{\mathbb{P}^1_K} \equiv 1 \cdot [\omega_{\mathbb{P}^1_K/K}^\vee]$
numerically on every smooth proper integral curve. -/
theorem numericalAnticanonicalEqMul_one_projectiveLine :
    (projectiveLine K).NumericalAnticanonicalEqMul K 1
      (anticanonicalClass K (projectiveLine K)) :=
  Scheme.numericalAnticanonicalEqMul_of_anticanonicalClass_eq_pow K (pow_one _).symm

/-- On an elliptic Weierstrass curve $W / K$, for any ample line-bundle class $a$ and any positive
integer $m \ge 1$, the numerical bound $-K_W \ge m \cdot a$ fails (witnessed by $W$ itself). -/
theorem not_numericalAnticanonicalGeMul_pos_projModel (W : WeierstrassCurve K) [W.IsElliptic]
    {a : LineBundleClass W.projModel} (ha : a.IsAmple) {m : ℤ} (hm : 1 ≤ m) :
    ¬ W.projModel.NumericalAnticanonicalGeMul K m a := by
  intro hge
  have h1 := hge W.projModel (𝟙 W.projModel)
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
    LineBundleClass.pullback_id, LineBundleClass.pullback_id,
    eulerDegree_anticanonicalClass_projModel K W] at h1
  have hpos : 0 < LineBundleClass.eulerDegree K a :=
    eulerDegree_pos_of_isAmple_curve K W.projModel ha
  nlinarith

/-- On an elliptic Weierstrass curve $W / K$, for any ample line-bundle class $a$ and any positive
integer $m \ge 1$, the numerical equality $-K_W \equiv m \cdot a$ fails. -/
theorem not_numericalAnticanonicalEqMul_pos_projModel (W : WeierstrassCurve K) [W.IsElliptic]
    {a : LineBundleClass W.projModel} (ha : a.IsAmple) {m : ℤ} (hm : 1 ≤ m) :
    ¬ W.projModel.NumericalAnticanonicalEqMul K m a :=
  fun heq ↦ not_numericalAnticanonicalGeMul_pos_projModel K W ha hm heq.ge

/-- On $\mathbb{P}^1_K$, the identity morphism on $\mathcal{T}_{\mathbb{P}^1_K/K} \cong
\omega_{\mathbb{P}^1_K/K}^\vee$ witnesses `HasNonzeroTwistedExteriorTangentSection` at $p = 1$ for
$\mathcal{L} = \omega_{\mathbb{P}^1_K/K}^\vee \cong \mathcal{O}(2)$. -/
theorem hasNonzeroTwistedExteriorTangentSection_one_projectiveLine_anticanonical :
    (projectiveLine K).HasNonzeroTwistedExteriorTangentSection K 1
      (anticanonicalSheaf K (projectiveLine K)) := by
  let iso : (InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj
      (anticanonicalSheaf K (projectiveLine K)) ≅ relativeTangentSheaf K (projectiveLine K) :=
    ObjectProperty.isoMk _ (relativeTangentSheafIsoAnticanonicalSheaf K (projectiveLine K)).symm
  refine Scheme.hasNonzeroTwistedExteriorTangentSection_one_of_ne_zero K iso.hom fun h0 ↦ ?_
  have hne : Nontrivial Γ((relativeTangentSheaf K (projectiveLine K)).obj, ⊤) := by
    have hfr : 0 < Module.finrank K (Scheme.Modules.Cohomology
        (relativeTangentSheaf K (projectiveLine K)).obj 0) := by
      rw [finrank_cohomology_zero_tangent_projectiveLine K]; decide
    have : Nontrivial (Scheme.Modules.Cohomology
        (relativeTangentSheaf K (projectiveLine K)).obj 0) :=
      Module.nontrivial_of_finrank_pos hfr
    exact (Scheme.Modules.cohomologyZeroBaseLinearEquiv K (projectiveLine K)
      (relativeTangentSheaf K (projectiveLine K)).obj).toEquiv.symm.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : Γ((relativeTangentSheaf K (projectiveLine K)).obj, ⊤))
  have hzero : (iso.inv.hom ≫ iso.hom.hom).app ⊤ v = 0 := by
    have hcomp : iso.inv ≫ iso.hom = 0 := by rw [h0, comp_zero]
    have hcomp' : iso.inv.hom ≫ iso.hom.hom = 0 := congrArg (fun f ↦ f.hom) hcomp
    rw [hcomp']
    rfl
  have hidT : iso.inv.hom ≫ iso.hom.hom = 𝟙 _ := congrArg (fun f ↦ f.hom) iso.inv_hom_id
  rw [hidT] at hzero
  exact hv hzero

private theorem nontrivial_globalSections_symTwistingOne_projectiveLine :
    Nontrivial Γ((symTwistingOne K (Fin 2 → K)).obj, ⊤) := by
  have hgg := Proj.isGloballyGenerated_twistingSheaf
    (_root_.SymmetricAlgebra.ι K (Fin 2 → K))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin 2 → K))
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top K (Fin 2 → K) id (by simp)) 1
  obtain ⟨x⟩ := (inferInstance : Nonempty (projectiveLine K))
  obtain ⟨s, hs⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp hgg) x
  exact ⟨⟨s, 0, fun h0 ↦ by
    have h0' : s = 0 := h0
    subst h0'
    have hbot := Scheme.Modules.nonvanishingLocus_zero
      (M := Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (1 : ℕ))
    rw [hbot] at hs
    exact hs⟩⟩

/-- On $\mathbb{P}^1_K$, there exists a monomorphism of $\mathcal{O}_{\mathbb{P}^1_K}$-modules
$\mathcal{O}_{\mathbb{P}^1_K}(1) \hookrightarrow \mathcal{T}_{\mathbb{P}^1_K/K}$. -/
theorem nonempty_mono_twistingOne_relativeTangentSheaf_projectiveLine :
    ∃ φ : (InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj
        (symTwistingOne K (Fin 2 → K)) ⟶ relativeTangentSheaf K (projectiveLine K),
      Mono φ := by
  let L1 : InvertibleSheaf (projectiveLine K) := symTwistingOne K (Fin 2 → K)
  have : Nontrivial Γ(L1.obj, ⊤) := nontrivial_globalSections_symTwistingOne_projectiveLine K
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(L1.obj, ⊤))
  let sHom : 𝟙_ (projectiveLine K).Modules ⟶ L1.obj := L1.obj.unitHomEquivTop.symm s
  have hsHom : sHom ≠ 0 := fun h0 ↦ hs <| by
    have h1 := congrArg L1.obj.unitHomEquivTop h0
    simpa [sHom, Scheme.Modules.unitHomEquivTop_zero] using h1
  let eT : (InvertibleSheaf.tensorProduct L1 L1).obj ≅
      (relativeTangentSheaf K (projectiveLine K)).obj := by
    have hcl : LineBundleClass.mk (InvertibleSheaf.tensorProduct L1 L1) =
        anticanonicalClass K (projectiveLine K) := by
      rw [LineBundleClass.mk_tensorProduct, ← sq, anticanonicalClass_projectiveLine_eq_sq K]; rfl
    rw [← mk_anticanonicalSheaf, LineBundleClass.mk_eq_mk_iff] at hcl
    exact hcl.some ≪≫ (relativeTangentSheafIsoAnticanonicalSheaf K (projectiveLine K)).symm
  let ψ0 : L1.obj ⟶ (InvertibleSheaf.tensorProduct L1 L1).obj :=
    (λ_ L1.obj).inv ≫ (sHom ▷ L1.obj) ≫ (InvertibleSheaf.tensorProductObjIso L1 L1).symm.hom
  have hψ0_ne : ψ0 ≠ 0 := by
    intro h0
    have hw : sHom ▷ L1.obj = 0 := by
      have h0' : (λ_ L1.obj).inv ≫ ((sHom ▷ L1.obj) ≫
          (InvertibleSheaf.tensorProductObjIso L1 L1).symm.hom) = 0 := h0
      have h1 : (sHom ▷ L1.obj) ≫ (InvertibleSheaf.tensorProductObjIso L1 L1).symm.hom = 0 :=
        (cancel_epi (λ_ L1.obj).inv).mp (h0'.trans (comp_zero).symm)
      exact (cancel_mono (InvertibleSheaf.tensorProductObjIso L1 L1).symm.hom).mp
        (h1.trans (zero_comp).symm)
    exact hsHom (whiskerRight_invertible_cancel L1 (hw.trans zero_whiskerRight_modules.symm))
  have hMono0 : Mono ψ0 :=
    mono_of_ne_zero_invertible L1 (InvertibleSheaf.tensorProduct L1 L1) ψ0 hψ0_ne
  let φ : (InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj L1 ⟶
      relativeTangentSheaf K (projectiveLine K) :=
    ObjectProperty.homMk (ψ0 ≫ eT.hom)
  have hMonoMod : Mono φ.hom := mono_comp ψ0 eT.hom
  refine ⟨φ, ⟨fun {Z} f g hfg ↦ ?_⟩⟩
  apply ObjectProperty.hom_ext
  exact (cancel_mono φ.hom).mp (congrArg (fun h ↦ h.hom) hfg)

/-- On $\mathbb{P}^1_K$, `symTwistingOne K (Fin 2 → K)` satisfies
`HasNonzeroTwistedExteriorTangentSection` at $p = 1$. -/
theorem hasNonzeroTwistedExteriorTangentSection_one_projectiveLine_twistingOne :
    (projectiveLine K).HasNonzeroTwistedExteriorTangentSection K 1
      (symTwistingOne K (Fin 2 → K)) := by
  obtain ⟨φ, hφ⟩ := nonempty_mono_twistingOne_relativeTangentSheaf_projectiveLine K
  refine Scheme.hasNonzeroTwistedExteriorTangentSection_one_of_ne_zero K φ fun h0 ↦ ?_
  have hid : (𝟙 ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj
      (symTwistingOne K (Fin 2 → K)))) = 0 :=
    (cancel_mono φ).mp (by rw [h0, Category.id_comp, zero_comp])
  have : Nontrivial Γ((symTwistingOne K (Fin 2 → K)).obj, ⊤) :=
    nontrivial_globalSections_symTwistingOne_projectiveLine K
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ((symTwistingOne K (Fin 2 → K)).obj, ⊤))
  have h0s : ((𝟙 ((symTwistingOne K (Fin 2 → K)).obj) : _ ⟶ _).app ⊤) s = 0 := by
    have hid' : (𝟙 ((symTwistingOne K (Fin 2 → K)).obj) : _ ⟶ _) = 0 :=
      congrArg (fun f ↦ f.hom) hid
    rw [hid']; rfl
  exact hs h0s

/-- Negative witness for `HasNonzeroTwistedExteriorTangentSection`: on the smooth projective model
of an elliptic Weierstrass curve $W / K$, no ample invertible sheaf $\mathcal{L}$ admits a nonzero
degree-$1$ twisted exterior tangent section $\mathcal{L} \to \bigwedge^1 \mathcal{T}_{W/K}$,
because $\mathcal{T}_{W/K} \otimes \mathcal{L}^\vee$ has strictly negative Euler degree. -/
theorem not_hasNonzeroTwistedExteriorTangentSection_one_projModel
    (W : WeierstrassCurve K) [W.IsElliptic] {L : InvertibleSheaf W.projModel} (hL : L.IsAmple) :
    ¬ W.projModel.HasNonzeroTwistedExteriorTangentSection K 1 L := by
  rintro ⟨φ, hφ⟩
  let X := W.projModel
  let eL : L.obj ≅ ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.npow L 1)).obj :=
    (InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.trivial X) L ≪≫
      whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) L.obj ≪≫ λ_ L.obj).symm
  let eT : ((FiniteLocallyFreeSheaf.exteriorPower X 1).obj (relativeTangentSheaf K X)).obj ≅
      (anticanonicalSheaf K X).obj :=
    eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj 1 _) ≪≫
      (SheafOfModules.exteriorPowerOneIso X.sheaf).app (relativeTangentSheaf K X).obj ≪≫
      relativeTangentSheafIsoAnticanonicalSheaf K X
  let ψ : L.obj ⟶ (anticanonicalSheaf K X).obj := eL.hom ≫ φ.hom ≫ eT.hom
  have hψ : ψ ≠ 0 := fun h0 ↦ hφ <| by
    apply ObjectProperty.hom_ext
    calc φ.hom = eL.inv ≫ ψ ≫ eT.inv := by
          simp only [ψ, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
      _ = eL.inv ≫ 0 ≫ eT.inv := by rw [h0]
      _ = 0 := by rw [Limits.zero_comp, Limits.comp_zero]
  let M : InvertibleSheaf X := InvertibleSheaf.tensorProduct (anticanonicalSheaf K X) L.dual
  let eLL : 𝟙_ X.Modules ≅ L.obj ⊗ L.dual.obj :=
    ((InvertibleSheaf.tensorProductObjIso L L.dual).symm ≪≫
      InvertibleSheaf.tensorDualIsoSheaf L ≪≫ InvertibleSheaf.trivialObjIsoUnit X).symm
  let sHom : 𝟙_ X.Modules ⟶ M.obj :=
    eLL.hom ≫ (ψ ▷ L.dual.obj) ≫ (InvertibleSheaf.tensorProductObjIso _ L.dual).symm.hom
  have hsHom : sHom ≠ 0 := fun h0 ↦ hψ <| by
    have hw : ψ ▷ L.dual.obj = 0 := by
      have h1 : (ψ ▷ L.dual.obj) ≫
          (InvertibleSheaf.tensorProductObjIso _ L.dual).symm.hom = 0 :=
        (cancel_epi eLL.hom).mp (h0.trans comp_zero.symm)
      exact (cancel_mono (InvertibleSheaf.tensorProductObjIso _ L.dual).symm.hom).mp
        (h1.trans zero_comp.symm)
    exact whiskerRight_invertible_cancel L.dual (hw.trans zero_whiskerRight_modules.symm)
  let s : Γ(M.obj, ⊤) := M.obj.unitHomEquivTop sHom
  have hs : s ≠ 0 := fun h0 ↦ hsHom <|
    M.obj.unitHomEquivTop.injective (h0.trans (Scheme.Modules.unitHomEquivTop_zero M.obj).symm)
  have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := X) K
  have hcoht : ∀ x : X, Order.coheight x ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := K)
  have : Fact (∀ x : X, Order.coheight x ≤ 1) := ⟨hcoht⟩
  have hdim1 : topologicalKrullDim X = 1 := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) K
  have : RelativeDimensionLE 1 (X ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim1.le)
  have : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    InvertibleSheaf.finiteDimensional_cohomology_zero K
      (coheight_le_of_relativeDimensionLE_of_field (d := 1) (X ↘ Spec (.of K)))
      (InvertibleSheaf.trivial X)
  have hnonneg : 0 ≤ M.eulerDegree K := M.eulerDegree_nonneg_of_ne_zero K s hs
  have hdegM : M.eulerDegree K = - L.eulerDegree K := by
    rw [← LineBundleClass.eulerDegree_mk, show LineBundleClass.mk M =
        anticanonicalClass K X * (LineBundleClass.mk L)⁻¹ by
      rw [LineBundleClass.mk_tensorProduct, mk_anticanonicalSheaf, LineBundleClass.inv_mk],
      LineBundleClass.eulerDegree_mul K hcoht, LineBundleClass.eulerDegree_inv K hcoht,
      eulerDegree_anticanonicalClass_projModel K W, LineBundleClass.eulerDegree_mk, zero_add]
  have hpos : 0 < L.eulerDegree K := by
    rw [← LineBundleClass.eulerDegree_mk]
    exact eulerDegree_pos_of_isAmple_curve K X (InvertibleSheaf.isAmple_iff.mp hL)
  omega

end ConcreteWitnesses

end AlgebraicGeometry
