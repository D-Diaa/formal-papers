module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FundamentalCycle
import PaperLib.AlgebraicGeometry.ArtinModuli.FogartySmoothness
public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbPointsSubfunctor
public import PaperLib.AlgebraicGeometry.Stack.PicardQuot
public import PaperLib.AlgebraicGeometry.Scheme.ConfigSpace.NestedScreen
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicGeometry.Blowup.Product
public import TauCeti.AlgebraicGeometry.IdealSheaf.Product

/-!
# Grothendieck Quot and Hilbert Schemes, Punctual Locus, Fulton–MacPherson Space, and Zero-Cycles

This module unifies and extends the foundational moduli spaces of subschemes, quotients, point
configurations, and algebraic zero-cycles in `PaperLib.AlgebraicGeometry`:

1. **Yoneda uniqueness and Grothendieck Quot / Hilbert scheme representability**:
   canonical `Over S`-uniqueness (`PaperLib.AlgebraicGeometry.overIsoOfRepresentedBySchemeOver`,
   `PaperLib.AlgebraicGeometry.schemeIsoOfRepresentedBySchemeOver`) and morphism-property
   invariance (`PaperLib.AlgebraicGeometry.morphismProperty_iff_of_isRepresentedBySchemeOver`)
   for relative functors represented by `S`-schemes, projective representability and intrinsic
   projectivity of Grothendieck's Quot and Hilbert functors
   (`PaperLib.AlgebraicGeometry.exists_projective_quot_scheme_unique`,
   `PaperLib.AlgebraicGeometry.exists_projective_hilb_scheme_unique`), and the Yoneda equivalence
   bridging `HilbPointsRep` with `hilbPointsFunctor`
   (`PaperLib.AlgebraicGeometry.hilbPointsRepNatIso`).
2. **Punctual Hilbert schemes and Fogarty smoothness on surfaces**:
   infinitesimal-neighborhood algebras and affine punctual Hilbert schemes
   (`PaperLib.AlgebraicGeometry.punctualHilbScheme`,
   `PaperLib.AlgebraicGeometry.punctualHilbToSpec`), global closed-immersion punctual subschemes
   (`PaperLib.AlgebraicGeometry.punctualHilbPointsRep`,
   `PaperLib.AlgebraicGeometry.punctualHilbPointsι`), properness over the base, collapse at
   length `0` and length `1` along sections, and intrinsic Fogarty smoothness of relative
   dimension `2 * n` on smooth quasi-projective surfaces
   (`PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_of_represented_hilbPoints_surface`).
3. **Fulton–MacPherson configuration space compactification `FM(X/S, I)` and `FM_n(X/S)`**:
   the simultaneous blowup (`PaperLib.AlgebraicGeometry.fmConfigSpace`,
   `PaperLib.AlgebraicGeometry.fultonMacPhersonSpace`) of `X^I_S` along the product ideal sheaf
   `PaperLib.AlgebraicGeometry.fmCenterIdeal` of all screen diagonals `|A| ≥ 2`, factorwise
   effective Cartier pullbacks
   (`PaperLib.AlgebraicGeometry.isEffectiveCartier_comap_fmToConfig_screenIdeal`), canonical
   projections to every individual screen blowup (`PaperLib.AlgebraicGeometry.fmScreenProj`),
   restriction isomorphism over the open configuration locus
   `PaperLib.AlgebraicGeometry.openConfigOpens`, projectivity and properness over `S`, and exact
   collapse for `n ∈ {0, 1}` together with the diagonal-blowup identification
   `FM_2(X/S) = Bl_Δ(X ×_S X)`.
4. **Effective Chow cycles and the Hilbert–Chow zero-cycle interface**:
   the monoid of effective `d`-cycles (`PaperLib.AlgebraicGeometry.effectiveCyclesOfDimension`),
   degree-`n` effective zero-cycles (`PaperLib.AlgebraicGeometry.IsEffectiveZeroCycleOfDegree`),
   pushforward from zero-dimensional closed subschemes to effective zero-cycles and `CH_0(X)`
   (`PaperLib.AlgebraicGeometry.hilbertChowZeroClass`), configuration-point cycle sums
   (`PaperLib.AlgebraicGeometry.configZeroCycle`), and fat-point multiplicity witnesses.

## Main definitions

* `PaperLib.AlgebraicGeometry.overIsoOfRepresentedBySchemeOver`,
  `PaperLib.AlgebraicGeometry.schemeIsoOfRepresentedBySchemeOver`,
  `PaperLib.AlgebraicGeometry.hilbPointsRepNatIso`
* `PaperLib.AlgebraicGeometry.infinitesimalQuotAlg`,
  `PaperLib.AlgebraicGeometry.punctualHilbScheme`,
  `PaperLib.AlgebraicGeometry.punctualHilbToSpec`,
  `PaperLib.AlgebraicGeometry.quotientKerPowOneAlgEquiv`,
  `PaperLib.AlgebraicGeometry.punctualHilbZeroIsoSpec`,
  `PaperLib.AlgebraicGeometry.punctualHilbOneSectionIsoSpec`,
  `PaperLib.AlgebraicGeometry.punctualHilbPointsRep`,
  `PaperLib.AlgebraicGeometry.punctualHilbPointsι`
* `PaperLib.AlgebraicGeometry.fmScreenFinset`, `PaperLib.AlgebraicGeometry.fmCenterIdeal`,
  `PaperLib.AlgebraicGeometry.openConfigOpens`, `PaperLib.AlgebraicGeometry.fmConfigSpace`,
  `PaperLib.AlgebraicGeometry.fmToConfig`, `PaperLib.AlgebraicGeometry.fmToBase`,
  `PaperLib.AlgebraicGeometry.fmScreenProj`,
  `PaperLib.AlgebraicGeometry.fultonMacPhersonSpace`,
  `PaperLib.AlgebraicGeometry.fultonMacPhersonToConfig`,
  `PaperLib.AlgebraicGeometry.fultonMacPhersonToBase`,
  `PaperLib.AlgebraicGeometry.fultonMacPhersonZeroIso`,
  `PaperLib.AlgebraicGeometry.fultonMacPhersonOneIso`
* `PaperLib.AlgebraicGeometry.effectiveCyclesOfDimension`,
  `PaperLib.AlgebraicGeometry.effectiveToChowMonoidHom`,
  `PaperLib.AlgebraicGeometry.IsEffectiveZeroCycleOfDegree`,
  `PaperLib.AlgebraicGeometry.hilbertChowZeroClass`,
  `PaperLib.AlgebraicGeometry.configZeroCycle`

## Main results

* `PaperLib.AlgebraicGeometry.morphismProperty_iff_of_isRepresentedBySchemeOver`,
  `PaperLib.AlgebraicGeometry.exists_projective_quot_scheme_unique`,
  `PaperLib.AlgebraicGeometry.exists_projective_hilb_scheme_unique`,
  `PaperLib.AlgebraicGeometry.isRepresentedBySchemeOver_hilbPointsRep`,
  `PaperLib.AlgebraicGeometry.isRepresentedBySchemeOver_hilbPointsFunctor_zero`,
  `PaperLib.AlgebraicGeometry.isQuasiProjective_of_represented_hilbPoints`
* `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_of_represented_hilbPoints_surface`,
  `PaperLib.AlgebraicGeometry.punctual_vs_ambient_affineLine_sharpness`
* `PaperLib.AlgebraicGeometry.isEffectiveCartier_comap_finset_prod_blowupToBase`,
  `PaperLib.AlgebraicGeometry.isEffectiveCartier_comap_fmToConfig_screenIdeal`,
  `PaperLib.AlgebraicGeometry.isIso_fmToConfig_of_card_le_one`,
  `PaperLib.AlgebraicGeometry.fultonMacPhersonTwoCenter_eq_screenIdeal`
* `PaperLib.AlgebraicGeometry.subschemeCycle_mem_effectiveCyclesOfDimension`,
  `PaperLib.AlgebraicGeometry.hilbertChowZeroClass_eq_subschemeChowClass`,
  `PaperLib.AlgebraicGeometry.isEffectiveZeroCycleOfDegree_configZeroCycle`,
  `PaperLib.AlgebraicGeometry.dualNumber_hilbertChow_degree_two`

## References

* A. Grothendieck, *Techniques de construction et théorèmes d'existence en géométrie algébrique
  IV : les schémas de Hilbert*, Séminaire Bourbaki, exp. 221, 1961.
* J. Fogarty, *Algebraic Families on an Algebraic Surface*, Amer. J. Math. 90 (1968), 511–521.
* W. Fulton and R. MacPherson, *A Compactification of Configuration Spaces*, Ann. of Math. (2)
  139 (1994), 183–225. DOI: 10.2307/2946631.
* J. Kollár, *Rational Curves on Algebraic Varieties*, Springer-Verlag, Berlin, 1996.
  DOI: 10.1007/978-3-662-03276-3.
* H. Nakajima, *Heisenberg Algebra and Hilbert Schemes of Points on Projective Surfaces*,
  Ann. of Math. (2) 145 (1997), 379–388. DOI: 10.2307/2951818.
* H. Nakajima, *Lectures on Hilbert Schemes of Points on Surfaces*, Univ. Lecture Ser. 18,
  American Mathematical Society, Providence, RI, 1999. DOI: 10.1090/ulect/018.
* M. D. Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
  J. Amer. Math. Soc. 14 (2001), 941–1006. DOI: 10.1090/s0894-0347-01-00373-3.
* E. Sernesi, *Deformations of Algebraic Schemes*, Grundlehren Math. Wiss. 334,
  Springer-Verlag, Berlin, 2006. DOI: 10.1007/978-3-540-30615-3.
-/

public section

noncomputable section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits Opposite Order Polynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open PaperLib.AlgebraicGeometry.Stack.PicardQuot
open PaperLib.AlgebraicGeometry

namespace PaperLib

namespace AlgebraicGeometry

universe u

/-! ### 1. Yoneda Uniqueness and Grothendieck Quot / Hilbert Representability -/

section QuotHilbertRepresentability

/-- Natural isomorphism invariance of relative scheme representability over `S`. -/
theorem isRepresentedBySchemeOver_of_natIso {S : Scheme.{u}}
    {F G : (Over S)ᵒᵖ ⥤ Type (u + 1)} {P : Scheme.{u}} {π : P ⟶ S}
    (hF : IsRepresentedBySchemeOver F P π) (e : F ≅ G) :
    IsRepresentedBySchemeOver G P π := by
  rcases hF with ⟨eF⟩
  exact ⟨eF ≪≫ e⟩

/-- Invariance of `IsRepresentedBySchemeOver` under `Over S`-isomorphism of representing schemes. -/
theorem isRepresentedBySchemeOver_of_overIso {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} {P₁ P₂ : Scheme.{u}} {π₁ : P₁ ⟶ S} {π₂ : P₂ ⟶ S}
    (h₁ : IsRepresentedBySchemeOver F P₁ π₁) (e : Over.mk π₁ ≅ Over.mk π₂) :
    IsRepresentedBySchemeOver F P₂ π₂ := by
  rcases h₁ with ⟨e₁⟩
  exact ⟨Functor.isoWhiskerRight (yoneda.mapIso e.symm) uliftFunctor.{u + 1, u} ≪≫ e₁⟩

/-- Yoneda uniqueness: any two `S`-schemes representing the same functor
`F : (Over S)ᵒᵖ ⥤ Type (u + 1)` are canonically isomorphic in `Over S` via `Classical.choice` on
their representing natural isomorphisms. -/
def overIsoOfRepresentedBySchemeOver {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} {P₁ P₂ : Scheme.{u}} {π₁ : P₁ ⟶ S} {π₂ : P₂ ⟶ S}
    (h₁ : IsRepresentedBySchemeOver F P₁ π₁) (h₂ : IsRepresentedBySchemeOver F P₂ π₂) :
    Over.mk π₁ ≅ Over.mk π₂ := by
  let e : yoneda.obj (Over.mk π₁) ⋙ uliftFunctor.{u + 1, u} ≅
      yoneda.obj (Over.mk π₂) ⋙ uliftFunctor.{u + 1, u} :=
    h₁.some ≪≫ h₂.some.symm
  let e₀ : yoneda.obj (Over.mk π₁) ≅ yoneda.obj (Over.mk π₂) :=
    NatIso.ofComponents
      (fun T ↦
        { hom := ↾fun φ ↦ (e.hom.app T ⟨φ⟩).down
          inv := ↾fun ψ ↦ (e.inv.app T ⟨ψ⟩).down
          hom_inv_id := ConcreteCategory.hom_ext _ _ fun φ ↦
            congrArg ULift.down (ConcreteCategory.congr_hom (e.hom_inv_id_app T) ⟨φ⟩)
          inv_hom_id := ConcreteCategory.hom_ext _ _ fun ψ ↦
            congrArg ULift.down (ConcreteCategory.congr_hom (e.inv_hom_id_app T) ⟨ψ⟩) })
      (fun {_ _} g ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
        congrArg ULift.down (ConcreteCategory.congr_hom (e.hom.naturality g) ⟨φ⟩))
  exact yoneda.preimageIso e₀

/-- The underlying scheme isomorphism `P₁ ≅ P₂` induced by `overIsoOfRepresentedBySchemeOver`. -/
def schemeIsoOfRepresentedBySchemeOver {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} {P₁ P₂ : Scheme.{u}} {π₁ : P₁ ⟶ S} {π₂ : P₂ ⟶ S}
    (h₁ : IsRepresentedBySchemeOver F P₁ π₁) (h₂ : IsRepresentedBySchemeOver F P₂ π₂) :
    P₁ ≅ P₂ :=
  (Over.forget S).mapIso (overIsoOfRepresentedBySchemeOver h₁ h₂)

/-- Compatibility of `(schemeIsoOfRepresentedBySchemeOver h₁ h₂).hom` with the projections to
`S`. -/
@[simp, reassoc, grind =]
theorem schemeIsoOfRepresentedBySchemeOver_hom_comp {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} {P₁ P₂ : Scheme.{u}} {π₁ : P₁ ⟶ S} {π₂ : P₂ ⟶ S}
    (h₁ : IsRepresentedBySchemeOver F P₁ π₁) (h₂ : IsRepresentedBySchemeOver F P₂ π₂) :
    (schemeIsoOfRepresentedBySchemeOver h₁ h₂).hom ≫ π₂ = π₁ :=
  (overIsoOfRepresentedBySchemeOver h₁ h₂).hom.w

/-- Compatibility of `(schemeIsoOfRepresentedBySchemeOver h₁ h₂).inv` with the projections to
`S`. -/
@[simp, reassoc, grind =]
theorem schemeIsoOfRepresentedBySchemeOver_inv_comp {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} {P₁ P₂ : Scheme.{u}} {π₁ : P₁ ⟶ S} {π₂ : P₂ ⟶ S}
    (h₁ : IsRepresentedBySchemeOver F P₁ π₁) (h₂ : IsRepresentedBySchemeOver F P₂ π₂) :
    (schemeIsoOfRepresentedBySchemeOver h₁ h₂).inv ≫ π₁ = π₂ :=
  (overIsoOfRepresentedBySchemeOver h₁ h₂).inv.w

/-- Every isomorphism-invariant `MorphismProperty` on `Scheme.{u}` transfers between any two
`S`-schemes representing the same functor `F : (Over S)ᵒᵖ ⥤ Type (u + 1)`. -/
theorem morphismProperty_iff_of_isRepresentedBySchemeOver
    (W : MorphismProperty Scheme.{u}) [W.RespectsIso] {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type (u + 1)} {P₁ P₂ : Scheme.{u}} {π₁ : P₁ ⟶ S} {π₂ : P₂ ⟶ S}
    (h₁ : IsRepresentedBySchemeOver F P₁ π₁) (h₂ : IsRepresentedBySchemeOver F P₂ π₂) :
    W π₁ ↔ W π₂ := by
  let e := schemeIsoOfRepresentedBySchemeOver h₁ h₂
  constructor
  · intro hW₁
    rw [← schemeIsoOfRepresentedBySchemeOver_inv_comp h₁ h₂]
    exact W.cancel_left_of_respectsIso e.inv π₁ |>.mpr hW₁
  · intro hW₂
    rw [← schemeIsoOfRepresentedBySchemeOver_hom_comp h₁ h₂]
    exact W.cancel_left_of_respectsIso e.hom π₂ |>.mpr hW₂

/-- **Grothendieck Quot scheme projective representability and intrinsic uniqueness**: for a
projective morphism `f : X ⟶ S` over Noetherian `S`, finitely presented `ℱ`, fiberwise ample `ℒ`,
and Hilbert polynomial `P`, `quotFunctor f ℱ ℒ P` is represented by a projective `S`-scheme, and
every `S`-scheme `(Q', π')` representing `quotFunctor f ℱ ℒ P` is projective over `S` and
isomorphic over `S` to `(Q, π)`. -/
@[megatheorem_corollary]
theorem exists_projective_quot_scheme_unique {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProjective f] (ℱ : FinitelyPresentedSheaf X) (ℒ : InvertibleSheaf X)
    (hℒ : ∀ s : S, (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk ℒ)).IsAmple)
    (P : Polynomial ℚ) :
    ∃ (Q : Scheme.{u}) (π : Q ⟶ S),
      IsProjective π ∧ IsRepresentedBySchemeOver (quotFunctor f ℱ ℒ P) Q π ∧
        ∀ (Q' : Scheme.{u}) (π' : Q' ⟶ S),
          IsRepresentedBySchemeOver (quotFunctor f ℱ ℒ P) Q' π' →
            IsProjective π' ∧ Nonempty (Over.mk π ≅ Over.mk π') := by
  obtain ⟨Q, π, hproj, hrep⟩ := grothendieck_quot_representable f ℱ ℒ hℒ P
  refine ⟨Q, π, hproj, hrep, fun Q' π' hrep' ↦ ⟨?_, ⟨overIsoOfRepresentedBySchemeOver hrep hrep'⟩⟩⟩
  exact (morphismProperty_iff_of_isRepresentedBySchemeOver @IsProjective.{u} hrep hrep').mp hproj

/-- **Grothendieck Hilbert scheme projective representability and intrinsic uniqueness**: for a
projective morphism `f : X ⟶ S` over Noetherian `S`, fiberwise ample `ℒ`, and Hilbert polynomial
`P`, `hilbFunctor f ℒ P` is represented by a projective (hence proper and separated) `S`-scheme,
unique up to `Over S`-isomorphism. -/
@[megatheorem_corollary]
theorem exists_projective_hilb_scheme_unique {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [IsProjective f] (ℒ : InvertibleSheaf X)
    (hℒ : ∀ s : S, (LineBundleClass.pullback (f.fiberι s) (LineBundleClass.mk ℒ)).IsAmple)
    (P : Polynomial ℚ) :
    ∃ (H : Scheme.{u}) (π : H ⟶ S),
      IsProjective π ∧ IsProper π ∧ IsRepresentedBySchemeOver (hilbFunctor f ℒ P) H π ∧
        ∀ (H' : Scheme.{u}) (π' : H' ⟶ S),
          IsRepresentedBySchemeOver (hilbFunctor f ℒ P) H' π' →
            IsProjective π' ∧ Nonempty (Over.mk π ≅ Over.mk π') := by
  obtain ⟨H, π, hproj, hrep, huniq⟩ :=
    exists_projective_quot_scheme_unique f
      ((InvertibleSheaf.toFinitelyPresented X).obj (InvertibleSheaf.trivial X)) ℒ hℒ P
  exact ⟨H, π, hproj, inferInstance, hrep, huniq⟩

/-- Canonical natural isomorphism identifying the Yoneda presheaf of any `R : HilbPointsRep f n`
with `hilbPointsFunctor f n`. -/
def hilbPointsRepNatIso {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    (R : HilbPointsRep f n) :
    yoneda.obj (Over.mk R.toBase) ⋙ uliftFunctor.{u + 1, u} ≅ hilbPointsFunctor f n :=
  NatIso.ofComponents
    (fun T ↦
      { hom := ↾fun ⟨φ⟩ ↦
          ⟨⟨R.univIdeal.comap ((Over.pullback f).map φ).left,
            IsFiniteFlatLengthNSubscheme.comap φ R.univ_valid⟩⟩
        inv := ↾fun ⟨⟨I, hI⟩⟩ ↦ ⟨R.classify I hI⟩
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun ⟨φ⟩ ↦
          congrArg ULift.up (R.classify_unique
            (IsFiniteFlatLengthNSubscheme.comap φ R.univ_valid) rfl).symm
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun ⟨⟨I, hI⟩⟩ ↦
          congrArg ULift.up (Subtype.ext (R.comap_classify I hI)) })
    (fun {_ _} g ↦ ConcreteCategory.hom_ext _ _ fun ⟨φ⟩ ↦
      congrArg ULift.up <| Subtype.ext <| by
        change R.univIdeal.comap ((Over.pullback f).map (g.unop ≫ φ)).left =
          (R.univIdeal.comap ((Over.pullback f).map φ).left).comap
            ((Over.pullback f).map g.unop).left
        have hcomp : ((Over.pullback f).map (g.unop ≫ φ)).left =
            ((Over.pullback f).map g.unop).left ≫ ((Over.pullback f).map φ).left := by
          rw [CategoryTheory.Functor.map_comp]; rfl
        rw [hcomp, Scheme.IdealSheafData.comap_comp])

/-- Forward evaluation of `hilbPointsRepNatIso R` pulls back `R.univIdeal`. -/
@[simp, grind =]
theorem hilbPointsRepNatIso_hom_app_down_val {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    (R : HilbPointsRep f n) (T : (Over S)ᵒᵖ) (φ : T.unop ⟶ Over.mk R.toBase) :
    (dsimp% (hilbPointsRepNatIso R).hom.app T ⟨φ⟩).down.1 =
      R.univIdeal.comap ((Over.pullback f).map φ).left := by
  unfold hilbPointsRepNatIso; rfl

/-- Inverse evaluation of `hilbPointsRepNatIso R` classifies a length-`n` family via
`R.classify`. -/
@[simp, grind =]
theorem hilbPointsRepNatIso_inv_app_down {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    (R : HilbPointsRep f n) (T : (Over S)ᵒᵖ)
    (I : {I : (pullback T.unop.hom f).IdealSheafData // IsFiniteFlatLengthNSubscheme f n I}) :
    (dsimp% (hilbPointsRepNatIso R).inv.app T ⟨I⟩).down = R.classify I.1 I.2 := by
  unfold hilbPointsRepNatIso; rfl

/-- Every `R : HilbPointsRep f n` represents `hilbPointsFunctor f n` over `S`. -/
theorem isRepresentedBySchemeOver_hilbPointsRep {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    (R : HilbPointsRep f n) :
    IsRepresentedBySchemeOver (hilbPointsFunctor f n) R.scheme R.toBase :=
  ⟨hilbPointsRepNatIso R⟩

/-- At `n = 0`, `hilbPointsFunctor f 0` is unconditionally represented over `S` by `(S, 𝟙 S)`. -/
theorem isRepresentedBySchemeOver_hilbPointsFunctor_zero {X S : Scheme.{u}} (f : X ⟶ S) :
    IsRepresentedBySchemeOver (hilbPointsFunctor f 0) S (𝟙 S) :=
  isRepresentedBySchemeOver_of_overIso
    (isRepresentedBySchemeOver_hilbPointsRep (hilbPointsRepZero f))
    (hilbPointsRepZeroIso f)

/-- For any quasi-projective scheme `f : X ⟶ Spec (.of k)` over a field `k`, every `k`-scheme
representing `hilbPointsFunctor f n` is quasi-projective over `Spec (.of k)`. -/
theorem isQuasiProjective_of_represented_hilbPoints {k : Type u} [Field k] {X H : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsQuasiProjective f] (n : ℕ) (π : H ⟶ Spec (.of k))
    (hrep : IsRepresentedBySchemeOver (hilbPointsFunctor f n) H π) :
    IsQuasiProjective π := by
  let R := hilbPointsRepQuasiProj f n
  have hR : IsQuasiProjective R.toBase := isQuasiProjective_hilbPointsRepQuasiProj f n R
  exact (morphismProperty_iff_of_isRepresentedBySchemeOver
    @IsQuasiProjective.{u} (isRepresentedBySchemeOver_hilbPointsRep R) hrep).mp hR

end QuotHilbertRepresentability

/-! ### 2. Punctual Hilbert Schemes and Fogarty Smoothness on Smooth Surfaces -/

section PunctualHilbertAndFogarty

/-- The `(n - 1)`-st infinitesimal-neighborhood quotient `S ⧸ 𝔪 ^ n` of a commutative ring `S`
along an ideal `𝔪 : Ideal S`. -/
abbrev infinitesimalQuotAlg (S : Type*) [CommRing S] (𝔪 : Ideal S) (n : ℕ) : Type _ :=
  S ⧸ 𝔪 ^ n

/-- **Affine punctual Hilbert scheme** `Hilb^n(Spec S, 𝔪)` parameterizing length-`n` ideals of the
infinitesimal neighborhood `S ⧸ 𝔪 ^ n` over `Spec R`. -/
@[expose]
def punctualHilbScheme (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal S) (n : ℕ) : Scheme.{u} :=
  Module.Grassmannian.hilbScheme R (S ⧸ 𝔪 ^ n) n

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.punctualHilbScheme`. -/
theorem punctualHilbScheme_def (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal S) (n : ℕ) :
    punctualHilbScheme R S 𝔪 n = Module.Grassmannian.hilbScheme R (S ⧸ 𝔪 ^ n) n := rfl

/-- Structure morphism `punctualHilbScheme R S 𝔪 n ⟶ Spec (.of R)`. -/
@[expose]
def punctualHilbToSpec (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal S) (n : ℕ) : punctualHilbScheme R S 𝔪 n ⟶ Spec (.of R) :=
  Module.Grassmannian.hilbToSpec R (S ⧸ 𝔪 ^ n) n

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.punctualHilbToSpec`. -/
theorem punctualHilbToSpec_def (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal S) (n : ℕ) :
    punctualHilbToSpec R S 𝔪 n = Module.Grassmannian.hilbToSpec R (S ⧸ 𝔪 ^ n) n := rfl

/-- `punctualHilbToSpec R S 𝔪 n` is always separated. -/
instance instIsSeparatedPunctualHilbToSpec (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal S) (n : ℕ) :
    IsSeparated (punctualHilbToSpec R S 𝔪 n) :=
  Module.Grassmannian.isSeparated_hilbToSpec

/-- Whenever the infinitesimal neighborhood `S ⧸ 𝔪 ^ n` is module-finite over `R`, the punctual
Hilbert scheme `punctualHilbToSpec R S 𝔪 n` is proper over `Spec R` (even if `Spec S` is not proper
over `Spec R`). -/
instance isProper_punctualHilbToSpec (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal S) (n : ℕ) [Module.Finite R (S ⧸ 𝔪 ^ n)] :
    IsProper (punctualHilbToSpec R S 𝔪 n) :=
  Module.Grassmannian.isProper_hilbToSpec

/-- At length `0`, `punctualHilbScheme R S 𝔪 0` is canonically isomorphic to `Spec (.of R)`. -/
def punctualHilbZeroIsoSpec (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal S) :
    punctualHilbScheme R S 𝔪 0 ≅ Spec (.of R) :=
  Module.Grassmannian.hilbZeroIsoSpec R (S ⧸ 𝔪 ^ 0)

/-- Compatibility of `punctualHilbZeroIsoSpec` with `punctualHilbToSpec`. -/
@[simp, grind =]
theorem punctualHilbZeroIsoSpec_hom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (𝔪 : Ideal S) :
    (punctualHilbZeroIsoSpec R S 𝔪).hom = punctualHilbToSpec R S 𝔪 0 :=
  Module.Grassmannian.hilbZeroIsoSpec_hom R (S ⧸ 𝔪 ^ 0)

/-- Given an `R`-algebra section `σ : S →ₐ[R] R`, the first infinitesimal neighborhood
`S ⧸ (RingHom.ker σ) ^ 1` is canonically `R`-algebra isomorphic to `R`. -/
def quotientKerPowOneAlgEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S →ₐ[R] R) :
    (S ⧸ RingHom.ker (σ : S →+* R) ^ 1) ≃ₐ[R] R :=
  have hsurj : Function.Surjective σ := fun r ↦ ⟨algebraMap R S r, AlgHom.commutes σ r⟩
  (Ideal.quotientEquivAlgOfEq R (pow_one (RingHom.ker (σ : S →+* R)))).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

/-- Evaluation of `quotientKerPowOneAlgEquiv σ` on a residue class recovers `σ s`. -/
@[simp, grind =]
theorem quotientKerPowOneAlgEquiv_mk {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S →ₐ[R] R) (s : S) :
    quotientKerPowOneAlgEquiv σ (Ideal.Quotient.mk (RingHom.ker (σ : S →+* R) ^ 1) s) = σ s := by
  unfold quotientKerPowOneAlgEquiv; rfl

/-- At length `1` along any `R`-section `σ : S →ₐ[R] R`, the punctual Hilbert scheme
`punctualHilbScheme R S (RingHom.ker (σ : S →+* R)) 1` is canonically isomorphic over
`Spec (.of R)` to `Spec (.of R)`. -/
def punctualHilbOneSectionIsoSpec (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (σ : S →ₐ[R] R) :
    Over.mk (punctualHilbToSpec R S (RingHom.ker (σ : S →+* R)) 1) ≅
      Over.mk (𝟙 (Spec (.of R))) := by
  let eAlg := quotientKerPowOneAlgEquiv σ
  let eSpec : Spec (.of (S ⧸ RingHom.ker (σ : S →+* R) ^ 1)) ≅ Spec (.of R) :=
    Scheme.Spec.mapIso eAlg.symm.toRingEquiv.toCommRingCatIso.op
  have heSpec : eSpec.hom ≫ 𝟙 (Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (S ⧸ RingHom.ker (σ : S →+* R) ^ 1))) := by
    rw [Category.comp_id]
    dsimp [eSpec]
    apply congrArg Spec.map
    ext r
    exact eAlg.symm.commutes r
  exact Module.Grassmannian.hilbOneOverIsoSpec R (S ⧸ RingHom.ker (σ : S →+* R) ^ 1) ≪≫
    Over.isoMk eSpec heSpec

/-- **Global punctual / thickened-locus Hilbert representation**: for any representing scheme
`R : HilbPointsRep f n` and quasi-coherent ideal sheaf `I : X.IdealSheafData`, the closed
subfunctor supported scheme-theoretically inside the `(n - 1)`-st thickening `(I ^ n).subscheme` is
represented by a closed subscheme of `R.scheme`. -/
@[expose]
def punctualHilbPointsRep {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    (R : HilbPointsRep f n) (I : X.IdealSheafData) :
    HilbPointsRep ((I ^ n).subschemeι ≫ f) n :=
  hilbPointsRepClosed R (I ^ n).subschemeι

/-- Closed immersion of `punctualHilbPointsRep R I` into the ambient Hilbert scheme `R.scheme`. -/
def punctualHilbPointsι {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    (R : HilbPointsRep f n) (I : X.IdealSheafData) :
    (punctualHilbPointsRep R I).scheme ⟶ R.scheme :=
  closedSubfunctorι R (I ^ n).subschemeι

/-- `punctualHilbPointsι R I` is a closed immersion. -/
instance instIsClosedImmersionPunctualHilbPointsι {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    (R : HilbPointsRep f n) (I : X.IdealSheafData) :
    IsClosedImmersion (punctualHilbPointsι R I) :=
  isClosedImmersion_closedSubfunctorι R (I ^ n).subschemeι

/-- `punctualHilbPointsι R I` commutes with the base projections to `S`. -/
@[simp, reassoc, grind =]
theorem punctualHilbPointsι_toBase {X S : Scheme.{u}} {f : X ⟶ S} {n : ℕ}
    (R : HilbPointsRep f n) (I : X.IdealSheafData) :
    punctualHilbPointsι R I ≫ R.toBase = (punctualHilbPointsRep R I).toBase :=
  closedSubfunctorι_toBase R (I ^ n).subschemeι

/-- **Intrinsic Fogarty smoothness**: for any smooth quasi-projective surface
`f : X ⟶ Spec (.of k)` over an arbitrary field `k` and any `n : ℕ`, *every* `k`-scheme `(H, π)`
representing `hilbPointsFunctor f n` is quasi-projective and smooth of relative dimension `2 * n`
over `Spec (.of k)`. -/
theorem smoothOfRelativeDimension_of_represented_hilbPoints_surface
    {k : Type u} [Field k] {X H : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsQuasiProjective f] [SmoothOfRelativeDimension 2 f] (n : ℕ)
    (π : H ⟶ Spec (.of k)) (hrep : IsRepresentedBySchemeOver (hilbPointsFunctor f n) H π) :
    IsQuasiProjective π ∧ SmoothOfRelativeDimension (2 * n) π := by
  obtain ⟨H₀, π₀, hqp₀, hsm₀, hrep₀⟩ := fogarty_hilb_points_smooth f n
  refine ⟨?_, ?_⟩
  · exact (morphismProperty_iff_of_isRepresentedBySchemeOver
      @IsQuasiProjective.{u} hrep₀ hrep).mp hqp₀
  · rw [← schemeIsoOfRepresentedBySchemeOver_hom_comp hrep hrep₀]
    have h0d : SmoothOfRelativeDimension (0 + 2 * n)
        ((schemeIsoOfRepresentedBySchemeOver hrep hrep₀).hom ≫ π₀) := inferInstance
    simpa only [zero_add] using h0d

/-- Sharpness dichotomy on `𝔸^1_k`: at `n = 1` over `k = ULift.{u} ℚ`, the ambient Hilbert scheme
`hilbToSpec k k[X] 1 ≅ 𝔸^1_k` fails `IsProper`, whereas the punctual Hilbert scheme at the origin
`punctualHilbToSpec k k[X] (Ideal.span {X}) 1 ≅ Spec k` is proper and smooth of relative dimension
`0`. -/
theorem punctual_vs_ambient_affineLine_sharpness :
    let k := ULift.{u} ℚ
    let σ : Polynomial k →ₐ[k] k := Polynomial.aeval 0
    ¬ IsProper (Module.Grassmannian.hilbToSpec k (Polynomial k) 1) ∧
      IsProper (punctualHilbToSpec k (Polynomial k) (RingHom.ker σ.toRingHom) 1) ∧
      SmoothOfRelativeDimension 0
        (punctualHilbToSpec k (Polynomial k) (RingHom.ker σ.toRingHom) 1) := by
  intro k σ
  let eOver := punctualHilbOneSectionIsoSpec k (Polynomial k) σ
  let eScheme : punctualHilbScheme k (Polynomial k) (RingHom.ker σ.toRingHom) 1 ≅ Spec (.of k) :=
    (Over.forget (Spec (.of k))).mapIso eOver
  have hcomp : eScheme.hom ≫ 𝟙 (Spec (.of k)) =
      punctualHilbToSpec k (Polynomial k) (RingHom.ker σ.toRingHom) 1 := eOver.hom.w
  rw [Category.comp_id] at hcomp
  refine ⟨not_isProper_hilbOne_affineLine_rat, ?_, ?_⟩
  · rw [← hcomp]
    infer_instance
  · rw [← hcomp]
    infer_instance

end PunctualHilbertAndFogarty

/-! ### 3. Fulton–MacPherson Configuration Compactification `FM(X/S, I)` and `FM_n(X/S)` -/

section FultonMacPherson

/-- Factorwise effective Cartier lemma: blowing up a finite product `∏ a ∈ s, ℐ a` of quasi-coherent
ideal sheaves turns *every* factor `ℐ a` (`a ∈ s`) into an effective Cartier divisor. -/
theorem isEffectiveCartier_comap_finset_prod_blowupToBase {Y : Scheme.{u}} {α : Type*}
    (s : Finset α) (ℐ : α → Y.IdealSheafData) {a : α} (ha : a ∈ s) :
    ((ℐ a).comap (∏ b ∈ s, ℐ b).blowupToBase).IsEffectiveCartier := by
  classical
  rw [← Finset.mul_prod_erase s ℐ ha]
  exact Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase_mul_left (ℐ a) _

/-- The finite set of all Fulton–MacPherson collision screens `A ⊆ I` of cardinality `|A| ≥ 2`. -/
def fmScreenFinset (I : Type*) [Fintype I] : Finset (Finset I) :=
  Finset.univ.filter fun A : Finset I ↦ 2 ≤ A.card

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.fmScreenFinset`. -/
theorem fmScreenFinset_def (I : Type*) [Fintype I] :
    fmScreenFinset I = Finset.univ.filter fun A : Finset I ↦ 2 ≤ A.card := by
  unfold fmScreenFinset; rfl

/-- Membership in `fmScreenFinset I` is equivalent to `2 ≤ A.card`. -/
@[simp, grind =]
theorem mem_fmScreenFinset_iff {I : Type*} [Fintype I] {A : Finset I} :
    A ∈ fmScreenFinset I ↔ 2 ≤ A.card := by
  simp [fmScreenFinset]

/-- `fmScreenFinset I` is empty if and only if `Fintype.card I ≤ 1`. -/
theorem fmScreenFinset_eq_empty_iff (I : Type*) [Fintype I] :
    fmScreenFinset I = ∅ ↔ Fintype.card I ≤ 1 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra hlt
    have h2 : 2 ≤ (Finset.univ : Finset I).card := by
      rw [Finset.card_univ]; omega
    exact h Finset.univ (mem_fmScreenFinset_iff.mpr h2)
  · intro hle A hA
    have h2 := mem_fmScreenFinset_iff.mp hA
    have hcard := A.card_le_univ
    omega

/-- On `Fin 2`, the unique collision screen of size `≥ 2` is `Finset.univ = {0, 1}`. -/
theorem fmScreenFinset_fin_two :
    fmScreenFinset (Fin 2) = {Finset.univ} := by
  ext A
  rw [mem_fmScreenFinset_iff, Finset.mem_singleton]
  constructor
  · intro hA
    exact Finset.eq_univ_of_card A (le_antisymm A.card_le_univ hA)
  · rintro rfl
    decide

/-- **Fulton–MacPherson total center ideal sheaf** `∏_{|A| ≥ 2} ℐ_A` on `X^I_S`. -/
def fmCenterIdeal {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    (relConfigSpace f I).IdealSheafData :=
  ∏ A ∈ fmScreenFinset I, screenIdeal f A

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.fmCenterIdeal`. -/
theorem fmCenterIdeal_def {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    fmCenterIdeal f I = ∏ A ∈ fmScreenFinset I, screenIdeal f A := by
  unfold fmCenterIdeal; rfl

/-- The support of `fmCenterIdeal f I` equals the union of the supports of all collision screen
ideals `screenIdeal f A` (`2 ≤ A.card`). -/
theorem support_fmCenterIdeal {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    (fmCenterIdeal f I).support =
      (fmScreenFinset I).sup fun A ↦ (screenIdeal f A).support :=
  Scheme.IdealSheafData.support_finset_prod (fmScreenFinset I) (screenIdeal f)

/-- When `Fintype.card I ≤ 1`, `fmCenterIdeal f I` equals the unit ideal sheaf `⊤`. -/
theorem fmCenterIdeal_eq_top_of_card_le_one {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [Fintype I] (hI : Fintype.card I ≤ 1) :
    fmCenterIdeal f I = ⊤ := by
  rw [fmCenterIdeal_def, (fmScreenFinset_eq_empty_iff I).mpr hI, Finset.prod_empty]
  rfl

/-- **Open configuration space** `F(X/S, I) ⊆ X^I_S`: the open complement of the collision union
`(fmCenterIdeal f I).support`. -/
def openConfigOpens {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    (relConfigSpace f I).Opens :=
  (fmCenterIdeal f I).support.compl

/-- A point `z : relConfigSpace f I` lies in `openConfigOpens f I` iff it avoids the closed support
of `screenIdeal f A` for every `A` with `2 ≤ A.card`. -/
theorem mem_openConfigOpens_iff {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
    [Fintype I] (z : relConfigSpace f I) :
    z ∈ (openConfigOpens f I : Set (relConfigSpace f I)) ↔
      ∀ A : Finset I, 2 ≤ A.card → z ∉ ((screenIdeal f A).support : Set (relConfigSpace f I)) := by
  change z ∉ ((fmCenterIdeal f I).support : Set (relConfigSpace f I)) ↔ _
  rw [support_fmCenterIdeal, TopologicalSpace.Closeds.coe_finset_sup]
  simp [Finset.sup_eq_iSup, mem_fmScreenFinset_iff]

/-- **Fulton–MacPherson configuration space** `X[I]_S` over `S`: the scheme-theoretic blowup of
`relConfigSpace f I` along `fmCenterIdeal f I`. -/
@[expose]
def fmConfigSpace {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    Scheme.{u} :=
  (fmCenterIdeal f I).blowup

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.fmConfigSpace`. -/
theorem fmConfigSpace_def {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    fmConfigSpace f I = (fmCenterIdeal f I).blowup := rfl

/-- Canonical blowup projection `fmToConfig f I : X[I]_S ⟶ X^I_S`. -/
def fmToConfig {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    fmConfigSpace f I ⟶ relConfigSpace f I :=
  (fmCenterIdeal f I).blowupToBase

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.fmToConfig`. -/
theorem fmToConfig_def {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    fmToConfig f I = (fmCenterIdeal f I).blowupToBase := by
  unfold fmToConfig; rfl

/-- Structure morphism `fmToBase f I : X[I]_S ⟶ S`. -/
def fmToBase {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    fmConfigSpace f I ⟶ S :=
  fmToConfig f I ≫ relConfigHom f I

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.fmToBase`. -/
theorem fmToBase_def {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*) [Fintype I] :
    fmToBase f I = fmToConfig f I ≫ relConfigHom f I := by
  unfold fmToBase; rfl

/-- Every individual screen ideal `screenIdeal f A` (`2 ≤ A.card`) pulls back along
`fmToConfig f I` to an effective Cartier divisor on `fmConfigSpace f I`. -/
theorem isEffectiveCartier_comap_fmToConfig_screenIdeal {S X : Scheme.{u}} (f : X ⟶ S)
    {I : Type*} [Fintype I] {A : Finset I} (hA : 2 ≤ A.card) :
    ((screenIdeal f A).comap (fmToConfig f I)).IsEffectiveCartier :=
  isEffectiveCartier_comap_finset_prod_blowupToBase (fmScreenFinset I) (screenIdeal f)
    (mem_fmScreenFinset_iff.mpr hA)

/-- **Fulton–MacPherson screen projection** `X[I]_S ⟶ Bl_{Δ_A}(X^I_S)` induced by the universal
property of the blowup along `screenIdeal f A` for each `2 ≤ A.card`. -/
def fmScreenProj {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Fintype I]
    (A : Finset I) (hA : 2 ≤ A.card) :
    fmConfigSpace f I ⟶ (screenIdeal f A).blowup :=
  (screenIdeal f A).blowupLift (fmToConfig f I)
    (isEffectiveCartier_comap_fmToConfig_screenIdeal f hA)

/-- `fmScreenProj f A hA` commutes with the blowup projections to `relConfigSpace f I`. -/
@[simp, reassoc, grind =]
theorem fmScreenProj_blowupToBase {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*}
    [Fintype I] (A : Finset I) (hA : 2 ≤ A.card) :
    fmScreenProj f A hA ≫ (screenIdeal f A).blowupToBase = fmToConfig f I :=
  (screenIdeal f A).blowupLift_blowupToBase (fmToConfig f I) _

/-- Uniqueness of `fmScreenProj f A hA` as a morphism over `relConfigSpace f I`. -/
theorem eq_fmScreenProj {S X : Scheme.{u}} (f : X ⟶ S) {I : Type*} [Fintype I]
    (A : Finset I) (hA : 2 ≤ A.card) {g : fmConfigSpace f I ⟶ (screenIdeal f A).blowup}
    (hg : g ≫ (screenIdeal f A).blowupToBase = fmToConfig f I) :
    g = fmScreenProj f A hA :=
  (screenIdeal f A).eq_blowupLift (isEffectiveCartier_comap_fmToConfig_screenIdeal f hA) hg

/-- Over the open configuration space `openConfigOpens f I`, `fmToConfig f I` restricts to an
isomorphism. -/
instance instIsIsoFmToConfigRestrictOpenConfigOpens {S X : Scheme.{u}} (f : X ⟶ S)
    (I : Type*) [Fintype I] :
    IsIso (fmToConfig f I ∣_ openConfigOpens f I) :=
  (fmCenterIdeal f I).isIso_blowupToBase_restrict_compl_support

/-- Whenever `relConfigSpace f I` is locally Noetherian, `fmToConfig f I` is projective (and hence
proper and separated). -/
instance instIsProjectiveFmToConfig {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [Fintype I] [IsLocallyNoetherian (relConfigSpace f I)] :
    IsProjective (fmToConfig f I) :=
  (fmCenterIdeal f I).isProjective_blowupToBase_of_isLocallyNoetherian

/-- Whenever `f : X ⟶ S` is proper and `relConfigSpace f I` is locally Noetherian, the
Fulton–MacPherson space `fmToBase f I : X[I]_S ⟶ S` is proper over `S`. -/
instance instIsProperFmToBase {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] (I : Type*)
    [Fintype I] [IsLocallyNoetherian (relConfigSpace f I)] :
    IsProper (fmToBase f I) := by
  rw [fmToBase_def]
  have : IsProper (fmToConfig f I) := inferInstance
  infer_instance

/-- When `Fintype.card I ≤ 1`, `fmToConfig f I : X[I]_S ⟶ X^I_S` is an isomorphism. -/
theorem isIso_fmToConfig_of_card_le_one {S X : Scheme.{u}} (f : X ⟶ S) (I : Type*)
    [Fintype I] (hI : Fintype.card I ≤ 1) :
    IsIso (fmToConfig f I) := by
  change IsIso (fmCenterIdeal f I).blowupToBase
  rw [(fmCenterIdeal f I).isIso_blowupToBase_iff, fmCenterIdeal_eq_top_of_card_le_one f I hI,
    ← (⊤ : (relConfigSpace f I).IdealSheafData).isIso_blowupToBase_iff]
  infer_instance

/-- **Numbered Fulton–MacPherson configuration space** `FM_n(X/S) := fmConfigSpace f (Fin n)`. -/
abbrev fultonMacPhersonSpace {S X : Scheme.{u}} (f : X ⟶ S) (n : ℕ) : Scheme.{u} :=
  fmConfigSpace f (Fin n)

/-- Canonical blowup morphism `fultonMacPhersonToConfig f n : FM_n(X/S) ⟶ X^{Fin n}_S`. -/
abbrev fultonMacPhersonToConfig {S X : Scheme.{u}} (f : X ⟶ S) (n : ℕ) :
    fultonMacPhersonSpace f n ⟶ relConfigSpace f (Fin n) :=
  fmToConfig f (Fin n)

/-- Structure morphism `fultonMacPhersonToBase f n : FM_n(X/S) ⟶ S`. -/
abbrev fultonMacPhersonToBase {S X : Scheme.{u}} (f : X ⟶ S) (n : ℕ) :
    fultonMacPhersonSpace f n ⟶ S :=
  fmToBase f (Fin n)

/-- Collapse at `n = 0`: `FM_0(X/S) ≅ S`. -/
def fultonMacPhersonZeroIso {S X : Scheme.{u}} (f : X ⟶ S) :
    fultonMacPhersonSpace f 0 ≅ S :=
  @asIso _ _ _ _ (fultonMacPhersonToConfig f 0)
    (isIso_fmToConfig_of_card_le_one f (Fin 0) (by simp)) ≪≫ relConfigEmptyIso f (Fin 0)

/-- Forward morphism of `fultonMacPhersonZeroIso f`. -/
@[simp, grind =]
theorem fultonMacPhersonZeroIso_hom {S X : Scheme.{u}} (f : X ⟶ S) :
    (fultonMacPhersonZeroIso f).hom =
      fultonMacPhersonToConfig f 0 ≫ (relConfigEmptyIso f (Fin 0)).hom := by
  unfold fultonMacPhersonZeroIso; rfl

/-- Collapse at `n = 1`: `FM_1(X/S) ≅ X` over `S`. -/
def fultonMacPhersonOneIso {S X : Scheme.{u}} (f : X ⟶ S) :
    fultonMacPhersonSpace f 1 ≅ X :=
  @asIso _ _ _ _ (fultonMacPhersonToConfig f 1)
    (isIso_fmToConfig_of_card_le_one f (Fin 1) (by simp)) ≪≫ relConfigUniqueIso f (Fin 1)

/-- Forward morphism of `fultonMacPhersonOneIso f`. -/
@[simp, grind =]
theorem fultonMacPhersonOneIso_hom {S X : Scheme.{u}} (f : X ⟶ S) :
    (fultonMacPhersonOneIso f).hom =
      fultonMacPhersonToConfig f 1 ≫ (relConfigUniqueIso f (Fin 1)).hom := by
  unfold fultonMacPhersonOneIso; rfl

/-- At `n = 2`, the Fulton–MacPherson center ideal equals the diagonal ideal
`screenIdeal f Finset.univ`, so `FM_2(X/S) = Bl_Δ(X ×_S X)`. -/
theorem fultonMacPhersonTwoCenter_eq_screenIdeal {S X : Scheme.{u}} (f : X ⟶ S) :
    fmCenterIdeal f (Fin 2) = screenIdeal f (Finset.univ : Finset (Fin 2)) := by
  rw [fmCenterIdeal_def, fmScreenFinset_fin_two, Finset.prod_singleton]

end FultonMacPherson

/-! ### 4. Effective Chow Cycles and the Hilbert–Chow Zero-Cycle Interface -/

section ChowCycleInterface

/-- **Monoid of effective `d`-cycles** on a scheme `X`: cycles supported in specialization height
`d` with nonnegative integer multiplicities (the set-theoretic points of the Chow monoid in
dimension `d`). -/
def effectiveCyclesOfDimension (X : Scheme.{u}) (d : ℤ) : AddSubmonoid (AlgebraicCycle X ℤ) where
  carrier := {c : AlgebraicCycle X ℤ | c ∈ Chow.cyclesOfDimension X d ∧ 0 ≤ c}
  zero_mem' := ⟨(Chow.cyclesOfDimension X d).zero_mem, le_rfl⟩
  add_mem' ha hb := ⟨(Chow.cyclesOfDimension X d).add_mem ha.1 hb.1, add_nonneg ha.2 hb.2⟩

/-- Membership characterization for `PaperLib.AlgebraicGeometry.effectiveCyclesOfDimension`. -/
@[grind =]
theorem mem_effectiveCyclesOfDimension_iff {X : Scheme.{u}} {d : ℤ} {c : AlgebraicCycle X ℤ} :
    c ∈ effectiveCyclesOfDimension X d ↔ c ∈ Chow.cyclesOfDimension X d ∧ 0 ≤ c := by
  unfold effectiveCyclesOfDimension; rfl

/-- Inclusion of `effectiveCyclesOfDimension X d` into the group `Chow.cyclesOfDimension X d`
followed by rational equivalence produces an additive monoid homomorphism to `ChowGroup X d`. -/
def effectiveToChowMonoidHom (X : Scheme.{u}) [IsLocallyNoetherian X] (d : ℤ) :
    effectiveCyclesOfDimension X d →+ ChowGroup X d where
  toFun c := Chow.cycleClass ⟨c.1, (mem_effectiveCyclesOfDimension_iff.mp c.2).1⟩
  map_zero' := map_zero Chow.cycleClass
  map_add' c₁ c₂ := map_add Chow.cycleClass
    ⟨c₁.1, (mem_effectiveCyclesOfDimension_iff.mp c₁.2).1⟩
    ⟨c₂.1, (mem_effectiveCyclesOfDimension_iff.mp c₂.2).1⟩

/-- Evaluation of `effectiveToChowMonoidHom X d`. -/
@[simp, grind =]
theorem effectiveToChowMonoidHom_apply {X : Scheme.{u}} [IsLocallyNoetherian X] {d : ℤ}
    (c : effectiveCyclesOfDimension X d) :
    effectiveToChowMonoidHom X d c =
      Chow.cycleClass ⟨c.1, (mem_effectiveCyclesOfDimension_iff.mp c.2).1⟩ := by
  unfold effectiveToChowMonoidHom; rfl

/-- Predicate that `c : AlgebraicCycle X ℤ` is an **effective zero-cycle of degree `n`** on a
quasi-compact `S`-scheme `f : X ⟶ S`. -/
def IsEffectiveZeroCycleOfDegree {X S : Scheme.{u}} [CompactSpace X] (f : X ⟶ S) (n : ℕ)
    (c : AlgebraicCycle X ℤ) : Prop :=
  c ∈ effectiveCyclesOfDimension X 0 ∧ AlgebraicCycle.degree f c = (n : ℤ)

/-- Unfolding of `PaperLib.AlgebraicGeometry.IsEffectiveZeroCycleOfDegree`. -/
@[grind =]
theorem isEffectiveZeroCycleOfDegree_iff {X S : Scheme.{u}} [CompactSpace X] (f : X ⟶ S) (n : ℕ)
    (c : AlgebraicCycle X ℤ) :
    IsEffectiveZeroCycleOfDegree f n c ↔
      (c ∈ Chow.cyclesOfDimension X 0 ∧ 0 ≤ c) ∧ AlgebraicCycle.degree f c = (n : ℤ) := by
  unfold IsEffectiveZeroCycleOfDegree effectiveCyclesOfDimension; rfl

/-- For any closed subscheme `V(I) ⊆ X` of a locally Noetherian scheme `X` whose codimension-zero
points have specialization height `d`, the fundamental cycle pushforward `subschemeCycle I` lies in
`effectiveCyclesOfDimension X d`. -/
theorem subschemeCycle_mem_effectiveCyclesOfDimension {X : Scheme.{u}} [IsLocallyNoetherian X]
    {I : X.IdealSheafData} {d : ℤ}
    (hI : ∀ y : I.subscheme, coheight y = 0 → y ∈ Chow.pointsOfDimension I.subscheme d) :
    AlgebraicCycle.subschemeCycle I ∈ effectiveCyclesOfDimension X d :=
  ⟨AlgebraicCycle.subschemeCycle_mem_cyclesOfDimension hI, AlgebraicCycle.subschemeCycle_nonneg I⟩

/-- **Hilbert–Chow zero-cycle class** of a zero-dimensional closed subscheme `V(I) ⊆ X` in
`ChowGroup X 0`. -/
def hilbertChowZeroClass {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hI : ∀ y : I.subscheme, coheight y = 0 → y ∈ Chow.pointsOfDimension I.subscheme 0) :
    ChowGroup X 0 :=
  effectiveToChowMonoidHom X 0 ⟨AlgebraicCycle.subschemeCycle I,
    subschemeCycle_mem_effectiveCyclesOfDimension hI⟩

/-- `hilbertChowZeroClass I hI` agrees with `Chow.subschemeChowClass I hI`. -/
@[simp, grind =]
theorem hilbertChowZeroClass_eq_subschemeChowClass {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData)
    (hI : ∀ y : I.subscheme, coheight y = 0 → y ∈ Chow.pointsOfDimension I.subscheme 0) :
    hilbertChowZeroClass I hI = Chow.subschemeChowClass I hI := by
  rw [hilbertChowZeroClass, effectiveToChowMonoidHom_apply, Chow.subschemeChowClass_def]

/-- **Configuration zero-cycle**: symmetric sum `∑ i, [p i]` associated to an `I`-tuple of closed
dimension-`0` points on `X`. -/
def configZeroCycle {X : Scheme.{u}} {I : Type*} [Fintype I]
    (p : I → {x : X // x ∈ Chow.pointsOfDimension X 0}) :
    effectiveCyclesOfDimension X 0 :=
  ∑ i : I, ⟨AlgebraicCycle.primeCycle (p i).1,
    ⟨AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr (p i).2,
      AlgebraicCycle.primeCycle_nonneg (p i).1⟩⟩

/-- Underlying cycle of `configZeroCycle p`. -/
@[simp, grind =]
theorem coe_configZeroCycle {X : Scheme.{u}} {I : Type*} [Fintype I]
    (p : I → {x : X // x ∈ Chow.pointsOfDimension X 0}) :
    (configZeroCycle p : AlgebraicCycle X ℤ) = ∑ i : I, AlgebraicCycle.primeCycle (p i).1 := by
  simp [configZeroCycle]

/-- When every marked point `p i` has residue degree `1` over `S` (in particular for `k`-rational
closed points over `Spec k`), `configZeroCycle p` is an effective zero-cycle of degree
`Fintype.card I`. -/
theorem isEffectiveZeroCycleOfDegree_configZeroCycle {X S : Scheme.{u}} [CompactSpace X]
    (f : X ⟶ S) {I : Type*} [Fintype I]
    (p : I → {x : X // x ∈ Chow.pointsOfDimension X 0})
    (hdeg : ∀ i : I, f.residueDegree (p i).1 = 1) :
    IsEffectiveZeroCycleOfDegree f (Fintype.card I) (configZeroCycle p : AlgebraicCycle X ℤ) := by
  refine ⟨(configZeroCycle p).2, ?_⟩
  rw [coe_configZeroCycle, map_sum]
  calc
    ∑ i : I, AlgebraicCycle.degree f (AlgebraicCycle.primeCycle (p i).1)
        = ∑ i : I, (f.residueDegree (p i).1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ ↦ AlgebraicCycle.degree_primeCycle f (p i).1
    _ = ∑ _i : I, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hdeg i, Nat.cast_one]
    _ = (Fintype.card I : ℤ) := by simp

/-- Fat-point multiplicity witness: on `Z = Spec (.of (DualNumber K))` over any field `K`, the
fundamental cycle equals `2 • [z₀]` and its Chow class under `ChowGroup.equivIntOfUnique` equals
`2 ∈ ℤ`. -/
theorem dualNumber_hilbertChow_degree_two (K : Type u) [Field K] :
    let Z := Spec (.of (DualNumber K))
    let hZ : ∀ y : (⊥ : Z.IdealSheafData).subscheme, coheight y = 0 →
        y ∈ Chow.pointsOfDimension (⊥ : Z.IdealSheafData).subscheme 0 := fun y _ ↦ by
      have hsub : Subsingleton (⊥ : Z.IdealSheafData).subscheme :=
        (⊥ : Z.IdealSheafData).subschemeι.isClosedEmbedding.injective.subsingleton
      exact Chow.mem_pointsOfDimension.mpr
        ⟨0, by exact_mod_cast Order.height_eq_zero.mpr fun z _ ↦ (hsub.elim y z).le, rfl⟩
    Chow.ChowGroup.equivIntOfUnique Z (hilbertChowZeroClass (⊥ : Z.IdealSheafData) hZ) = 2 := by
  intro Z hZ
  rw [hilbertChowZeroClass_eq_subschemeChowClass, Chow.subschemeChowClass_def,
    Chow.ChowGroup.equivIntOfUnique_cycleClass]
  have hsub : AlgebraicCycle.subschemeCycle (⊥ : Z.IdealSheafData) =
      AlgebraicCycle.fundamentalCycle Z := by
    rw [AlgebraicCycle.subschemeCycle_def]
    exact AlgebraicCycle.map_height_fundamentalCycle_of_isIso (⊥ : Z.IdealSheafData).subschemeι
  change AlgebraicCycle.subschemeCycle (⊥ : Z.IdealSheafData) default = 2
  rw [hsub, AlgebraicCycle.fundamentalCycle_apply, Scheme.geometricMultiplicity_spec_dualNumber]
  rfl

end ChowCycleInterface

end AlgebraicGeometry

end PaperLib
