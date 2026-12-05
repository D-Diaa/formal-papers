module

public import PaperLib.RingTheory.StanleyReisner.Defs
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-!
# Projective Stanley–Reisner Schemes, Closed Immersions, Properness, and Vertex Links

Homogeneous Stanley–Reisner ideals, graded quotient morphisms, projective Stanley–Reisner schemes
`PaperLib.AlgebraicGeometry.projStanleyReisner` (with simplicial complex specializations), ambient
and functorial closed immersions, reducedness, properness over `Spec (.of R)` on `Fin (n + 1)`, the
singleton-emptiness dichotomy, coordinate contraction `PaperLib.LowerSet.contractNth`, and
pulled-back vertex links `PaperLib.PreAbstractSimplicialComplex.pullbackLink`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MvPolynomial.stanleyReisnerHomogeneousIdeal`,
  `PaperLib.MvPolynomial.stanleyReisnerGradedMk`,
  `PaperLib.MvPolynomial.stanleyReisnerGradedFactor`,
  `PaperLib.AlgebraicGeometry.projStanleyReisner`,
  `PaperLib.PreAbstractSimplicialComplex.projStanleyReisner`,
  `PaperLib.AbstractSimplicialComplex.projStanleyReisner`:
  homogeneous Stanley–Reisner ideals, graded quotient morphisms, and projective face schemes.
- `PaperLib.AlgebraicGeometry.projStanleyReisnerι`,
  `PaperLib.AlgebraicGeometry.projStanleyReisnerMap`:
  ambient and functorial closed immersions of projective Stanley–Reisner schemes.
- `PaperLib.LowerSet.contractNth`, `PaperLib.PreAbstractSimplicialComplex.pullbackLink`:
  coordinate contraction and pulled-back vertex-link precomplexes.

## Main results

- `PaperLib.AlgebraicGeometry.instIsReducedProjStanleyReisner`,
  `PaperLib.AlgebraicGeometry.instIsClosedImmersionProjStanleyReisnerι`,
  `PaperLib.AlgebraicGeometry.projStanleyReisnerι_toSpecCoeff`,
  `PaperLib.AlgebraicGeometry.instIsClosedImmersionProjStanleyReisnerMap`,
  `PaperLib.AlgebraicGeometry.projStanleyReisnerMap_refl`,
  `PaperLib.AlgebraicGeometry.projStanleyReisnerMap_comp`,
  `PaperLib.AlgebraicGeometry.projStanleyReisnerMap_ι`,
  `PaperLib.AlgebraicGeometry.projStanleyReisnerMap_toSpecCoeff`: reducedness, closed
  immersions, and functoriality.
- `PaperLib.AlgebraicGeometry.instIsProperProjStanleyReisner`,
  `PaperLib.AlgebraicGeometry.iSup_basicOpen_projStanleyReisner_eq_top`,
  `PaperLib.AlgebraicGeometry.nonempty_basicOpen_stanleyReisnerVar_iff`,
  `PaperLib.AlgebraicGeometry.nonempty_projStanleyReisner_iff`,
  `PaperLib.AlgebraicGeometry.isEmpty_projStanleyReisner_iff`,
  `PaperLib.AbstractSimplicialComplex.instNonemptyProjStanleyReisner`: properness over
  `Spec (.of R)` on `Fin (n + 1)`, standard open cover, and singleton-emptiness dichotomy.
- `PaperLib.LowerSet.contractNth_eq_bot_iff`,
  `PaperLib.PreAbstractSimplicialComplex.coe_mem_contractNth_faceIdeal_iff`,
  `PaperLib.PreAbstractSimplicialComplex.faceIdeal_pullbackLink`: face-ideal characterization of
  pulled-back vertex links.

## References

- David A. Cox, John B. Little, and Henry K. Schenck, *Toric Varieties*, Graduate Studies in
  Mathematics **124**, American Mathematical Society, Providence, RI, 2011, `doi:10.1090/gsm/124`.
- Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York, 1977, `doi:10.1007/978-1-4757-3849-0`.
- Ezra Miller and Bernd Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in
  Mathematics **227**, Springer-Verlag, New York, 2005, `doi:10.1007/b138602`.
- Richard P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics
  **41**, Birkhäuser, Boston, 1996, `doi:10.1007/b139094`.

## Tags

Stanley–Reisner ideal, projective Stanley–Reisner scheme, closed immersion, properness, vertex link
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v
namespace PaperLib
namespace MvPolynomial
section HomogeneousIdealAndGradedMaps
variable (R : Type*) [CommRing R] {ι : Type*}
/-- Stanley–Reisner ideal of `F : LowerSet (Set ι)` bundled as a homogeneous ideal. -/
@[expose] noncomputable def stanleyReisnerHomogeneousIdeal (F : LowerSet (Set ι)) :
    HomogeneousIdeal (homogeneousSubmodule ι R) :=
  ⟨stanleyReisnerIdeal R F, isHomogeneous_stanleyReisnerIdeal R F⟩

/-- Definitional unfolding of `PaperLib.MvPolynomial.stanleyReisnerHomogeneousIdeal`. -/
lemma stanleyReisnerHomogeneousIdeal_def (F : LowerSet (Set ι)) :
    stanleyReisnerHomogeneousIdeal R F =
      ⟨stanleyReisnerIdeal R F, isHomogeneous_stanleyReisnerIdeal R F⟩ := (rfl)

/-- The underlying ideal of `stanleyReisnerHomogeneousIdeal R F` is `stanleyReisnerIdeal R F`. -/
@[simp, grind =] lemma toIdeal_stanleyReisnerHomogeneousIdeal (F : LowerSet (Set ι)) :
    (stanleyReisnerHomogeneousIdeal R F).toIdeal = stanleyReisnerIdeal R F := (rfl)

/-- Membership in `stanleyReisnerHomogeneousIdeal R F` matches `stanleyReisnerIdeal R F`. -/
@[simp, grind =] theorem mem_stanleyReisnerHomogeneousIdeal_iff {F : LowerSet (Set ι)}
    {f : _root_.MvPolynomial ι R} :
    f ∈ stanleyReisnerHomogeneousIdeal R F ↔ f ∈ stanleyReisnerIdeal R F := Iff.rfl

/-- The homogeneous Stanley–Reisner ideal of `⊥` is `⊤`. -/
@[simp, grind =] theorem stanleyReisnerHomogeneousIdeal_bot :
    stanleyReisnerHomogeneousIdeal R (⊥ : LowerSet (Set ι)) = ⊤ :=
  HomogeneousIdeal.toIdeal_injective ((stanleyReisnerIdeal_bot R).trans
    HomogeneousIdeal.toIdeal_top.symm)

/-- The homogeneous Stanley–Reisner ideal of `⊤` is `⊥`. -/
@[simp, grind =] theorem stanleyReisnerHomogeneousIdeal_top :
    stanleyReisnerHomogeneousIdeal R (⊤ : LowerSet (Set ι)) = ⊥ :=
  HomogeneousIdeal.toIdeal_injective ((stanleyReisnerIdeal_top R).trans
    HomogeneousIdeal.toIdeal_bot.symm)

/-- `stanleyReisnerHomogeneousIdeal R` reverses inclusion of lower sets. -/
theorem stanleyReisnerHomogeneousIdeal_anti :
    Antitone (stanleyReisnerHomogeneousIdeal R :
      LowerSet (Set ι) → HomogeneousIdeal (homogeneousSubmodule ι R)) :=
  fun _ _ hFG ↦ stanleyReisnerIdeal_anti R hFG

/-- Identifies `stanleyReisnerVar R F i` with `Ideal.Quotient.mk _ (X i)`. -/
theorem stanleyReisnerVar_eq_mk_X (F : LowerSet (Set ι)) (i : ι) :
    (stanleyReisnerVar R F i :
      _root_.MvPolynomial ι R ⧸ (stanleyReisnerHomogeneousIdeal R F).toIdeal) =
      Ideal.Quotient.mk (stanleyReisnerHomogeneousIdeal R F).toIdeal (X i) :=
  show stanleyReisnerVar R F i = Ideal.Quotient.mk (stanleyReisnerIdeal R F) (X i) by
    rw [stanleyReisnerVar_def, stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk]

/-- Each coordinate residue class `stanleyReisnerVar R F i` has degree `1` in the quotient. -/
theorem stanleyReisnerVar_mem_quotientGrading (F : LowerSet (Set ι)) (i : ι) :
    (stanleyReisnerVar R F i :
      _root_.MvPolynomial ι R ⧸ (stanleyReisnerHomogeneousIdeal R F).toIdeal) ∈
      (stanleyReisnerHomogeneousIdeal R F).quotientGrading 1 :=
  stanleyReisnerVar_eq_mk_X R F i ▸
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_X R i)

/-- Canonical surjective graded quotient homomorphism onto the graded Stanley–Reisner ring. -/
@[expose] noncomputable def stanleyReisnerGradedMk (F : LowerSet (Set ι)) :
    homogeneousSubmodule ι R →+*ᵍ (stanleyReisnerHomogeneousIdeal R F).quotientGrading :=
  ⟨(Ideal.Quotient.mkₐ R (stanleyReisnerHomogeneousIdeal R F).toIdeal).toRingHom,
    fun hx ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hx⟩

/-- Definitional unfolding of `PaperLib.MvPolynomial.stanleyReisnerGradedMk`. -/
lemma stanleyReisnerGradedMk_def (F : LowerSet (Set ι)) :
    stanleyReisnerGradedMk R F =
      ⟨(Ideal.Quotient.mkₐ R (stanleyReisnerHomogeneousIdeal R F).toIdeal).toRingHom,
        fun hx ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hx⟩ := (rfl)

/-- Evaluating `stanleyReisnerGradedMk R F` on `f` equals `stanleyReisnerMk R F f`. -/
@[simp, grind =] lemma stanleyReisnerGradedMk_apply (F : LowerSet (Set ι))
    (f : _root_.MvPolynomial ι R) :
    stanleyReisnerGradedMk R F f = stanleyReisnerMk R F f := by
  change Ideal.Quotient.mk (stanleyReisnerIdeal R F) f = stanleyReisnerMk R F f
  rw [stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk]

/-- `stanleyReisnerGradedMk R F` sends `X i` to `stanleyReisnerVar R F i`. -/
@[grind =] lemma stanleyReisnerGradedMk_X (F : LowerSet (Set ι)) (i : ι) :
    stanleyReisnerGradedMk R F (X i) = stanleyReisnerVar R F i := by
  rw [stanleyReisnerGradedMk_apply, stanleyReisnerMk_X]

/-- `stanleyReisnerGradedMk R F` is surjective. -/
theorem stanleyReisnerGradedMk_surjective (F : LowerSet (Set ι)) :
    Function.Surjective (stanleyReisnerGradedMk R F) := Ideal.Quotient.mk_surjective

/-- The quotient irrelevant ideal lies in the mapped polynomial irrelevant ideal. -/
theorem irrelevant_le_map_stanleyReisnerGradedMk (F : LowerSet (Set ι)) :
    HomogeneousIdeal.irrelevant (stanleyReisnerHomogeneousIdeal R F).quotientGrading ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R)).map (stanleyReisnerGradedMk R F) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _ (stanleyReisnerGradedMk_surjective R F)

/-- Surjective graded quotient homomorphism induced by an inclusion `F ≤ G` of lower sets. -/
@[expose] noncomputable def stanleyReisnerGradedFactor {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    (stanleyReisnerHomogeneousIdeal R G).quotientGrading →+*ᵍ
      (stanleyReisnerHomogeneousIdeal R F).quotientGrading where
  toRingHom := Ideal.Quotient.factor
    (show (stanleyReisnerHomogeneousIdeal R G).toIdeal ≤
      (stanleyReisnerHomogeneousIdeal R F).toIdeal from stanleyReisnerIdeal_anti R hFG)
  map_mem hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    change Ideal.Quotient.factor _ (Ideal.Quotient.mk _ p) ∈ _
    rw [Ideal.Quotient.factor_mk]; exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hp

/-- Definitional unfolding of `(stanleyReisnerGradedFactor R hFG).toRingHom`. -/
lemma stanleyReisnerGradedFactor_def {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    (stanleyReisnerGradedFactor R hFG).toRingHom =
      Ideal.Quotient.factor (stanleyReisnerIdeal_anti R hFG) := (rfl)

/-- Evaluating `stanleyReisnerGradedFactor R hFG` on `x` equals `stanleyReisnerFactor R hFG x`. -/
@[simp, grind =] lemma stanleyReisnerGradedFactor_apply {F G : LowerSet (Set ι)} (hFG : F ≤ G)
    (x : StanleyReisnerRing R G) :
    stanleyReisnerGradedFactor R hFG x = stanleyReisnerFactor R hFG x := by
  obtain ⟨f, rfl⟩ := stanleyReisnerMk_surjective R G x
  rw [stanleyReisnerFactor_mk, stanleyReisnerMk_def, stanleyReisnerMk_def,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.factor_mk (stanleyReisnerIdeal_anti R hFG) f

/-- Action of `stanleyReisnerGradedFactor R hFG` on `stanleyReisnerMk R G f`. -/
@[grind =] lemma stanleyReisnerGradedFactor_mk {F G : LowerSet (Set ι)} (hFG : F ≤ G)
    (f : _root_.MvPolynomial ι R) :
    stanleyReisnerGradedFactor R hFG (stanleyReisnerMk R G f) = stanleyReisnerMk R F f := by
  rw [stanleyReisnerGradedFactor_apply, stanleyReisnerFactor_mk]

/-- Action of `stanleyReisnerGradedFactor R hFG` on `stanleyReisnerVar R G i`. -/
@[grind =] lemma stanleyReisnerGradedFactor_var {F G : LowerSet (Set ι)} (hFG : F ≤ G)
    (i : ι) :
    stanleyReisnerGradedFactor R hFG (stanleyReisnerVar R G i) = stanleyReisnerVar R F i := by
  rw [stanleyReisnerGradedFactor_apply, stanleyReisnerFactor_var]

/-- `stanleyReisnerGradedFactor R hFG` is surjective for every inclusion `F ≤ G`. -/
theorem stanleyReisnerGradedFactor_surjective {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    Function.Surjective (stanleyReisnerGradedFactor R hFG) :=
  Ideal.Quotient.factor_surjective (stanleyReisnerIdeal_anti R hFG)

/-- For `le_refl F`, `stanleyReisnerGradedFactor R` is the identity graded ring homomorphism. -/
@[simp] theorem stanleyReisnerGradedFactor_refl (F : LowerSet (Set ι)) :
    stanleyReisnerGradedFactor R (le_refl F) =
      GradedRingHom.id (stanleyReisnerHomogeneousIdeal R F).quotientGrading := by
  ext x; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.factor_mk (stanleyReisnerIdeal_anti R (le_refl F)) f

/-- Composition of graded quotient factor maps induced by `F ≤ G` and `G ≤ H`. -/
@[simp] theorem stanleyReisnerGradedFactor_comp {F G H : LowerSet (Set ι)}
    (hFG : F ≤ G) (hGH : G ≤ H) :
    (stanleyReisnerGradedFactor R hFG).comp (stanleyReisnerGradedFactor R hGH) =
      stanleyReisnerGradedFactor R (hFG.trans hGH) := by
  ext x; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.factor (stanleyReisnerIdeal_anti R hFG)
      (Ideal.Quotient.factor (stanleyReisnerIdeal_anti R hGH)
        (Ideal.Quotient.mk (stanleyReisnerIdeal R H) f)) =
    Ideal.Quotient.factor (stanleyReisnerIdeal_anti R (hFG.trans hGH))
      (Ideal.Quotient.mk (stanleyReisnerIdeal R H) f)
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

/-- Composing `stanleyReisnerGradedFactor R hFG` with `stanleyReisnerGradedMk R G` yields
`stanleyReisnerGradedMk R F`. -/
@[simp] theorem stanleyReisnerGradedFactor_comp_stanleyReisnerGradedMk {F G : LowerSet (Set ι)}
    (hFG : F ≤ G) :
    (stanleyReisnerGradedFactor R hFG).comp (stanleyReisnerGradedMk R G) =
      stanleyReisnerGradedMk R F := by
  ext f; exact Ideal.Quotient.factor_mk (stanleyReisnerIdeal_anti R hFG) f

/-- The irrelevant ideal of the `F`-quotient lies in the mapped irrelevant ideal of `G`. -/
theorem irrelevant_le_map_stanleyReisnerGradedFactor {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    HomogeneousIdeal.irrelevant (stanleyReisnerHomogeneousIdeal R F).quotientGrading ≤
      (HomogeneousIdeal.irrelevant (stanleyReisnerHomogeneousIdeal R G).quotientGrading).map
        (stanleyReisnerGradedFactor R hFG) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _ (stanleyReisnerGradedFactor_surjective R hFG)
end HomogeneousIdealAndGradedMaps
end MvPolynomial
namespace AlgebraicGeometry
section ProjectiveSchemeAndClosedImmersions
/-- Projective Stanley–Reisner scheme `Proj (R[X_i] ⧸ I_F)` attached to `F : LowerSet (Set ι)`. -/
noncomputable abbrev projStanleyReisner (R : Type (max u v)) [CommRing R] {ι : Type v}
    (F : LowerSet (Set ι)) : Scheme.{max u v} :=
  Proj (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projStanleyReisner`. -/
lemma projStanleyReisner_def (R : Type (max u v)) [CommRing R] {ι : Type v} (F : LowerSet (Set ι)) :
    projStanleyReisner R F =
      Proj (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading := (rfl)

/-- Over any reduced commutative ring `R`, `projStanleyReisner R F` is a reduced scheme. -/
instance instIsReducedProjStanleyReisner (R : Type (max u v)) [CommRing R] [_root_.IsReduced R]
    {ι : Type v} (F : LowerSet (Set ι)) : IsReduced (projStanleyReisner R F) :=
  have : _root_.IsReduced (_root_.MvPolynomial ι R ⧸
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal) :=
    _root_.MvPolynomial.instIsReducedStanleyReisnerRing R F
  Proj.isReduced (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading

/-- Closed immersion of `projStanleyReisner R F` into ambient projective polynomial space. -/
@[expose] noncomputable def projStanleyReisnerι (R : Type (max u v)) [CommRing R] {ι : Type v}
    (F : LowerSet (Set ι)) :
    projStanleyReisner R F ⟶ Proj (_root_.MvPolynomial.homogeneousSubmodule ι R) :=
  Proj.map (MvPolynomial.stanleyReisnerGradedMk R F)
    (MvPolynomial.irrelevant_le_map_stanleyReisnerGradedMk R F)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projStanleyReisnerι`. -/
lemma projStanleyReisnerι_def (R : Type (max u v)) [CommRing R] {ι : Type v}
    (F : LowerSet (Set ι)) :
    projStanleyReisnerι R F = Proj.map (MvPolynomial.stanleyReisnerGradedMk R F)
      (MvPolynomial.irrelevant_le_map_stanleyReisnerGradedMk R F) := (rfl)

/-- `projStanleyReisnerι R F` is a closed immersion. -/
instance instIsClosedImmersionProjStanleyReisnerι (R : Type (max u v)) [CommRing R] {ι : Type v}
    (F : LowerSet (Set ι)) : IsClosedImmersion (projStanleyReisnerι R F) :=
  Proj.isClosedImmersion_map _ _ (MvPolynomial.stanleyReisnerGradedMk_surjective R F)

/-- `projStanleyReisnerι R F` commutes with `Proj.toSpecCoeff`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerι_toSpecCoeff (R : Type (max u v)) [CommRing R] {ι : Type v}
    (F : LowerSet (Set ι)) :
    projStanleyReisnerι R F ≫ Proj.toSpecCoeff (_root_.MvPolynomial.homogeneousSubmodule ι R) =
      Proj.toSpecCoeff (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading := by
  refine Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ?_
  change Ideal.Quotient.mk (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal
    (algebraMap R (_root_.MvPolynomial.homogeneousSubmodule ι R 0) r) =
      algebraMap R ((MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading 0) r
  rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap,
    ← Ideal.Quotient.mk_algebraMap]

/-- Functorial closed immersion `projStanleyReisner R F ⟶ projStanleyReisner R G` for `F ≤ G`. -/
@[expose] noncomputable def projStanleyReisnerMap (R : Type (max u v)) [CommRing R] {ι : Type v}
    {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    projStanleyReisner R F ⟶ projStanleyReisner R G :=
  Proj.map (MvPolynomial.stanleyReisnerGradedFactor R hFG)
    (MvPolynomial.irrelevant_le_map_stanleyReisnerGradedFactor R hFG)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projStanleyReisnerMap`. -/
lemma projStanleyReisnerMap_def (R : Type (max u v)) [CommRing R] {ι : Type v}
    {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    projStanleyReisnerMap R hFG = Proj.map (MvPolynomial.stanleyReisnerGradedFactor R hFG)
      (MvPolynomial.irrelevant_le_map_stanleyReisnerGradedFactor R hFG) := (rfl)

/-- `projStanleyReisnerMap R hFG` is a closed immersion for every inclusion `F ≤ G`. -/
instance instIsClosedImmersionProjStanleyReisnerMap (R : Type (max u v)) [CommRing R] {ι : Type v}
    {F G : LowerSet (Set ι)} (hFG : F ≤ G) : IsClosedImmersion (projStanleyReisnerMap R hFG) :=
  Proj.isClosedImmersion_map _ _ (MvPolynomial.stanleyReisnerGradedFactor_surjective R hFG)

/-- For `le_refl F`, `projStanleyReisnerMap R` is the identity morphism on
`projStanleyReisner R F`. -/
@[simp] theorem projStanleyReisnerMap_refl (R : Type (max u v)) [CommRing R] {ι : Type v}
    (F : LowerSet (Set ι)) :
    projStanleyReisnerMap R (le_refl F) = 𝟙 (projStanleyReisner R F) := by
  rw [projStanleyReisnerMap_def]
  exact (Proj.map_congr (MvPolynomial.stanleyReisnerGradedFactor_refl R F) _ (by simp)).trans
    Proj.map_id

/-- Functorial composition of `projStanleyReisnerMap` for `F ≤ G` and `G ≤ H`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerMap_comp (R : Type (max u v)) [CommRing R] {ι : Type v}
    {F G H : LowerSet (Set ι)} (hFG : F ≤ G) (hGH : G ≤ H) :
    projStanleyReisnerMap R hFG ≫ projStanleyReisnerMap R hGH =
      projStanleyReisnerMap R (hFG.trans hGH) := by
  rw [projStanleyReisnerMap_def, projStanleyReisnerMap_def, ← Proj.map_comp]
  exact Proj.map_congr (MvPolynomial.stanleyReisnerGradedFactor_comp R hFG hGH) _ _

/-- Compatibility of `projStanleyReisnerMap R hFG` with the ambient closed immersions
`projStanleyReisnerι`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerMap_ι (R : Type (max u v)) [CommRing R] {ι : Type v}
    {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    projStanleyReisnerMap R hFG ≫ projStanleyReisnerι R G = projStanleyReisnerι R F := by
  rw [projStanleyReisnerMap_def, projStanleyReisnerι_def, ← Proj.map_comp]
  exact Proj.map_congr
    (MvPolynomial.stanleyReisnerGradedFactor_comp_stanleyReisnerGradedMk R hFG) _ _

/-- `projStanleyReisnerMap R hFG` commutes with `Proj.toSpecCoeff`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerMap_toSpecCoeff (R : Type (max u v)) [CommRing R] {ι : Type v}
    {F G : LowerSet (Set ι)} (hFG : F ≤ G) :
    projStanleyReisnerMap R hFG ≫
        Proj.toSpecCoeff (MvPolynomial.stanleyReisnerHomogeneousIdeal R G).quotientGrading =
      Proj.toSpecCoeff (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading := by
  rw [← projStanleyReisnerι_toSpecCoeff R G, ← Category.assoc, projStanleyReisnerMap_ι,
    projStanleyReisnerι_toSpecCoeff]

/-- On `Fin (n + 1)` vertices, `projStanleyReisner R F` is proper over `Spec (.of R)`. -/
instance instIsProperProjStanleyReisner (R : Type u) [CommRing R] {n : ℕ}
    (F : LowerSet (Set (Fin (n + 1)))) :
    IsProper (projStanleyReisner R F ↘ Spec (.of R)) := inferInstance

/-- On `Fin (n + 1)` vertices, the standard opens `D₊(xᵢ)` cover `projStanleyReisner R F`. -/
theorem iSup_basicOpen_projStanleyReisner_eq_top (R : Type u) [CommRing R] {n : ℕ}
    (F : LowerSet (Set (Fin (n + 1)))) :
    (⨆ i : Fin (n + 1), Proj.basicOpen
      (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R F i)) = ⊤ :=
  (iSup_congr fun i ↦ by rw [MvPolynomial.stanleyReisnerVar_eq_mk_X]).trans
    (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).iSup_basicOpen_eq_top
end ProjectiveSchemeAndClosedImmersions
section SingletonEmptiness
private lemma map_mem_evalSingleVar {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (𝔪 : Ideal R) (i : ι) {d : ℕ} {p : _root_.MvPolynomial ι R}
    (hp : p ∈ _root_.MvPolynomial.homogeneousSubmodule ι R d) :
    _root_.MvPolynomial.eval₂Hom (_root_.MvPolynomial.C.comp (Ideal.Quotient.mk 𝔪))
      (fun j ↦ if j = i then _root_.MvPolynomial.X () else 0) p ∈
      _root_.MvPolynomial.homogeneousSubmodule Unit (R ⧸ 𝔪) d := by
  rw [_root_.MvPolynomial.mem_homogeneousSubmodule] at hp; rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (_root_.MvPolynomial.mem_support_iff.mp hm)
  simp only [_root_.MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
  by_cases hsub : ∀ j ∈ m.support, j = i
  · have hm_eq : m = Finsupp.single i d := by
      ext j; by_cases hji : j = i
      · rw [hji, Finsupp.single_eq_same, ← hdeg, Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
        by_cases him : i ∈ m.support
        · rw [Finsupp.sum, Finset.sum_eq_single i (fun k hk hki ↦ absurd (hsub k hk) hki)
            (fun hnot ↦ (hnot him).elim)]; simp
        · rw [Finsupp.sum, Finset.sum_eq_zero fun k hk ↦ (him (hsub k hk ▸ hk)).elim,
            Finsupp.notMem_support_iff.mp him]
      · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hji)]
        exact Finsupp.notMem_support_iff.mp fun hj ↦ hji (hsub j hj)
    subst hm_eq
    have hprod : ((Finsupp.single i d).prod fun k e ↦
        (if k = i then
          (_root_.MvPolynomial.X () : _root_.MvPolynomial Unit (R ⧸ 𝔪)) else 0) ^ e) =
        _root_.MvPolynomial.X () ^ d := by rw [Finsupp.prod_single_index (by simp)]; simp
    rw [hprod, _root_.MvPolynomial.mem_homogeneousSubmodule]
    simpa using (_root_.MvPolynomial.isHomogeneous_C Unit
      (Ideal.Quotient.mk 𝔪 (p.coeff (Finsupp.single i d)))).mul
      (_root_.MvPolynomial.isHomogeneous_X_pow () d)
  · push Not at hsub; obtain ⟨j, hjm, hji⟩ := hsub
    have hprod0 : (m.prod fun k e ↦
        (if k = i then
          (_root_.MvPolynomial.X () : _root_.MvPolynomial Unit (R ⧸ 𝔪)) else 0) ^ e) = 0 :=
      Finset.prod_eq_zero hjm (by simp [hji, zero_pow (Finsupp.mem_support_iff.mp hjm)])
    rw [hprod0, mul_zero]; exact Submodule.zero_mem _

/-- Over `[Nontrivial R]`, `D₊(xᵢ)` in `projStanleyReisner R F` is nonempty iff `{i} ∈ F`. -/
theorem nonempty_basicOpen_stanleyReisnerVar_iff (R : Type (max u v)) [CommRing R] [Nontrivial R]
    {ι : Type v} (F : LowerSet (Set ι)) (i : ι) : Nonempty (Proj.basicOpen
      (A := _root_.MvPolynomial ι R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R F i)) ↔ ({i} : Set ι) ∈ F := by
  classical
  let 𝒜 := (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
  let xᵢ : _root_.MvPolynomial ι R ⧸
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal :=
    _root_.MvPolynomial.stanleyReisnerVar R F i
  refine ⟨fun ⟨⟨x, hx⟩⟩ ↦ ?_, fun hiF ↦ ?_⟩
  · by_contra hnot
    have hzero : xᵢ = 0 := by
      change _root_.MvPolynomial.stanleyReisnerVar R F i = 0
      rw [_root_.MvPolynomial.stanleyReisnerVar_def,
        ← _root_.MvPolynomial.squarefreeMonomial_singleton R i]
      exact _root_.MvPolynomial.stanleyReisnerMk_squarefreeMonomial_eq_zero R (by simpa using hnot)
    have hx' : xᵢ ∉ x.asHomogeneousIdeal := hx
    rw [hzero] at hx'; exact hx' x.asHomogeneousIdeal.zero_mem
  · obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
    let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let ψ : _root_.MvPolynomial ι R →+* _root_.MvPolynomial Unit (R ⧸ 𝔪) :=
      _root_.MvPolynomial.eval₂Hom (_root_.MvPolynomial.C.comp (Ideal.Quotient.mk 𝔪))
        (fun j ↦ if j = i then _root_.MvPolynomial.X () else 0)
    have hker : ∀ p ∈ (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal, ψ p = 0 := by
      intro p hp; have hp' : p ∈ _root_.MvPolynomial.stanleyReisnerIdeal R F := hp
      rw [_root_.MvPolynomial.stanleyReisnerIdeal_def] at hp'
      refine Submodule.span_induction ?_ (map_zero ψ)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp'
      rintro _ ⟨S, hSF, rfl⟩; rw [_root_.MvPolynomial.squarefreeMonomial_def, map_prod]
      obtain ⟨j, hjS, hji⟩ := Set.not_subset.mp (fun hsub ↦ hSF (F.lower hsub hiF))
      have hji' : j ≠ i := fun h ↦ hji (Set.mem_singleton_iff.mpr h)
      exact Finset.prod_eq_zero (Finset.mem_coe.mp hjS) (by simp [ψ, hji'])
    let barψ := Ideal.Quotient.lift (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal ψ hker
    let barψg : 𝒜 →+*ᵍ _root_.MvPolynomial.homogeneousSubmodule Unit (R ⧸ 𝔪) :=
      ⟨barψ, fun hx ↦
        let ⟨_, hp, hmk⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
        hmk ▸ map_mem_evalSingleVar 𝔪 i hp⟩
    have hX_ne : (_root_.MvPolynomial.X () : _root_.MvPolynomial Unit (R ⧸ 𝔪)) ≠ 0 :=
      _root_.MvPolynomial.X_ne_zero ()
    have hx_bar : barψ xᵢ = _root_.MvPolynomial.X () := by
      rw [show xᵢ = _ from MvPolynomial.stanleyReisnerVar_eq_mk_X R F i]
      change Ideal.Quotient.lift _ ψ hker (Ideal.Quotient.mk _ (X i)) = _
      rw [Ideal.Quotient.lift_mk]; simp [ψ]
    let pt : Proj 𝒜 :=
      ⟨(⊥ : HomogeneousIdeal (_root_.MvPolynomial.homogeneousSubmodule Unit (R ⧸ 𝔪))).comap barψg,
        RingHom.ker_isPrime barψ, fun hle ↦ hX_ne (hx_bar.symm.trans (hle
          (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos
            (MvPolynomial.stanleyReisnerVar_mem_quotientGrading R F i))))⟩
    exact ⟨⟨pt, fun (hmem : barψ xᵢ = 0) ↦ hX_ne (hx_bar.symm.trans hmem)⟩⟩

/-- Over `[Nontrivial R]`, `projStanleyReisner R F` is nonempty iff `∃ i : ι, {i} ∈ F`. -/
theorem nonempty_projStanleyReisner_iff (R : Type (max u v)) [CommRing R] [Nontrivial R]
    {ι : Type v} (F : LowerSet (Set ι)) :
    Nonempty (projStanleyReisner R F) ↔ ∃ i : ι, ({i} : Set ι) ∈ F := by
  refine ⟨fun ⟨x⟩ ↦ ?_, fun ⟨i, hiF⟩ ↦ ?_⟩
  · by_contra! hall
    let x' : ProjectiveSpectrum (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading :=
      x
    refine x'.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).mpr fun d hd y hy ↦ ?_)
    obtain ⟨q, hq, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
    rw [_root_.MvPolynomial.mem_homogeneousSubmodule] at hq
    have hqX : q ∈ _root_.MvPolynomial.idealOfVars ι R := by
      simpa only [pow_one] using
        (_root_.MvPolynomial.mem_pow_idealOfVars_iff 1 q).mpr fun s hs ↦ by
          rw [Finsupp.degree_eq_weight_one]
          exact (hq (_root_.MvPolynomial.mem_support_iff.mp hs)).symm ▸ hd
    have hqI : _root_.MvPolynomial.idealOfVars ι R ≤
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal := by
      rw [_root_.MvPolynomial.idealOfVars, Ideal.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, MvPolynomial.toIdeal_stanleyReisnerHomogeneousIdeal,
        ← _root_.MvPolynomial.squarefreeMonomial_singleton R i]
      exact _root_.MvPolynomial.squarefreeMonomial_mem_stanleyReisnerIdeal R
        (by simpa using hall i)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hqI hqX)]; exact x'.asHomogeneousIdeal.zero_mem
  · obtain ⟨pt⟩ := (nonempty_basicOpen_stanleyReisnerVar_iff R F i).mpr hiF; exact ⟨pt.1⟩

/-- Over `[Nontrivial R]`, `projStanleyReisner R F` is empty iff `∀ i : ι, {i} ∉ F`. -/
theorem isEmpty_projStanleyReisner_iff (R : Type (max u v)) [CommRing R] [Nontrivial R]
    {ι : Type v} (F : LowerSet (Set ι)) :
    IsEmpty (projStanleyReisner R F) ↔ ∀ i : ι, ({i} : Set ι) ∉ F := by
  rw [← not_nonempty_iff, nonempty_projStanleyReisner_iff, not_exists]
end SingletonEmptiness
end AlgebraicGeometry
namespace PreAbstractSimplicialComplex
/-- The projective Stanley–Reisner scheme of `K : PreAbstractSimplicialComplex ι` over `R`. -/
noncomputable abbrev projStanleyReisner {ι : Type v} (K : _root_.PreAbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] : Scheme.{max u v} :=
  AlgebraicGeometry.projStanleyReisner R K.faceIdeal

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.projStanleyReisner`. -/
lemma projStanleyReisner_def {ι : Type v} (K : _root_.PreAbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] :
    projStanleyReisner K R = AlgebraicGeometry.projStanleyReisner R K.faceIdeal := (rfl)
end PreAbstractSimplicialComplex
namespace AbstractSimplicialComplex
/-- The projective Stanley–Reisner scheme of `K : AbstractSimplicialComplex ι` over `R`. -/
noncomputable abbrev projStanleyReisner {ι : Type v} (K : _root_.AbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] : Scheme.{max u v} :=
  AlgebraicGeometry.projStanleyReisner R K.faceIdeal

/-- Definitional unfolding of `PaperLib.AbstractSimplicialComplex.projStanleyReisner`. -/
lemma projStanleyReisner_def {ι : Type v} (K : _root_.AbstractSimplicialComplex ι)
    (R : Type (max u v)) [CommRing R] :
    projStanleyReisner K R = AlgebraicGeometry.projStanleyReisner R K.faceIdeal := (rfl)

/-- `PreAbstractSimplicialComplex.projStanleyReisner K.toPreAbstractSimplicialComplex R` coincides
definitionally with `AbstractSimplicialComplex.projStanleyReisner K R`. -/
lemma toPreAbstractSimplicialComplex_projStanleyReisner {ι : Type v}
    (K : _root_.AbstractSimplicialComplex ι) (R : Type (max u v)) [CommRing R] :
    PreAbstractSimplicialComplex.projStanleyReisner K.toPreAbstractSimplicialComplex R =
      projStanleyReisner K R := (rfl)

/-- For `[Nonempty ι]` and `[Nontrivial R]`, `projStanleyReisner K R` is nonempty. -/
instance instNonemptyProjStanleyReisner {ι : Type v} [Nonempty ι]
    (K : _root_.AbstractSimplicialComplex ι) (R : Type (max u v)) [CommRing R] [Nontrivial R] :
    Nonempty (projStanleyReisner K R) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine (AlgebraicGeometry.nonempty_projStanleyReisner_iff R K.faceIdeal).mpr ⟨i, ?_⟩
  simpa using K.coe_mem_faceIdeal_iff.mpr (Or.inr (K.singleton_mem i))
end AbstractSimplicialComplex
namespace LowerSet
section ContractNth
variable {n : ℕ}
/-- Coordinate contraction `{T : Set (Fin n) | insert i (i.succAbove '' T) ∈ F}` of `F`. -/
def contractNth (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    _root_.LowerSet (Set (Fin n)) :=
  ⟨{T : Set (Fin n) | insert i (i.succAbove '' T) ∈ F},
    fun _ _ hUT hT ↦ F.lower (Set.insert_subset_insert (Set.image_mono hUT)) hT⟩

/-- Definitional unfolding of `PaperLib.LowerSet.contractNth`. -/
lemma contractNth_def (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    contractNth i F =
      ⟨{T : Set (Fin n) | insert i (i.succAbove '' T) ∈ F},
        fun _ _ hUT hT ↦ F.lower (Set.insert_subset_insert (Set.image_mono hUT)) hT⟩ := (rfl)

/-- Underlying set of `contractNth i F` in `Set (Set (Fin n))`. -/
@[simp] lemma coe_contractNth (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    (contractNth i F : Set (Set (Fin n))) =
      {T : Set (Fin n) | insert i (i.succAbove '' T) ∈ F} := (rfl)

/-- Membership in `contractNth i F`: `T ∈ contractNth i F` iff
`insert i (i.succAbove '' T) ∈ F`. -/
@[simp, grind =] lemma mem_contractNth_iff {i : Fin (n + 1)}
    {F : _root_.LowerSet (Set (Fin (n + 1)))} {T : Set (Fin n)} :
    T ∈ contractNth i F ↔ insert i (i.succAbove '' T) ∈ F := Iff.rfl

/-- `contractNth i F = ⊥` holds iff `{i} ∉ F`. -/
@[simp, grind =] theorem contractNth_eq_bot_iff {i : Fin (n + 1)}
    {F : _root_.LowerSet (Set (Fin (n + 1)))} :
    contractNth i F = ⊥ ↔ ({i} : Set (Fin (n + 1))) ∉ F := by
  rw [← not_iff_not, ← ne_eq, ← _root_.LowerSet.empty_mem_iff_ne_bot, not_not,
    mem_contractNth_iff]
  simp

/-- Contracting `⊥ : LowerSet (Set (Fin (n + 1)))` at `i` yields `⊥`. -/
@[simp] theorem contractNth_bot (i : Fin (n + 1)) :
    contractNth i (⊥ : _root_.LowerSet (Set (Fin (n + 1)))) = ⊥ :=
  contractNth_eq_bot_iff.mpr _root_.LowerSet.notMem_bot

/-- Contracting `⊤ : LowerSet (Set (Fin (n + 1)))` at `i` yields `⊤`. -/
@[simp] theorem contractNth_top (i : Fin (n + 1)) :
    contractNth i (⊤ : _root_.LowerSet (Set (Fin (n + 1)))) = ⊤ := SetLike.ext fun _ ↦ by simp

/-- `PaperLib.LowerSet.contractNth i` is monotone in `F`. -/
theorem contractNth_mono (i : Fin (n + 1)) :
    Monotone (contractNth i :
      _root_.LowerSet (Set (Fin (n + 1))) → _root_.LowerSet (Set (Fin n))) :=
  fun _ _ hFG _ hT ↦ hFG hT
end ContractNth
end LowerSet
namespace PreAbstractSimplicialComplex
section PullbackLink
open _root_.PreAbstractSimplicialComplex
variable {n : ℕ}
/-- For `{i} ∈ K`, `↑σ ∈ LowerSet.contractNth i K.faceIdeal` iff `σ = ∅` or mapped
`σ ∈ K.link {i}`. -/
theorem coe_mem_contractNth_faceIdeal_iff {K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : ({i} : Finset (Fin (n + 1))) ∈ K) {σ : Finset (Fin n)} :
    (σ : Set (Fin n)) ∈ LowerSet.contractNth i K.faceIdeal ↔
      σ = ∅ ∨ σ.map ⟨i.succAbove, i.succAbove_right_injective⟩ ∈ K.link {i} := by
  let emb : Fin n ↪ Fin (n + 1) := ⟨i.succAbove, i.succAbove_right_injective⟩
  have hdisj : Disjoint (σ.map emb) ({i} : Finset (Fin (n + 1))) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_map]
    rintro ⟨j, _, hj⟩; exact Fin.succAbove_ne i j hj
  have hset : insert i (i.succAbove '' (σ : Set (Fin n))) =
      ((σ.map emb ∪ {i} : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
    ext x; simp [emb, Set.mem_insert_iff]
  rw [LowerSet.mem_contractNth_iff, hset, coe_mem_faceIdeal_iff]
  rcases σ.eq_empty_or_nonempty with rfl | hne
  · simp [hi]
  · have hne' : (σ.map emb ∪ {i}).Nonempty :=
      (Finset.singleton_nonempty i).mono Finset.subset_union_right
    rw [or_iff_right hne'.ne_empty, or_iff_right hne.ne_empty, mem_link_nonempty]
    exact ⟨fun hK ↦ ⟨hne.map, hdisj, hK⟩, fun ⟨_, _, hK⟩ ↦ hK⟩

private lemma isRelLowerSet_pullbackLink_faces
    (K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))) (i : Fin (n + 1)) :
    IsRelLowerSet
      {σ : Finset (Fin n) | σ.map ⟨i.succAbove, i.succAbove_right_injective⟩ ∈ K.link {i}}
      Finset.Nonempty := by
  intro a ha; obtain ⟨hane, hdis, haK⟩ := mem_link_nonempty.mp ha
  refine ⟨Finset.map_nonempty.mp hane, fun {b} hba hbne ↦ mem_link_nonempty.mpr ?_⟩
  exact ⟨hbne.map, hdis.mono_left (Finset.map_subset_map.mpr hba),
    (K.isRelLowerSet_faces haK).2
      (Finset.union_subset_union_left (Finset.map_subset_map.mpr hba))
      (hbne.map.mono Finset.subset_union_left)⟩

/-- Vertex link of `i : Fin (n + 1)` in `K`, pulled back to `Fin n` along `i.succAbove`. -/
def pullbackLink (K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))) (i : Fin (n + 1)) :
    _root_.PreAbstractSimplicialComplex (Fin n) :=
  ⟨{σ : Finset (Fin n) | σ.map ⟨i.succAbove, i.succAbove_right_injective⟩ ∈ K.link {i}},
    isRelLowerSet_pullbackLink_faces K i⟩

/-- Definitional unfolding of `(pullbackLink K i).faces`. -/
lemma pullbackLink_def (K : _root_.PreAbstractSimplicialComplex (Fin (n + 1)))
    (i : Fin (n + 1)) :
    (pullbackLink K i).faces =
      {σ : Finset (Fin n) |
        σ.map ⟨i.succAbove, i.succAbove_right_injective⟩ ∈ K.link {i}} := (rfl)

/-- A finite set `σ : Finset (Fin n)` belongs to `pullbackLink K i` iff its `i.succAbove`-image
lies in `K.link {i}`. -/
@[simp, grind =] lemma mem_pullbackLink_iff
    {K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))}
    {i : Fin (n + 1)} {σ : Finset (Fin n)} :
    σ ∈ pullbackLink K i ↔
      σ.map ⟨i.succAbove, i.succAbove_right_injective⟩ ∈ K.link {i} := Iff.rfl

/-- When `{i} ∈ K`, `(pullbackLink K i).faceIdeal` coincides with
`LowerSet.contractNth i K.faceIdeal`. -/
theorem faceIdeal_pullbackLink {K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : ({i} : Finset (Fin (n + 1))) ∈ K) :
    (pullbackLink K i).faceIdeal = LowerSet.contractNth i K.faceIdeal := by
  refine SetLike.ext fun S ↦ ?_
  have hfin := Set.toFinite S
  rw [← hfin.coe_toFinset, coe_mem_faceIdeal_iff, coe_mem_contractNth_faceIdeal_iff hi,
    mem_pullbackLink_iff]
end PullbackLink
end PreAbstractSimplicialComplex
end PaperLib
end
