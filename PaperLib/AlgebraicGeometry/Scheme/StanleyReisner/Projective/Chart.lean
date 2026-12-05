module

public import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
public import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.Projective.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.KrullDimension

/-!
# Dehomogenization, Vertex-Link Standard Charts, and Projective Krull Dimension

Coordinate dehomogenization of Stanley–Reisner ideals, homogeneous localization and standard affine
chart isomorphisms `D₊(xᵢ) ≅ stanleyReisnerScheme R (LowerSet.contractNth i F)` and
`D₊(xᵢ) ≅ stanleyReisnerScheme (PreAbstractSimplicialComplex.pullbackLink K i) R` over
`Spec (.of R)`, exact projective Krull dimension over fields, and `Fin 3` coordinate-arrangement
and nodal-triangle witnesses, continuing
`PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.Projective.Basic`, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MvPolynomial.stanleyReisnerAwayAlgEquiv`,
  `PaperLib.MvPolynomial.stanleyReisnerIicEmptyAlgEquiv`: homogeneous localization and empty
  face-ideal algebra equivalences.
- `PaperLib.AlgebraicGeometry.projStanleyReisnerChartIsoSpec`,
  `PaperLib.PreAbstractSimplicialComplex.projStanleyReisnerChartIsoLink`,
  `PaperLib.AbstractSimplicialComplex.projStanleyReisnerChartIsoLink`: standard affine chart
  isomorphisms over `Spec (.of R)`.
- `PaperLib.AbstractSimplicialComplex.projStanleyReisnerChartBotFinThreeIsoSpec`,
  `PaperLib.AbstractSimplicialComplex.projStanleyReisnerChartSimplexBoundaryFinThreeIsoSpec`:
  `Fin 3` coordinate-arrangement and nodal-triangle chart isomorphisms.

## Main results

- `PaperLib.MvPolynomial.dehomogenize_squarefreeMonomial`,
  `PaperLib.MvPolynomial.map_dehomogenize_stanleyReisnerIdeal`,
  `PaperLib.MvPolynomial.stanleyReisnerAwayAlgEquiv_mk`,
  `PaperLib.MvPolynomial.stanleyReisnerAwayAlgEquiv_symm_var`,
  `PaperLib.MvPolynomial.stanleyReisnerIicEmptyAlgEquiv_mk`,
  `PaperLib.MvPolynomial.stanleyReisnerIicEmptyAlgEquiv_symm_apply`: ideal dehomogenization and
  localization evaluation formulas.
- `PaperLib.AlgebraicGeometry.projStanleyReisnerChartIsoSpec_inv_toSpecCoeff`,
  `PaperLib.AlgebraicGeometry.projStanleyReisnerChartIsoSpec_hom_toSpec`,
  `PaperLib.PreAbstractSimplicialComplex.projStanleyReisnerChartIsoLink_inv_toSpecCoeff`,
  `PaperLib.PreAbstractSimplicialComplex.projStanleyReisnerChartIsoLink_hom_toSpec`,
  `PaperLib.AbstractSimplicialComplex.projStanleyReisnerChartIsoLink_inv_toSpecCoeff`,
  `PaperLib.AbstractSimplicialComplex.projStanleyReisnerChartIsoLink_hom_toSpec`: compatibility of
  standard affine chart isomorphisms with structural morphisms to `Spec (.of R)`.
- `PaperLib.AlgebraicGeometry.topologicalKrullDim_projStanleyReisner_add_one_le`,
  `PaperLib.AlgebraicGeometry.topologicalKrullDim_projStanleyReisner_field`,
  `PaperLib.PreAbstractSimplicialComplex.topologicalKrullDim_projStanleyReisner`,
  `PaperLib.AbstractSimplicialComplex.topologicalKrullDim_projStanleyReisner`: projective Krull
  dimension upper bound and exact simplicial dimension over fields.
- `PaperLib.AlgebraicGeometry.exists_nonempty_projStanleyReisner_fin_three`,
  `PaperLib.AlgebraicGeometry.exists_isEmpty_projStanleyReisner_fin_three`,
  `PaperLib.AbstractSimplicialComplex.basicOpen_inf_basicOpen_bot_fin_three_eq_bot`,
  `PaperLib.AbstractSimplicialComplex.disjoint_basicOpen_bot_fin_three`,
  `PaperLib.AbstractSimplicialComplex.topologicalKrullDim_projStanleyReisner_bot_fin_three`,
  `PaperLib.AbstractSimplicialComplex.exists_projStanleyReisner_dim_zero_fin_three`,
  `PaperLib.AbstractSimplicialComplex.exists_projStanleyReisner_dim_one_fin_three`, together with
  `topologicalKrullDim_projStanleyReisner_simplexBoundaryUniv_fin_three` (in
  `PaperLib.AbstractSimplicialComplex`): `Fin 3` nonemptiness, emptiness, disjointness, and
  dimension witnesses.

## References

- Winfried Bruns and Jürgen Herzog, *Cohen–Macaulay Rings*, rev. ed., Cambridge Studies in Advanced
  Mathematics **39**, Cambridge University Press, 1998, `doi:10.1017/cbo9780511608681`.
- David A. Cox, John B. Little, and Henry K. Schenck, *Toric Varieties*, Graduate Studies in
  Mathematics **124**, American Mathematical Society, Providence, RI, 2011, `doi:10.1090/gsm/124`.
- Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York, 1977, `doi:10.1007/978-1-4757-3849-0`.
- Ezra Miller and Bernd Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in
  Mathematics **227**, Springer-Verlag, New York, 2005, `doi:10.1007/b138602`.

## Tags

Stanley–Reisner ideal, projective Stanley–Reisner scheme, dehomogenization, standard affine chart,
vertex link, Krull dimension
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace PaperLib

namespace MvPolynomial
section DehomogenizationAndAwayChart
/-- Dehomogenizing `squarefreeMonomial R S` at `i` retains `{j | i.succAbove j ∈ S}`. -/
theorem dehomogenize_squarefreeMonomial (R : Type*) [CommSemiring R] {n : ℕ}
    (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) :
    TauCeti.dehomogenize i (squarefreeMonomial R S) =
      squarefreeMonomial R (Finset.univ.filter fun j : Fin n ↦ i.succAbove j ∈ S) := by
  rw [squarefreeMonomial_def, map_prod]
  have hfilter_univ : Finset.univ.filter (· ∈ S) = S := by ext x; simp
  conv_lhs => rw [← hfilter_univ]
  rw [Finset.prod_filter, Fin.prod_univ_succAbove _ i]
  have hi1 : (if i ∈ S then TauCeti.dehomogenize (R := R) i (X i) else 1) = 1 := by
    simp [TauCeti.dehomogenize_X]
  rw [hi1, one_mul, squarefreeMonomial_def, Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [TauCeti.dehomogenize_X]

/-- `(stanleyReisnerIdeal R F).map (dehomogenize i) = stanleyReisnerIdeal R (contractNth i F)`. -/
theorem map_dehomogenize_stanleyReisnerIdeal (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    (stanleyReisnerIdeal R F).map (TauCeti.dehomogenize i) =
      stanleyReisnerIdeal R (LowerSet.contractNth i F) := by
  rw [stanleyReisnerIdeal_def, stanleyReisnerIdeal_def, Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨S, hSF, rfl⟩, rfl⟩
    let T : Finset (Fin n) := Finset.univ.filter fun j ↦ i.succAbove j ∈ S
    have hsub : (S : Set (Fin (n + 1))) ⊆ insert i (i.succAbove '' (T : Set (Fin n))) := by
      intro x hx; by_cases hxi : x = i
      · rw [hxi]; exact Set.mem_insert i _
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
        exact Set.mem_insert_of_mem i ⟨j, by simpa [T] using hx, rfl⟩
    have hTF : (T : Set (Fin n)) ∉ LowerSet.contractNth i F :=
      fun hmem ↦ hSF (F.lower hsub (LowerSet.mem_contractNth_iff.mp hmem))
    rw [dehomogenize_squarefreeMonomial R i S]; exact Ideal.subset_span ⟨T, hTF, rfl⟩
  · rintro _ ⟨T, hTF, rfl⟩
    let S : Finset (Fin (n + 1)) := insert i (T.map ⟨i.succAbove, i.succAbove_right_injective⟩)
    have hSF : (S : Set (Fin (n + 1))) ∉ F := by simpa [S, LowerSet.mem_contractNth_iff] using hTF
    have hfilter : (Finset.univ.filter fun j : Fin n ↦ i.succAbove j ∈ S) = T := by
      ext j; simp [S, Fin.succAbove_ne]
    rw [← hfilter, ← dehomogenize_squarefreeMonomial R i S]
    exact Ideal.subset_span ⟨squarefreeMonomial R S, ⟨S, hSF, rfl⟩, rfl⟩

/-- `R`-algebra isomorphism `Away _ (stanleyReisnerVar R F i) ≃ₐ[R] R[contractNth i F]`. -/
@[expose] noncomputable def stanleyReisnerAwayAlgEquiv (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    Away (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
        (stanleyReisnerHomogeneousIdeal R F).toIdeal)
      (stanleyReisnerHomogeneousIdeal R F).quotientGrading (stanleyReisnerVar R F i) ≃ₐ[R]
      StanleyReisnerRing R (LowerSet.contractNth i F) :=
  ((stanleyReisnerVar_eq_mk_X R F i).symm ▸
    (stanleyReisnerHomogeneousIdeal R F).awayEquivDehomogenize i).trans
    (Ideal.quotientEquivAlgOfEq R
      (show (stanleyReisnerHomogeneousIdeal R F).toIdeal.map (TauCeti.dehomogenize i) =
        stanleyReisnerIdeal R (LowerSet.contractNth i F) from
        map_dehomogenize_stanleyReisnerIdeal R i F))

/-- Definitional unfolding of `PaperLib.MvPolynomial.stanleyReisnerAwayAlgEquiv`. -/
lemma stanleyReisnerAwayAlgEquiv_def (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    stanleyReisnerAwayAlgEquiv R i F =
      ((stanleyReisnerVar_eq_mk_X R F i).symm ▸
        (stanleyReisnerHomogeneousIdeal R F).awayEquivDehomogenize i).trans
        (Ideal.quotientEquivAlgOfEq R
          (show (stanleyReisnerHomogeneousIdeal R F).toIdeal.map (TauCeti.dehomogenize i) =
            stanleyReisnerIdeal R (LowerSet.contractNth i F) from
            map_dehomogenize_stanleyReisnerIdeal R i F)) := (rfl)

private lemma subst_awayEquiv_mk {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {x y : A} (hxy : x = y) (e : Away 𝒜 y ≃ₐ[R] B) {m : ℕ} {a : A}
    (hx : x ∈ 𝒜 1) (ha : a ∈ 𝒜 (m • 1)) :
    (hxy.symm ▸ e) (Away.mk 𝒜 hx m a ha) = e (Away.mk 𝒜 (hxy ▸ hx) m a ha) := by subst hxy; rfl

/-- `stanleyReisnerAwayAlgEquiv R i F` sends a homogeneous fraction of `Ideal.Quotient.mk _ p` to
`stanleyReisnerMk R (LowerSet.contractNth i F) (TauCeti.dehomogenize i p)`. -/
@[simp] theorem stanleyReisnerAwayAlgEquiv_mk (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n + 1))
    (F : _root_.LowerSet (Set (Fin (n + 1)))) {m : ℕ} {p : _root_.MvPolynomial (Fin (n + 1)) R}
    (hp : Ideal.Quotient.mk (stanleyReisnerHomogeneousIdeal R F).toIdeal p ∈
      (stanleyReisnerHomogeneousIdeal R F).quotientGrading (m • 1)) :
    stanleyReisnerAwayAlgEquiv R i F
        (Away.mk (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
            (stanleyReisnerHomogeneousIdeal R F).toIdeal)
          (stanleyReisnerHomogeneousIdeal R F).quotientGrading
          (stanleyReisnerVar_mem_quotientGrading R F i) m _ hp) =
      stanleyReisnerMk R (LowerSet.contractNth i F) (TauCeti.dehomogenize i p) := by
  have heq : (stanleyReisnerHomogeneousIdeal R F).toIdeal.map (TauCeti.dehomogenize i) =
      stanleyReisnerIdeal R (LowerSet.contractNth i F) :=
    (congrArg (Ideal.map (TauCeti.dehomogenize i))
      (toIdeal_stanleyReisnerHomogeneousIdeal R F)).trans
      (map_dehomogenize_stanleyReisnerIdeal R i F)
  have h1 := subst_awayEquiv_mk (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
      (stanleyReisnerHomogeneousIdeal R F).toIdeal)
    (stanleyReisnerHomogeneousIdeal R F).quotientGrading (stanleyReisnerVar_eq_mk_X R F i)
    ((stanleyReisnerHomogeneousIdeal R F).awayEquivDehomogenize i)
    (stanleyReisnerVar_mem_quotientGrading R F i) hp
  refine (congrArg (Ideal.quotientEquivAlgOfEq R heq)
    (h1.trans ((stanleyReisnerHomogeneousIdeal R F).awayEquivDehomogenize_mk i hp))).trans ?_
  rw [Ideal.quotientEquivAlgOfEq_mk, stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk]

/-- `(stanleyReisnerAwayAlgEquiv R i F).symm` sends `stanleyReisnerVar R (contractNth i F) j` to
the degree-`1` homogeneous fraction of `X (i.succAbove j)` over `stanleyReisnerVar R F i`. -/
@[simp] theorem stanleyReisnerAwayAlgEquiv_symm_var (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) (j : Fin n) :
    (stanleyReisnerAwayAlgEquiv R i F).symm
        (stanleyReisnerVar R (LowerSet.contractNth i F) j) =
      Away.mk (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
          (stanleyReisnerHomogeneousIdeal R F).toIdeal)
        (stanleyReisnerHomogeneousIdeal R F).quotientGrading
        (stanleyReisnerVar_mem_quotientGrading R F i) 1
        (Ideal.Quotient.mk (stanleyReisnerHomogeneousIdeal R F).toIdeal (X (i.succAbove j)))
        (by simpa using
          (stanleyReisnerHomogeneousIdeal R F).mk_X_mem_quotientGrading (i.succAbove j)) := by
  rw [AlgEquiv.symm_apply_eq, stanleyReisnerAwayAlgEquiv_mk, TauCeti.dehomogenize_X,
    Fin.insertNth_apply_succAbove, stanleyReisnerMk_X]
end DehomogenizationAndAwayChart
section IicEmptyAlgEquiv
/-- Canonical `R`-algebra isomorphism `StanleyReisnerRing R (LowerSet.Iic ∅) ≃ₐ[R] R`. -/
noncomputable def stanleyReisnerIicEmptyAlgEquiv (R : Type*) [CommRing R] (ι : Type*) :
    StanleyReisnerRing R (_root_.LowerSet.Iic (∅ : Set ι)) ≃ₐ[R] R :=
  ((Ideal.quotientEquivAlgOfEq R (stanleyReisnerIdeal_Iic R (∅ : Set ι))).trans
    (quotientCoordVarIdealComplAlgEquiv R (∅ : Set ι))).trans
    (_root_.MvPolynomial.isEmptyAlgEquiv R ↥(∅ : Set ι))

/-- Definitional unfolding of `PaperLib.MvPolynomial.stanleyReisnerIicEmptyAlgEquiv`. -/
lemma stanleyReisnerIicEmptyAlgEquiv_def (R : Type*) [CommRing R] (ι : Type*) :
    stanleyReisnerIicEmptyAlgEquiv R ι =
      (((Ideal.quotientEquivAlgOfEq R (stanleyReisnerIdeal_Iic R (∅ : Set ι))).trans
        (quotientCoordVarIdealComplAlgEquiv R (∅ : Set ι))).trans
        (_root_.MvPolynomial.isEmptyAlgEquiv R ↥(∅ : Set ι))) := (rfl)

/-- `stanleyReisnerIicEmptyAlgEquiv R ι` evaluates `stanleyReisnerMk R (LowerSet.Iic ∅) p` to
`MvPolynomial.constantCoeff p`. -/
@[simp, grind =] lemma stanleyReisnerIicEmptyAlgEquiv_mk (R : Type*) [CommRing R] (ι : Type*)
    (p : _root_.MvPolynomial ι R) :
    stanleyReisnerIicEmptyAlgEquiv R ι
        (stanleyReisnerMk R (_root_.LowerSet.Iic (∅ : Set ι)) p) =
      _root_.MvPolynomial.constantCoeff p := by
  rw [stanleyReisnerIicEmptyAlgEquiv_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.quotientEquivAlgOfEq_mk,
    quotientCoordVarIdealComplAlgEquiv_mk, _root_.MvPolynomial.isEmptyAlgEquiv_apply,
    coeff_coordProj, Finsupp.mapDomain_zero]; rfl

/-- `(stanleyReisnerIicEmptyAlgEquiv R ι).symm` maps `r : R` to `algebraMap R _ r`. -/
@[simp, grind =] lemma stanleyReisnerIicEmptyAlgEquiv_symm_apply (R : Type*) [CommRing R]
    (ι : Type*) (r : R) :
    (stanleyReisnerIicEmptyAlgEquiv R ι).symm r =
      algebraMap R (StanleyReisnerRing R (_root_.LowerSet.Iic (∅ : Set ι))) r :=
  (stanleyReisnerIicEmptyAlgEquiv R ι).symm.commutes r
end IicEmptyAlgEquiv
end MvPolynomial

namespace AlgebraicGeometry

section ChartIsoAndKrullDim
/-- Standard affine chart isomorphism `D₊(xᵢ) ≅ stanleyReisnerScheme R (contractNth i F)` over
`Spec (.of R)`. -/
@[expose] noncomputable def projStanleyReisnerChartIsoSpec (R : Type u) [CommRing R] {n : ℕ}
    (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    (Proj.basicOpen (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R F i)).toScheme ≅
        stanleyReisnerScheme R (LowerSet.contractNth i F) :=
  Proj.basicOpenIsoSpec (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal)
    (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
    (_root_.MvPolynomial.stanleyReisnerVar R F i)
    (MvPolynomial.stanleyReisnerVar_mem_quotientGrading R F i) one_pos ≪≫
    specIsoOfAlgEquiv (MvPolynomial.stanleyReisnerAwayAlgEquiv R i F)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.projStanleyReisnerChartIsoSpec`. -/
lemma projStanleyReisnerChartIsoSpec_def (R : Type u) [CommRing R] {n : ℕ} (i : Fin (n + 1))
    (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    projStanleyReisnerChartIsoSpec R i F = Proj.basicOpenIsoSpec
      (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R F i)
      (MvPolynomial.stanleyReisnerVar_mem_quotientGrading R F i) one_pos ≪≫
      specIsoOfAlgEquiv (MvPolynomial.stanleyReisnerAwayAlgEquiv R i F) := (rfl)

/-- Forward morphism of `projStanleyReisnerChartIsoSpec R i F` expressed as a composition of
`Proj.basicOpenIsoSpec` and `Spec.map` of `(stanleyReisnerAwayAlgEquiv R i F).symm`. -/
lemma projStanleyReisnerChartIsoSpec_hom (R : Type u) [CommRing R] {n : ℕ} (i : Fin (n + 1))
    (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    (projStanleyReisnerChartIsoSpec R i F).hom =
      (Proj.basicOpenIsoSpec (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R F i)
        (MvPolynomial.stanleyReisnerVar_mem_quotientGrading R F i) one_pos).hom ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.stanleyReisnerAwayAlgEquiv R i F).symm.toRingHom) :=
  (rfl)

/-- Inverse morphism of `projStanleyReisnerChartIsoSpec R i F` expressed as a composition of
`Spec.map` of `stanleyReisnerAwayAlgEquiv R i F` and `(Proj.basicOpenIsoSpec ...).inv`. -/
lemma projStanleyReisnerChartIsoSpec_inv (R : Type u) [CommRing R] {n : ℕ} (i : Fin (n + 1))
    (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    (projStanleyReisnerChartIsoSpec R i F).inv =
      Spec.map (CommRingCat.ofHom (MvPolynomial.stanleyReisnerAwayAlgEquiv R i F).toRingHom) ≫
      (Proj.basicOpenIsoSpec (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R F i)
        (MvPolynomial.stanleyReisnerVar_mem_quotientGrading R F i) one_pos).inv :=
  (rfl)

/-- `(projStanleyReisnerChartIsoSpec R i F).inv` commutes with the structural morphisms to
`Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerChartIsoSpec_inv_toSpecCoeff (R : Type u) [CommRing R] {n : ℕ}
    (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    (projStanleyReisnerChartIsoSpec R i F).inv ≫
      (Proj.basicOpen (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R F i)).ι ≫
      Proj.toSpecCoeff (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading =
    stanleyReisnerToSpec R (LowerSet.contractNth i F) := by
  let 𝒜 := (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
  let xᵢ : _root_.MvPolynomial (Fin (n + 1)) R ⧸
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal :=
    _root_.MvPolynomial.stanleyReisnerVar R F i
  have hxᵢ : xᵢ ∈ 𝒜 1 := MvPolynomial.stanleyReisnerVar_mem_quotientGrading R F i
  have h1 : (Proj.basicOpenIsoSpec 𝒜 xᵢ hxᵢ one_pos).inv ≫ (Proj.basicOpen 𝒜 xᵢ).ι ≫
      Proj.toSpecCoeff 𝒜 = Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜 xᵢ))) := by
    rw [Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_toSpecCoeff]
  rw [projStanleyReisnerChartIsoSpec_inv, Category.assoc, h1, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, stanleyReisnerToSpec_def]
  congr 2; exact RingHom.ext ((MvPolynomial.stanleyReisnerAwayAlgEquiv R i F).commutes)

/-- `(projStanleyReisnerChartIsoSpec R i F).hom` commutes with the structural morphisms to
`Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerChartIsoSpec_hom_toSpec (R : Type u) [CommRing R] {n : ℕ}
    (i : Fin (n + 1)) (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    (projStanleyReisnerChartIsoSpec R i F).hom ≫
        stanleyReisnerToSpec R (LowerSet.contractNth i F) =
      (Proj.basicOpen (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R F i)).ι ≫
      Proj.toSpecCoeff (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading := by
  rw [← projStanleyReisnerChartIsoSpec_inv_toSpecCoeff, Iso.hom_inv_id_assoc]

/-- General upper bound: `topologicalKrullDim (projStanleyReisner R F) + 1 ≤ ringKrullDim R[F]`. -/
theorem topologicalKrullDim_projStanleyReisner_add_one_le (R : Type (max u v)) [CommRing R]
    {ι : Type v} (F : _root_.LowerSet (Set ι)) :
    topologicalKrullDim (projStanleyReisner R F) + 1 ≤
      ringKrullDim (_root_.MvPolynomial.StanleyReisnerRing R F) :=
  Proj.topologicalKrullDim_add_one_le_ringKrullDim _

private lemma ncard_insert_image_succAbove {n : ℕ} (i : Fin (n + 1)) (T : Set (Fin n)) :
    (insert i (i.succAbove '' T)).ncard = T.ncard + 1 := by
  have hnot : i ∉ i.succAbove '' T := by rintro ⟨j, _, hj⟩; exact Fin.succAbove_ne i j hj
  rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    Set.ncard_image_of_injective T i.succAbove_right_injective]

/-- Over a field `k`, `topologicalKrullDim (projStanleyReisner k F)` is `⨆` of `S.ncard - 1`. -/
theorem topologicalKrullDim_projStanleyReisner_field (k : Type u) [Field k] {n : ℕ}
    (F : _root_.LowerSet (Set (Fin (n + 1)))) :
    topologicalKrullDim (projStanleyReisner k F) =
      ⨆ S ∈ F, ⨆ (_ : S.Nonempty), ((S.ncard - 1 : ℕ) : WithBot ℕ∞) := by
  let U := fun i : Fin (n + 1) ↦ Proj.basicOpen
    (A := _root_.MvPolynomial (Fin (n + 1)) k ⧸
      (MvPolynomial.stanleyReisnerHomogeneousIdeal k F).toIdeal)
    (MvPolynomial.stanleyReisnerHomogeneousIdeal k F).quotientGrading
    (_root_.MvPolynomial.stanleyReisnerVar k F i)
  have hcov : ∀ x : projStanleyReisner k F, ∃ i : Fin (n + 1), x ∈ Set.range ((U i).ι.base) := by
    intro x; have hx : x ∈ (⊤ : (projStanleyReisner k F).Opens) := trivial
    rw [← iSup_basicOpen_projStanleyReisner_eq_top k F, TopologicalSpace.Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx; exact ⟨i, (Scheme.Opens.range_ι (U i)).symm ▸ hi⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun i ↦ (U i).ι.base)
    (fun i ↦ (U i).ι.isOpenEmbedding) hcov]
  have hchart_dim : ∀ i : Fin (n + 1), topologicalKrullDim ↥((U i).toScheme) =
      ⨆ (T : Set (Fin n)) (_ : T ∈ LowerSet.contractNth i F), (T.ncard : WithBot ℕ∞) :=
    fun i ↦ by
      rw [(projStanleyReisnerChartIsoSpec k i F).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
        topologicalKrullDim_stanleyReisnerScheme_of_field]
      refine iSup_congr fun T ↦ iSup_congr fun _ ↦ ?_; rw [Nat.card_coe_set_eq]
  refine (iSup_congr hchart_dim).trans (le_antisymm (iSup_le fun i ↦ iSup₂_le fun T hT ↦ ?_)
    (iSup₂_le fun S hSF ↦ iSup_le fun ⟨i, hiS⟩ ↦ ?_))
  · let S : Set (Fin (n + 1)) := insert i (i.succAbove '' T)
    have hcard : S.ncard - 1 = T.ncard := by
      dsimp [S]; rw [ncard_insert_image_succAbove, Nat.add_sub_cancel]
    exact le_iSup₂_of_le S (LowerSet.mem_contractNth_iff.mp hT)
      (le_iSup_of_le (Set.insert_nonempty i _) (by rw [hcard]))
  · let T : Set (Fin n) := i.succAbove ⁻¹' S
    have hsub : insert i (i.succAbove '' T) ⊆ S := by
      rintro _ (rfl | ⟨j, hj, rfl⟩)
      · exact hiS
      · exact hj
    have hSeq : S = insert i (i.succAbove '' T) := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) hsub
      by_cases hxi : x = i
      · rw [hxi]; exact Set.mem_insert i _
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
        exact Set.mem_insert_of_mem i ⟨j, hx, rfl⟩
    have hcard : S.ncard - 1 = T.ncard := by
      rw [hSeq, ncard_insert_image_succAbove, Nat.add_sub_cancel]
    exact le_iSup_of_le i (le_iSup₂_of_le T (LowerSet.mem_contractNth_iff.mpr (F.lower hsub hSF))
      (by rw [hcard]))

/-- Positive witness on `Fin 3`: there exists a lower set with nonempty `projStanleyReisner R F`. -/
theorem exists_nonempty_projStanleyReisner_fin_three (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ F : _root_.LowerSet (Set (Fin 3)), Nonempty (projStanleyReisner R F) :=
  ⟨(⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal,
    AbstractSimplicialComplex.instNonemptyProjStanleyReisner _ R⟩

/-- Negative witness on `Fin 3`: there exists `F ≠ ⊥` with empty `projStanleyReisner R F`. -/
theorem exists_isEmpty_projStanleyReisner_fin_three (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ F : _root_.LowerSet (Set (Fin 3)), F ≠ ⊥ ∧ IsEmpty (projStanleyReisner R F) := by
  refine ⟨(⊥ : _root_.PreAbstractSimplicialComplex (Fin 3)).faceIdeal,
    (⊥ : _root_.PreAbstractSimplicialComplex (Fin 3)).faceIdeal_ne_bot, ?_⟩
  rw [isEmpty_projStanleyReisner_iff, _root_.PreAbstractSimplicialComplex.faceIdeal_bot]
  intro i hi; rw [_root_.LowerSet.mem_Iic_iff, Set.subset_empty_iff] at hi
  exact Set.singleton_ne_empty i hi
end ChartIsoAndKrullDim
end AlgebraicGeometry

namespace PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

/-- Vertex-link standard affine chart isomorphism
`D₊(xᵢ) ≅ stanleyReisnerScheme (pullbackLink K i) R`
over `Spec (.of R)` for `{i} ∈ K`. -/
noncomputable def projStanleyReisnerChartIsoLink {n : ℕ}
    {K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))} {i : Fin (n + 1)}
    (hi : ({i} : Finset (Fin (n + 1))) ∈ K) (R : Type u) [CommRing R] :
    (Proj.basicOpen (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R K.faceIdeal i)).toScheme ≅
        stanleyReisnerScheme (pullbackLink K i) R :=
  AlgebraicGeometry.projStanleyReisnerChartIsoSpec R i K.faceIdeal ≪≫
    AlgebraicGeometry.specIsoOfAlgEquiv
      (Ideal.quotientEquivAlgOfEq R
        (congrArg (_root_.MvPolynomial.stanleyReisnerIdeal R) (faceIdeal_pullbackLink hi).symm))

/-- Definitional unfolding of
`PaperLib.PreAbstractSimplicialComplex.projStanleyReisnerChartIsoLink`. -/
lemma projStanleyReisnerChartIsoLink_def {n : ℕ}
    {K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))} {i : Fin (n + 1)}
    (hi : ({i} : Finset (Fin (n + 1))) ∈ K) (R : Type u) [CommRing R] :
    projStanleyReisnerChartIsoLink hi R =
      (AlgebraicGeometry.projStanleyReisnerChartIsoSpec R i K.faceIdeal ≪≫
        AlgebraicGeometry.specIsoOfAlgEquiv
          (Ideal.quotientEquivAlgOfEq R
            (congrArg (_root_.MvPolynomial.stanleyReisnerIdeal R)
              (faceIdeal_pullbackLink hi).symm))) :=
  (rfl)

/-- `(projStanleyReisnerChartIsoLink hi R).inv` commutes with the structural morphisms to
`Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerChartIsoLink_inv_toSpecCoeff {n : ℕ}
    {K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))} {i : Fin (n + 1)}
    (hi : ({i} : Finset (Fin (n + 1))) ∈ K) (R : Type u) [CommRing R] :
    (projStanleyReisnerChartIsoLink hi R).inv ≫
      (Proj.basicOpen (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R K.faceIdeal i)).ι ≫
      Proj.toSpecCoeff (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading =
    AlgebraicGeometry.stanleyReisnerToSpec R (pullbackLink K i).faceIdeal := by
  rw [projStanleyReisnerChartIsoLink_def, Iso.trans_inv, Category.assoc,
    AlgebraicGeometry.projStanleyReisnerChartIsoSpec_inv_toSpecCoeff,
    AlgebraicGeometry.specIsoOfAlgEquiv_inv, AlgebraicGeometry.stanleyReisnerToSpec_def,
    AlgebraicGeometry.stanleyReisnerToSpec_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let e := Ideal.quotientEquivAlgOfEq R
    (congrArg (_root_.MvPolynomial.stanleyReisnerIdeal R) (faceIdeal_pullbackLink hi).symm)
  have hcomp : e.toRingHom.comp
      (algebraMap R (_root_.MvPolynomial.StanleyReisnerRing R
        (LowerSet.contractNth i K.faceIdeal))) =
    algebraMap R (_root_.MvPolynomial.StanleyReisnerRing R (pullbackLink K i).faceIdeal) :=
    RingHom.ext e.commutes
  rw [hcomp]

/-- `(projStanleyReisnerChartIsoLink hi R).hom` commutes with the structural morphisms to
`Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerChartIsoLink_hom_toSpec {n : ℕ}
    {K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))} {i : Fin (n + 1)}
    (hi : ({i} : Finset (Fin (n + 1))) ∈ K) (R : Type u) [CommRing R] :
    (projStanleyReisnerChartIsoLink hi R).hom ≫
      AlgebraicGeometry.stanleyReisnerToSpec R (pullbackLink K i).faceIdeal =
    (Proj.basicOpen (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R K.faceIdeal i)).ι ≫
      Proj.toSpecCoeff
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading :=
  by
  rw [← projStanleyReisnerChartIsoLink_inv_toSpecCoeff hi R, Iso.hom_inv_id_assoc]

/-- Over a field `k`, `topologicalKrullDim (projStanleyReisner K k) = K.dimension`. -/
theorem topologicalKrullDim_projStanleyReisner {n : ℕ}
    (K : _root_.PreAbstractSimplicialComplex (Fin (n + 1))) (k : Type u) [Field k] :
    topologicalKrullDim (projStanleyReisner K k) = K.dimension := by
  rw [AlgebraicGeometry.topologicalKrullDim_projStanleyReisner_field]
  refine le_antisymm (iSup₂_le fun S hSF ↦ iSup_le fun hSne ↦ ?_)
    (K.dimension_le_iff.mpr fun σ hσK ↦ ?_)
  · have hfin := Set.toFinite S
    have hmem : hfin.toFinset ∈ K :=
      (coe_mem_faceIdeal_iff.mp (hfin.coe_toFinset.symm ▸ hSF)).resolve_left
        ((hfin.toFinset_nonempty.mpr hSne).ne_empty)
    rw [show S.ncard = hfin.toFinset.card by rw [← Set.ncard_coe_finset, hfin.coe_toFinset]]
    exact K.le_dimension hmem
  · exact le_iSup₂_of_le (σ : Set (Fin (n + 1))) (coe_mem_faceIdeal_iff.mpr (Or.inr hσK))
      (le_iSup_of_le (Finset.coe_nonempty.mpr (K.isRelLowerSet_faces hσK).1)
        (by rw [Set.ncard_coe_finset]))
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

/-- Vertex-link standard affine chart isomorphism
`D₊(xᵢ) ≅ stanleyReisnerScheme (pullbackLink K.toPreAbstractSimplicialComplex i) R` over
`Spec (.of R)`. -/
noncomputable def projStanleyReisnerChartIsoLink {n : ℕ}
    (K : _root_.AbstractSimplicialComplex (Fin (n + 1))) (i : Fin (n + 1)) (R : Type u)
    [CommRing R] :
    (Proj.basicOpen (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R K.faceIdeal i)).toScheme ≅
        PreAbstractSimplicialComplex.stanleyReisnerScheme
          (PreAbstractSimplicialComplex.pullbackLink K.toPreAbstractSimplicialComplex i) R :=
  PreAbstractSimplicialComplex.projStanleyReisnerChartIsoLink
    (K.mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem i)) R

/-- Definitional unfolding of
`PaperLib.AbstractSimplicialComplex.projStanleyReisnerChartIsoLink`. -/
lemma projStanleyReisnerChartIsoLink_def {n : ℕ}
    (K : _root_.AbstractSimplicialComplex (Fin (n + 1))) (i : Fin (n + 1)) (R : Type u)
    [CommRing R] :
    projStanleyReisnerChartIsoLink K i R =
      PreAbstractSimplicialComplex.projStanleyReisnerChartIsoLink
        (K.mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem i)) R := (rfl)

/-- `(projStanleyReisnerChartIsoLink K i R).inv` commutes with the structural morphisms to
`Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerChartIsoLink_inv_toSpecCoeff {n : ℕ}
    (K : _root_.AbstractSimplicialComplex (Fin (n + 1))) (i : Fin (n + 1)) (R : Type u)
    [CommRing R] :
    (projStanleyReisnerChartIsoLink K i R).inv ≫
      (Proj.basicOpen (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R K.faceIdeal i)).ι ≫
      Proj.toSpecCoeff (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading =
    AlgebraicGeometry.stanleyReisnerToSpec R
      (PreAbstractSimplicialComplex.pullbackLink K.toPreAbstractSimplicialComplex i).faceIdeal :=
  PreAbstractSimplicialComplex.projStanleyReisnerChartIsoLink_inv_toSpecCoeff
    (K.mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem i)) R

/-- `(projStanleyReisnerChartIsoLink K i R).hom` commutes with the structural morphisms to
`Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerChartIsoLink_hom_toSpec {n : ℕ}
    (K : _root_.AbstractSimplicialComplex (Fin (n + 1))) (i : Fin (n + 1)) (R : Type u)
    [CommRing R] :
    (projStanleyReisnerChartIsoLink K i R).hom ≫
      AlgebraicGeometry.stanleyReisnerToSpec R
        (PreAbstractSimplicialComplex.pullbackLink K.toPreAbstractSimplicialComplex i).faceIdeal =
    (Proj.basicOpen (A := _root_.MvPolynomial (Fin (n + 1)) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R K.faceIdeal i)).ι ≫
      Proj.toSpecCoeff
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R K.faceIdeal).quotientGrading :=
  PreAbstractSimplicialComplex.projStanleyReisnerChartIsoLink_hom_toSpec
    (K.mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem i)) R

/-- Over a field `k`, `topologicalKrullDim (projStanleyReisner K k) = K.dimension`. -/
theorem topologicalKrullDim_projStanleyReisner {n : ℕ}
    (K : _root_.AbstractSimplicialComplex (Fin (n + 1))) (k : Type u) [Field k] :
    topologicalKrullDim (projStanleyReisner K k) = K.dimension := by
  rw [← toPreAbstractSimplicialComplex_projStanleyReisner,
    ← dimension_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.topologicalKrullDim_projStanleyReisner
    K.toPreAbstractSimplicialComplex k

section FinThreeWitnesses
/-- Contracting `(⊥ : AbstractSimplicialComplex (Fin 3)).faceIdeal` at `i` gives `{∅}`. -/
@[simp] theorem contractNth_faceIdeal_bot_fin_three (i : Fin 3) :
    LowerSet.contractNth i (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal =
      _root_.LowerSet.Iic (∅ : Set (Fin 2)) := by
  rw [faceIdeal_def, ← PreAbstractSimplicialComplex.faceIdeal_pullbackLink (singleton_mem _ i),
    ← _root_.PreAbstractSimplicialComplex.faceIdeal_bot]
  congr 1; refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, False.elim⟩
  rw [PreAbstractSimplicialComplex.mem_pullbackLink_iff, link_bot_singleton] at hσ; exact hσ

/-- Dehomogenizing `(⊥ : AbstractSimplicialComplex (Fin 3)).stanleyReisnerIdeal R` at `i` gives
`MvPolynomial.idealOfVars (Fin 2) R`. -/
theorem map_dehomogenize_stanleyReisnerIdeal_bot_fin_three (R : Type*) [CommRing R] (i : Fin 3) :
    ((⊥ : _root_.AbstractSimplicialComplex (Fin 3)).stanleyReisnerIdeal R).map
        (TauCeti.dehomogenize i) =
      _root_.MvPolynomial.idealOfVars (Fin 2) R := by
  rw [_root_.AbstractSimplicialComplex.stanleyReisnerIdeal_def,
    MvPolynomial.map_dehomogenize_stanleyReisnerIdeal, contractNth_faceIdeal_bot_fin_three,
    MvPolynomial.stanleyReisnerIdeal_Iic, Set.compl_empty, _root_.MvPolynomial.coordVarIdeal_univ]

/-- Standard affine chart `D₊(xᵢ) ≅ Spec (.of R)` over `Spec (.of R)` for the three-point
coordinate arrangement `projStanleyReisner (⊥ : AbstractSimplicialComplex (Fin 3)) R`. -/
noncomputable def projStanleyReisnerChartBotFinThreeIsoSpec (R : Type u) [CommRing R] (i : Fin 3) :
    (Proj.basicOpen (A := _root_.MvPolynomial (Fin 3) R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R
        (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R
        (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal i)).toScheme ≅
        Spec (.of R) :=
  AlgebraicGeometry.projStanleyReisnerChartIsoSpec R i
      (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal ≪≫
    AlgebraicGeometry.specIsoOfAlgEquiv
      ((Ideal.quotientEquivAlgOfEq R
        (congrArg (_root_.MvPolynomial.stanleyReisnerIdeal R)
          (contractNth_faceIdeal_bot_fin_three i))).trans
        (MvPolynomial.stanleyReisnerIicEmptyAlgEquiv R (Fin 2)))

/-- Definitional unfolding of
`PaperLib.AbstractSimplicialComplex.projStanleyReisnerChartBotFinThreeIsoSpec`. -/
lemma projStanleyReisnerChartBotFinThreeIsoSpec_def (R : Type u) [CommRing R] (i : Fin 3) :
    projStanleyReisnerChartBotFinThreeIsoSpec R i =
      (AlgebraicGeometry.projStanleyReisnerChartIsoSpec R i
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal ≪≫
        AlgebraicGeometry.specIsoOfAlgEquiv
          ((Ideal.quotientEquivAlgOfEq R
            (congrArg (_root_.MvPolynomial.stanleyReisnerIdeal R)
              (contractNth_faceIdeal_bot_fin_three i))).trans
            (MvPolynomial.stanleyReisnerIicEmptyAlgEquiv R (Fin 2)))) := (rfl)

/-- `(projStanleyReisnerChartBotFinThreeIsoSpec R i).inv` is a section of the structural
morphism to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projStanleyReisnerChartBotFinThreeIsoSpec_inv_toSpecCoeff (R : Type u) [CommRing R]
    (i : Fin 3) :
    (projStanleyReisnerChartBotFinThreeIsoSpec R i).inv ≫
      (Proj.basicOpen (A := _root_.MvPolynomial (Fin 3) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R
            (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal i)).ι ≫
      Proj.toSpecCoeff (MvPolynomial.stanleyReisnerHomogeneousIdeal R
        (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).quotientGrading =
    𝟙 (Spec (.of R)) := by
  rw [projStanleyReisnerChartBotFinThreeIsoSpec_def, Iso.trans_inv, Category.assoc,
    AlgebraicGeometry.projStanleyReisnerChartIsoSpec_inv_toSpecCoeff,
    AlgebraicGeometry.specIsoOfAlgEquiv_inv, AlgebraicGeometry.stanleyReisnerToSpec_def,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let e := (Ideal.quotientEquivAlgOfEq R
    (congrArg (_root_.MvPolynomial.stanleyReisnerIdeal R)
      (contractNth_faceIdeal_bot_fin_three i))).trans
    (MvPolynomial.stanleyReisnerIicEmptyAlgEquiv R (Fin 2))
  have hcomp : e.toRingHom.comp
      (algebraMap R (_root_.MvPolynomial.StanleyReisnerRing R
        (LowerSet.contractNth i (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal))) =
      RingHom.id R := RingHom.ext e.commutes
  rw [hcomp, CommRingCat.ofHom_id, Spec.map_id]

/-- Pairwise empty chart overlaps `D₊(xᵢ) ⊓ D₊(xⱼ) = ⊥` (`i ≠ j`) in
`projStanleyReisner (⊥ : AbstractSimplicialComplex (Fin 3)) R`. -/
theorem basicOpen_inf_basicOpen_bot_fin_three_eq_bot (R : Type u) [CommRing R] {i j : Fin 3}
    (hij : i ≠ j) :
    Proj.basicOpen (A := _root_.MvPolynomial (Fin 3) R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R
        (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R
        (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal i) ⊓
    Proj.basicOpen (A := _root_.MvPolynomial (Fin 3) R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R
        (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R
        (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal j) =
    ⊥ := by
  let F := (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal
  have hmul : _root_.MvPolynomial.stanleyReisnerVar R F i *
      _root_.MvPolynomial.stanleyReisnerVar R F j = 0 := by
    rw [_root_.MvPolynomial.stanleyReisnerVar_def, _root_.MvPolynomial.stanleyReisnerVar_def,
      ← map_mul, ← Finset.prod_pair hij, ← _root_.MvPolynomial.squarefreeMonomial_def]
    refine _root_.MvPolynomial.stanleyReisnerMk_squarefreeMonomial_eq_zero R ?_
    rw [coe_mem_faceIdeal_iff, TauCeti.AbstractSimplicialComplex.mem_bot, not_or, not_exists]
    refine ⟨Finset.insert_ne_empty i {j}, fun v hv ↦ ?_⟩
    have hc := congrArg Finset.card hv
    rw [Finset.card_pair hij, Finset.card_singleton] at hc; omega
  let 𝒜 := (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).quotientGrading
  let xᵢ : _root_.MvPolynomial (Fin 3) R ⧸
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal :=
    _root_.MvPolynomial.stanleyReisnerVar R F i
  let xⱼ : _root_.MvPolynomial (Fin 3) R ⧸
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R F).toIdeal :=
    _root_.MvPolynomial.stanleyReisnerVar R F j
  have hmul' : xᵢ * xⱼ = 0 := hmul
  exact (Proj.basicOpen_mul 𝒜 (f := xᵢ) (g := xⱼ)).symm.trans
    (hmul' ▸ Proj.basicOpen_zero 𝒜)

/-- For `i ≠ j` in `Fin 3`, the standard charts `D₊(xᵢ)` and `D₊(xⱼ)` of
`projStanleyReisner (⊥ : AbstractSimplicialComplex (Fin 3)) R` are disjoint. -/
theorem disjoint_basicOpen_bot_fin_three (R : Type u) [CommRing R] {i j : Fin 3} (hij : i ≠ j) :
    Disjoint
      (Proj.basicOpen (A := _root_.MvPolynomial (Fin 3) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R
            (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal i))
      (Proj.basicOpen (A := _root_.MvPolynomial (Fin 3) R ⧸
          (MvPolynomial.stanleyReisnerHomogeneousIdeal R
            (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).toIdeal)
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal).quotientGrading
        (_root_.MvPolynomial.stanleyReisnerVar R
          (⊥ : _root_.AbstractSimplicialComplex (Fin 3)).faceIdeal j)) :=
  disjoint_iff.mpr (basicOpen_inf_basicOpen_bot_fin_three_eq_bot R hij)

/-- Over a field `k`, `projStanleyReisner (⊥ : AbstractSimplicialComplex (Fin 3)) k` has dim `0`. -/
@[simp] theorem topologicalKrullDim_projStanleyReisner_bot_fin_three (k : Type u) [Field k] :
    topologicalKrullDim
        (projStanleyReisner (⊥ : _root_.AbstractSimplicialComplex (Fin 3)) k) = 0 := by
  rw [topologicalKrullDim_projStanleyReisner, ← dimension_toPreAbstractSimplicialComplex]
  refine le_antisymm (_root_.PreAbstractSimplicialComplex.dimension_le_zero_iff.mpr fun σ hσ ↦
    TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ) ?_
  simpa using _root_.PreAbstractSimplicialComplex.le_dimension
    (mem_toPreAbstractSimplicialComplex.mpr
      ((⊥ : _root_.AbstractSimplicialComplex (Fin 3)).singleton_mem 0))

/-- Contracting `(simplexBoundaryUniv (Fin 3)).faceIdeal` gives `(simplexBoundaryUniv (Fin 2))`. -/
theorem contractNth_faceIdeal_simplexBoundaryUniv_fin_three (i : Fin 3) :
    LowerSet.contractNth i (simplexBoundaryUniv (Fin 3)).faceIdeal =
      (simplexBoundaryUniv (Fin 2)).faceIdeal := by
  refine SetLike.ext fun T ↦ ?_
  rw [LowerSet.mem_contractNth_iff, faceIdeal_simplexBoundaryUniv, faceIdeal_simplexBoundaryUniv,
    _root_.PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff,
    _root_.PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff]
  refine not_congr ⟨fun h ↦ Set.eq_univ_of_forall fun j ↦ ?_, fun h ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp (h ▸ Set.mem_univ (i.succAbove j)) with hij | ⟨j', hj', hjj'⟩
    · exact (Fin.succAbove_ne i j hij).elim
    · exact i.succAbove_right_injective hjj' ▸ hj'
  · subst h; refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hxi : x = i
    · rw [hxi]; exact Set.mem_insert i _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
      exact Set.mem_insert_of_mem i ⟨j, Set.mem_univ j, rfl⟩

/-- Over `[CommSemiring R]`, `(simplexBoundaryUniv (Fin 2)).stanleyReisnerIdeal R` is spanned by
`X 0 * X 1`. -/
theorem stanleyReisnerIdeal_simplexBoundaryUniv_fin_two (R : Type*) [CommSemiring R] :
    (simplexBoundaryUniv (Fin 2)).stanleyReisnerIdeal R =
      Ideal.span ({_root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1} :
        Set (_root_.MvPolynomial (Fin 2) R)) := by
  rw [_root_.AbstractSimplicialComplex.stanleyReisnerIdeal_def,
    _root_.MvPolynomial.stanleyReisnerIdeal_eq_span_isMinimalNonFace]
  have hmin : {T : Finset (Fin 2) | (simplexBoundaryUniv (Fin 2)).faceIdeal.IsMinimalNonFace T} =
      {Finset.univ} := by
    ext T; rw [Set.mem_ofPred, ← isMinimalNonFace_def, isMinimalNonFace_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hTne, hnot, _⟩ ↦ by_contra fun hne ↦
      hnot (mem_simplexBoundaryUniv_iff.mpr ⟨hTne, Finset.ssubset_univ_iff.mpr hne⟩), fun h ↦
      h ▸ ⟨Finset.univ_nonempty, fun hu ↦ (mem_simplexBoundaryUniv_iff.mp hu).2.ne rfl,
        fun _ hSne hSsub ↦ mem_simplexBoundaryUniv_iff.mpr ⟨hSne, hSsub⟩⟩⟩
  rw [hmin, Set.image_singleton, _root_.MvPolynomial.squarefreeMonomial_def, Fin.prod_univ_two]

/-- Dehomogenizing `(simplexBoundaryUniv (Fin 3)).stanleyReisnerIdeal R` is `span {X 0 * X 1}`. -/
theorem map_dehomogenize_stanleyReisnerIdeal_simplexBoundaryUniv_fin_three (R : Type*)
    [CommRing R] (i : Fin 3) :
    ((simplexBoundaryUniv (Fin 3)).stanleyReisnerIdeal R).map (TauCeti.dehomogenize i) =
      Ideal.span ({_root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1} :
        Set (_root_.MvPolynomial (Fin 2) R)) := by
  rw [_root_.AbstractSimplicialComplex.stanleyReisnerIdeal_def,
    MvPolynomial.map_dehomogenize_stanleyReisnerIdeal,
    contractNth_faceIdeal_simplexBoundaryUniv_fin_three,
    ← _root_.AbstractSimplicialComplex.stanleyReisnerIdeal_def,
    stanleyReisnerIdeal_simplexBoundaryUniv_fin_two]

/-- Standard affine chart isomorphism `D₊(xᵢ) ≅ Spec (R[Y₀, Y₁] ⧸ (Y₀ Y₁))` for the projective
nodal triangle `projStanleyReisner (simplexBoundaryUniv (Fin 3)) R`. -/
noncomputable def projStanleyReisnerChartSimplexBoundaryFinThreeIsoSpec (R : Type u) [CommRing R]
    (i : Fin 3) :
    (Proj.basicOpen (A := _root_.MvPolynomial (Fin 3) R ⧸
        (MvPolynomial.stanleyReisnerHomogeneousIdeal R
          (simplexBoundaryUniv (Fin 3)).faceIdeal).toIdeal)
      (MvPolynomial.stanleyReisnerHomogeneousIdeal R
        (simplexBoundaryUniv (Fin 3)).faceIdeal).quotientGrading
      (_root_.MvPolynomial.stanleyReisnerVar R
        (simplexBoundaryUniv (Fin 3)).faceIdeal i)).toScheme ≅
        Spec (.of (_root_.MvPolynomial (Fin 2) R ⧸
          Ideal.span ({_root_.MvPolynomial.X 0 * _root_.MvPolynomial.X 1} :
            Set (_root_.MvPolynomial (Fin 2) R)))) :=
  AlgebraicGeometry.projStanleyReisnerChartIsoSpec R i
      (simplexBoundaryUniv (Fin 3)).faceIdeal ≪≫
    AlgebraicGeometry.specIsoOfAlgEquiv
      (Ideal.quotientEquivAlgOfEq R
        ((congrArg (_root_.MvPolynomial.stanleyReisnerIdeal R)
          (contractNth_faceIdeal_simplexBoundaryUniv_fin_three i)).trans
          ((stanleyReisnerIdeal_def _ R).symm.trans
            (stanleyReisnerIdeal_simplexBoundaryUniv_fin_two R))))

/-- Definitional unfolding of
`PaperLib.AbstractSimplicialComplex.projStanleyReisnerChartSimplexBoundaryFinThreeIsoSpec`. -/
lemma projStanleyReisnerChartSimplexBoundaryFinThreeIsoSpec_def (R : Type u) [CommRing R]
    (i : Fin 3) :
    projStanleyReisnerChartSimplexBoundaryFinThreeIsoSpec R i =
      (AlgebraicGeometry.projStanleyReisnerChartIsoSpec R i
          (simplexBoundaryUniv (Fin 3)).faceIdeal ≪≫
        AlgebraicGeometry.specIsoOfAlgEquiv
          (Ideal.quotientEquivAlgOfEq R
            ((congrArg (_root_.MvPolynomial.stanleyReisnerIdeal R)
              (contractNth_faceIdeal_simplexBoundaryUniv_fin_three i)).trans
              ((stanleyReisnerIdeal_def _ R).symm.trans
                (stanleyReisnerIdeal_simplexBoundaryUniv_fin_two R))))) := (rfl)

/-- Over a field `k`, `projStanleyReisner (simplexBoundaryUniv (Fin 3)) k` has Krull dim `1`. -/
@[simp] theorem topologicalKrullDim_projStanleyReisner_simplexBoundaryUniv_fin_three
    (k : Type u) [Field k] :
    topologicalKrullDim (projStanleyReisner (simplexBoundaryUniv (Fin 3)) k) = 1 := by
  rw [topologicalKrullDim_projStanleyReisner, ← dimension_toPreAbstractSimplicialComplex,
    simplexBoundaryUniv_toPreAbstractSimplicialComplex,
    _root_.PreAbstractSimplicialComplex.dimension_simplexBoundary
      (by decide : 1 < (Finset.univ : Finset (Fin 3)).card)]
  simp

/-- Witness: there exists `K : AbstractSimplicialComplex (Fin 3)` with projective Krull dim `0`. -/
theorem exists_projStanleyReisner_dim_zero_fin_three (k : Type u) [Field k] :
    ∃ K : _root_.AbstractSimplicialComplex (Fin 3),
      topologicalKrullDim (projStanleyReisner K k) = 0 :=
  ⟨⊥, topologicalKrullDim_projStanleyReisner_bot_fin_three k⟩

/-- Witness: there exists `K : AbstractSimplicialComplex (Fin 3)` with projective Krull dim `1`. -/
theorem exists_projStanleyReisner_dim_one_fin_three (k : Type u) [Field k] :
    ∃ K : _root_.AbstractSimplicialComplex (Fin 3),
      topologicalKrullDim (projStanleyReisner K k) = 1 :=
  ⟨simplexBoundaryUniv (Fin 3),
    topologicalKrullDim_projStanleyReisner_simplexBoundaryUniv_fin_three k⟩
end FinThreeWitnesses
end AbstractSimplicialComplex

end PaperLib
end
