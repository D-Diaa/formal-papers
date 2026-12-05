module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicTopology.Cohomology.Relative

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Universal Complete Intersection Incidence Geometry in `ℙ^N_ℂ`

Defines the finite-dimensional Euclidean space `AlgebraicGeometry.HomogTupleSpace` of `h`-tuples of
homogeneous complex polynomials of multidegree `d : Fin h → ℕ` in `N + 1` variables, their
homogeneous ideals, projective complete intersection subschemes, analytic zero loci, smooth
complete intersection loci, universal incidence topological pairs, and projective sections.

## Main declarations

* `AlgebraicGeometry.ratSingularCohomology`, `AlgebraicGeometry.analRatCohomology`.
* `AlgebraicGeometry.HomogMonomialIndex`, `AlgebraicGeometry.homogSubmoduleEquivCoeff`,
  `AlgebraicGeometry.HomogTupleSpace`, `AlgebraicGeometry.HomogTupleSpace.component`,
  `AlgebraicGeometry.homogTupleSpaceEquivCoeff`, `AlgebraicGeometry.homogTupleSpaceHomeomorphCoeff`,
  `AlgebraicGeometry.nontrivial_homogTupleSpace_of_pos`.
* `AlgebraicGeometry.homogTupleIdeal`, `AlgebraicGeometry.homogTupleSubscheme`,
  `AlgebraicGeometry.homogTupleSubschemeι`, `AlgebraicGeometry.projectiveZeroLocus`,
  `AlgebraicGeometry.smoothCompleteIntersectionLocus`, `AlgebraicGeometry.universalCIIncidence`,
  `AlgebraicGeometry.universalCIPair`, `AlgebraicGeometry.universalCIRelCohomology`,
  `AlgebraicGeometry.universalCIRestrictionMap`.
* `AlgebraicGeometry.projectiveSection`, `AlgebraicGeometry.projectiveSectionι`,
  `AlgebraicGeometry.smoothSectionLocus`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

section HomogTupleGeometry

/-- Rational singular cohomology `H^k(X; ℚ)` of a topological space `X : TopCat.{0}`. -/
noncomputable abbrev ratSingularCohomology (X : TopCat.{0}) (k : ℕ) : ModuleCat.{0} ℚ :=
  X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k

/-- Rational singular cohomology `H^k(X^{an}; ℚ)` of a complex scheme `X` over `Spec ℂ`. -/
noncomputable abbrev analRatCohomology (X : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))] (k : ℕ) :
    ModuleCat.{0} ℚ := ratSingularCohomology (TopCat.of (X.Analytification ℂ)) k

/-- Multi-indices `s : Fin (N + 1) →₀ ℕ` of total degree `k`. -/
abbrev HomogMonomialIndex (N k : ℕ) : Type := { s : Fin (N + 1) →₀ ℕ // s.degree = k }

/-- Finiteness of degree-`k` monomial multi-indices in `N + 1` variables. -/
noncomputable instance instFintypeHomogMonomialIndex (N k : ℕ) :
    Fintype (HomogMonomialIndex N k) :=
  (Finsupp.finite_of_degree_eq (σ := Fin (N + 1)) k).fintype

/-- Canonical `ℂ`-linear equivalence identifying degree-`k` homogeneous polynomials in `N + 1`
variables with their monomial-coefficient vectors `HomogMonomialIndex N k → ℂ`. -/
noncomputable def homogSubmoduleEquivCoeff (N k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ k ≃ₗ[ℂ]
      (HomogMonomialIndex N k → ℂ) where
  toFun f s := f.1.coeff s.1
  map_add' f g := funext fun s ↦ by
    rw [Submodule.coe_add]; exact congrArg (fun h ↦ h s.1) (AddMonoidAlgebra.coeff_add f.1 g.1)
  map_smul' c f := funext fun s ↦ MvPolynomial.coeff_smul s.1 c f.1
  invFun c := ⟨∑ s : HomogMonomialIndex N k, MvPolynomial.monomial s.1 (c s),
    Submodule.sum_mem _ fun s _ ↦ (MvPolynomial.mem_homogeneousSubmodule k _).mpr
      (MvPolynomial.isHomogeneous_monomial (c s) s.2)⟩
  left_inv f := by
    apply Subtype.ext; ext m; rw [MvPolynomial.coeff_sum]
    by_cases hm : m.degree = k
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [MvPolynomial.coeff_monomial]
      · intro s _ hs; rw [MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hs]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · have h0 : f.1.coeff m = 0 := by
        by_contra hne
        exact hm (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
          ((MvPolynomial.mem_homogeneousSubmodule k f.1).mp f.2) hne)
      rw [h0]; exact Finset.sum_eq_zero fun s _ ↦ by rw [MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun (h : s.1 = m) ↦ absurd (h ▸ s.2) hm]
  right_inv c := funext fun s ↦ by
    change (∑ t : HomogMonomialIndex N k, MvPolynomial.monomial t.1 (c t)).coeff s.1 = c s
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single s]
    · simp [MvPolynomial.coeff_monomial]
    · intro t _ hts; rw [MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hts]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Applying `homogSubmoduleEquivCoeff` extracts the coefficient of each degree-`k` monomial. -/
@[simp, grind =]
theorem homogSubmoduleEquivCoeff_apply (N k : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ k) (s : HomogMonomialIndex N k) :
    homogSubmoduleEquivCoeff N k f s = f.1.coeff s.1 := by rfl

/-- Applying `(homogSubmoduleEquivCoeff N k).symm` reconstructs a homogeneous polynomial as the
sum of its degree-`k` monomials. -/
@[simp, grind =]
theorem homogSubmoduleEquivCoeff_symm_apply (N k : ℕ) (c : HomogMonomialIndex N k → ℂ) :
    ((homogSubmoduleEquivCoeff N k).symm c).1 =
      ∑ s : HomogMonomialIndex N k, MvPolynomial.monomial s.1 (c s) := by rfl

section TupleTopology
variable (N : ℕ) {h : ℕ} (d : Fin h → ℕ)
/-- Space of `h`-tuples of homogeneous polynomials of multidegree `d : Fin h → ℕ` in `N + 1`
complex variables. -/
@[expose] def HomogTupleSpace : Type :=
  ∀ j : Fin h, MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (d j)

/-- Definitional expansion of `AlgebraicGeometry.HomogTupleSpace`. -/
theorem homogTupleSpace_def :
    HomogTupleSpace N d =
      ∀ j : Fin h, MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (d j) := rfl

/-- The `j`-th homogeneous polynomial component of `F : HomogTupleSpace N d`. -/
@[expose] def HomogTupleSpace.component {N h : ℕ} {d : Fin h → ℕ}
    (F : HomogTupleSpace N d) (j : Fin h) :
    MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (d j) := F j

/-- Canonical coefficient bijection identifying `HomogTupleSpace N d` with complex coordinates. -/
noncomputable def homogTupleSpaceEquivCoeff :
    HomogTupleSpace N d ≃ (∀ j : Fin h, HomogMonomialIndex N (d j) → ℂ) :=
  Equiv.piCongrRight fun j ↦ (homogSubmoduleEquivCoeff N (d j)).toEquiv

/-- Canonical coordinate-free finite-dimensional Euclidean topology on `HomogTupleSpace N d`. -/
noncomputable instance instTopologicalSpaceHomogTupleSpace :
    TopologicalSpace (HomogTupleSpace N d) :=
  TopologicalSpace.induced (homogTupleSpaceEquivCoeff N d) inferInstance

/-- Canonical homeomorphism between `HomogTupleSpace N d` and its complex coefficient space. -/
noncomputable def homogTupleSpaceHomeomorphCoeff :
    HomogTupleSpace N d ≃ₜ (∀ j : Fin h, HomogMonomialIndex N (d j) → ℂ) where
  toEquiv := homogTupleSpaceEquivCoeff N d
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <|
    continuous_id.congr fun c ↦ ((homogTupleSpaceEquivCoeff N d).apply_symm_apply c).symm

/-- Applying `homogTupleSpaceHomeomorphCoeff` extracts the `(j, s)`-th monomial coefficient of a
homogeneous polynomial tuple. -/
@[simp, grind =]
theorem homogTupleSpaceHomeomorphCoeff_apply (F : HomogTupleSpace N d) (j : Fin h)
    (s : HomogMonomialIndex N (d j)) :
    homogTupleSpaceHomeomorphCoeff N d F j s = (F.component j).1.coeff s.1 := by rfl

/-- `HomogTupleSpace N d` is Hausdorff under its finite-dimensional Euclidean topology. -/
instance instT2SpaceHomogTupleSpace : T2Space (HomogTupleSpace N d) :=
  (homogTupleSpaceHomeomorphCoeff N d).symm.t2Space

/-- `HomogTupleSpace N d` is a Baire space (homeomorphic to finite-dimensional complex space). -/
instance instBaireSpaceHomogTupleSpace : BaireSpace (HomogTupleSpace N d) :=
  (homogTupleSpaceHomeomorphCoeff N d).symm.baireSpace

/-- `HomogTupleSpace N d` is path-connected. -/
instance instPathConnectedSpaceHomogTupleSpace : PathConnectedSpace (HomogTupleSpace N d) :=
  (homogTupleSpaceHomeomorphCoeff N d).symm.surjective.pathConnectedSpace
    (homogTupleSpaceHomeomorphCoeff N d).symm.continuous
end TupleTopology

/-- For every positive tuple length `h > 0`, the homogeneous tuple space `HomogTupleSpace N d` is
nontrivial (witnessed by the zero coefficient vector and the all-ones coefficient vector evaluated
at the pure power `Z₀ ^ d 0`). -/
theorem nontrivial_homogTupleSpace_of_pos {N h : ℕ} (hh : 0 < h) (d : Fin h → ℕ) :
    Nontrivial (HomogTupleSpace N d) := by
  let j₀ : Fin h := ⟨0, hh⟩
  let s₀ : HomogMonomialIndex N (d j₀) :=
    ⟨Finsupp.single (0 : Fin (N + 1)) (d j₀), by simp [Finsupp.degree_eq_sum]⟩
  refine ⟨⟨(homogTupleSpaceEquivCoeff N d).symm (fun _ _ ↦ 0),
    (homogTupleSpaceEquivCoeff N d).symm (fun _ _ ↦ 1), fun heq ↦ ?_⟩⟩
  have hc := congrFun (congrFun ((homogTupleSpaceEquivCoeff N d).symm.injective heq) j₀) s₀
  exact zero_ne_one hc

section TupleIdealAndLocus
variable {N h : ℕ} {d : Fin h → ℕ} (F : HomogTupleSpace N d)
/-- The homogeneous ideal of `ℂ[Z₀, …, Z_N]` generated by `F : HomogTupleSpace N d`. -/
noncomputable def homogTupleIdeal :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
  ⟨Ideal.span (Set.range fun j : Fin h ↦ (F.component j).1),
    Ideal.homogeneous_span _ _ fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨d j, (F.component j).2⟩⟩

/-- The underlying ideal of `homogTupleIdeal F` is generated by the components of `F`. -/
@[simp, grind =]
theorem homogTupleIdeal_toIdeal :
    (homogTupleIdeal F).toIdeal =
      Ideal.span (Set.range fun j : Fin h ↦ (F.component j).1) := by rfl

/-- Scheme-theoretic complete intersection `Proj (ℂ[Z₀, …, Z_N] ⧸ (F₀, …, F_{h-1})) ⊂ ℙ^N_ℂ`. -/
@[expose] noncomputable def homogTupleSubscheme : Scheme.{0} :=
  Proj (homogTupleIdeal F).quotientGrading

/-- Definitional expansion of `AlgebraicGeometry.homogTupleSubscheme`. -/
theorem homogTupleSubscheme_def :
    homogTupleSubscheme F = Proj (homogTupleIdeal F).quotientGrading := by rfl

/-- Structure morphism exhibiting `homogTupleSubscheme F` as a scheme over `Spec ℂ`. -/
noncomputable instance instOverHomogTupleSubscheme :
    Scheme.Over (homogTupleSubscheme F) (Spec (.of ℂ)) :=
  inferInstanceAs (Scheme.Over (Proj (homogTupleIdeal F).quotientGrading) (Spec (.of ℂ)))

/-- Canonical closed immersion `homogTupleSubscheme F ⟶ projectiveSpace ℂ N`. -/
@[expose] noncomputable def homogTupleSubschemeι :
    homogTupleSubscheme F ⟶ projectiveSpace ℂ N :=
  projQuotientGradingι (homogTupleIdeal F)

/-- The canonical morphism `homogTupleSubscheme F ⟶ ℙ^N_ℂ` is a closed immersion. -/
instance instIsClosedImmersionHomogTupleSubschemeι :
    IsClosedImmersion (homogTupleSubschemeι F) :=
  inferInstanceAs (IsClosedImmersion (projQuotientGradingι (homogTupleIdeal F)))

/-- The canonical closed immersion `homogTupleSubscheme F ⟶ ℙ^N_ℂ` is over `Spec ℂ`. -/
instance instIsOverHomogTupleSubschemeι :
    Scheme.Hom.IsOver (homogTupleSubschemeι F) (Spec (.of ℂ)) :=
  inferInstanceAs
    (Scheme.Hom.IsOver (projQuotientGradingι (homogTupleIdeal F)) (Spec (.of ℂ)))

/-- The closed analytic zero locus of `F` in `(projectiveSpace ℂ N).Analytification ℂ`. -/
noncomputable def projectiveZeroLocus : Set ((projectiveSpace ℂ N).Analytification ℂ) :=
  Set.range ((homogTupleSubschemeι F).analytificationMap (K := ℂ))

/-- Membership characterization of the analytic zero locus `projectiveZeroLocus F`. -/
@[simp, grind =]
theorem mem_projectiveZeroLocus_iff (p : (projectiveSpace ℂ N).Analytification ℂ) :
    p ∈ projectiveZeroLocus F ↔
      p ∈ Set.range ((homogTupleSubschemeι F).analytificationMap (K := ℂ)) := Iff.rfl

/-- The analytic zero locus `projectiveZeroLocus F` is closed in `(ℙ^N_ℂ)^{an}`. -/
theorem isClosed_projectiveZeroLocus : IsClosed (projectiveZeroLocus F) :=
  (isClosedEmbedding_analytificationMap_projQuotientGradingι (K := ℂ)
    (homogTupleIdeal F)).isClosed_range
end TupleIdealAndLocus

section UniversalPair
variable (N : ℕ) {h : ℕ} (d : Fin h → ℕ)
/-- Locus of tuples cutting out a nonempty smooth complete intersection of pure dimension
`N - h` (with `h ≤ N`) in `ℙ^N_ℂ`. -/
def smoothCompleteIntersectionLocus : Set (HomogTupleSpace N d) :=
  { F | h ≤ N ∧ Nonempty (homogTupleSubscheme F) ∧
    SmoothOfRelativeDimension (N - h) (homogTupleSubscheme F ↘ Spec (.of ℂ)) }

/-- Membership characterization of `smoothCompleteIntersectionLocus N d`. -/
@[grind =]
theorem mem_smoothCompleteIntersectionLocus_iff (F : HomogTupleSpace N d) :
    F ∈ smoothCompleteIntersectionLocus N d ↔ h ≤ N ∧ Nonempty (homogTupleSubscheme F) ∧
      SmoothOfRelativeDimension (N - h)
        (homogTupleSubscheme F ↘ Spec (.of ℂ)) := Iff.rfl
variable (S : Set (HomogTupleSpace N d))
/-- Universal complete-intersection incidence subset `Y_S ⊆ S × (ℙ^N_ℂ)^{an}`. -/
def universalCIIncidence : Set (S × (projectiveSpace ℂ N).Analytification ℂ) :=
  { p | p.2 ∈ projectiveZeroLocus p.1.1 }

/-- Membership characterization of the universal complete-intersection incidence set
`universalCIIncidence N d S`. -/
@[simp, grind =]
theorem mem_universalCIIncidence_iff (p : S × (projectiveSpace ℂ N).Analytification ℂ) :
    p ∈ universalCIIncidence N d S ↔ p.2 ∈ projectiveZeroLocus p.1.1 := Iff.rfl

/-- Canonical topological pair `(S × (ℙ^N_ℂ)^{an}, Y_S)` over `S ⊆ HomogTupleSpace N d`. -/
@[expose] noncomputable def universalCIPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (S × (projectiveSpace ℂ N).Analytification ℂ))
    (universalCIIncidence N d S)

/-- Definitional expansion of `AlgebraicGeometry.universalCIPair`. -/
theorem universalCIPair_def :
    universalCIPair N d S =
      TopPair.ofSubset (X := TopCat.of (S × (projectiveSpace ℂ N).Analytification ℂ))
        (universalCIIncidence N d S) := rfl

/-- Relative rational singular cohomology `H^k(S × (ℙ^N_ℂ)^{an}, Y_S; ℚ)`. -/
noncomputable abbrev universalCIRelCohomology (k : ℕ) : ModuleCat.{0} ℚ :=
  (universalCIPair N d S).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k

/-- Restriction morphism `H^k(S × (ℙ^N_ℂ)^{an}; ℚ) ⟶ H^k(Y_S; ℚ)`. -/
noncomputable abbrev universalCIRestrictionMap (k : ℕ) :
    ratSingularCohomology (universalCIPair N d S).fst k ⟶
      ratSingularCohomology (universalCIPair N d S).snd k :=
  TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
    (universalCIPair N d S).map k
end UniversalPair

section ProjectiveSection
variable {N h : ℕ} {d : Fin h → ℕ}
  (X : Scheme.{0}) (iX : X ⟶ projectiveSpace ℂ N) (F : HomogTupleSpace N d)

/-- Scheme-theoretic complete-intersection section `X ∩ V(F)` of
`iX : X ⟶ projectiveSpace ℂ N`. -/
noncomputable def projectiveSection : Scheme.{0} :=
  Limits.pullback iX (homogTupleSubschemeι F)

/-- Definitional expansion of `AlgebraicGeometry.projectiveSection`. -/
theorem projectiveSection_def :
    projectiveSection X iX F = Limits.pullback iX (homogTupleSubschemeι F) := by rfl

/-- The canonical closed immersion `X ∩ V(F) ⟶ X`. -/
noncomputable def projectiveSectionι : projectiveSection X iX F ⟶ X :=
  Limits.pullback.fst iX (homogTupleSubschemeι F)

/-- The canonical morphism `X ∩ V(F) ⟶ X` is a closed immersion. -/
instance instIsClosedImmersionProjectiveSectionι :
    IsClosedImmersion (projectiveSectionι X iX F) :=
  inferInstanceAs
    (IsClosedImmersion (Limits.pullback.fst iX (homogTupleSubschemeι F)))

/-- Any projective section of a locally Noetherian scheme `X` is locally Noetherian. -/
instance instIsLocallyNoetherianProjectiveSection [IsLocallyNoetherian X] :
    IsLocallyNoetherian (projectiveSection X iX F) :=
  LocallyOfFiniteType.isLocallyNoetherian (projectiveSectionι X iX F)

/-- Structure morphism exhibiting `X ∩ V(F)` as a scheme over `Spec ℂ`. -/
noncomputable instance instOverProjectiveSection [Scheme.Over X (Spec (.of ℂ))] :
    Scheme.Over (projectiveSection X iX F) (Spec (.of ℂ)) where
  hom := projectiveSectionι X iX F ≫ (X ↘ Spec (.of ℂ))

/-- The canonical closed immersion `X ∩ V(F) ⟶ X` is a morphism over `Spec ℂ`. -/
instance instIsOverProjectiveSectionι [Scheme.Over X (Spec (.of ℂ))] :
    Scheme.Hom.IsOver (projectiveSectionι X iX F) (Spec (.of ℂ)) where comp_over := rfl

end ProjectiveSection

/-- Locus of tuples `F` cutting out a nonempty smooth complete intersection of pure dimension
`d` in `X ↪ ℙ^N_ℂ`. -/
def smoothSectionLocus {N h : ℕ} (X : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))]
    (iX : X ⟶ projectiveSpace ℂ N) (d : ℕ) (deg : Fin h → ℕ) : Set (HomogTupleSpace N deg) :=
  { F | Nonempty (projectiveSection X iX F) ∧
    SmoothOfRelativeDimension d (projectiveSection X iX F ↘ Spec (.of ℂ)) }

/-- Membership characterization of `smoothSectionLocus X iX d deg`. -/
@[grind =]
theorem mem_smoothSectionLocus_iff {N h : ℕ} (X : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))]
    (iX : X ⟶ projectiveSpace ℂ N) (d : ℕ) (deg : Fin h → ℕ) (F : HomogTupleSpace N deg) :
    F ∈ smoothSectionLocus X iX d deg ↔ Nonempty (projectiveSection X iX F) ∧
      SmoothOfRelativeDimension d (projectiveSection X iX F ↘ Spec (.of ℂ)) := Iff.rfl

end HomogTupleGeometry

end AlgebraicGeometry

end
