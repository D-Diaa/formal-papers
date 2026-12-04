module

public import PaperLib.AlgebraicGeometry.RationalPoint.PotentialDensity

import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Bounded-Degree Points and Potential Density Degree Sets

This module develops the arithmetic-geometric theory of **points of bounded and prescribed residue
degree** on a $K$-scheme (`boundedDegreePointImage`, `degreePointSet`), **potential density of
points of degree at most $e$** (`Scheme.IsPotentiallyDenseAtMost`), and **Viray--Vogt's potential
density degree set $\wp(X/K)$** (`Scheme.potentialDensityDegreeSet`,
`Scheme.minPotentialDensityDegree`), together with monotonicity, tower ascent, dominant morphism
and rational-map pushforward, open correspondence / double-cover pushforward, and domain-authentic
`[Nontrivial]` witnesses. All declarations in this module use only standard Lean axioms.

## Main declarations

* `AlgebraicGeometry.boundedDegreePointImage`,
  `AlgebraicGeometry.boundedDegreePointImage_eq_setOf_residueDegree_le`,
  `AlgebraicGeometry.degreePointSet`,
  `AlgebraicGeometry.boundedDegreePointImage_zero`,
  `AlgebraicGeometry.degreePointSet_zero`,
  `AlgebraicGeometry.boundedDegreePointImage_one`,
  `AlgebraicGeometry.degreePointSet_one`,
  `AlgebraicGeometry.boundedDegreePointImage_two_eq_union`,
  `AlgebraicGeometry.boundedDegreePointImage_mono`,
  `AlgebraicGeometry.boundedDegreePointImage_eq_biUnion_degreePointSet`,
  `AlgebraicGeometry.image_boundedDegreePointImage_subset`:
  points of bounded and exact residue degree over $K$, residue-field characterization, low-degree
  identifications, degree decomposition, and covariant pushforward.
* `AlgebraicGeometry.relativeBoundedDegreePointImage`,
  `AlgebraicGeometry.image_boundedDegreePointImage_of_isPullback`,
  `AlgebraicGeometry.Scheme.IsPotentiallyDenseAtMost`,
  `AlgebraicGeometry.Scheme.dense_image_boundedDegreePointImage_iff_of_isPullback`,
  `AlgebraicGeometry.Scheme.isPotentiallyDenseAtMost_iff_exists_isPullback`,
  `AlgebraicGeometry.Scheme.potentialDensityDegreeSet`,
  `AlgebraicGeometry.Scheme.minPotentialDensityDegree`,
  `AlgebraicGeometry.Scheme.isPotentiallyDenseAtMost_one_iff`,
  `AlgebraicGeometry.Scheme.one_mem_potentialDensityDegreeSet_iff`,
  `AlgebraicGeometry.Scheme.minPotentialDensityDegree_eq_one_iff`,
  `AlgebraicGeometry.Scheme.minPotentialDensityDegree_le_two_of_two_mem`,
  `AlgebraicGeometry.Scheme.isPotentiallyDense_or_dense_image_degreePointSet_two_of_isPullback`:
  relative bounded-degree images, potential density at most $e$, Viray--Vogt potential density
  degree sets $\wp(X/K)$, minimum potential density degree, and the irreducible quadratic dichotomy.
* `AlgebraicGeometry.Scheme.IsPotentiallyDenseAtMost.mono`,
  `AlgebraicGeometry.Scheme.mem_potentialDensityDegreeSet_of_le`,
  `AlgebraicGeometry.Scheme.isPotentiallyDenseAtMost_of_finite_tower`,
  `AlgebraicGeometry.Scheme.isPotentiallyDenseAtMost_of_dominant`,
  `AlgebraicGeometry.Scheme.isPotentiallyDenseAtMost_of_dominant_opens`,
  `AlgebraicGeometry.Scheme.isPotentiallyDenseAtMost_of_open_correspondence_lift`,
  `AlgebraicGeometry.Scheme.isPotentiallyDenseAtMost_of_open_correspondence`,
  `AlgebraicGeometry.Scheme.isPotentiallyDenseAtMost_two_of_open_correspondence`,
  `AlgebraicGeometry.Scheme.two_mem_potentialDensityDegreeSet_of_open_correspondence`,
  `AlgebraicGeometry.Scheme.minPotentialDensityDegree_le_two_of_open_correspondence`:
  degree monotonicity, finite scalar-extension tower ascent, dominant pushforward, and open
  correspondence / double-cover pushforward.
* `AlgebraicGeometry.one_mem_potentialDensityDegreeSet_projectiveLine`,
  `AlgebraicGeometry.minPotentialDensityDegree_projectiveLine`,
  `AlgebraicGeometry.not_dense_boundedDegreePointImage_one_spec_adjoinRoot_sq_add_one`,
  `AlgebraicGeometry.dense_degreePointSet_two_spec_adjoinRoot_sq_add_one`,
  `AlgebraicGeometry.dense_boundedDegreePointImage_two_spec_adjoinRoot_sq_add_one`,
  `AlgebraicGeometry.potentialDensityDegreeSet_spec_ratFunc`,
  `AlgebraicGeometry.minPotentialDensityDegree_spec_ratFunc`:
  domain-authentic `[Nontrivial]` witnesses on $\mathbb{P}^1_K$,
  $\mathrm{Spec}(\mathbb{Q}[X]/(X^2 + 1))$, and $\mathrm{Spec}(K(X))$.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### 1. Points of bounded and prescribed degree -/

section BoundedDegree

/-- The subset of underlying points of a $K$-scheme $X$ realized as images of $L$-rational points
for some finite field extension $L / K$ of degree $[L : K] \le e$. -/
noncomputable def boundedDegreePointImage (K : Type u) [Field K] (e : ℕ) (X : Scheme.{u})
    [X.Over (Spec (.of K))] : Set X :=
  {x : X | ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
    Module.Finite K L ∧ Module.finrank K L ≤ e ∧ x ∈ rationalPointImage K L X}

/-- Definitional unfolding of `boundedDegreePointImage`. -/
theorem boundedDegreePointImage_def (K : Type u) [Field K] (e : ℕ) (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    boundedDegreePointImage K e X =
      {x : X | ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        Module.Finite K L ∧ Module.finrank K L ≤ e ∧ x ∈ rationalPointImage K L X} := by
  rw [boundedDegreePointImage]

/-- Membership characterization of `boundedDegreePointImage`. -/
@[simp, grind =]
theorem mem_boundedDegreePointImage_iff {K : Type u} [Field K] {e : ℕ} {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {x : X} :
    x ∈ boundedDegreePointImage K e X ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
        Module.Finite K L ∧ Module.finrank K L ≤ e ∧ x ∈ rationalPointImage K L X := by
  rw [boundedDegreePointImage_def]; rfl

/-- Residue-field characterization of `boundedDegreePointImage`: a point `x : X` comes from an
$L$-rational point over a finite extension $L / K$ of degree at most $e$ if and only if
`X.residueField x` is finite over $K$ with `(X ↘ Spec (.of K)).residueDegree x ≤ e`. -/
theorem boundedDegreePointImage_eq_setOf_residueDegree_le (K : Type u) [Field K] (e : ℕ)
    (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    boundedDegreePointImage K e X =
      {x : X | Module.Finite K (X.residueField x) ∧ (X ↘ Spec (.of K)).residueDegree x ≤ e} := by
  ext x
  simp only [mem_boundedDegreePointImage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨L, _, _, hfinL, hle, hx⟩
    obtain ⟨p, rfl⟩ := mem_rationalPointImage_iff.mp hx
    have hdvd := p.residueDegree_dvd_finrank
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    have hdeg_le :
        (X ↘ Spec (.of K)).residueDegree (p.hom (IsLocalRing.closedPoint L)) ≤ e :=
      (Nat.le_of_dvd hpos hdvd).trans hle
    have hdeg_pos :
        0 < (X ↘ Spec (.of K)).residueDegree (p.hom (IsLocalRing.closedPoint L)) :=
      Nat.pos_of_dvd_of_pos hdvd hpos
    rw [Scheme.residueDegree_over_eq_finrank X] at hdeg_pos
    exact ⟨Module.finite_of_finrank_pos hdeg_pos, hdeg_le⟩
  · rintro ⟨hfin, hle⟩
    let p : (X ↘ Spec (.of K)).RationalPoint (X.residueField x) :=
      .mk (X.fromSpecResidueField x) (X.fromSpecResidueField_comp_over (k := K) x)
    have hle' : Module.finrank K (X.residueField x) ≤ e := by
      rwa [← Scheme.residueDegree_over_eq_finrank X]
    exact ⟨X.residueField x, inferInstance, inferInstance, hfin, hle',
      mem_rationalPointImage_iff.mpr ⟨p, X.fromSpecResidueField_apply x _⟩⟩

/-- The set of points of a $K$-scheme $X$ whose residue field is finite over $K$ of exact residue
degree `e`. -/
def degreePointSet (K : Type u) [Field K] (e : ℕ) (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    Set X :=
  {x : X | Module.Finite K (X.residueField x) ∧ (X ↘ Spec (.of K)).residueDegree x = e}

/-- Definitional unfolding of `degreePointSet`. -/
theorem degreePointSet_def (K : Type u) [Field K] (e : ℕ) (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    degreePointSet K e X =
      {x : X | Module.Finite K (X.residueField x) ∧ (X ↘ Spec (.of K)).residueDegree x = e} := by
  rw [degreePointSet]

/-- Membership characterization of `degreePointSet`. -/
@[simp, grind =]
theorem mem_degreePointSet_iff {K : Type u} [Field K] {e : ℕ} {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {x : X} :
    x ∈ degreePointSet K e X ↔
      Module.Finite K (X.residueField x) ∧ (X ↘ Spec (.of K)).residueDegree x = e := by
  rw [degreePointSet_def]; rfl

/-- No points of a $K$-scheme have residue degree at most `0`. -/
@[simp, grind =]
theorem boundedDegreePointImage_zero (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    boundedDegreePointImage K 0 X = ∅ := by
  ext x
  rw [boundedDegreePointImage_eq_setOf_residueDegree_le]
  simp only [Set.mem_ofPred_eq, Nat.le_zero, Scheme.residueDegree_over_eq_finrank X,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hfin
  exact (Module.finrank_pos (R := K) (M := X.residueField x)).ne'

/-- No points of a $K$-scheme have residue degree equal to `0`. -/
@[simp, grind =]
theorem degreePointSet_zero (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    degreePointSet K 0 X = ∅ := by
  ext x
  simp only [mem_degreePointSet_iff, Scheme.residueDegree_over_eq_finrank X,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hfin
  exact (Module.finrank_pos (R := K) (M := X.residueField x)).ne'

/-- Points of exact residue degree `1` coincide with $K$-rational points. -/
@[simp, grind =]
theorem degreePointSet_one (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    degreePointSet K 1 X = PaperLib.AlgebraicGeometry.rationalPointSet K X := by
  ext x
  rw [mem_degreePointSet_iff, Scheme.residueDegree_over_eq_finrank X,
    PaperLib.AlgebraicGeometry.mem_rationalPointSet_iff]
  constructor
  · rintro ⟨_, hdeg⟩
    have hbij : Function.Bijective (algebraMap K (X.residueField x)) :=
      (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hdeg
    let eK : K ≃ₐ[K] X.residueField x :=
      AlgEquiv.ofBijective (Algebra.ofId K (X.residueField x)) hbij
    let p : (X ↘ Spec (.of K)).RationalPoint K :=
      Scheme.rationalPointEquivSigmaAlgHom.symm ⟨x, eK.symm.toAlgHom⟩
    exact ⟨p, congrArg Sigma.fst
      (Scheme.rationalPointEquivSigmaAlgHom.apply_symm_apply ⟨x, eK.symm.toAlgHom⟩)⟩
  · rintro ⟨p, rfl⟩
    let φ := p.residueFieldAlgHom
    let _ : Algebra (X.residueField (p.hom (IsLocalRing.closedPoint K))) K :=
      φ.toRingHom.toAlgebra
    have : IsScalarTower K (X.residueField (p.hom (IsLocalRing.closedPoint K))) K :=
      IsScalarTower.of_algebraMap_eq' (AlgHom.comp_algebraMap φ).symm
    have hmul :
        Module.finrank K (X.residueField (p.hom (IsLocalRing.closedPoint K))) *
          Module.finrank (X.residueField (p.hom (IsLocalRing.closedPoint K))) K = 1 := by
      simpa using Module.finrank_mul_finrank K
        (X.residueField (p.hom (IsLocalRing.closedPoint K))) K
    have h1 : Module.finrank K (X.residueField (p.hom (IsLocalRing.closedPoint K))) = 1 :=
      Nat.eq_one_of_mul_eq_one_right hmul
    exact ⟨Module.finite_of_finrank_eq_succ h1, h1⟩

/-- Points of residue degree at most `1` coincide with $K$-rational points. -/
@[simp, grind =]
theorem boundedDegreePointImage_one (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    boundedDegreePointImage K 1 X = PaperLib.AlgebraicGeometry.rationalPointSet K X := by
  rw [← degreePointSet_one, boundedDegreePointImage_eq_setOf_residueDegree_le]
  ext x
  simp only [Set.mem_ofPred_eq, mem_degreePointSet_iff, Scheme.residueDegree_over_eq_finrank X]
  refine ⟨fun ⟨hfin, hle⟩ ↦ ⟨hfin, ?_⟩, fun ⟨hfin, heq⟩ ↦ ⟨hfin, heq.le⟩⟩
  have hpos : 0 < Module.finrank K (X.residueField x) :=
    Module.finrank_pos (R := K) (M := X.residueField x)
  omega

/-- Monotonicity of `boundedDegreePointImage` in the degree bound. -/
theorem boundedDegreePointImage_mono {K : Type u} [Field K] {e₁ e₂ : ℕ} (hle : e₁ ≤ e₂)
    (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    boundedDegreePointImage K e₁ X ⊆ boundedDegreePointImage K e₂ X := by
  intro x hx
  obtain ⟨L, _, _, hfin, hdeg, hxL⟩ := mem_boundedDegreePointImage_iff.mp hx
  exact mem_boundedDegreePointImage_iff.mpr
    ⟨L, inferInstance, inferInstance, hfin, hdeg.trans hle, hxL⟩

/-- Exact decomposition of `boundedDegreePointImage K e X` into points of prescribed degree
`1 ≤ d ≤ e`. -/
theorem boundedDegreePointImage_eq_biUnion_degreePointSet (K : Type u) [Field K] (e : ℕ)
    (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    boundedDegreePointImage K e X =
      ⋃ d ∈ Set.Icc 1 e, degreePointSet K d X := by
  rw [boundedDegreePointImage_eq_setOf_residueDegree_le]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Icc, mem_degreePointSet_iff]
  constructor
  · rintro ⟨hfin, hle⟩
    refine ⟨(X ↘ Spec (.of K)).residueDegree x, ⟨?_, hle⟩, hfin, rfl⟩
    rw [Scheme.residueDegree_over_eq_finrank X]
    exact Module.finrank_pos (R := K) (M := X.residueField x)
  · rintro ⟨d, ⟨_, hde⟩, hfin, hdeg⟩
    exact ⟨hfin, hdeg ▸ hde⟩

/-- Points of degree at most `2` decompose into $K$-rational points and exact degree-`2` points. -/
theorem boundedDegreePointImage_two_eq_union (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    boundedDegreePointImage K 2 X =
      PaperLib.AlgebraicGeometry.rationalPointSet K X ∪ degreePointSet K 2 X := by
  rw [← degreePointSet_one, boundedDegreePointImage_eq_biUnion_degreePointSet]
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_union, mem_degreePointSet_iff]
  constructor
  · rintro ⟨d, ⟨hd1, hd2⟩, hfin, rfl⟩
    have hcases : (X ↘ Spec (.of K)).residueDegree x = 1 ∨
        (X ↘ Spec (.of K)).residueDegree x = 2 := by omega
    rcases hcases with h1 | h2
    · exact Or.inl ⟨hfin, h1⟩
    · exact Or.inr ⟨hfin, h2⟩
  · rintro (⟨hfin, h1⟩ | ⟨hfin, h2⟩)
    · exact ⟨1, ⟨le_rfl, by norm_num⟩, hfin, h1⟩
    · exact ⟨2, ⟨by norm_num, le_rfl⟩, hfin, h2⟩

/-- Covariant pushforward of `boundedDegreePointImage` along any $K$-morphism `f : Y ⟶ X`. -/
theorem image_boundedDegreePointImage_subset {K : Type u} [Field K] {e : ℕ}
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (f : Y ⟶ X) (hf : f ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K)) :
    f '' boundedDegreePointImage K e Y ⊆ boundedDegreePointImage K e X := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨L, _, _, hfin, hle, hyL⟩ := mem_boundedDegreePointImage_iff.mp hy
  exact mem_boundedDegreePointImage_iff.mpr ⟨L, inferInstance, inferInstance, hfin, hle,
    image_rationalPointImage_subset f hf ⟨y, hyL, rfl⟩⟩

end BoundedDegree

/-! ### 2. Potential density at most `e` and Viray--Vogt's set $\wp(X/K)$ -/

section PotentialDensityDegreeSet

/-- The subset of underlying points of a $K$-scheme $X$ realized as images of $L$-rational points
for field extensions $L$ in a scalar tower $K \to K' \to L$ with $L / K'$ finite of degree at most
`e`. -/
noncomputable def relativeBoundedDegreePointImage (K K' : Type u) [Field K] [Field K']
    [Algebra K K'] (e : ℕ) (X : Scheme.{u}) [X.Over (Spec (.of K))] : Set X :=
  {x : X | ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra K' L)
    (_ : IsScalarTower K K' L),
    Module.Finite K' L ∧ Module.finrank K' L ≤ e ∧ x ∈ rationalPointImage K L X}

/-- Definitional unfolding of `relativeBoundedDegreePointImage`. -/
theorem relativeBoundedDegreePointImage_def (K K' : Type u) [Field K] [Field K'] [Algebra K K']
    (e : ℕ) (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    relativeBoundedDegreePointImage K K' e X =
      {x : X | ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra K' L)
        (_ : IsScalarTower K K' L),
        Module.Finite K' L ∧ Module.finrank K' L ≤ e ∧ x ∈ rationalPointImage K L X} := by
  rw [relativeBoundedDegreePointImage]

/-- Membership characterization of `relativeBoundedDegreePointImage`. -/
@[simp, grind =]
theorem mem_relativeBoundedDegreePointImage_iff {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] {e : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of K))] {x : X} :
    x ∈ relativeBoundedDegreePointImage K K' e X ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra K' L)
        (_ : IsScalarTower K K' L),
        Module.Finite K' L ∧ Module.finrank K' L ≤ e ∧ x ∈ rationalPointImage K L X := by
  rw [relativeBoundedDegreePointImage_def]; rfl

/-- No points of a $K$-scheme have relative degree over $K'$ at most `0`. -/
@[simp, grind =]
theorem relativeBoundedDegreePointImage_zero (K K' : Type u) [Field K] [Field K'] [Algebra K K']
    (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    relativeBoundedDegreePointImage K K' 0 X = ∅ := by
  ext x
  simp only [mem_relativeBoundedDegreePointImage_iff, Nat.le_zero, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨L, _, _, _, _, hfin, hle, -⟩
  exact (Module.finrank_pos (R := K') (M := L)).ne' hle

/-- Over the base field $K$ itself, `relativeBoundedDegreePointImage` reduces to
`boundedDegreePointImage`. -/
@[simp, grind =]
theorem relativeBoundedDegreePointImage_self (K : Type u) [Field K] (e : ℕ) (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    relativeBoundedDegreePointImage K K e X = boundedDegreePointImage K e X := by
  ext x
  simp only [mem_relativeBoundedDegreePointImage_iff, mem_boundedDegreePointImage_iff]
  constructor
  · rintro ⟨L, hFL, hAKL, hAK'L, hTow, hfin, hle, hx⟩
    have heq : hAKL = hAK'L := by
      refine Algebra.algebra_ext _ _ fun c ↦ ?_
      have hc := @IsScalarTower.algebraMap_apply K K L _ _ _
        (Algebra.id K) hAK'L hAKL hTow c
      exact hc.trans (congrArg (@algebraMap K L _ _ hAK'L) (RingHom.id_apply c))
    subst heq
    exact ⟨L, hFL, hAKL, hfin, hle, hx⟩
  · rintro ⟨L, hFL, hAKL, hfin, hle, hx⟩
    exact ⟨L, hFL, hAKL, hAKL, IsScalarTower.left K, hfin, hle, hx⟩

/-- Relative degree at most `1` over $K'$ recovers the image of $K'$-rational points. -/
@[simp, grind =]
theorem relativeBoundedDegreePointImage_one (K K' : Type u) [Field K] [Field K'] [Algebra K K']
    (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    relativeBoundedDegreePointImage K K' 1 X = rationalPointImage K K' X := by
  ext x
  simp only [mem_relativeBoundedDegreePointImage_iff]
  constructor
  · rintro ⟨L, _, _, _, _, hfin, hle, hx⟩
    have hpos : 0 < Module.finrank K' L := Module.finrank_pos
    have h1 : Module.finrank K' L = 1 := by omega
    have hbij : Function.Bijective (algebraMap K' L) :=
      (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap).mp h1
    let eL : K' ≃ₐ[K'] L := AlgEquiv.ofBijective (Algebra.ofId K' L) hbij
    let φK : L →ₐ[K] K' := {
      toRingHom := eL.symm.toRingHom
      commutes' := fun c ↦ by
        apply eL.injective
        change eL (eL.symm (algebraMap K L c)) = eL (algebraMap K K' c)
        rw [eL.apply_symm_apply, IsScalarTower.algebraMap_apply K K' L c]
        rfl
    }
    exact rationalPointImage_subset_of_algHom φK hx
  · intro hx
    exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      by simp, hx⟩

/-- Base-change compatibility of `boundedDegreePointImage`: for any Cartesian pullback square
`IsPullback p₁ (X' ↘ Spec (.of K')) (X ↘ Spec (.of K)) (Spec.map (algebraMap K K'))`, pushing
`boundedDegreePointImage K' e X'` forward along `p₁` recovers
`relativeBoundedDegreePointImage K K' e X`. -/
theorem image_boundedDegreePointImage_of_isPullback {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] {e : ℕ} {X X' : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over X' (Spec (.of K'))] {p₁ : X' ⟶ X}
    (hp : IsPullback p₁ (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K K')))) :
    p₁ '' boundedDegreePointImage K' e X' = relativeBoundedDegreePointImage K K' e X := by
  ext x
  simp only [Set.mem_image, mem_boundedDegreePointImage_iff,
    mem_relativeBoundedDegreePointImage_iff]
  constructor
  · rintro ⟨x', ⟨L, _, _, hfin, hle, hx'⟩, rfl⟩
    obtain ⟨y, rfl⟩ := mem_rationalPointImage_iff.mp hx'
    let _ : Algebra K L := RingHom.toAlgebra ((algebraMap K' L).comp (algebraMap K K'))
    have : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq' rfl
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hfin, hle, ?_⟩
    refine mem_rationalPointImage_iff.mpr ⟨Scheme.Hom.rationalPointBaseChangeEquiv hp L y, ?_⟩
    exact (congrArg (fun m : Spec (.of L) ⟶ X ↦ m (IsLocalRing.closedPoint L))
      (Scheme.Hom.rationalPointBaseChangeEquiv_apply_hom hp L y)).trans
      (Scheme.Hom.comp_apply y.hom p₁ _)
  · rintro ⟨L, _, _, _, _, hfin, hle, hx⟩
    obtain ⟨p, rfl⟩ := mem_rationalPointImage_iff.mp hx
    let y : (X' ↘ Spec (.of K')).RationalPoint L :=
      (Scheme.Hom.rationalPointBaseChangeEquiv hp L).symm p
    have hy : y.hom ≫ p₁ = p.hom := by
      rw [← Scheme.Hom.rationalPointBaseChangeEquiv_apply_hom hp L y, Equiv.apply_symm_apply]
    refine ⟨y.hom (IsLocalRing.closedPoint L),
      ⟨L, inferInstance, inferInstance, hfin, hle, mem_rationalPointImage_iff.mpr ⟨y, rfl⟩⟩, ?_⟩
    exact (Scheme.Hom.comp_apply y.hom p₁ _).symm.trans
      (congrArg (fun m : Spec (.of L) ⟶ X ↦ m (IsLocalRing.closedPoint L)) hy)

/-- A $K$-scheme $X$ has **potentially dense points of degree at most `e`** over $K$ if there
exists a finite field extension $K' / K$ such that `relativeBoundedDegreePointImage K K' e X` is
Zariski dense in $X$. -/
def Scheme.IsPotentiallyDenseAtMost (K : Type u) [Field K] (e : ℕ) (X : Scheme.{u})
    [X.Over (Spec (.of K))] : Prop :=
  ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K'),
    Module.Finite K K' ∧ Dense (relativeBoundedDegreePointImage K K' e X)

/-- Definitional unfolding of `Scheme.IsPotentiallyDenseAtMost`. -/
theorem Scheme.isPotentiallyDenseAtMost_def (K : Type u) [Field K] (e : ℕ) (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    X.IsPotentiallyDenseAtMost K e =
      (∃ (K' : Type u) (_ : Field K') (_ : Algebra K K'),
        Module.Finite K K' ∧ Dense (relativeBoundedDegreePointImage K K' e X)) := by
  rw [Scheme.IsPotentiallyDenseAtMost]

/-- Equivalence characterization of `Scheme.IsPotentiallyDenseAtMost`. -/
@[grind =]
theorem Scheme.isPotentiallyDenseAtMost_iff (K : Type u) [Field K] (e : ℕ) (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    X.IsPotentiallyDenseAtMost K e ↔
      ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K'),
        Module.Finite K K' ∧ Dense (relativeBoundedDegreePointImage K K' e X) := by
  rw [Scheme.isPotentiallyDenseAtMost_def]

/-- No nonempty $K$-scheme has potentially dense points of degree at most `0`. -/
@[simp]
theorem Scheme.not_isPotentiallyDenseAtMost_zero {K : Type u} [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [Nonempty X] :
    ¬ X.IsPotentiallyDenseAtMost K 0 := by
  rw [Scheme.isPotentiallyDenseAtMost_iff]
  rintro ⟨K', _, _, _, hd⟩
  rw [relativeBoundedDegreePointImage_zero] at hd
  exact Set.not_nonempty_empty hd.nonempty

/-- For a fixed finite extension $K' / K$ and pullback square `hp`, Zariski density of
`relativeBoundedDegreePointImage K K' e X` is equivalent to Zariski density of
`p₁ '' boundedDegreePointImage K' e X'`. -/
theorem Scheme.dense_image_boundedDegreePointImage_iff_of_isPullback {K K' : Type u}
    [Field K] [Field K'] [Algebra K K'] {e : ℕ} {X X' : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X' (Spec (.of K'))] {p₁ : X' ⟶ X}
    (hp : IsPullback p₁ (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K K')))) :
    Dense (p₁ '' boundedDegreePointImage K' e X') ↔
      Dense (relativeBoundedDegreePointImage K K' e X) := by
  rw [image_boundedDegreePointImage_of_isPullback hp]

/-- Pullback characterization of `Scheme.IsPotentiallyDenseAtMost`: `X` has potentially dense
points of degree at most `e` over `K` iff for some finite extension `K' / K` and pullback `X'` of
`X` to `Spec K'`, the image `p₁ '' boundedDegreePointImage K' e X'` is dense in `X`. -/
theorem Scheme.isPotentiallyDenseAtMost_iff_exists_isPullback (K : Type u) [Field K] (e : ℕ)
    (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    X.IsPotentiallyDenseAtMost K e ↔
      ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Module.Finite K K')
        (X' : Scheme.{u}) (_ : X'.Over (Spec (.of K'))) (p₁ : X' ⟶ X),
        IsPullback p₁ (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K K'))) ∧
        Dense (p₁ '' boundedDegreePointImage K' e X') := by
  rw [Scheme.isPotentiallyDenseAtMost_iff]
  constructor
  · rintro ⟨K', _, _, hfin, hd⟩
    let g : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
    let X' : Scheme.{u} := pullback (X ↘ Spec (.of K)) g
    let _ : X'.Over (Spec (.of K')) := ⟨pullback.snd (X ↘ Spec (.of K)) g⟩
    have hp : IsPullback (pullback.fst (X ↘ Spec (.of K)) g) (X' ↘ Spec (.of K'))
        (X ↘ Spec (.of K)) g := IsPullback.of_hasPullback (X ↘ Spec (.of K)) g
    exact ⟨K', inferInstance, inferInstance, hfin, X', inferInstance,
      pullback.fst (X ↘ Spec (.of K)) g, hp,
      (image_boundedDegreePointImage_of_isPullback hp).symm ▸ hd⟩
  · rintro ⟨K', _, _, hfin, X', _, p₁, hp, hd⟩
    exact ⟨K', inferInstance, inferInstance, hfin,
      (image_boundedDegreePointImage_of_isPullback hp) ▸ hd⟩

/-- **Viray--Vogt potential density degree set $\wp(X/K)$**: the set of positive integers `e ≥ 1`
such that `X` has potentially dense points of degree at most `e` over `K`. -/
def Scheme.potentialDensityDegreeSet (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : Set ℕ :=
  {e : ℕ | 1 ≤ e ∧ X.IsPotentiallyDenseAtMost K e}

/-- Definitional unfolding of `Scheme.potentialDensityDegreeSet`. -/
theorem Scheme.potentialDensityDegreeSet_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    X.potentialDensityDegreeSet K = {e : ℕ | 1 ≤ e ∧ X.IsPotentiallyDenseAtMost K e} := by
  rw [Scheme.potentialDensityDegreeSet]

/-- Membership characterization of `Scheme.potentialDensityDegreeSet`. -/
@[simp, grind =]
theorem Scheme.mem_potentialDensityDegreeSet_iff {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {e : ℕ} :
    e ∈ X.potentialDensityDegreeSet K ↔ 1 ≤ e ∧ X.IsPotentiallyDenseAtMost K e := by
  rw [Scheme.potentialDensityDegreeSet_def]; rfl

/-- The **minimum potential density degree** $\min\wp(X/K) = \inf\wp(X/K) \in \mathbb{N}$ (equal to
`0` when $\wp(X/K) = \emptyset$). -/
noncomputable def Scheme.minPotentialDensityDegree (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : ℕ :=
  sInf (X.potentialDensityDegreeSet K)

/-- Definitional unfolding of `Scheme.minPotentialDensityDegree`. -/
theorem Scheme.minPotentialDensityDegree_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    X.minPotentialDensityDegree K = sInf (X.potentialDensityDegreeSet K) := by
  rw [Scheme.minPotentialDensityDegree]

/-- Potential density of points of degree at most `1` is equivalent to potential density. -/
@[simp, grind =]
theorem Scheme.isPotentiallyDenseAtMost_one_iff {K : Type u} [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    X.IsPotentiallyDenseAtMost K 1 ↔ X.IsPotentiallyDense K := by
  rw [Scheme.isPotentiallyDenseAtMost_iff, Scheme.isPotentiallyDense_iff]
  simp only [relativeBoundedDegreePointImage_one]

/-- Membership of `1` in Viray--Vogt's potential density degree set `wp(X/K)` is equivalent to
`X.IsPotentiallyDense K`. -/
@[grind =]
theorem Scheme.one_mem_potentialDensityDegreeSet_iff {K : Type u} [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    1 ∈ X.potentialDensityDegreeSet K ↔ X.IsPotentiallyDense K := by
  simp [Scheme.mem_potentialDensityDegreeSet_iff]

/-- Unconditional characterization of `minPotentialDensityDegree = 1`: because every member of
`potentialDensityDegreeSet` satisfies `1 ≤ e`, the infimum equals `1` if and only if `X` is
potentially dense over `K`. -/
@[simp, grind =]
theorem Scheme.minPotentialDensityDegree_eq_one_iff {K : Type u} [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    X.minPotentialDensityDegree K = 1 ↔ X.IsPotentiallyDense K := by
  rw [Scheme.minPotentialDensityDegree_def, ← Scheme.one_mem_potentialDensityDegreeSet_iff]
  constructor
  · intro h
    have hne : (X.potentialDensityDegreeSet K).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty] at h
      omega
    exact h ▸ Nat.sInf_mem hne
  · intro h1
    exact le_antisymm (Nat.sInf_le h1)
      (le_csInf ⟨1, h1⟩ fun e he ↦ (Scheme.mem_potentialDensityDegreeSet_iff.mp he).1)

/-- If `2 ∈ X.potentialDensityDegreeSet K`, then `1 ≤ X.minPotentialDensityDegree K ≤ 2`. -/
theorem Scheme.minPotentialDensityDegree_le_two_of_two_mem {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (h2 : 2 ∈ X.potentialDensityDegreeSet K) :
    1 ≤ X.minPotentialDensityDegree K ∧ X.minPotentialDensityDegree K ≤ 2 := by
  rw [Scheme.minPotentialDensityDegree_def]
  exact ⟨le_csInf ⟨2, h2⟩ fun e he ↦ (Scheme.mem_potentialDensityDegreeSet_iff.mp he).1,
    Nat.sInf_le h2⟩

/-- **Irreducible quadratic dichotomy on base-change pullbacks**: on an irreducible $K$-scheme $X$,
if $p_1 : X' \to X$ is the pullback of $X$ to a finite field extension $K' / K$ and
`p₁ '' boundedDegreePointImage K' 2 X'` is Zariski dense in $X$, then either $X$ is potentially
dense over $K$ or the exact quadratic locus `p₁ '' degreePointSet K' 2 X'` is Zariski dense in
$X$. -/
theorem Scheme.isPotentiallyDense_or_dense_image_degreePointSet_two_of_isPullback
    {K K' : Type u} [Field K] [Field K'] [Algebra K K'] [Module.Finite K K']
    {X X' : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over X' (Spec (.of K'))]
    [IrreducibleSpace X] {p₁ : X' ⟶ X}
    (hp : IsPullback p₁ (X' ↘ Spec (.of K')) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    (hd : Dense (p₁ '' boundedDegreePointImage K' 2 X')) :
    X.IsPotentiallyDense K ∨ Dense (p₁ '' degreePointSet K' 2 X') := by
  have hunion : p₁ '' boundedDegreePointImage K' 2 X' =
      p₁ '' boundedDegreePointImage K' 1 X' ∪ p₁ '' degreePointSet K' 2 X' := by
    rw [boundedDegreePointImage_two_eq_union, Set.image_union, boundedDegreePointImage_one]
  have hcl : closure (p₁ '' boundedDegreePointImage K' 1 X') ∪
      closure (p₁ '' degreePointSet K' 2 X') = Set.univ := by
    rw [← closure_union, ← hunion, hd.closure_eq]
  have hirr := isPreirreducible_iff_isClosed_union_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ X).isPreirreducible
    (closure (p₁ '' boundedDegreePointImage K' 1 X'))
    (closure (p₁ '' degreePointSet K' 2 X'))
    isClosed_closure isClosed_closure (hcl ▸ Set.Subset.rfl)
  rcases hirr with h1 | h2
  · left
    have hd1 : Dense (p₁ '' boundedDegreePointImage K' 1 X') :=
      dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset h1)
    rw [image_boundedDegreePointImage_of_isPullback hp, relativeBoundedDegreePointImage_one] at hd1
    exact Scheme.isPotentiallyDense_of_dense_rationalPointImage (L := K') hd1
  · right
    exact dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset h2)

end PotentialDensityDegreeSet

/-! ### 3. Monotonicity, tower ascent, dominance, and open correspondence pushforward -/

section TransferAndCorrespondence

/-- Monotonicity of `Scheme.IsPotentiallyDenseAtMost` in the degree bound. -/
theorem Scheme.IsPotentiallyDenseAtMost.mono {K : Type u} [Field K] {e₁ e₂ : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (h : X.IsPotentiallyDenseAtMost K e₁)
    (hle : e₁ ≤ e₂) :
    X.IsPotentiallyDenseAtMost K e₂ := by
  obtain ⟨K', _, _, hfin, hd⟩ := (Scheme.isPotentiallyDenseAtMost_iff K e₁ X).mp h
  refine (Scheme.isPotentiallyDenseAtMost_iff K e₂ X).mpr
    ⟨K', inferInstance, inferInstance, hfin, hd.mono ?_⟩
  rintro x hx
  obtain ⟨L, _, _, _, _, hfinL, hdeg, hxL⟩ := mem_relativeBoundedDegreePointImage_iff.mp hx
  exact mem_relativeBoundedDegreePointImage_iff.mpr
    ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hfinL, hdeg.trans hle, hxL⟩

/-- Upward closure of Viray--Vogt's potential density degree set $\wp(X/K)$. -/
theorem Scheme.mem_potentialDensityDegreeSet_of_le {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {e₁ e₂ : ℕ} (he₁ : e₁ ∈ X.potentialDensityDegreeSet K)
    (hle : e₁ ≤ e₂) :
    e₂ ∈ X.potentialDensityDegreeSet K := by
  obtain ⟨h1, hd⟩ := Scheme.mem_potentialDensityDegreeSet_iff.mp he₁
  exact Scheme.mem_potentialDensityDegreeSet_iff.mpr ⟨h1.trans hle, hd.mono hle⟩

/-- **Finite scalar-extension tower ascent**: if $K \to K_1 \to K'$ is a scalar tower of finite
field extensions and `relativeBoundedDegreePointImage K K' e X` (or points over towers
$K \to K_1 \to K' \to L$ of degree $[L : K'] \le e$) is dense in $X$, then $X$ has potentially
dense points of degree at most $e$ over $K$. -/
theorem Scheme.isPotentiallyDenseAtMost_of_finite_tower {K K₁ K' : Type u} [Field K] [Field K₁]
    [Field K'] [Algebra K K₁] [Algebra K K'] [Algebra K₁ K'] [IsScalarTower K K₁ K']
    [Module.Finite K K₁] [Module.Finite K₁ K'] {e : ℕ} {X : Scheme.{u}}
    [X.Over (Spec (.of K))]
    (hd : Dense {x : X | ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L)
      (_ : Algebra K' L) (_ : IsScalarTower K K₁ L) (_ : IsScalarTower K₁ K' L),
      Module.Finite K' L ∧ Module.finrank K' L ≤ e ∧ x ∈ rationalPointImage K L X}) :
    X.IsPotentiallyDenseAtMost K e := by
  have hfinK' : Module.Finite K K' := Module.Finite.trans K₁ K'
  refine (Scheme.isPotentiallyDenseAtMost_iff K e X).mpr ⟨K', inferInstance, inferInstance,
    hfinK', hd.mono ?_⟩
  rintro x ⟨L, _, _, _, _, _, _, hfinL, hle, hx⟩
  have hTow : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K K₁ K' c, ← IsScalarTower.algebraMap_apply K₁ K' L,
      ← IsScalarTower.algebraMap_apply K K₁ L]
  exact mem_relativeBoundedDegreePointImage_iff.mpr
    ⟨L, inferInstance, inferInstance, inferInstance, hTow, hfinL, hle, hx⟩

/-- Pushforward of `Scheme.IsPotentiallyDenseAtMost` along a dominant $K$-morphism `f : Y ⟶ X`. -/
theorem Scheme.isPotentiallyDenseAtMost_of_dominant {K : Type u} [Field K] {e : ℕ}
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (f : Y ⟶ X) (hf : f ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K))
    (hdom : Dense (Set.range f)) (hY : Y.IsPotentiallyDenseAtMost K e) :
    X.IsPotentiallyDenseAtMost K e := by
  obtain ⟨K', _, _, hfin, hd⟩ := (Scheme.isPotentiallyDenseAtMost_iff K e Y).mp hY
  refine (Scheme.isPotentiallyDenseAtMost_iff K e X).mpr
    ⟨K', inferInstance, inferInstance, hfin, (DenseRange.dense_image hdom f.continuous hd).mono ?_⟩
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨L, _, _, _, _, hfinL, hle, hyL⟩ := mem_relativeBoundedDegreePointImage_iff.mp hy
  exact mem_relativeBoundedDegreePointImage_iff.mpr
    ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hfinL, hle,
      image_rationalPointImage_subset f hf ⟨y, hyL, rfl⟩⟩

/-- Pushforward of `Scheme.IsPotentiallyDenseAtMost` along a dominant $K$-morphism `f : U ⟶ X`
defined on an open subscheme `U` of `Y`. -/
theorem Scheme.isPotentiallyDenseAtMost_of_dominant_opens {K : Type u} [Field K] {e : ℕ}
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (U : Y.Opens) (f : (U : Scheme) ⟶ X)
    (hf : f ≫ (X ↘ Spec (.of K)) = U.ι ≫ (Y ↘ Spec (.of K)))
    (hdom : Dense (Set.range f)) (hY : Y.IsPotentiallyDenseAtMost K e) :
    X.IsPotentiallyDenseAtMost K e := by
  obtain ⟨K', _, _, hfin, hd⟩ := (Scheme.isPotentiallyDenseAtMost_iff K e Y).mp hY
  have hpre : Dense (U.ι ⁻¹' relativeBoundedDegreePointImage K K' e Y) :=
    hd.preimage U.ι.isOpenEmbedding.isOpenMap
  refine (Scheme.isPotentiallyDenseAtMost_iff K e X).mpr
    ⟨K', inferInstance, inferInstance, hfin,
      (DenseRange.dense_image hdom f.continuous hpre).mono ?_⟩
  rintro x ⟨u, hu, rfl⟩
  obtain ⟨L, _, _, _, _, hfinL, hle, hyL⟩ := mem_relativeBoundedDegreePointImage_iff.mp hu
  obtain ⟨p, hp⟩ := mem_rationalPointImage_iff.mp hyL
  have hmem : p.hom (IsLocalRing.closedPoint L) ∈ Set.range U.ι := ⟨u, hp.symm⟩
  obtain ⟨q, hq⟩ := (Scheme.Hom.exists_lift_of_isPreimmersion U.ι p.hom).mpr hmem
  have hqu : q (IsLocalRing.closedPoint L) = u := by
    apply U.ι.isOpenEmbedding.injective
    exact (Scheme.Hom.comp_apply q U.ι _).symm.trans
      ((congrArg (fun m : Spec (.of L) ⟶ Y ↦ m (IsLocalRing.closedPoint L)) hq).trans hp)
  let pX : (X ↘ Spec (.of K)).RationalPoint L :=
    .mk (q ≫ f) (by rw [Category.assoc, hf, ← Category.assoc, hq, p.comp_eq])
  exact mem_relativeBoundedDegreePointImage_iff.mpr
    ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hfinL, hle,
      mem_rationalPointImage_iff.mpr ⟨pX, (Scheme.Hom.comp_apply q f _).trans (congrArg f hqu)⟩⟩

private lemma exists_composite_field_lift {K K' F E L₀ : Type u} [Field K] [Field K'] [Field F]
    [Field E] [Field L₀] [Algebra K K'] [Algebra K F] [Algebra K E] [Algebra K L₀]
    [Algebra K' L₀] [IsScalarTower K K' L₀] [Algebra F E] [IsScalarTower K F E]
    [Algebra F L₀] [IsScalarTower K F L₀]
    {e₀ d : ℕ} (hfin₀ : Module.Finite K' L₀) (hle₀ : Module.finrank K' L₀ ≤ e₀)
    (hfinE : Module.Finite F E) (hleE : Module.finrank F E ≤ d) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra K' L) (_ : IsScalarTower K K' L),
      Module.Finite K' L ∧ Module.finrank K' L ≤ e₀ * d ∧ Nonempty (E →ₐ[K] L) := by
  let A : Type u := L₀ ⊗[F] E
  have hnt : Nontrivial A :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain F L₀ E
      (algebraMap F L₀).injective (algebraMap F E).injective
  have hfinA : Module.Finite L₀ A := Module.Finite.base_change F L₀ E
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let L : Type u := A ⧸ m
  let _ : Field L := Ideal.Quotient.field m
  have : IsScalarTower K L₀ A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K' L₀ A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfinL₀ : Module.Finite L₀ L := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ L₀ m).toLinearMap Ideal.Quotient.mk_surjective
  have hleL₀ : Module.finrank L₀ L ≤ d := by
    have hq : Module.finrank L₀ L ≤ Module.finrank L₀ A :=
      LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.mkₐ L₀ m).toLinearMap)
        Ideal.Quotient.mk_surjective
    have ht : Module.finrank L₀ A = Module.finrank F E := Module.finrank_baseChange
    exact hq.trans (ht.trans_le hleE)
  have hfinK' : Module.Finite K' L := Module.Finite.trans L₀ L
  have hleK' : Module.finrank K' L ≤ e₀ * d := by
    rw [← Module.finrank_mul_finrank K' L₀ L]
    exact Nat.mul_le_mul hle₀ hleL₀
  let ψE : E →ₐ[F] L := (Ideal.Quotient.mkₐ F m).comp Algebra.TensorProduct.includeRight
  let ψK : E →ₐ[K] L := {
    toRingHom := ψE.toRingHom
    commutes' := fun c ↦ by
      change (Ideal.Quotient.mk m) (1 ⊗ₜ[F] algebraMap K E c) =
        (Ideal.Quotient.mk m) (algebraMap K L₀ c ⊗ₜ[F] 1)
      rw [IsScalarTower.algebraMap_apply K F E c, IsScalarTower.algebraMap_apply K F L₀ c,
        ← Algebra.TensorProduct.algebraMap_apply' (R := F) (A := L₀) (B := E),
        Algebra.TensorProduct.algebraMap_apply (R := F) (S := F) (A := L₀) (B := E)]
  }
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hfinK', hleK', ⟨ψK⟩⟩

/-- **Open correspondence pushforward (general point-lift form)**: given $K$-schemes $P, Z, X$ and
 morphisms `π : Z ⟶ P` (open) and `ev : Z ⟶ X` (dominant $K$-morphism) such that for every finite
extension $K' / K$, points of $Z$ lying over `relativeBoundedDegreePointImage K K' e₀ P` lift to
`relativeBoundedDegreePointImage K K' (e₀ * d) Z`, bounded-degree potential density at most `e₀`
on `P` pushes forward to `e₀ * d` on `X`. -/
theorem Scheme.isPotentiallyDenseAtMost_of_open_correspondence_lift {K : Type u} [Field K]
    {P Z X : Scheme.{u}} [Scheme.Over P (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over X (Spec (.of K))] (π : Z ⟶ P) (ev : Z ⟶ X)
    (hev : ev ≫ (X ↘ Spec (.of K)) = Z ↘ Spec (.of K))
    (hopen : IsOpenMap π) (hdom : Dense (Set.range ev)) {e₀ d : ℕ}
    (hlift : ∀ (K' : Type u) [Field K'] [Algebra K K'] [Module.Finite K K'],
      π ⁻¹' relativeBoundedDegreePointImage K K' e₀ P ⊆
        relativeBoundedDegreePointImage K K' (e₀ * d) Z)
    (hP : P.IsPotentiallyDenseAtMost K e₀) :
    X.IsPotentiallyDenseAtMost K (e₀ * d) := by
  obtain ⟨K', _, _, hfin, hdP⟩ := (Scheme.isPotentiallyDenseAtMost_iff K e₀ P).mp hP
  have hdZ : Dense (relativeBoundedDegreePointImage K K' (e₀ * d) Z) :=
    (hdP.preimage hopen).mono (hlift K')
  exact Scheme.isPotentiallyDenseAtMost_of_dominant ev hev hdom
    ((Scheme.isPotentiallyDenseAtMost_iff K (e₀ * d) Z).mpr
      ⟨K', inferInstance, inferInstance, hfin, hdZ⟩)

/-- **Open correspondence pushforward (automatic residue-degree form)**: given $K$-schemes
$P, Z, X$ and $K$-morphisms `π : Z ⟶ P` and `ev : Z ⟶ X` with `IsOpenMap π` and
`Dense (Set.range ev)` such that every fiber point `z : Z` has finite residue-field extension over
`P.residueField (π z)` of residue degree at most `d`, potential density at most `e₀` on `P` implies
potential density at most `e₀ * d` on `X`. -/
theorem Scheme.isPotentiallyDenseAtMost_of_open_correspondence {K : Type u} [Field K]
    {P Z X : Scheme.{u}} [Scheme.Over P (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over X (Spec (.of K))] (π : Z ⟶ P)
    (hπ : π ≫ (P ↘ Spec (.of K)) = Z ↘ Spec (.of K))
    (ev : Z ⟶ X) (hev : ev ≫ (X ↘ Spec (.of K)) = Z ↘ Spec (.of K))
    (hopen : IsOpenMap π) (hdom : Dense (Set.range ev)) {e₀ d : ℕ}
    (hdeg : ∀ z : Z, (π.residueFieldMap z).hom.Finite ∧ π.residueDegree z ≤ d)
    (hP : P.IsPotentiallyDenseAtMost K e₀) :
    X.IsPotentiallyDenseAtMost K (e₀ * d) := by
  refine Scheme.isPotentiallyDenseAtMost_of_open_correspondence_lift π ev hev hopen hdom
    (fun K' _ _ _ z hz ↦ ?_) hP
  obtain ⟨L₀, _, _, _, _, hfin₀, hle₀, hzP⟩ := mem_relativeBoundedDegreePointImage_iff.mp hz
  obtain ⟨p, hp⟩ := mem_rationalPointImage_iff.mp hzP
  have : π.IsOver (Spec (.of K)) := ⟨hπ⟩
  let _ : Algebra (P.residueField (π z)) (Z.residueField z) :=
    (π.residueFieldMap z).hom.toAlgebra
  have hTowKZ : IsScalarTower K (P.residueField (π z)) (Z.residueField z) :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      (π.residueFieldMap_algebraMap K z c).symm
  have hp_alg : ∀ y : P, p.hom (IsLocalRing.closedPoint L₀) = y →
      Nonempty (P.residueField y →ₐ[K] L₀) := by
    rintro _ rfl
    exact ⟨p.residueFieldAlgHom⟩
  obtain ⟨φP⟩ := hp_alg (π z) hp
  let _ : Algebra (P.residueField (π z)) L₀ := φP.toRingHom.toAlgebra
  have hTowKL₀ : IsScalarTower K (P.residueField (π z)) L₀ :=
    IsScalarTower.of_algebraMap_eq' (AlgHom.comp_algebraMap φP).symm
  obtain ⟨hfinZ, hleZ⟩ := hdeg z
  have hfinZ' : Module.Finite (P.residueField (π z)) (Z.residueField z) := hfinZ
  have hleZ' : Module.finrank (P.residueField (π z)) (Z.residueField z) ≤ d := hleZ
  obtain ⟨L, _, _, _, _, hfinL, hleL, ⟨ψK⟩⟩ :=
    exists_composite_field_lift (K := K) (K' := K') (F := P.residueField (π z))
      (E := Z.residueField z) (L₀ := L₀) hfin₀ hle₀ hfinZ' hleZ'
  let q : (Z ↘ Spec (.of K)).RationalPoint L :=
    Scheme.rationalPointEquivSigmaAlgHom.symm ⟨z, ψK⟩
  have hqz : q.hom (IsLocalRing.closedPoint L) = z :=
    congrArg Sigma.fst (Scheme.rationalPointEquivSigmaAlgHom.apply_symm_apply ⟨z, ψK⟩)
  exact mem_relativeBoundedDegreePointImage_iff.mpr
    ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hfinL, hleL,
      mem_rationalPointImage_iff.mpr ⟨q, hqz⟩⟩

/-- **Double-cover correspondence specialization (`e₀ = 1`, `d = 2`)**: if `P` is potentially
dense over `K`, `π : Z ⟶ P` is an open $K$-morphism with finite fiber residue-field extensions of
residue degree at most `2`, and `ev : Z ⟶ X` is a dominant $K$-morphism, then
`X.IsPotentiallyDenseAtMost K 2`. -/
theorem Scheme.isPotentiallyDenseAtMost_two_of_open_correspondence {K : Type u} [Field K]
    {P Z X : Scheme.{u}} [Scheme.Over P (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over X (Spec (.of K))] (π : Z ⟶ P)
    (hπ : π ≫ (P ↘ Spec (.of K)) = Z ↘ Spec (.of K))
    (ev : Z ⟶ X) (hev : ev ≫ (X ↘ Spec (.of K)) = Z ↘ Spec (.of K))
    (hopen : IsOpenMap π) (hdom : Dense (Set.range ev))
    (hdeg : ∀ z : Z, (π.residueFieldMap z).hom.Finite ∧ π.residueDegree z ≤ 2)
    (hP : P.IsPotentiallyDense K) :
    X.IsPotentiallyDenseAtMost K 2 := by
  have h1 : P.IsPotentiallyDenseAtMost K 1 := (Scheme.isPotentiallyDenseAtMost_one_iff P).mpr hP
  simpa using Scheme.isPotentiallyDenseAtMost_of_open_correspondence π hπ ev hev hopen hdom hdeg h1

/-- Under the hypotheses of `isPotentiallyDenseAtMost_two_of_open_correspondence`, one has
`2 ∈ X.potentialDensityDegreeSet K`. -/
theorem Scheme.two_mem_potentialDensityDegreeSet_of_open_correspondence {K : Type u} [Field K]
    {P Z X : Scheme.{u}} [Scheme.Over P (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over X (Spec (.of K))] (π : Z ⟶ P)
    (hπ : π ≫ (P ↘ Spec (.of K)) = Z ↘ Spec (.of K))
    (ev : Z ⟶ X) (hev : ev ≫ (X ↘ Spec (.of K)) = Z ↘ Spec (.of K))
    (hopen : IsOpenMap π) (hdom : Dense (Set.range ev))
    (hdeg : ∀ z : Z, (π.residueFieldMap z).hom.Finite ∧ π.residueDegree z ≤ 2)
    (hP : P.IsPotentiallyDense K) :
    2 ∈ X.potentialDensityDegreeSet K :=
  Scheme.mem_potentialDensityDegreeSet_iff.mpr ⟨by norm_num,
    Scheme.isPotentiallyDenseAtMost_two_of_open_correspondence π hπ ev hev hopen hdom hdeg hP⟩

/-- Under the hypotheses of `isPotentiallyDenseAtMost_two_of_open_correspondence`, one has
`1 ≤ X.minPotentialDensityDegree K` and `X.minPotentialDensityDegree K ≤ 2`. -/
theorem Scheme.minPotentialDensityDegree_le_two_of_open_correspondence {K : Type u} [Field K]
    {P Z X : Scheme.{u}} [Scheme.Over P (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over X (Spec (.of K))] (π : Z ⟶ P)
    (hπ : π ≫ (P ↘ Spec (.of K)) = Z ↘ Spec (.of K))
    (ev : Z ⟶ X) (hev : ev ≫ (X ↘ Spec (.of K)) = Z ↘ Spec (.of K))
    (hopen : IsOpenMap π) (hdom : Dense (Set.range ev))
    (hdeg : ∀ z : Z, (π.residueFieldMap z).hom.Finite ∧ π.residueDegree z ≤ 2)
    (hP : P.IsPotentiallyDense K) :
    1 ≤ X.minPotentialDensityDegree K ∧ X.minPotentialDensityDegree K ≤ 2 :=
  Scheme.minPotentialDensityDegree_le_two_of_two_mem
    (Scheme.two_mem_potentialDensityDegreeSet_of_open_correspondence π hπ ev hev hopen hdom hdeg hP)

end TransferAndCorrespondence

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- Over every infinite field $K$, the projective line $\mathbb{P}^1_K$ satisfies
`1 ∈ (projectiveLine K).potentialDensityDegreeSet K`. -/
theorem one_mem_potentialDensityDegreeSet_projectiveLine (K : Type u) [Field K] [Infinite K] :
    1 ∈ (projectiveLine K).potentialDensityDegreeSet K :=
  (Scheme.one_mem_potentialDensityDegreeSet_iff (projectiveLine K)).mpr
    (isPotentiallyDense_projectiveLine K)

/-- Over every infinite field $K$, the projective line $\mathbb{P}^1_K$ has minimum potential
density degree equal to `1`. -/
theorem minPotentialDensityDegree_projectiveLine (K : Type u) [Field K] [Infinite K] :
    (projectiveLine K).minPotentialDensityDegree K = 1 :=
  (Scheme.minPotentialDensityDegree_eq_one_iff (projectiveLine K)).mpr
    (isPotentiallyDense_projectiveLine K)

/-- Over $\mathbb{Q}$, the affine scheme $\mathrm{Spec}(\mathbb{Q}[X]/(X^2 + 1))$ does **not** have
Zariski-dense points of degree at most `1` over $\mathbb{Q}$. -/
theorem not_dense_boundedDegreePointImage_one_spec_adjoinRoot_sq_add_one :
    ¬ Dense (boundedDegreePointImage ℚ 1
      (Spec (.of (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ))))) := by
  rw [boundedDegreePointImage_one]
  exact not_dense_rationalPointSet_spec_adjoinRoot_sq_add_one

/-- Over $\mathbb{Q}$, the exact degree-`2` point locus `degreePointSet ℚ 2` of
$\mathrm{Spec}(\mathbb{Q}[X]/(X^2 + 1))$ is already Zariski dense over $\mathbb{Q}$ without base
extension. -/
theorem dense_degreePointSet_two_spec_adjoinRoot_sq_add_one :
    Dense (degreePointSet ℚ 2
      (Spec (.of (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ))))) := by
  let L := AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)
  have hne0 : (Polynomial.X ^ 2 + 1 : Polynomial ℚ) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0; norm_num at h1
  have hdegP : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
    compute_degree!
  have hfinL : Module.Finite ℚ L := Module.Finite.of_basis (AdjoinRoot.powerBasis hne0).basis
  have hfrL : Module.finrank ℚ L = 2 := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hne0), AdjoinRoot.powerBasis_dim hne0, hdegP]
  refine dense_univ.mono fun x _ ↦ ?_
  rw [mem_degreePointSet_iff]
  let p : (Spec (.of L) ↘ Spec (.of ℚ)).RationalPoint L :=
    .mk (𝟙 (Spec (.of L))) (by
      rw [Category.id_comp]; change (Spec (.of L) ↘ Spec (.of ℚ)) = _; rw [specOverSpec_over])
  let x₀ : Spec (.of L) := p.hom (IsLocalRing.closedPoint L)
  have hx : x₀ = x := Subsingleton.elim _ _
  subst hx
  have hdvd : (Spec (.of L) ↘ Spec (.of ℚ)).residueDegree x₀ ∣ 2 := by
    simpa [hfrL] using p.residueDegree_dvd_finrank
  have hne1 : (Spec (.of L) ↘ Spec (.of ℚ)).residueDegree x₀ ≠ 1 := by
    intro h1
    have hfinx : Module.Finite ℚ ((Spec (.of L)).residueField x₀) := by
      rw [Scheme.residueDegree_over_eq_finrank] at h1
      exact Module.finite_of_finrank_eq_succ h1
    have hmem1 : x₀ ∈ degreePointSet ℚ 1 (Spec (.of L)) :=
      mem_degreePointSet_iff.mpr ⟨hfinx, h1⟩
    rw [degreePointSet_one] at hmem1
    have hd1 : Dense (PaperLib.AlgebraicGeometry.rationalPointSet ℚ (Spec (.of L))) :=
      dense_univ.mono fun y _ ↦ (Subsingleton.elim y x₀) ▸ hmem1
    exact not_dense_rationalPointSet_spec_adjoinRoot_sq_add_one hd1
  have hpos : 0 < (Spec (.of L) ↘ Spec (.of ℚ)).residueDegree x₀ :=
    Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle2 : (Spec (.of L) ↘ Spec (.of ℚ)).residueDegree x₀ ≤ 2 :=
    Nat.le_of_dvd (by norm_num) hdvd
  have heq2 : (Spec (.of L) ↘ Spec (.of ℚ)).residueDegree x₀ = 2 := by omega
  have hfinx : Module.Finite ℚ ((Spec (.of L)).residueField x₀) := by
    rw [Scheme.residueDegree_over_eq_finrank] at heq2
    exact Module.finite_of_finrank_pos (by omega)
  exact ⟨hfinx, heq2⟩

/-- Over $\mathbb{Q}$, `boundedDegreePointImage ℚ 2` on $\mathrm{Spec}(\mathbb{Q}[X]/(X^2 + 1))$ is
already Zariski dense over $\mathbb{Q}$, strictly separating degree `1` from degree `2`. -/
theorem dense_boundedDegreePointImage_two_spec_adjoinRoot_sq_add_one :
    Dense (boundedDegreePointImage ℚ 2
      (Spec (.of (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ))))) := by
  rw [boundedDegreePointImage_two_eq_union]
  exact dense_degreePointSet_two_spec_adjoinRoot_sq_add_one.mono Set.subset_union_right

/-- Over every field $K$, Viray--Vogt's potential density degree set of $\mathrm{Spec}(K(X))$ is
empty. -/
@[simp, grind =]
theorem potentialDensityDegreeSet_spec_ratFunc (K : Type u) [Field K] :
    (Spec (.of (RatFunc K))).potentialDensityDegreeSet K = ∅ := by
  ext e
  simp only [Scheme.mem_potentialDensityDegreeSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hd
  obtain ⟨K', _, _, hfinK', hd'⟩ := (Scheme.isPotentiallyDenseAtMost_iff K e _).mp hd
  have hne : Nonempty (Spec (.of (RatFunc K))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  obtain ⟨x, hx⟩ := hd'.nonempty
  obtain ⟨L, _, _, _, _, hfinL, -, hxL⟩ := mem_relativeBoundedDegreePointImage_iff.mp hx
  have hfinKL : Module.Finite K L := Module.Finite.trans K' L
  have hdL : Dense (rationalPointImage K L (Spec (.of (RatFunc K)))) :=
    dense_univ.mono fun y _ ↦ (Subsingleton.elim y x) ▸ hxL
  exact not_isPotentiallyDense_spec_ratFunc K
    (Scheme.isPotentiallyDense_of_dense_rationalPointImage (L := L) hdL)

/-- Over every field $K$, the minimum potential density degree of $\mathrm{Spec}(K(X))$ is `0`. -/
@[simp, grind =]
theorem minPotentialDensityDegree_spec_ratFunc (K : Type u) [Field K] :
    (Spec (.of (RatFunc K))).minPotentialDensityDegree K = 0 := by
  rw [Scheme.minPotentialDensityDegree_def, potentialDensityDegreeSet_spec_ratFunc, Nat.sInf_empty]

end Witnesses

end AlgebraicGeometry
