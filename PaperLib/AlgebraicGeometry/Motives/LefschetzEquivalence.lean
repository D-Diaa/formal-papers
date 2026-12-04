module

public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.PointCount
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

import PaperLib.AlgebraicGeometry.AffineSpace.Relative.Charts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-!
# Projective Cellular Scissor Decompositions and Lefschetz Equivalence

This module formalizes open-closed scheme scissor decompositions, projective Lefschetz sums,
cellular hyperplane excision and Grothendieck classes of standard projective spaces over fields,
and the ring-theoretic and motivic calculus of Lefschetz ($\mathbb{L}$-) equivalence:

- **Scissor decompositions, projective sums, and $L$-equivalence**: `IsScissorDecomposition`,
  `projectiveLefschetzSum` ($P_n(L) = \sum_{k = 0}^n L^k$), `IsLefschetzEquivAt`,
  `IsLefschetzEquiv`, and `IsMotivicLefschetzEquiv`.
- **Projective hyperplane excision and cellular class formulas**: `FiniteTypeOver.projectiveSpace`,
  `projectiveHyperplaneImmersion`, `projectiveLastChart`, `projectiveLastChartImmersion`,
  `projectiveLastChartIsoAffineSpace`
  ($D_+(X_{n + 1}) \cong \mathbb{A}^{n + 1}_{\mathrm{Spec}\,K}$),
  `grothendieckClass_affineSpace`, `grothendieckClass_projectiveSpace`, and finite-field point
  counts (`pointCountRingHom_projectiveSpace`, `injective_grothendieckClass_projectiveSpace`).
- **Congruence, localization kernel, zero-divisors, blowups, and cancellation**:
  `lefschetzRingCon`, `isLefschetzEquiv_iff_algebraMap_eq`,
  `isMotivicLefschetzEquiv_iff_algebraMap_eq`, `mem_nonZeroDivisors_iff_isLefschetzEquiv_iff_eq`,
  `exists_ne_and_isLefschetzEquiv_iff_exists_ne_zero_and_mul_eq_zero`, `sub_one_mul_blowup_sub`,
  `blowup_codim_two_projectivePlane`, `grothendieckClass_pullbackObj_projectiveLine`,
  `isLefschetzEquiv_of_quadricFibration`, and `isLefschetzEquivAt_of_quadricFibration_eq`.

## Main declarations

- `AlgebraicGeometry.IsScissorDecomposition`, `AlgebraicGeometry.projectiveLefschetzSum`,
  `AlgebraicGeometry.IsLefschetzEquivAt`, `AlgebraicGeometry.IsLefschetzEquiv`,
  `AlgebraicGeometry.IsMotivicLefschetzEquiv`
- `AlgebraicGeometry.FiniteTypeOver.projectiveSpace`,
  `AlgebraicGeometry.projectiveHyperplaneImmersion`, `AlgebraicGeometry.projectiveLastChart`,
  `AlgebraicGeometry.projectiveLastChartImmersion`,
  `AlgebraicGeometry.projectiveLastChartIsoAffineSpace`,
  `AlgebraicGeometry.isScissorDecomposition_projectiveHyperplane_lastChart`
- `AlgebraicGeometry.grothendieckClass_affineSpace`,
  `AlgebraicGeometry.grothendieckClass_projectiveSpace`,
  `AlgebraicGeometry.pointCountRingHom_projectiveSpace`,
  `AlgebraicGeometry.injective_grothendieckClass_projectiveSpace`
- `AlgebraicGeometry.lefschetzRingCon`, `AlgebraicGeometry.isLefschetzEquiv_iff_algebraMap_eq`,
  `AlgebraicGeometry.isMotivicLefschetzEquiv_iff_algebraMap_eq`,
  `AlgebraicGeometry.mem_nonZeroDivisors_iff_isLefschetzEquiv_iff_eq`,
  `AlgebraicGeometry.exists_ne_and_isLefschetzEquiv_iff_exists_ne_zero_and_mul_eq_zero`,
  `AlgebraicGeometry.sub_one_mul_blowup_sub`,
  `AlgebraicGeometry.grothendieckClass_pullbackObj_projectiveLine`,
  `AlgebraicGeometry.isLefschetzEquiv_of_quadricFibration`,
  `AlgebraicGeometry.isLefschetzEquivAt_of_quadricFibration_eq`
-/

public section

open CategoryTheory Limits MvPolynomial HomogeneousLocalization PaperLib.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### Open-Closed Scissor Decompositions, Projective Sums, and $L$-Equivalence -/

section ScissorDecomposition

/-- Two scheme morphisms $i : Z \longrightarrow X$ and $j : U \longrightarrow X$ form an
open-closed scissor decomposition of $X$ if $i$ is a closed immersion, $j$ is an open immersion,
and their set-theoretic images partition $X$. -/
@[expose]
def IsScissorDecomposition {Z U X : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X) : Prop :=
  IsClosedImmersion i ∧ IsOpenImmersion j ∧
    Disjoint (Set.range i) (Set.range j) ∧ Set.range i ∪ Set.range j = Set.univ

/-- Explicit propositional unfolding of `IsScissorDecomposition`. -/
lemma isScissorDecomposition_def {Z U X : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X) :
    IsScissorDecomposition i j =
      (IsClosedImmersion i ∧ IsOpenImmersion j ∧
        Disjoint (Set.range i) (Set.range j) ∧ Set.range i ∪ Set.range j = Set.univ) := rfl

/-- Equivalence characterization of `IsScissorDecomposition`. -/
@[grind =]
lemma isScissorDecomposition_iff {Z U X : Scheme.{u}} {i : Z ⟶ X} {j : U ⟶ X} :
    IsScissorDecomposition i j ↔
      IsClosedImmersion i ∧ IsOpenImmersion j ∧
        Disjoint (Set.range i) (Set.range j) ∧ Set.range i ∪ Set.range j = Set.univ := Iff.rfl

/-- The first morphism of an open-closed scissor decomposition is a closed immersion. -/
theorem IsScissorDecomposition.isClosedImmersion {Z U X : Scheme.{u}} {i : Z ⟶ X} {j : U ⟶ X}
    (h : IsScissorDecomposition i j) : IsClosedImmersion i := h.1

/-- The second morphism of an open-closed scissor decomposition is an open immersion. -/
theorem IsScissorDecomposition.isOpenImmersion {Z U X : Scheme.{u}} {i : Z ⟶ X} {j : U ⟶ X}
    (h : IsScissorDecomposition i j) : IsOpenImmersion j := h.2.1

/-- The images of the closed and open immersions in an open-closed scissor decomposition are
disjoint. -/
theorem IsScissorDecomposition.disjoint_range {Z U X : Scheme.{u}} {i : Z ⟶ X} {j : U ⟶ X}
    (h : IsScissorDecomposition i j) : Disjoint (Set.range i) (Set.range j) := h.2.2.1

/-- The images of the closed and open immersions in an open-closed scissor decomposition cover the
ambient scheme. -/
theorem IsScissorDecomposition.range_union_eq_univ {Z U X : Scheme.{u}} {i : Z ⟶ X} {j : U ⟶ X}
    (h : IsScissorDecomposition i j) : Set.range i ∪ Set.range j = Set.univ := h.2.2.2

/-- A motivic invariant is additive across any `FiniteTypeOver S` morphisms whose underlying scheme
morphisms form an open-closed scissor decomposition. -/
theorem IsMotivicInvariant.map_eq_add_of_isScissorDecomposition {S : Scheme.{u}} {R : Type*}
    [CommRing R] {μ : FiniteTypeOver S → R} (hμ : IsMotivicInvariant μ)
    {X Z U : FiniteTypeOver S} (i : Z ⟶ X) (j : U ⟶ X)
    (hscis : IsScissorDecomposition i.left j.left) :
    μ X = μ Z + μ U :=
  hμ.map_eq_add_of_scissor i j hscis.1 hscis.2.1 hscis.2.2.1 hscis.2.2.2

/-- Bridge from `IsScissorDecomposition` to Grothendieck-ring scissor additivity: if $i : Z \to X$
and $j : U \to X$ in `FiniteTypeOver S` form an open-closed scissor decomposition, then
$[X] = [Z] + [U]$ in `GrothendieckRing S`. -/
theorem grothendieckClass_eq_add_of_isScissorDecomposition {S : Scheme.{u}}
    {X Z U : FiniteTypeOver S} (i : Z ⟶ X) (j : U ⟶ X)
    (hscis : IsScissorDecomposition i.left j.left) :
    grothendieckClass X = grothendieckClass Z + grothendieckClass U :=
  grothendieckClass_eq_add_of_scissor i j hscis.1 hscis.2.1 hscis.2.2.1 hscis.2.2.2

/-- On any nonempty scheme $X$, the pair $(\mathrm{id}_X, \mathrm{id}_X)$ is not an open-closed
scissor decomposition because its images are not disjoint. -/
theorem not_isScissorDecomposition_id_id (X : Scheme.{u}) [Nonempty X] :
    ¬ IsScissorDecomposition (𝟙 X) (𝟙 X) := fun h ↦
  let ⟨x⟩ := ‹Nonempty X›
  Set.disjoint_left.mp h.disjoint_range ⟨x, rfl⟩ ⟨x, rfl⟩

end ScissorDecomposition

section ProjectiveSumAndLefschetzDefs

variable {R : Type*} [CommRing R]

/-- The $n$-th projective Lefschetz sum $P_n(L) = \sum_{k = 0}^n L^k$ in a commutative ring $R$. -/
@[expose]
def projectiveLefschetzSum (L : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), L ^ k

/-- Definitional unfolding of `projectiveLefschetzSum` as $\sum_{k = 0}^n L^k$. -/
lemma projectiveLefschetzSum_def (L : R) (n : ℕ) :
    projectiveLefschetzSum L n = ∑ k ∈ Finset.range (n + 1), L ^ k := rfl

/-- The $0$-th projective Lefschetz sum is $P_0(L) = 1$. -/
@[simp, grind =]
lemma projectiveLefschetzSum_zero (L : R) : projectiveLefschetzSum L 0 = 1 := by
  simp [projectiveLefschetzSum_def]

/-- Recurrence $P_{n + 1}(L) = P_n(L) + L^{n + 1}$ for projective Lefschetz sums. -/
@[simp, grind =]
lemma projectiveLefschetzSum_succ (L : R) (n : ℕ) :
    projectiveLefschetzSum L (n + 1) = projectiveLefschetzSum L n + L ^ (n + 1) := by
  rw [projectiveLefschetzSum_def, Finset.sum_range_succ, ← projectiveLefschetzSum_def]

/-- Telescoping geometric-series identity $(L - 1) P_n(L) = L^{n + 1} - 1$. -/
theorem sub_one_mul_projectiveLefschetzSum (L : R) (n : ℕ) :
    (L - 1) * projectiveLefschetzSum L n = L ^ (n + 1) - 1 := by
  rw [projectiveLefschetzSum_def, mul_comm, geom_sum_mul]

/-- Two elements $x, y \in R$ are $L$-equivalent at exponent $r \in \mathbb{N}$ if
$L^r (x - y) = 0$. -/
@[expose]
def IsLefschetzEquivAt (L : R) (r : ℕ) (x y : R) : Prop :=
  L ^ r * (x - y) = 0

/-- Explicit propositional unfolding of `IsLefschetzEquivAt`. -/
lemma isLefschetzEquivAt_def (L : R) (r : ℕ) (x y : R) :
    IsLefschetzEquivAt L r x y = (L ^ r * (x - y) = 0) := rfl

/-- Equivalence characterization of fixed-exponent $L$-equivalence `IsLefschetzEquivAt`. -/
@[simp, grind =]
lemma isLefschetzEquivAt_iff {L : R} {r : ℕ} {x y : R} :
    IsLefschetzEquivAt L r x y ↔ L ^ r * (x - y) = 0 := Iff.rfl

/-- Fixed-exponent $L$-equivalence at $r = 0$ coincides with equality. -/
lemma isLefschetzEquivAt_zero_iff {L x y : R} :
    IsLefschetzEquivAt L 0 x y ↔ x = y := by
  rw [isLefschetzEquivAt_iff, pow_zero, one_mul, sub_eq_zero]

/-- Two elements $x, y \in R$ are $L$-equivalent ($x \equiv_L y$) if $L^r (x - y) = 0$ for some
exponent $r \in \mathbb{N}$. -/
@[expose]
def IsLefschetzEquiv (L : R) (x y : R) : Prop :=
  ∃ r : ℕ, L ^ r * (x - y) = 0

/-- Explicit propositional unfolding of `IsLefschetzEquiv`. -/
lemma isLefschetzEquiv_def (L : R) (x y : R) :
    IsLefschetzEquiv L x y = (∃ r : ℕ, L ^ r * (x - y) = 0) := rfl

/-- Equivalence characterization of $L$-equivalence `IsLefschetzEquiv`. -/
@[grind =]
lemma isLefschetzEquiv_iff {L : R} {x y : R} :
    IsLefschetzEquiv L x y ↔ ∃ r : ℕ, L ^ r * (x - y) = 0 := Iff.rfl

/-- Fixed-exponent $L$-equivalence at $r$ implies existential $L$-equivalence. -/
theorem IsLefschetzEquivAt.isLefschetzEquiv {L : R} {r : ℕ} {x y : R}
    (h : IsLefschetzEquivAt L r x y) : IsLefschetzEquiv L x y := ⟨r, h⟩

/-- Motivic Lefschetz ($\mathbb{L}_S$-) equivalence of virtual motives in $K_0(\mathrm{Var}_S)$,
specializing `IsLefschetzEquiv` to `lefschetzClass S`. -/
@[expose]
def IsMotivicLefschetzEquiv (S : Scheme.{u}) (x y : GrothendieckRing S) : Prop :=
  IsLefschetzEquiv (lefschetzClass S) x y

/-- Definitional unfolding of `IsMotivicLefschetzEquiv`. -/
lemma isMotivicLefschetzEquiv_def (S : Scheme.{u}) (x y : GrothendieckRing S) :
    IsMotivicLefschetzEquiv S x y = IsLefschetzEquiv (lefschetzClass S) x y := rfl

/-- Equivalence characterization of `IsMotivicLefschetzEquiv`. -/
@[grind =]
lemma isMotivicLefschetzEquiv_iff {S : Scheme.{u}} {x y : GrothendieckRing S} :
    IsMotivicLefschetzEquiv S x y ↔ ∃ r : ℕ, lefschetzClass S ^ r * (x - y) = 0 := Iff.rfl

end ProjectiveSumAndLefschetzDefs

/-! ### Projective Hyperplane Excision and Cellular Class Formulas -/

/-- Standard projective $n$-space $\mathbb{P}^n_K = \mathrm{Proj}\,K[X_0, \dots, X_n]$ over a field
$K$, packaged as an object of `FiniteTypeOver (Spec (.of K))` via `Proj.toSpecCoeff`. -/
@[expose]
noncomputable def FiniteTypeOver.projectiveSpace (K : Type u) [Field K] (n : ℕ) :
    FiniteTypeOver (Spec (.of K)) :=
  FiniteTypeOver.mk' (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

namespace FiniteTypeOver

/-- Definitional unfolding of `FiniteTypeOver.projectiveSpace`. -/
lemma projectiveSpace_def (K : Type u) [Field K] (n : ℕ) :
    projectiveSpace K n =
      mk' (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) := rfl

/-- Underlying scheme of `FiniteTypeOver.projectiveSpace K n` as
`Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)`. -/
@[simp, grind =]
lemma projectiveSpace_left (K : Type u) [Field K] (n : ℕ) :
    (projectiveSpace K n).left = Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := rfl

/-- Structure morphism of `FiniteTypeOver.projectiveSpace K n` over `Spec (.of K)`. -/
@[simp, grind =]
lemma projectiveSpace_hom (K : Type u) [Field K] (n : ℕ) :
    (projectiveSpace K n).hom =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) := rfl

end FiniteTypeOver

section AffineSpaceClass

private def finOneSumEquiv (m : ℕ) :
    ULift.{u} (Fin 1) ⊕ ULift.{u} (Fin m) ≃ ULift.{u} (Fin (m + 1)) :=
  (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
    ((finSumFinEquiv (m := 1) (n := m)).trans
      ((Equiv.cast (congrArg Fin (Nat.add_comm 1 m))).trans Equiv.ulift.symm))

/-- Over any base scheme $S$ and integer $m \ge 0$, relative affine $m$-space $\mathbb{A}^m_S$ has
Grothendieck class $[\mathbb{A}^m_S] = \mathbb{L}_S^m$ in `GrothendieckRing S`. -/
@[simp, grind =]
theorem grothendieckClass_affineSpace (S : Scheme.{u}) (m : ℕ) :
    grothendieckClass (FiniteTypeOver.affineSpace m S) = lefschetzClass S ^ m := by
  induction m with
  | zero => rw [pow_zero, grothendieckClass_affineSpace_zero]
  | succ m ih =>
    let eOver : FiniteTypeOver.affineSpace (m + 1) S ≅
        FiniteTypeOver.pullbackObj
          (FiniteTypeOver.affineSpace 1 S) (FiniteTypeOver.affineSpace m S) :=
      MorphismProperty.Over.isoMk
        ((AffineSpace.reindexIso (finOneSumEquiv m).symm S).trans
          (AffineSpace.sumIsoPullback (ULift.{u} (Fin 1)) (ULift.{u} (Fin m)) S)) <| by
        change (AffineSpace.reindexIso (finOneSumEquiv m).symm S).hom ≫
          (AffineSpace.sumIsoPullback (ULift.{u} (Fin 1)) (ULift.{u} (Fin m)) S).hom ≫
          pullback.fst _ _ ≫ (𝔸(ULift.{u} (Fin 1); S) ↘ S) = _
        rw [AffineSpace.sumIsoPullback_hom_fst_assoc, AffineSpace.reindex_over,
          AffineSpace.reindexIso_hom_over]; rfl
    rw [grothendieckClass_of_iso eOver, grothendieckClass_pullbackObj, ih, ← lefschetzClass_def,
      pow_succ']

end AffineSpaceClass

section ProjectiveSpaceExcision

variable (K : Type u) [Field K]

private lemma X_mem_homogeneousSubmodule_one (m : ℕ) (j : Fin (m + 1)) :
    (X j : MvPolynomial (Fin (m + 1)) K) ∈ homogeneousSubmodule (Fin (m + 1)) K 1 :=
  (mem_homogeneousSubmodule 1 (X j)).mpr (isHomogeneous_X K j)

private noncomputable def awayMvPolyToDehom {m : ℕ} (i : Fin (m + 1)) :
    Away (homogeneousSubmodule (Fin (m + 1)) K) (X i) →ₐ[K] MvPolynomial (Fin m) K where
  __ := Away.lift (homogeneousSubmodule (Fin (m + 1)) K) (TauCeti.dehomogenize i).toRingHom <| by
    change IsUnit (TauCeti.dehomogenize i (X i))
    rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]; exact isUnit_one
  commutes' r := (Away.lift_algebraMap _ _
    (algebraMap K (homogeneousSubmodule (Fin (m + 1)) K 0) r)).trans <| by
      rw [SetLike.GradeZero.coe_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.commutes]

private noncomputable def awayMvPolyCoord {m : ℕ} (i j : Fin (m + 1)) :
    Away (homogeneousSubmodule (Fin (m + 1)) K) (X i) :=
  Away.mk (homogeneousSubmodule (Fin (m + 1)) K) (X_mem_homogeneousSubmodule_one K m i) 1 (X j)
    (by simpa only [smul_eq_mul, mul_one] using X_mem_homogeneousSubmodule_one K m j)

private lemma awayMvPolyCoord_self {m : ℕ} (i : Fin (m + 1)) : awayMvPolyCoord K i i = 1 := by
  apply val_injective
  rw [awayMvPolyCoord, Away.val_mk, val_one, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_iff_eq_mul]
  simp

private lemma aeval_awayMvPolyCoord {m d : ℕ} (i : Fin (m + 1))
    {p : MvPolynomial (Fin (m + 1)) K} (hp : p ∈ homogeneousSubmodule (Fin (m + 1)) K d) :
    aeval (awayMvPolyCoord K i) p =
      Away.mk (homogeneousSubmodule (Fin (m + 1)) K) (X_mem_homogeneousSubmodule_one K m i) d p
        (by simpa only [smul_eq_mul, mul_one] using hp) := by
  apply val_injective
  let L := Localization.Away (X i : MvPolynomial (Fin (m + 1)) K)
  let a : L := Localization.mk 1 ⟨X i, 1, pow_one _⟩
  have hcoord : (algebraMap (Away _ (X i)) L) ∘ awayMvPolyCoord K i =
      fun j ↦ a * (algebraMap (MvPolynomial (Fin (m + 1)) K) L) (X j) := funext fun j ↦ by
    rw [Function.comp_apply, HomogeneousLocalization.algebraMap_apply, awayMvPolyCoord,
      Away.val_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]; congr 1 <;> simp
  have hbase := (IsScalarTower.algebraMap_eq K (Away (homogeneousSubmodule (Fin (m + 1)) K) (X i))
    L).symm.trans (IsScalarTower.algebraMap_eq K (MvPolynomial (Fin (m + 1)) K) L)
  have hmk : eval₂ ((algebraMap (MvPolynomial (Fin (m + 1)) K) L).comp (algebraMap K _))
      (fun j ↦ (algebraMap (MvPolynomial (Fin (m + 1)) K) L) (X j)) p = algebraMap _ L p := by
    rw [← IsScalarTower.algebraMap_eq K (MvPolynomial (Fin (m + 1)) K) L]
    exact (DFunLike.congr_fun (aeval_unique (IsScalarTower.toAlgHom K _ L)) p).symm
  rw [aeval_def, ← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left, hbase, hcoord,
    ((mem_homogeneousSubmodule d p).mp hp).eval₂_const_mul, hmk, Away.val_mk,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul]
  exact congr_arg₂ _ (by simp) (Subtype.ext (by simp))

private noncomputable def awayMvPolyEquiv {m : ℕ} (i : Fin (m + 1)) :
    Away (homogeneousSubmodule (Fin (m + 1)) K) (X i) ≃ₐ[K] MvPolynomial (Fin m) K :=
  (AlgEquiv.ofAlgHom (aeval (awayMvPolyCoord K i ∘ i.succAbove)) (awayMvPolyToDehom K i)
    (AlgHom.ext fun z ↦ by
      obtain ⟨d, p, hp, rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Fin (m + 1)) K)
        (X_mem_homogeneousSubmodule_one K m i) z
      have hp' : p ∈ homogeneousSubmodule (Fin (m + 1)) K d := by
        simpa only [smul_eq_mul, mul_one] using hp
      have hu : (show IsUnit (TauCeti.dehomogenize (R := K) i (X i)) by
          rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]; exact isUnit_one).unit = 1 :=
        Units.ext (by simp)
      have hmk : awayMvPolyToDehom K i
          (Away.mk (homogeneousSubmodule (Fin (m + 1)) K)
            (X_mem_homogeneousSubmodule_one K m i) d p hp) = TauCeti.dehomogenize i p := by
        change Away.lift _ _ _ _ = _
        rw [Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]; rfl
      have hins : i.insertNth 1 (awayMvPolyCoord K i ∘ i.succAbove) = awayMvPolyCoord K i :=
        Fin.insertNth_eq_iff.mpr ⟨(awayMvPolyCoord_self K i).symm, rfl⟩
      rw [AlgHom.comp_apply, hmk, TauCeti.aeval_dehomogenize, hins,
        aeval_awayMvPolyCoord K i hp', AlgHom.id_apply])
    (MvPolynomial.algHom_ext fun j ↦ by
      have hu : (show IsUnit (TauCeti.dehomogenize (R := K) i (X i)) by
          rw [TauCeti.dehomogenize_X, Fin.insertNth_apply_same]; exact isUnit_one).unit = 1 :=
        Units.ext (by simp)
      rw [AlgHom.comp_apply, aeval_X, Function.comp_apply, awayMvPolyCoord]
      change Away.lift _ _ _ _ = _
      rw [Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]
      change TauCeti.dehomogenize i (X (i.succAbove j)) = X j; simp)).symm

/-- The graded ring surjection $K[X_0, \dots, X_{n + 1}] \twoheadrightarrow K[X_0, \dots, X_n]$
sending $X_{n + 1} \mapsto 0$ and $X_j \mapsto X_j$ ($0 \le j \le n$). -/
@[expose]
noncomputable def projectiveHyperplaneGradedHom (n : ℕ) :
    homogeneousSubmodule (Fin (n + 2)) K →+*ᵍ homogeneousSubmodule (Fin (n + 1)) K where
  toRingHom := (aeval (Fin.snoc X 0)).toRingHom
  map_mem {d p} hp := by
    rw [mem_homogeneousSubmodule] at hp ⊢
    change (aeval (Fin.snoc X 0) p).IsHomogeneous d
    have hv : ∀ j : Fin (n + 2),
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (n + 1)) K) X 0 j).IsHomogeneous 1 :=
      Fin.lastCases (by simp [isHomogeneous_zero]) (fun i ↦ by simp [isHomogeneous_X])
    simpa only [one_mul] using hp.aeval (Fin.snoc X 0) hv

/-- Definitional evaluation of `projectiveHyperplaneGradedHom`. -/
lemma projectiveHyperplaneGradedHom_def (n : ℕ) (p : MvPolynomial (Fin (n + 2)) K) :
    projectiveHyperplaneGradedHom K n p = aeval (Fin.snoc X 0) p := rfl

/-- `projectiveHyperplaneGradedHom K n` fixes the first $n + 1$ indeterminates $X_i$. -/
@[simp, grind =]
lemma projectiveHyperplaneGradedHom_X_castSucc (n : ℕ) (i : Fin (n + 1)) :
    projectiveHyperplaneGradedHom K n (X i.castSucc) = X i := by
  simp [projectiveHyperplaneGradedHom_def]

/-- `projectiveHyperplaneGradedHom K n` annihilates the last indeterminate $X_{n + 1}$. -/
@[simp, grind =]
lemma projectiveHyperplaneGradedHom_X_last (n : ℕ) :
    projectiveHyperplaneGradedHom K n (X (Fin.last (n + 1))) = 0 := by
  simp [projectiveHyperplaneGradedHom_def]

/-- `projectiveHyperplaneGradedHom K n` is surjective, split by
`MvPolynomial.rename Fin.castSucc`. -/
theorem surjective_projectiveHyperplaneGradedHom (n : ℕ) :
    Function.Surjective (projectiveHyperplaneGradedHom K n) := fun q ↦
  ⟨rename Fin.castSucc q, by
    rw [projectiveHyperplaneGradedHom_def]
    exact DFunLike.congr_fun
      (show (aeval (Fin.snoc (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) 0)).comp
          (rename Fin.castSucc) = AlgHom.id K _ by
        ext i; simp) q⟩

private lemma sub_rename_projectiveHyperplane_mem_span_last (n : ℕ)
    (p : MvPolynomial (Fin (n + 2)) K) :
    p - rename Fin.castSucc (projectiveHyperplaneGradedHom K n p) ∈
      Ideal.span {(X (Fin.last (n + 1)) : MvPolynomial (Fin (n + 2)) K)} := by
  rw [projectiveHyperplaneGradedHom_def]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ hf hg
  | mul_X f j hf =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [map_mul, aeval_X, Fin.snoc_last, mul_zero, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ f (Ideal.subset_span rfl)
    · simp only [map_mul, aeval_X, Fin.snoc_castSucc, rename_X]
      have hsub :
          f * X i.castSucc - rename Fin.castSucc (aeval (Fin.snoc X 0) f) * X i.castSucc =
            (f - rename Fin.castSucc (aeval (Fin.snoc X 0) f)) * X i.castSucc := by ring
      rw [hsub]; exact Ideal.mul_mem_right _ _ hf

/-- The coordinate-hyperplane closed immersion
$\iota_{H, n} : \mathbb{P}^n_K \hookrightarrow \mathbb{P}^{n + 1}_K$ in
`FiniteTypeOver (Spec (.of K))` cut out by $X_{n + 1} = 0$. -/
@[expose]
noncomputable def projectiveHyperplaneImmersion (n : ℕ) :
    FiniteTypeOver.projectiveSpace K n ⟶ FiniteTypeOver.projectiveSpace K (n + 1) :=
  MorphismProperty.Over.homMk
    (Proj.map (projectiveHyperplaneGradedHom K n)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (surjective_projectiveHyperplaneGradedHom K n)))
    (Proj.map_toSpecCoeff (homogeneousSubmodule (Fin (n + 2)) K)
      (projectiveHyperplaneGradedHom K n)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (surjective_projectiveHyperplaneGradedHom K n))
      fun r ↦ Subtype.ext <| by
        rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
          SetLike.GradeZero.coe_algebraMap, projectiveHyperplaneGradedHom_def]
        exact (aeval (Fin.snoc X 0)).commutes r)

/-- Explicit `.left` characterization of `projectiveHyperplaneImmersion`. -/
@[simp, grind =]
lemma projectiveHyperplaneImmersion_left (n : ℕ) :
    (projectiveHyperplaneImmersion K n).left =
      Proj.map (projectiveHyperplaneGradedHom K n)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (surjective_projectiveHyperplaneGradedHom K n)) := rfl

/-- The hyperplane morphism $\iota_{H, n} : \mathbb{P}^n_K \hookrightarrow \mathbb{P}^{n + 1}_K$ is
a closed immersion. -/
instance isClosedImmersion_projectiveHyperplaneImmersion (n : ℕ) :
    IsClosedImmersion (projectiveHyperplaneImmersion K n).left := by
  rw [projectiveHyperplaneImmersion_left]
  exact Proj.isClosedImmersion_map (projectiveHyperplaneGradedHom K n) _
    (surjective_projectiveHyperplaneGradedHom K n)

/-- The set-theoretic image of `projectiveHyperplaneImmersion K n` is the vanishing locus
$V_+(X_{n + 1}) \subseteq \mathbb{P}^{n + 1}_K$. -/
theorem range_projectiveHyperplaneImmersion (n : ℕ) :
    Set.range (projectiveHyperplaneImmersion K n).left =
      {p : (FiniteTypeOver.projectiveSpace K (n + 1)).left |
        (X (Fin.last (n + 1)) : MvPolynomial (Fin (n + 2)) K) ∈ p.asHomogeneousIdeal} := by
  rw [projectiveHyperplaneImmersion_left]
  ext p; simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, rfl⟩
    change projectiveHyperplaneGradedHom K n (X (Fin.last (n + 1))) ∈ q.asHomogeneousIdeal
    simp
  · intro hlast
    let σ : homogeneousSubmodule (Fin (n + 1)) K →+*ᵍ homogeneousSubmodule (Fin (n + 2)) K :=
      { toRingHom := (rename Fin.castSucc).toRingHom
        map_mem := fun {d q} hq ↦ by
          rw [mem_homogeneousSubmodule] at hq ⊢; exact hq.rename_isHomogeneous }
    have hnot : ¬ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K) ≤
        p.asHomogeneousIdeal.comap σ := fun hle ↦ p.not_irrelevant_le <|
      (HomogeneousIdeal.irrelevant_le _).mpr fun d hd f hf ↦ by
        have hdiff : f - σ (projectiveHyperplaneGradedHom K n f) ∈ p.asHomogeneousIdeal.toIdeal :=
          (Ideal.span_singleton_le_iff_mem p.asHomogeneousIdeal.toIdeal).mpr hlast
            (sub_rename_projectiveHyperplane_mem_span_last K n f)
        have hσmem : σ (projectiveHyperplaneGradedHom K n f) ∈ p.asHomogeneousIdeal :=
          hle (HomogeneousIdeal.mem_irrelevant_of_mem _ hd
            ((projectiveHyperplaneGradedHom K n).map_mem hf))
        have hfmem := p.asHomogeneousIdeal.toIdeal.add_mem hdiff hσmem
        rwa [sub_add_cancel] at hfmem
    refine ⟨⟨p.asHomogeneousIdeal.comap σ, p.isPrime.comap σ, hnot⟩,
      ProjectiveSpectrum.ext <| HomogeneousIdeal.ext <| Ideal.ext fun f ↦ ?_⟩
    change σ (projectiveHyperplaneGradedHom K n f) ∈ p.asHomogeneousIdeal.toIdeal ↔
      f ∈ p.asHomogeneousIdeal.toIdeal
    have hdiff : f - σ (projectiveHyperplaneGradedHom K n f) ∈ p.asHomogeneousIdeal.toIdeal :=
      (Ideal.span_singleton_le_iff_mem p.asHomogeneousIdeal.toIdeal).mpr hlast
        (sub_rename_projectiveHyperplane_mem_span_last K n f)
    exact ⟨fun h ↦ by simpa using p.asHomogeneousIdeal.toIdeal.add_mem hdiff h,
      fun h ↦ by simpa using p.asHomogeneousIdeal.toIdeal.sub_mem h hdiff⟩

/-- The last standard affine chart
$D_+(X_{n + 1}) = \mathrm{Spec}(K[X_0, \dots, X_{n + 1}]_{(X_{n + 1})})$ of $\mathbb{P}^{n + 1}_K$,
packaged as an object of `FiniteTypeOver (Spec (.of K))`. -/
@[expose]
noncomputable def projectiveLastChart (n : ℕ) : FiniteTypeOver (Spec (.of K)) :=
  let i : Fin (n + 2) := Fin.last (n + 1)
  have : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom
        (algebraMap K (Away (homogeneousSubmodule (Fin (n + 2)) K) (X i))))) := by
    have hcomp : LocallyOfFiniteType
        (Proj.awayι (homogeneousSubmodule (Fin (n + 2)) K) (X i)
          ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X K i)) Nat.one_pos ≫
          Proj.toSpecCoeff (homogeneousSubmodule (Fin (n + 2)) K)) := inferInstance
    rwa [Proj.awayι_toSpecCoeff] at hcomp
  FiniteTypeOver.mk'
    (Spec.map (CommRingCat.ofHom
      (algebraMap K (Away (homogeneousSubmodule (Fin (n + 2)) K) (X i)))))

/-- Explicit `.left` characterization of `projectiveLastChart`. -/
@[simp, grind =]
lemma projectiveLastChart_left (n : ℕ) :
    (projectiveLastChart K n).left =
      Spec (.of (Away (homogeneousSubmodule (Fin (n + 2)) K) (X (Fin.last (n + 1))))) := rfl

/-- Structure morphism of `projectiveLastChart K n` over `Spec (.of K)`. -/
@[simp, grind =]
lemma projectiveLastChart_hom (n : ℕ) :
    (projectiveLastChart K n).hom =
      Spec.map (CommRingCat.ofHom
        (algebraMap K (Away (homogeneousSubmodule (Fin (n + 2)) K) (X (Fin.last (n + 1)))))) := rfl

/-- The canonical open immersion $j_{n + 1} : D_+(X_{n + 1}) \hookrightarrow \mathbb{P}^{n + 1}_K$
in `FiniteTypeOver (Spec (.of K))`. -/
@[expose]
noncomputable def projectiveLastChartImmersion (n : ℕ) :
    projectiveLastChart K n ⟶ FiniteTypeOver.projectiveSpace K (n + 1) :=
  MorphismProperty.Over.homMk
    (Proj.awayι (homogeneousSubmodule (Fin (n + 2)) K) (X (Fin.last (n + 1)))
      ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K _)) Nat.one_pos)
    (Proj.awayι_toSpecCoeff (homogeneousSubmodule (Fin (n + 2)) K)
      ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K _)) Nat.one_pos)

/-- Explicit `.left` characterization of `projectiveLastChartImmersion`. -/
@[simp, grind =]
lemma projectiveLastChartImmersion_left (n : ℕ) :
    (projectiveLastChartImmersion K n).left =
      Proj.awayι (homogeneousSubmodule (Fin (n + 2)) K) (X (Fin.last (n + 1)))
        ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K _)) Nat.one_pos := rfl

/-- `projectiveLastChartImmersion K n` is an open immersion of schemes. -/
instance isOpenImmersion_projectiveLastChartImmersion (n : ℕ) :
    IsOpenImmersion (projectiveLastChartImmersion K n).left :=
  inferInstanceAs <| IsOpenImmersion <|
    Proj.awayι (homogeneousSubmodule (Fin (n + 2)) K) (X (Fin.last (n + 1)))
      ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K _)) Nat.one_pos

/-- The set-theoretic image of `projectiveLastChartImmersion K n` is the nonvanishing locus
$D_+(X_{n + 1}) \subseteq \mathbb{P}^{n + 1}_K$. -/
theorem range_projectiveLastChartImmersion (n : ℕ) :
    Set.range (projectiveLastChartImmersion K n).left =
      {p : (FiniteTypeOver.projectiveSpace K (n + 1)).left |
        (X (Fin.last (n + 1)) : MvPolynomial (Fin (n + 2)) K) ∉ p.asHomogeneousIdeal} := by
  change Set.range (Proj.awayι (homogeneousSubmodule (Fin (n + 2)) K) (X (Fin.last (n + 1)))
    ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K _)) Nat.one_pos) = _
  rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]; rfl

/-- Dehomogenization isomorphism $D_+(X_{n + 1}) \cong \mathbb{A}^{n + 1}_{\mathrm{Spec}\,K}$ in
`FiniteTypeOver (Spec (.of K))`. -/
noncomputable def projectiveLastChartIsoAffineSpace (n : ℕ) :
    projectiveLastChart K n ≅ FiniteTypeOver.affineSpace (n + 1) (Spec (.of K)) := by
  let i : Fin (n + 2) := Fin.last (n + 1)
  let eAway : Away (homogeneousSubmodule (Fin (n + 2)) K) (X i) ≃ₐ[K]
      MvPolynomial (ULift.{u} (Fin (n + 1))) K :=
    (awayMvPolyEquiv K i).trans (renameEquiv K Equiv.ulift.symm)
  let eSpec : Spec (.of (Away (homogeneousSubmodule (Fin (n + 2)) K) (X i))) ≅
      Spec (.of (MvPolynomial (ULift.{u} (Fin (n + 1))) K)) :=
    Scheme.Spec.mapIso eAway.symm.toRingEquiv.toCommRingCatIso.op
  refine MorphismProperty.Over.isoMk
    (eSpec ≪≫ (AffineSpace.SpecIso (ULift.{u} (Fin (n + 1))) (.of K)).symm) ?_
  change eSpec.hom ≫ (AffineSpace.SpecIso (ULift.{u} (Fin (n + 1))) (.of K)).inv ≫
    (𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)) ↘ Spec (.of K)) =
    Spec.map (CommRingCat.ofHom (algebraMap K _))
  rw [AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin (n + 1))) (.of K)]
  change Spec.map (CommRingCat.ofHom eAway.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom MvPolynomial.C) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; apply RingHom.ext; intro r
  have hc := eAway.symm.commutes r; rw [MvPolynomial.algebraMap_eq] at hc; exact hc

/-- Underlying scheme isomorphism $D_+(X_{n + 1}) \cong \mathbb{A}^{n + 1}_{\mathrm{Spec}\,K}$. -/
noncomputable def projectiveLastChartLeftIsoAffineSpace (n : ℕ) :
    (projectiveLastChart K n).left ≅
      (FiniteTypeOver.affineSpace (n + 1) (Spec (.of K))).left :=
  ((MorphismProperty.Over.forget _ _ _).comp (Over.forget _)).mapIso
    (projectiveLastChartIsoAffineSpace K n)

/-- The coordinate-hyperplane closed immersion $\mathbb{P}^n_K \hookrightarrow \mathbb{P}^{n + 1}_K$
and the last standard affine chart open immersion $D_+(X_{n + 1}) \hookrightarrow
\mathbb{P}^{n + 1}_K$ form an open-closed scissor decomposition of $\mathbb{P}^{n + 1}_K$. -/
theorem isScissorDecomposition_projectiveHyperplane_lastChart (n : ℕ) :
    IsScissorDecomposition
      (projectiveHyperplaneImmersion K n).left (projectiveLastChartImmersion K n).left := by
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · rw [Set.disjoint_left, range_projectiveHyperplaneImmersion, range_projectiveLastChartImmersion]
    exact fun _ hp₁ hp₂ ↦ hp₂ hp₁
  · rw [range_projectiveHyperplaneImmersion, range_projectiveLastChartImmersion]
    ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩

private noncomputable def diagonalPointProj (n : ℕ) :
    Spec (.of K) ⟶ (FiniteTypeOver.projectiveSpace K n).left :=
  let φ : MvPolynomial (Fin (n + 1)) K →+* K := (aeval (fun _ ↦ (1 : K))).toRingHom
  have hunit : IsUnit (φ (X 0)) := by change IsUnit (aeval (fun _ ↦ (1 : K)) (X 0)); simp
  Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule (Fin (n + 1)) K) φ hunit)) ≫
    Proj.awayι (homogeneousSubmodule (Fin (n + 1)) K) (X 0)
      (X_mem_homogeneousSubmodule_one K n 0) Nat.one_pos

namespace FiniteTypeOver

/-- Standard projective $n$-space over a field $K$ is nonempty for every $n \ge 0$. -/
instance instNonemptyProjectiveSpaceLeft (n : ℕ) :
    Nonempty (projectiveSpace K n).left :=
  ⟨diagonalPointProj K n (IsLocalRing.closedPoint K)⟩

/-- For every $n \ge 0$, standard projective $(n + 1)$-space $\mathbb{P}^{n + 1}_K$ over a field
$K$ is a nontrivial topological space (witnessed by points on $V_+(X_{n + 1})$ and
$D_+(X_{n + 1})$). -/
instance instNontrivialProjectiveSpaceSuccLeft (n : ℕ) :
    Nontrivial (projectiveSpace K (n + 1)).left := by
  obtain ⟨z⟩ : Nonempty (projectiveSpace K n).left := inferInstance
  let pAff : (affineSpace (n + 1) (Spec (.of K))).left :=
    (AffineSpace.SpecIso (ULift.{u} (Fin (n + 1))) (.of K)).inv
      (Spec.map (CommRingCat.ofHom (aeval 0).toRingHom) (IsLocalRing.closedPoint K))
  let u : (projectiveLastChart K n).left :=
    (projectiveLastChartLeftIsoAffineSpace K n).inv pAff
  exact ⟨(projectiveHyperplaneImmersion K n).left z, (projectiveLastChartImmersion K n).left u,
    fun h ↦ Set.disjoint_left.mp
      (isScissorDecomposition_projectiveHyperplane_lastChart K n).disjoint_range
      ⟨z, rfl⟩ ⟨u, h.symm⟩⟩

end FiniteTypeOver

/-- Positive `[Nontrivial]` scheme witness for `IsScissorDecomposition`: $\mathbb{P}^1_K$ over any
field $K$ admits an open-closed scissor decomposition. -/
theorem exists_isScissorDecomposition_projectiveLine :
    ∃ (Z U : Scheme.{u}) (i : Z ⟶ (FiniteTypeOver.projectiveSpace K 1).left)
      (j : U ⟶ (FiniteTypeOver.projectiveSpace K 1).left),
      Nontrivial (FiniteTypeOver.projectiveSpace K 1).left ∧ IsScissorDecomposition i j :=
  ⟨(FiniteTypeOver.projectiveSpace K 0).left, (projectiveLastChart K 0).left,
    (projectiveHyperplaneImmersion K 0).left, (projectiveLastChartImmersion K 0).left,
    inferInstance, isScissorDecomposition_projectiveHyperplane_lastChart K 0⟩

/-- Negative `[Nontrivial]` scheme witness for `IsScissorDecomposition`: on the nontrivial scheme
$\mathbb{P}^1_K$, the pair $(\mathrm{id}, \mathrm{id})$ fails `IsScissorDecomposition`. -/
theorem exists_not_isScissorDecomposition_projectiveLine :
    ∃ (Z U : Scheme.{u}) (i : Z ⟶ (FiniteTypeOver.projectiveSpace K 1).left)
      (j : U ⟶ (FiniteTypeOver.projectiveSpace K 1).left),
      Nontrivial (FiniteTypeOver.projectiveSpace K 1).left ∧ ¬ IsScissorDecomposition i j :=
  ⟨(FiniteTypeOver.projectiveSpace K 1).left, (FiniteTypeOver.projectiveSpace K 1).left,
    𝟙 _, 𝟙 _, inferInstance,
    not_isScissorDecomposition_id_id (FiniteTypeOver.projectiveSpace K 1).left⟩

/-- Canonical isomorphism $\mathbb{P}^0_K = \mathrm{Proj}\,K[X_0] \cong \mathrm{Spec}\,K$ in
`FiniteTypeOver (Spec (.of K))`. -/
noncomputable def projectiveSpaceZeroIsoBase :
    FiniteTypeOver.projectiveSpace K 0 ≅ FiniteTypeOver.base (Spec (.of K)) := by
  have hopens :
      (Proj.awayι (homogeneousSubmodule (Fin 1) K) (X (0 : Fin 1))
        (X_mem_homogeneousSubmodule_one K 0 0) Nat.one_pos).opensRange = ⊤ := by
    rw [Proj.opensRange_awayι, eq_top_iff]
    intro p _
    by_contra hnot
    have hxmem : (X (0 : Fin 1) : MvPolynomial (Fin 1) K) ∈ p.asHomogeneousIdeal.toIdeal := by
      simpa [ProjectiveSpectrum.mem_basicOpen] using hnot
    refine p.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).mpr fun d hd f hf ↦ ?_)
    have hf' : f.IsHomogeneous d := (mem_homogeneousSubmodule d f).mp hf
    rw [f.as_sum]
    refine p.asHomogeneousIdeal.toIdeal.sum_mem fun s hs ↦ ?_
    have hdeg : s 0 = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hf' (mem_support_iff.mp hs)
    have hs_eq : s = Finsupp.single (0 : Fin 1) d :=
      Finsupp.ext fun j ↦ by fin_cases j; simp [hdeg]
    rw [hs_eq, monomial_eq, Finsupp.prod_single_index (by simp)]
    exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _
      (p.asHomogeneousIdeal.toIdeal.pow_mem_of_mem hxmem d hd)
  have hrange :
      Set.range (Proj.awayι (homogeneousSubmodule (Fin 1) K) (X (0 : Fin 1))
        (X_mem_homogeneousSubmodule_one K 0 0) Nat.one_pos) =
        Set.range (𝟙 (Proj (homogeneousSubmodule (Fin 1) K))) := by
    rw [← Scheme.Hom.coe_opensRange, hopens, TopologicalSpace.Opens.coe_top]; ext p; simp
  let ι₀ := Proj.awayι (homogeneousSubmodule (Fin 1) K) (X (0 : Fin 1))
    (X_mem_homogeneousSubmodule_one K 0 0) Nat.one_pos
  let eProjSpec := (IsOpenImmersion.isoOfRangeEq ι₀ (𝟙 _) hrange).symm
  let eAlg := (awayMvPolyEquiv K (0 : Fin 1)).trans (MvPolynomial.isEmptyAlgEquiv K (Fin 0))
  let eSpecK : Spec (.of (Away (homogeneousSubmodule (Fin 1) K) (X (0 : Fin 1)))) ≅
      Spec (.of K) := Scheme.Spec.mapIso eAlg.symm.toRingEquiv.toCommRingCatIso.op
  let eTotal : (FiniteTypeOver.projectiveSpace K 0).left ≅
      (FiniteTypeOver.base (Spec (.of K))).left := eProjSpec ≪≫ eSpecK
  refine MorphismProperty.Over.isoMk eTotal ?_
  change eProjSpec.hom ≫ eSpecK.hom ≫ 𝟙 (Spec (.of K)) =
    Proj.toSpecCoeff (homogeneousSubmodule (Fin 1) K)
  have heProj : eProjSpec.inv = ι₀ := by
    simpa [eProjSpec] using IsOpenImmersion.isoOfRangeEq_hom_fac ι₀ (𝟙 _) hrange
  rw [Category.comp_id, ← Iso.eq_inv_comp, heProj, Proj.awayι_toSpecCoeff]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ by
    simpa using eAlg.symm.commutes r))

/-- Zero-dimensional projective space $\mathbb{P}^0_K$ has Grothendieck class $1$ in
$K_0(\mathrm{Var}_{\mathrm{Spec}\,K})$. -/
@[simp, grind =]
theorem grothendieckClass_projectiveSpace_zero :
    grothendieckClass (FiniteTypeOver.projectiveSpace K 0) = 1 := by
  rw [grothendieckClass_of_iso (projectiveSpaceZeroIsoBase K), grothendieckClass_base]

/-- Cellular recurrence $[\mathbb{P}^{n + 1}_K] = [\mathbb{P}^n_K] +
\mathbb{L}_{\mathrm{Spec}\,K}^{n + 1}$ in $K_0(\mathrm{Var}_{\mathrm{Spec}\,K})$. -/
theorem grothendieckClass_projectiveSpace_succ (n : ℕ) :
    grothendieckClass (FiniteTypeOver.projectiveSpace K (n + 1)) =
      grothendieckClass (FiniteTypeOver.projectiveSpace K n) +
        lefschetzClass (Spec (.of K)) ^ (n + 1) := by
  rw [grothendieckClass_eq_add_of_isScissorDecomposition
    (projectiveHyperplaneImmersion K n) (projectiveLastChartImmersion K n)
    (isScissorDecomposition_projectiveHyperplane_lastChart K n),
    grothendieckClass_of_iso (projectiveLastChartIsoAffineSpace K n),
    grothendieckClass_affineSpace]

/-- Closed geometric-sum formula $[\mathbb{P}^n_K] = P_n(\mathbb{L}_{\mathrm{Spec}\,K}) =
\sum_{k = 0}^n \mathbb{L}_{\mathrm{Spec}\,K}^k$ in $K_0(\mathrm{Var}_{\mathrm{Spec}\,K})$. -/
theorem grothendieckClass_projectiveSpace (n : ℕ) :
    grothendieckClass (FiniteTypeOver.projectiveSpace K n) =
      projectiveLefschetzSum (lefschetzClass (Spec (.of K))) n := by
  induction n with
  | zero => rw [grothendieckClass_projectiveSpace_zero, projectiveLefschetzSum_zero]
  | succ n ih => rw [grothendieckClass_projectiveSpace_succ, ih, projectiveLefschetzSum_succ]

/-- Telescoping identity $(\mathbb{L}_{\mathrm{Spec}\,K} - 1)[\mathbb{P}^n_K] =
\mathbb{L}_{\mathrm{Spec}\,K}^{n + 1} - 1$ in $K_0(\mathrm{Var}_{\mathrm{Spec}\,K})$. -/
theorem sub_one_mul_grothendieckClass_projectiveSpace (n : ℕ) :
    (lefschetzClass (Spec (.of K)) - 1) *
        grothendieckClass (FiniteTypeOver.projectiveSpace K n) =
      lefschetzClass (Spec (.of K)) ^ (n + 1) - 1 := by
  rw [grothendieckClass_projectiveSpace, sub_one_mul_projectiveLefschetzSum]

/-- Over a finite field $K = \mathbb{F}_q$, the rational point-counting homomorphism
`pointCountRingHom K K` maps $[\mathbb{P}^n_K]$ to $\sum_{k = 0}^n q^k \in \mathbb{Z}$. -/
theorem pointCountRingHom_projectiveSpace [Fintype K] (n : ℕ) :
    pointCountRingHom K K (grothendieckClass (FiniteTypeOver.projectiveSpace K n)) =
      ∑ k ∈ Finset.range (n + 1), (Fintype.card K : ℤ) ^ k := by
  rw [grothendieckClass_projectiveSpace, projectiveLefschetzSum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_pow, pointCountRingHom_lefschetzClass, Nat.card_eq_fintype_card]

/-- Over any finite field $K = \mathbb{F}_q$, the Grothendieck classes
$n \mapsto [\mathbb{P}^n_K]$ in $K_0(\mathrm{Var}_{\mathrm{Spec}\,K})$ are pairwise distinct. -/
theorem injective_grothendieckClass_projectiveSpace [Finite K] :
    Function.Injective (fun n : ℕ ↦ grothendieckClass (FiniteTypeOver.projectiveSpace K n)) := by
  let _ : Fintype K := Fintype.ofFinite K
  have hmono : StrictMono (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (Fintype.card K : ℤ) ^ k) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      rw [Finset.sum_range_succ (fun k ↦ (Fintype.card K : ℤ) ^ k) (n + 1), lt_add_iff_pos_right]
      exact pow_pos (by exact_mod_cast Fintype.card_pos (α := K)) (n + 1)
  exact fun a b hab ↦ hmono.injective <| by
    simpa only [pointCountRingHom_projectiveSpace] using congrArg (pointCountRingHom K K) hab

end ProjectiveSpaceExcision

/-! ### Congruence, Localization Kernel, Zero-Divisor Criterion, and Cancellation -/

section LefschetzCalculus

variable {R : Type*} [CommRing R]

/-- Bundled ring congruence on a commutative ring $R$ defined by $L$-equivalence
$x \equiv_L y \iff \exists r \in \mathbb{N},\, L^r (x - y) = 0$. -/
@[expose]
def lefschetzRingCon (L : R) : RingCon R where
  r := IsLefschetzEquiv L
  iseqv :=
    { refl := fun x ↦ ⟨0, by simp⟩
      symm := fun ⟨r, hr⟩ ↦ ⟨r, by rw [← neg_sub, mul_neg, hr, neg_zero]⟩
      trans := fun {x y z} ⟨r, hr⟩ ⟨s, hs⟩ ↦ ⟨r + s, by
        rw [show L ^ (r + s) * (x - z) =
          L ^ s * (L ^ r * (x - y)) + L ^ r * (L ^ s * (y - z)) by rw [pow_add]; ring,
          hr, hs, mul_zero, mul_zero, add_zero]⟩ }
  add' := fun {x₁ x₂ y₁ y₂} ⟨r, hr⟩ ⟨s, hs⟩ ↦ ⟨r + s, by
    rw [show L ^ (r + s) * (x₁ + y₁ - (x₂ + y₂)) =
      L ^ s * (L ^ r * (x₁ - x₂)) + L ^ r * (L ^ s * (y₁ - y₂)) by rw [pow_add]; ring,
      hr, hs, mul_zero, mul_zero, add_zero]⟩
  mul' := fun {x₁ x₂ y₁ y₂} ⟨r, hr⟩ ⟨s, hs⟩ ↦ ⟨r + s, by
    rw [show L ^ (r + s) * (x₁ * y₁ - x₂ * y₂) =
      L ^ s * y₁ * (L ^ r * (x₁ - x₂)) + L ^ r * x₂ * (L ^ s * (y₁ - y₂)) by rw [pow_add]; ring,
      hr, hs, mul_zero, mul_zero, add_zero]⟩

/-- Underlying binary relation of `lefschetzRingCon L` as `IsLefschetzEquiv L`. -/
lemma lefschetzRingCon_def (L : R) : (lefschetzRingCon L).r = IsLefschetzEquiv L := rfl

/-- Relation characterization of `lefschetzRingCon L` in terms of `IsLefschetzEquiv L`. -/
@[simp, grind =]
lemma lefschetzRingCon_rel {L x y : R} : lefschetzRingCon L x y ↔ IsLefschetzEquiv L x y := Iff.rfl

/-- Localization kernel characterization of $L$-equivalence: $x \equiv_L y$ in $R$ if and only if
`algebraMap R (Localization.Away L)` sends $x$ and $y$ to the same element of $R[L^{-1}]$. -/
theorem isLefschetzEquiv_iff_algebraMap_eq (L x y : R) :
    IsLefschetzEquiv L x y ↔
      algebraMap R (Localization.Away L) x = algebraMap R (Localization.Away L) y := by
  rw [IsLocalization.eq_iff_exists (Submonoid.powers L) (Localization.Away L)]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨⟨L ^ r, pow_mem (Submonoid.mem_powers L) r⟩,
      by simpa [mul_sub, sub_eq_zero] using hr⟩,
    fun ⟨⟨_, r, rfl⟩, hr⟩ ↦ ⟨r, by simpa [mul_sub, sub_eq_zero] using hr⟩⟩

/-- Motivic localization kernel characterization: for any base scheme $S$ and virtual motives
$x, y \in K_0(\mathrm{Var}_S)$, $x \equiv_{\mathbb{L}_S} y$ if and only if $x$ and $y$ have equal
images in $\mathcal{M}_S = K_0(\mathrm{Var}_S)[\mathbb{L}_S^{-1}]$. -/
theorem isMotivicLefschetzEquiv_iff_algebraMap_eq (S : Scheme.{u}) (x y : GrothendieckRing S) :
    IsMotivicLefschetzEquiv S x y ↔
      algebraMap (GrothendieckRing S) (LocalizedMotivicRing S) x =
        algebraMap (GrothendieckRing S) (LocalizedMotivicRing S) y :=
  isLefschetzEquiv_iff_algebraMap_eq (lefschetzClass S) x y

/-- Non-zero-divisor criterion: $L \in R$ is a non-zero-divisor if and only if $L$-equivalence on
$R$ coincides with equality for all $x, y \in R$. -/
theorem mem_nonZeroDivisors_iff_isLefschetzEquiv_iff_eq (L : R) :
    L ∈ nonZeroDivisors R ↔ ∀ x y : R, (IsLefschetzEquiv L x y ↔ x = y) := by
  refine ⟨fun hL x y ↦ ⟨fun ⟨r, hr⟩ ↦ sub_eq_zero.mp
    ((mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hL r)).mp hr),
    fun hxy ↦ ⟨0, by simp [hxy]⟩⟩, fun h ↦ mem_nonZeroDivisors_iff.mpr
      ⟨fun z hz ↦ (h z 0).mp ⟨1, by simpa using hz⟩,
        fun z hz ↦ (h z 0).mp ⟨1, by simpa [mul_comm] using hz⟩⟩⟩

/-- Zero-divisor criterion for nontrivial $L$-equivalence: there exist distinct $x \ne y$ in $R$
with $x \equiv_L y$ if and only if $L$ annihilates a nonzero element $z \ne 0$ in $R$. -/
theorem exists_ne_and_isLefschetzEquiv_iff_exists_ne_zero_and_mul_eq_zero (L : R) :
    (∃ x y : R, x ≠ y ∧ IsLefschetzEquiv L x y) ↔ ∃ z : R, z ≠ 0 ∧ L * z = 0 := by
  classical
  refine ⟨?_, fun ⟨z, hz, hLz⟩ ↦ ⟨z, 0, by simpa using hz, 1, by simpa using hLz⟩⟩
  rintro ⟨x, y, hne, hrel⟩
  have hex : ∃ r : ℕ, L ^ r * (x - y) = 0 := hrel
  let r₀ := Nat.find hex
  have hr₀ : L ^ r₀ * (x - y) = 0 := Nat.find_spec hex
  have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero fun h0 ↦ hne <| sub_eq_zero.mp <| by
    simpa [h0] using hr₀
  refine ⟨L ^ (r₀ - 1) * (x - y), Nat.find_min hex (Nat.sub_lt hr₀_pos Nat.one_pos), ?_⟩
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr₀_pos]; exact hr₀

/-- Positive `[Nontrivial]` witness for `IsLefschetzEquiv`: in `ZMod 4`, the elements $2 \ne 0$
are $2$-equivalent since $2^1 (2 - 0) = 0$. -/
theorem exists_ne_and_isLefschetzEquiv_zmod_four :
    have : Fact (1 < 4) := ⟨by decide⟩
    Nontrivial (ZMod 4) ∧ ∃ x y : ZMod 4, x ≠ y ∧ IsLefschetzEquiv (2 : ZMod 4) x y := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨inferInstance, 2, 0, by decide, 1, by decide⟩

/-- Negative `[Nontrivial]` witness for `IsLefschetzEquiv`: in $\mathbb{Z}$, $1$ and $0$ are not
$2$-equivalent because $2 \in \mathbb{Z}$ is a non-zero-divisor. -/
theorem not_isLefschetzEquiv_int_two_one_zero :
    Nontrivial ℤ ∧ ¬ IsLefschetzEquiv (2 : ℤ) 1 0 := by
  refine ⟨inferInstance, ?_⟩
  have h2 : (2 : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_iff.mpr
    ⟨fun z hz ↦ (mul_eq_zero.mp hz).resolve_left (by decide),
      fun z hz ↦ (mul_eq_zero.mp hz).resolve_right (by decide)⟩
  rw [(mem_nonZeroDivisors_iff_isLefschetzEquiv_iff_eq (2 : ℤ)).mp h2 1 0]; decide

/-- Codimension-$c$ blowup identity: if $c \ge 1$ and $b = x + z (P_{c - 1}(L) - 1)$, then
$(L - 1)(b - x) = z (L^c - L)$. -/
theorem sub_one_mul_blowup_sub (L x z b : R) {c : ℕ} (hc : 1 ≤ c)
    (hb : b = x + z * (projectiveLefschetzSum L (c - 1) - 1)) :
    (L - 1) * (b - x) = z * (L ^ c - L) := by
  have htel := sub_one_mul_projectiveLefschetzSum L (c - 1)
  rw [Nat.sub_add_cancel hc] at htel
  rw [show (L - 1) * (b - x) = z * ((L - 1) * projectiveLefschetzSum L (c - 1) - (L - 1)) by
    rw [hb]; ring, htel]; ring

/-- Point-blowup of the projective plane ($c = 2$, $z = 1$, $x = P_2(L)$):
$P_2(L) + 1 \cdot (P_1(L) - 1) = P_1(L)^2$. -/
theorem blowup_codim_two_projectivePlane (L : R) :
    projectiveLefschetzSum L 2 + 1 * (projectiveLefschetzSum L (2 - 1) - 1) =
      projectiveLefschetzSum L 1 ^ 2 := by
  simp only [Nat.reduceSub, projectiveLefschetzSum_succ, projectiveLefschetzSum_zero]; ring

/-- Ruled-surface / quadric-surface motivic identity over any field $K$:
$[\mathbb{P}^1_K \times_{\mathrm{Spec}\,K} \mathbb{P}^1_K] = [\mathbb{P}^2_K] +
\mathbb{L}_{\mathrm{Spec}\,K}$ in `GrothendieckRing (Spec (.of K))`. -/
theorem grothendieckClass_pullbackObj_projectiveLine (K : Type u) [Field K] :
    grothendieckClass
        (FiniteTypeOver.pullbackObj
          (FiniteTypeOver.projectiveSpace K 1) (FiniteTypeOver.projectiveSpace K 1)) =
      grothendieckClass (FiniteTypeOver.projectiveSpace K 2) +
        lefschetzClass (Spec (.of K)) := by
  rw [grothendieckClass_pullbackObj, grothendieckClass_projectiveSpace,
    grothendieckClass_projectiveSpace, ← sq, ← blowup_codim_two_projectivePlane]
  simp only [Nat.reduceSub, projectiveLefschetzSum_succ, projectiveLefschetzSum_zero]; ring

/-- Quadric-fibration base cancellation under $L$-equivalence: if $q_1 = P_m(L) + L^k x$ and
$q_2 = P_m(L) + L^k y$, then $q_1 \equiv_L q_2$ implies $x \equiv_L y$. -/
theorem isLefschetzEquiv_of_quadricFibration {L x y q₁ q₂ : R} {m k : ℕ}
    (hq₁ : q₁ = projectiveLefschetzSum L m + L ^ k * x)
    (hq₂ : q₂ = projectiveLefschetzSum L m + L ^ k * y)
    (hq : IsLefschetzEquiv L q₁ q₂) : IsLefschetzEquiv L x y := by
  obtain ⟨r, hr⟩ := hq
  exact ⟨r + k, (show L ^ (r + k) * (x - y) = L ^ r * (q₁ - q₂) by
    rw [hq₁, hq₂, pow_add]; ring).trans hr⟩

/-- Exact quadric-fibration base cancellation: if $q_1 = P_m(L) + L^k x$ and
$q_2 = P_m(L) + L^k y$ satisfy $q_1 = q_2$, then $x$ and $y$ are $L$-equivalent at exponent $k$. -/
theorem isLefschetzEquivAt_of_quadricFibration_eq {L x y q₁ q₂ : R} {m k : ℕ}
    (hq₁ : q₁ = projectiveLefschetzSum L m + L ^ k * x)
    (hq₂ : q₂ = projectiveLefschetzSum L m + L ^ k * y)
    (hq : q₁ = q₂) : IsLefschetzEquivAt L k x y := by
  exact (show L ^ k * (x - y) = q₁ - q₂ by rw [hq₁, hq₂]; ring).trans (sub_eq_zero.mpr hq)

end LefschetzCalculus

end AlgebraicGeometry
