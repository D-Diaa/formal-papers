module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.RingTheory.Poisson.Quantization.FilteredQuantization
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Conical Graded Poisson Algebras, Cone-Point Ideals, and Namikawa Parameter Spaces

This module develops the canonical algebraic framework for positively $\mathbb{N}$-graded conical
Poisson algebras (affine Poisson cones with contracting $\mathbb{G}_m$-actions), their irrelevant
origin ideals, and finite-Weyl-group parameter spaces governing filtered quantizations:

* `PaperLib.AlgebraicGeometry.IsConicalGrading` and
  `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra`: an $\mathbb{N}$-graded commutative
  $R$-algebra $A = \bigoplus_{n \ge 0} A_n$ with $A_0 = R$ equipped with an $R$-bilinear Poisson
  bracket of negative homogeneous degree $-d$ ($d \ge 1$), together with the normality predicate
  `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.IsNormal` and the bridge
  `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.hasPoissonDegree_gradedFiltration` to
  `Algebra.Filtration.HasPoissonDegree`.
* `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.originIdeal`: the irrelevant ideal
  $\mathfrak{m}_0 = \bigoplus_{n \ge 1} A_n$, together with the canonical augmentation homomorphism
  $A \to R$, the quotient isomorphism $A / \mathfrak{m}_0 \simeq_R R$, maximality of
  $\mathfrak{m}_0$ over a field, and uniqueness of $\mathfrak{m}_0$ among proper homogeneous ideals.
* `PaperLib.AlgebraicGeometry.NamikawaParameterSpace` and
  `PaperLib.AlgebraicGeometry.ExtendedParameterSpace`: a finite-dimensional vector space $P$
  equipped with a linear action of a finite Weyl group $W$ (for which $0 \in P$ is a singleton
  $W$-orbit), its orbit quotient $P / W$, fixed subspace, essentiality predicate, and central
  extension $P \times Z$ with canonical equivalences $(P \times Z) / W \simeq (P / W) \times Z$
  and $(P \times Z)^W \simeq P^W \times Z$.
* Concrete genuine witnesses under standard Lean axioms: the symplectic affine plane
  $\mathbb{A}^2_R = \mathrm{Spec}(R[x, y])$ with the standard Darboux Poisson bracket
  $\{x, y\} = 1$ of degree $-2$, a non-conical product grading on $R \times R$, and essential vs.
  trivial Namikawa parameter spaces over fields of characteristic $\neq 2$ and arbitrary fields.

## Main definitions

* `PaperLib.AlgebraicGeometry.IsConicalGrading`,
  `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra`,
  `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.IsNormal`: conical gradings and conical
  Poisson algebras.
* `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.originIdeal`,
  `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.augmentationHom`,
  `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.quotientOriginIdealEquiv`: the irrelevant
  cone-point ideal and augmentation quotient.
* `PaperLib.AlgebraicGeometry.NamikawaParameterSpace`,
  `PaperLib.AlgebraicGeometry.NamikawaParameterSpace.orbitQuotient`,
  `PaperLib.AlgebraicGeometry.NamikawaParameterSpace.fixedSubspace`,
  `PaperLib.AlgebraicGeometry.NamikawaParameterSpace.IsEssential`,
  `PaperLib.AlgebraicGeometry.ExtendedParameterSpace`,
  `PaperLib.AlgebraicGeometry.extendedOrbitQuotientEquiv`,
  `PaperLib.AlgebraicGeometry.extendedFixedSubspaceEquiv`: Namikawa parameter spaces and central
  extensions.
* `PaperLib.AlgebraicGeometry.darbouxBracket`,
  `PaperLib.AlgebraicGeometry.affinePlaneConicalPoisson`,
  `PaperLib.AlgebraicGeometry.trivialProdGrading`,
  `PaperLib.AlgebraicGeometry.signNamikawaSpace`,
  `PaperLib.AlgebraicGeometry.trivialNamikawaSpace`: positive and negative witnesses.

## Main results

* `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.hasPoissonDegree_gradedFiltration`: filtered
  Poisson degree of the ascending grading filtration.
* `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.originIdeal_isMaximal`,
  `PaperLib.AlgebraicGeometry.ConicalPoissonAlgebra.le_originIdeal_of_homogeneous`: maximality and
  uniqueness of the irrelevant origin ideal over a field.
* `PaperLib.AlgebraicGeometry.NamikawaParameterSpace.quotientMk_eq_zeroOrbit_iff`,
  `PaperLib.AlgebraicGeometry.extendedFixedSubspaceEquivOfEssential`: singleton zero orbit and
  fixed-subspace reduction for essential parameter spaces.
* `PaperLib.AlgebraicGeometry.isPoissonBracket_darbouxBracket`,
  `PaperLib.AlgebraicGeometry.not_isConicalGrading_trivialProdGrading`,
  `PaperLib.AlgebraicGeometry.isEssential_signNamikawaSpace`,
  `PaperLib.AlgebraicGeometry.not_isEssential_trivialNamikawaSpace`: witness properties.

## References

* Yoshinori Namikawa, *Flops and Poisson Deformations of Symplectic Varieties*,
  Publ. Res. Inst. Math. Sci. **44** (2008), no. 2, 259–314,
  DOI `10.2977/prims/1210167328`.
* Yoshinori Namikawa, *Poisson deformations of affine symplectic varieties*,
  Duke Math. J. **156** (2010), no. 1, 51–85,
  DOI `10.1215/00127094-2010-066`.
* David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*,
  Springer, 1995, ISBN `978-0-387-94268-1`.
* Winfried Bruns and Jürgen Herzog, *Cohen-Macaulay Rings*,
  Cambridge University Press, 1998, ISBN `0-521-56674-6`.
* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
  Springer, 1972, ISBN `0-387-90053-5`.

## Tags

conical Poisson algebra, symplectic singularity, irrelevant ideal, Namikawa parameter space
-/

public section

universe u v w z

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Conical Gradings and Conical Poisson Algebras -/

section ConicalGrading

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- An $\mathbb{N}$-grading `𝒜 : ℕ → Submodule R A` on a commutative $R$-algebra $A$ is
**conical** if every degree-$0$ element is an $R$-scalar, i.e., $A_0 \subseteq \mathrm{im}(R \to A)$
(which for a graded algebra means $A_0 = R$, corresponding geometrically to a contracting
$\mathbb{G}_m$-action on $\mathrm{Spec}(A)$). -/
def IsConicalGrading (𝒜 : ℕ → Submodule R A) : Prop :=
  ∀ a ∈ 𝒜 0, ∃ r : R, algebraMap R A r = a

/-- Definitional unfolding of `IsConicalGrading`. -/
theorem isConicalGrading_def (𝒜 : ℕ → Submodule R A) :
    IsConicalGrading 𝒜 = (∀ a ∈ 𝒜 0, ∃ r : R, algebraMap R A r = a) := by rfl

/-- Characterization of `IsConicalGrading 𝒜`. -/
@[grind =]
theorem isConicalGrading_iff (𝒜 : ℕ → Submodule R A) :
    IsConicalGrading 𝒜 ↔ ∀ a ∈ 𝒜 0, ∃ r : R, algebraMap R A r = a := by rfl

/-- In any $\mathbb{N}$-graded $R$-algebra, every $R$-scalar lies in degree $0$. -/
theorem algebraMap_mem_grading_zero (𝒜 : ℕ → Submodule R A) [SetLike.GradedOne 𝒜] (r : R) :
    algebraMap R A r ∈ 𝒜 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem (𝒜 0) r SetLike.GradedOne.one_mem

/-- For an $\mathbb{N}$-graded algebra with conical grading, membership in degree $0$ is
equivalent to being in the image of `algebraMap R A`. -/
theorem IsConicalGrading.mem_zero_iff {𝒜 : ℕ → Submodule R A} [SetLike.GradedOne 𝒜]
    (h : IsConicalGrading 𝒜) (a : A) :
    a ∈ 𝒜 0 ↔ ∃ r : R, algebraMap R A r = a :=
  ⟨fun ha ↦ h a ha, fun ⟨r, hr⟩ ↦ hr ▸ algebraMap_mem_grading_zero 𝒜 r⟩

/-- For an $\mathbb{N}$-graded algebra with conical grading, the degree-$0$ piece equals
`(⊥ : Subalgebra R A).toSubmodule`. -/
theorem IsConicalGrading.zero_eq_bot_toSubmodule {𝒜 : ℕ → Submodule R A} [SetLike.GradedOne 𝒜]
    (h : IsConicalGrading 𝒜) :
    𝒜 0 = (⊥ : Subalgebra R A).toSubmodule := by
  ext a
  rw [h.mem_zero_iff, Subalgebra.mem_toSubmodule, Algebra.mem_bot, Set.mem_range]

end ConicalGrading

/-- A **conical Poisson algebra** over a commutative ring $R$ is an $\mathbb{N}$-graded
commutative $R$-algebra $A = \bigoplus_{n \ge 0} A_n$ with $A_0 = R$ equipped with an
$R$-bilinear Poisson bracket of negative homogeneous degree $-d$ ($d \ge 1$). -/
structure ConicalPoissonAlgebra (R : Type u) [CommRing R] : Type (max u (v + 1)) where
  /-- The underlying carrier ring. -/
  Carrier : Type v
  /-- Commutative ring structure on `Carrier`. -/
  commRing : CommRing Carrier
  /-- Commutative $R$-algebra structure on `Carrier`. -/
  algebra : Algebra R Carrier
  /-- The $\mathbb{N}$-grading submodules $A_n \subseteq A$. -/
  grading : ℕ → Submodule R Carrier
  /-- Direct-sum graded-algebra structure on `grading`. -/
  gradedAlgebra : GradedAlgebra grading
  /-- Conicality condition $A_0 = R$. -/
  isConical : IsConicalGrading grading
  /-- The $R$-bilinear Poisson bracket on `Carrier`. -/
  bracket : Carrier →ₗ[R] Carrier →ₗ[R] Carrier
  /-- Proof that `bracket` satisfies alternating, Jacobi, and Leibniz identities. -/
  isPoisson : bracket.IsPoissonBracket
  /-- Positive integer $d \ge 1$ such that the Poisson bracket has homogeneous degree $-d$. -/
  degree : ℕ
  /-- Positivity of the bracket degree shift $d \ge 1$. -/
  one_le_degree : 1 ≤ degree
  /-- Homogeneous brackets vanish when $i + j < d$. -/
  bracket_eq_zero_of_lt :
    ∀ ⦃i j : ℕ⦄ ⦃a b : Carrier⦄, a ∈ grading i → b ∈ grading j → i + j < degree → bracket a b = 0
  /-- Homogeneous brackets land in degree $i + j - d$ when $d \le i + j$. -/
  bracket_mem_grading :
    ∀ ⦃i j : ℕ⦄ ⦃a b : Carrier⦄, a ∈ grading i → b ∈ grading j → degree ≤ i + j →
      bracket a b ∈ grading (i + j - degree)

namespace ConicalPoissonAlgebra

variable {R : Type u} [CommRing R]

/-- Commutative ring instance on the carrier of a `ConicalPoissonAlgebra`. -/
instance instCommRing (A : ConicalPoissonAlgebra.{u, v} R) : CommRing A.Carrier := A.commRing

/-- $R$-algebra instance on the carrier of a `ConicalPoissonAlgebra`. -/
instance instAlgebra (A : ConicalPoissonAlgebra.{u, v} R) : Algebra R A.Carrier := A.algebra

/-- Graded algebra instance on the grading of a `ConicalPoissonAlgebra`. -/
instance instGradedAlgebra (A : ConicalPoissonAlgebra.{u, v} R) : GradedAlgebra A.grading :=
  A.gradedAlgebra

/-- A conical Poisson $R$-algebra is **normal** (an affine normal conical Poisson variety) if it is
finitely generated over $R$, an integral domain, and integrally closed in its fraction field. -/
def IsNormal (A : ConicalPoissonAlgebra.{u, v} R) : Prop :=
  Algebra.FiniteType R A.Carrier ∧ IsDomain A.Carrier ∧ IsIntegrallyClosed A.Carrier

/-- Definitional unfolding of `ConicalPoissonAlgebra.IsNormal`. -/
theorem isNormal_def (A : ConicalPoissonAlgebra.{u, v} R) :
    A.IsNormal =
      (Algebra.FiniteType R A.Carrier ∧ IsDomain A.Carrier ∧ IsIntegrallyClosed A.Carrier) := by
  rfl

/-- Characterization of `ConicalPoissonAlgebra.IsNormal`. -/
@[grind =]
theorem isNormal_iff (A : ConicalPoissonAlgebra.{u, v} R) :
    A.IsNormal ↔
      Algebra.FiniteType R A.Carrier ∧ IsDomain A.Carrier ∧ IsIntegrallyClosed A.Carrier := by
  rfl

/-- A normal conical Poisson algebra is finitely generated over `R`. -/
theorem IsNormal.finiteType {A : ConicalPoissonAlgebra.{u, v} R} (hA : A.IsNormal) :
    Algebra.FiniteType R A.Carrier :=
  hA.1

/-- A normal conical Poisson algebra is an integral domain. -/
theorem IsNormal.isDomain {A : ConicalPoissonAlgebra.{u, v} R} (hA : A.IsNormal) :
    IsDomain A.Carrier :=
  hA.2.1

/-- A normal conical Poisson algebra is integrally closed in its fraction field. -/
theorem IsNormal.isIntegrallyClosed {A : ConicalPoissonAlgebra.{u, v} R} (hA : A.IsNormal) :
    IsIntegrallyClosed A.Carrier :=
  hA.2.2

private lemma gradedFiltration_induction (A : ConicalPoissonAlgebra.{u, v} R) (n : ℕ)
    (P : A.Carrier → Prop) (hmem : ∀ k ≤ n, ∀ x ∈ A.grading k, P x)
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    {a : A.Carrier} (ha : a ∈ Algebra.Filtration.gradedFiltration A.grading n) : P a := by
  rw [Algebra.Filtration.gradedFiltration_def] at ha
  induction ha using Submodule.iSup_induction' with
  | mem k x hx =>
    induction hx using Submodule.iSup_induction' with
    | mem hk y hy => exact hmem k hk y hy
    | zero => exact hzero
    | add _ _ _ _ ih₁ ih₂ => exact hadd _ _ ih₁ ih₂
  | zero => exact hzero
  | add _ _ _ _ ih₁ ih₂ => exact hadd _ _ ih₁ ih₂

private lemma gradedFiltration_induction₂ (A : ConicalPoissonAlgebra.{u, v} R) (i j : ℕ)
    (P : A.Carrier → A.Carrier → Prop)
    (hmem : ∀ k ≤ i, ∀ l ≤ j, ∀ x ∈ A.grading k, ∀ y ∈ A.grading l, P x y)
    (hzero_left : ∀ v, P 0 v) (hadd_left : ∀ x₁ x₂ v, P x₁ v → P x₂ v → P (x₁ + x₂) v)
    (hzero_right : ∀ u, P u 0) (hadd_right : ∀ u y₁ y₂, P u y₁ → P u y₂ → P u (y₁ + y₂))
    {a b : A.Carrier}
    (ha : a ∈ Algebra.Filtration.gradedFiltration A.grading i)
    (hb : b ∈ Algebra.Filtration.gradedFiltration A.grading j) : P a b := by
  refine gradedFiltration_induction A i (fun u ↦ P u b) ?_ (hzero_left b)
    (fun x₁ x₂ hx₁ hx₂ ↦ hadd_left x₁ x₂ b hx₁ hx₂) ha
  intro k hk x hx
  exact gradedFiltration_induction A j (fun v ↦ P x v)
    (fun l hl y hy ↦ hmem k hk l hl x hx y hy) (hzero_right x)
    (fun y₁ y₂ hy₁ hy₂ ↦ hadd_right x y₁ y₂ hy₁ hy₂) hb

/-- The Poisson bracket of a conical Poisson algebra has filtered Poisson degree `A.degree` with
respect to the ascending grading filtration `Algebra.Filtration.gradedFiltration A.grading`. -/
theorem hasPoissonDegree_gradedFiltration (A : ConicalPoissonAlgebra.{u, v} R) :
    Algebra.Filtration.HasPoissonDegree
      (Algebra.Filtration.gradedFiltration A.grading) A.bracket A.degree := by
  rw [Algebra.Filtration.hasPoissonDegree_iff]
  refine ⟨A.one_le_degree, fun i j a b ha hb ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩⟩
  · refine gradedFiltration_induction₂ A i j (fun u v ↦ A.bracket u v = 0)
      (fun k hk l hl x hx y hy ↦ A.bracket_eq_zero_of_lt hx hy (by omega))
      (by simp) (fun x₁ x₂ v h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero])
      (by simp) (fun u y₁ y₂ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]) ha hb
  · refine gradedFiltration_induction₂ A i j
      (fun u v ↦ A.bracket u v ∈ Algebra.Filtration.gradedFiltration A.grading (i + j - A.degree))
      (fun k hk l hl x hx y hy ↦ ?_)
      (by simp only [map_zero, LinearMap.zero_apply, Submodule.zero_mem, implies_true])
      (fun x₁ x₂ v h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h₁ h₂)
      (by simp only [map_zero, Submodule.zero_mem, implies_true])
      (fun u y₁ y₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂) ha hb
    by_cases hkl : k + l < A.degree
    · rw [A.bracket_eq_zero_of_lt hx hy hkl]
      exact Submodule.zero_mem _
    · have hle : A.degree ≤ k + l := Nat.le_of_not_lt hkl
      have hsub : k + l - A.degree ≤ i + j - A.degree := by omega
      rw [Algebra.Filtration.gradedFiltration_def]
      exact Submodule.mem_iSup_of_mem (k + l - A.degree)
        (Submodule.mem_iSup_of_mem hsub (A.bracket_mem_grading hx hy hle))

/-! ### 2. The Irrelevant Origin Ideal and Cone-Point Quotient -/

/-- The **irrelevant origin ideal** $\mathfrak{m}_0 = \bigoplus_{n \ge 1} A_n$ of a conical
Poisson algebra $A$, consisting of all elements whose degree-$0$ homogeneous component vanishes. -/
def originIdeal (A : ConicalPoissonAlgebra.{u, v} R) : Ideal A.Carrier :=
  (HomogeneousIdeal.irrelevant A.grading).toIdeal

/-- Membership characterization for `ConicalPoissonAlgebra.originIdeal`. -/
@[simp, grind =]
theorem mem_originIdeal_iff (A : ConicalPoissonAlgebra.{u, v} R) (a : A.Carrier) :
    a ∈ A.originIdeal ↔ DirectSum.decompose A.grading a 0 = 0 := by
  change a ∈ HomogeneousIdeal.irrelevant A.grading ↔ _
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply, ← Subtype.coe_inj,
    ZeroMemClass.coe_zero]

/-- Definitional unfolding of `ConicalPoissonAlgebra.originIdeal`. -/
theorem originIdeal_def (A : ConicalPoissonAlgebra.{u, v} R) :
    (A.originIdeal : Set A.Carrier) = {a : A.Carrier | DirectSum.decompose A.grading a 0 = 0} :=
  Set.ext A.mem_originIdeal_iff

/-- Every homogeneous element of positive degree $n \ge 1$ lies in `A.originIdeal`. -/
theorem mem_originIdeal_of_mem_grading (A : ConicalPoissonAlgebra.{u, v} R)
    {n : ℕ} (hn : 1 ≤ n) {a : A.Carrier} (ha : a ∈ A.grading n) :
    a ∈ A.originIdeal := by
  rw [mem_originIdeal_iff, DirectSum.decompose_of_mem A.grading ha]
  exact DirectSum.of_eq_of_ne n 0 _ (by omega)

/-- Every element of `A.Carrier` differs from its degree-$0$ component by an element of
`A.originIdeal`. -/
theorem sub_decompose_zero_mem_originIdeal (A : ConicalPoissonAlgebra.{u, v} R) (a : A.Carrier) :
    a - (DirectSum.decompose A.grading a 0 : A.Carrier) ∈ A.originIdeal := by
  rw [mem_originIdeal_iff, DirectSum.decompose_sub, DirectSum.sub_apply]
  apply Subtype.ext
  change (DirectSum.decompose A.grading a 0 : A.Carrier) -
    (DirectSum.decompose A.grading (DirectSum.decompose A.grading a 0 : A.Carrier) 0 : A.Carrier) =
      0
  rw [DirectSum.decompose_of_mem_same A.grading (DirectSum.decompose A.grading a 0).2, sub_self]

/-- Whenever `A.Carrier` is nontrivial, `A.originIdeal` is a proper ideal. -/
theorem originIdeal_ne_top (A : ConicalPoissonAlgebra.{u, v} R) [Nontrivial A.Carrier] :
    A.originIdeal ≠ ⊤ := by
  intro htop
  have h1 : (1 : A.Carrier) ∈ A.originIdeal := by rw [htop]; trivial
  rw [mem_originIdeal_iff] at h1
  have h1' : (DirectSum.decompose A.grading (1 : A.Carrier) 0 : A.Carrier) = 0 :=
    congrArg Subtype.val h1
  have hmem1 : (1 : A.Carrier) ∈ A.grading 0 := SetLike.GradedOne.one_mem
  rw [DirectSum.decompose_of_mem_same A.grading hmem1] at h1'
  exact one_ne_zero h1'

private noncomputable def augmentationFun (A : ConicalPoissonAlgebra.{u, v} R)
    (a : A.Carrier) : R :=
  Classical.choose (A.isConical _ (DirectSum.decompose A.grading a 0).2)

private lemma algebraMap_augmentationFun (A : ConicalPoissonAlgebra.{u, v} R) (a : A.Carrier) :
    algebraMap R A.Carrier (A.augmentationFun a) = GradedRing.projZeroRingHom A.grading a := by
  simpa [augmentationFun, GradedRing.projZeroRingHom_apply] using
    Classical.choose_spec (A.isConical _ (DirectSum.decompose A.grading a 0).2)

/-- The canonical augmentation $R$-algebra homomorphism $\varepsilon : A \to R$ projecting onto the
degree-$0$ component $A_0 = R$, defined whenever `algebraMap R A.Carrier` is injective. -/
noncomputable def augmentationHom (A : ConicalPoissonAlgebra.{u, v} R)
    (hinj : Function.Injective (algebraMap R A.Carrier)) : A.Carrier →ₐ[R] R where
  toFun := A.augmentationFun
  map_one' := hinj (by rw [algebraMap_augmentationFun, map_one, map_one])
  map_mul' a b := hinj <| by
    rw [map_mul, algebraMap_augmentationFun, algebraMap_augmentationFun,
      algebraMap_augmentationFun, map_mul]
  map_zero' := hinj (by rw [map_zero, algebraMap_augmentationFun, map_zero])
  map_add' a b := hinj <| by
    rw [map_add, algebraMap_augmentationFun, algebraMap_augmentationFun,
      algebraMap_augmentationFun, map_add]
  commutes' r := hinj <| by
    rw [algebraMap_augmentationFun, GradedRing.projZeroRingHom_apply,
      DirectSum.decompose_of_mem_same A.grading (algebraMap_mem_grading_zero A.grading r)]
    simp

/-- Characterizing equation of `augmentationHom`: applying `algebraMap R A.Carrier` recovers the
degree-$0$ component of $a$. -/
theorem algebraMap_augmentationHom (A : ConicalPoissonAlgebra.{u, v} R)
    (hinj : Function.Injective (algebraMap R A.Carrier)) (a : A.Carrier) :
    algebraMap R A.Carrier (A.augmentationHom hinj a) =
      (DirectSum.decompose A.grading a 0 : A.Carrier) :=
  Classical.choose_spec (A.isConical _ (DirectSum.decompose A.grading a 0).2)

/-- Characterization of when `A.augmentationHom hinj a = r`. -/
theorem augmentationHom_eq_iff (A : ConicalPoissonAlgebra.{u, v} R)
    (hinj : Function.Injective (algebraMap R A.Carrier)) {a : A.Carrier} {r : R} :
    A.augmentationHom hinj a = r ↔
      (DirectSum.decompose A.grading a 0 : A.Carrier) = algebraMap R A.Carrier r :=
  ⟨fun h ↦ h ▸ (A.algebraMap_augmentationHom hinj a).symm,
    fun h ↦ hinj ((A.algebraMap_augmentationHom hinj a).trans h)⟩

/-- The augmentation homomorphism is a left inverse to `algebraMap R A.Carrier`. -/
theorem augmentationHom_algebraMap (A : ConicalPoissonAlgebra.{u, v} R)
    (hinj : Function.Injective (algebraMap R A.Carrier)) (r : R) :
    A.augmentationHom hinj (algebraMap R A.Carrier r) = r :=
  (A.augmentationHom hinj).commutes r

/-- The augmentation homomorphism is surjective. -/
theorem augmentationHom_surjective (A : ConicalPoissonAlgebra.{u, v} R)
    (hinj : Function.Injective (algebraMap R A.Carrier)) :
    Function.Surjective (A.augmentationHom hinj) :=
  fun r ↦ ⟨algebraMap R A.Carrier r, A.augmentationHom_algebraMap hinj r⟩

/-- The kernel of the augmentation homomorphism is precisely `A.originIdeal`. -/
theorem ker_augmentationHom (A : ConicalPoissonAlgebra.{u, v} R)
    (hinj : Function.Injective (algebraMap R A.Carrier)) :
    RingHom.ker (A.augmentationHom hinj) = A.originIdeal := by
  ext a
  rw [RingHom.mem_ker, mem_originIdeal_iff]
  constructor
  · intro ha
    apply Subtype.ext
    change (DirectSum.decompose A.grading a 0 : A.Carrier) = 0
    rw [← A.algebraMap_augmentationHom hinj a, ha, map_zero]
  · intro ha
    apply hinj
    rw [A.algebraMap_augmentationHom hinj a, map_zero]
    exact congrArg Subtype.val ha

/-- Canonical $R$-algebra isomorphism $A / \mathfrak{m}_0 \simeq_R R$ identifying the quotient by
the irrelevant origin ideal with the base ring $R$. -/
noncomputable def quotientOriginIdealEquiv (A : ConicalPoissonAlgebra.{u, v} R)
    (hinj : Function.Injective (algebraMap R A.Carrier)) :
    (A.Carrier ⧸ A.originIdeal) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R (A.ker_augmentationHom hinj).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (A.augmentationHom_surjective hinj))

/-- Applying `quotientOriginIdealEquiv` to the residue class of $a \in A$ gives
`A.augmentationHom hinj a`. -/
@[simp, grind =]
theorem quotientOriginIdealEquiv_mk (A : ConicalPoissonAlgebra.{u, v} R)
    (hinj : Function.Injective (algebraMap R A.Carrier)) (a : A.Carrier) :
    A.quotientOriginIdealEquiv hinj (Ideal.Quotient.mk A.originIdeal a) =
      A.augmentationHom hinj a := by rfl

/-- Applying the inverse of `quotientOriginIdealEquiv` to $r \in R$ gives the residue class of
`algebraMap R A.Carrier r`. -/
@[simp, grind =]
theorem quotientOriginIdealEquiv_symm_apply (A : ConicalPoissonAlgebra.{u, v} R)
    (hinj : Function.Injective (algebraMap R A.Carrier)) (r : R) :
    (A.quotientOriginIdealEquiv hinj).symm r =
      Ideal.Quotient.mk A.originIdeal (algebraMap R A.Carrier r) := by
  apply (A.quotientOriginIdealEquiv hinj).injective
  simp

/-- Over a field $K$, the irrelevant origin ideal of any nontrivial conical Poisson $K$-algebra is
maximal. -/
theorem originIdeal_isMaximal {K : Type u} [Field K] (A : ConicalPoissonAlgebra.{u, v} K)
    [Nontrivial A.Carrier] : A.originIdeal.IsMaximal := by
  have hinj : Function.Injective (algebraMap K A.Carrier) := RingHom.injective _
  rw [← A.ker_augmentationHom hinj]
  exact RingHom.ker_isMaximal_of_surjective _ (A.augmentationHom_surjective hinj)

/-- Over a field $K$, `A.originIdeal` is the unique maximal homogeneous ideal: every proper
homogeneous ideal $I \subsetneq A$ is contained in `A.originIdeal`. -/
theorem le_originIdeal_of_homogeneous {K : Type u} [Field K] (A : ConicalPoissonAlgebra.{u, v} K)
    {I : Ideal A.Carrier} (hI_ne : I ≠ ⊤)
    (hI_hom : ∀ a ∈ I, ∀ n : ℕ, (DirectSum.decompose A.grading a n : A.Carrier) ∈ I) :
    I ≤ A.originIdeal := by
  intro a ha
  rw [mem_originIdeal_iff]
  have hmem0 : (DirectSum.decompose A.grading a 0 : A.Carrier) ∈ I := hI_hom a ha 0
  obtain ⟨c, hc⟩ := A.isConical _ (DirectSum.decompose A.grading a 0).2
  by_cases hc0 : c = 0
  · apply Subtype.ext
    change (DirectSum.decompose A.grading a 0 : A.Carrier) = 0
    rw [← hc, hc0, map_zero]
  · exfalso
    have hunit : IsUnit (algebraMap K A.Carrier c) := (Ne.isUnit hc0).map (algebraMap K A.Carrier)
    rw [hc] at hunit
    exact hI_ne (Ideal.eq_top_of_isUnit_mem I hmem0 hunit)

end ConicalPoissonAlgebra

/-! ### 3. Namikawa Parameter Spaces and Central Extensions -/

/-- A **Namikawa parameter space** over a field $K$ consists of a finite-dimensional $K$-vector
space $P$ equipped with a $K$-linear action of a finite group $W$ (the Namikawa Weyl group). The
orbit quotient $P / W$ parameterizes filtered quantizations of a conical symplectic variety, with
$0 \in P$ forming a canonical singleton $W$-orbit. -/
structure NamikawaParameterSpace (K : Type u) [Field K] : Type (max u (v + 1) (w + 1)) where
  /-- The underlying parameter vector space $P$. -/
  Space : Type v
  /-- Additive commutative group structure on `Space`. -/
  addCommGroup : AddCommGroup Space
  /-- $K$-vector space structure on `Space`. -/
  module : Module K Space
  /-- Finite-dimensionality of `Space` over $K$. -/
  finiteDimensional : Module.Finite K Space
  /-- The finite Weyl group $W$. -/
  WeylGroup : Type w
  /-- Group structure on `WeylGroup`. -/
  group : Group WeylGroup
  /-- Finiteness of `WeylGroup`. -/
  finiteWeyl : Finite WeylGroup
  /-- Linear (distributive) action of `WeylGroup` on `Space`. -/
  distribMulAction : DistribMulAction WeylGroup Space
  /-- $K$-linearity of the `WeylGroup`-action on `Space`. -/
  smulCommClass : SMulCommClass WeylGroup K Space

namespace NamikawaParameterSpace

variable {K : Type u} [Field K]

/-- Additive commutative group instance on `N.Space`. -/
instance instAddCommGroup (N : NamikawaParameterSpace.{u, v, w} K) : AddCommGroup N.Space :=
  N.addCommGroup

/-- $K$-module instance on `N.Space`. -/
instance instModule (N : NamikawaParameterSpace.{u, v, w} K) : Module K N.Space :=
  N.module

/-- Finite-dimensionality instance on `N.Space`. -/
instance instFiniteDimensional (N : NamikawaParameterSpace.{u, v, w} K) :
    Module.Finite K N.Space :=
  N.finiteDimensional

/-- Group instance on `N.WeylGroup`. -/
instance instGroup (N : NamikawaParameterSpace.{u, v, w} K) : Group N.WeylGroup :=
  N.group

/-- Finiteness instance on `N.WeylGroup`. -/
instance instFiniteWeyl (N : NamikawaParameterSpace.{u, v, w} K) : Finite N.WeylGroup :=
  N.finiteWeyl

/-- Distributive action instance of `N.WeylGroup` on `N.Space`. -/
instance instDistribMulAction (N : NamikawaParameterSpace.{u, v, w} K) :
    DistribMulAction N.WeylGroup N.Space :=
  N.distribMulAction

/-- Scalar-commutativity instance witnessing $K$-linearity of the `N.WeylGroup`-action. -/
instance instSMulCommClass (N : NamikawaParameterSpace.{u, v, w} K) :
    SMulCommClass N.WeylGroup K N.Space :=
  N.smulCommClass

/-- The orbit quotient $P / W$ of a Namikawa parameter space. -/
@[expose] def orbitQuotient (N : NamikawaParameterSpace.{u, v, w} K) : Type v :=
  MulAction.orbitRel.Quotient N.WeylGroup N.Space

/-- Definitional unfolding of `orbitQuotient`. -/
theorem orbitQuotient_def (N : NamikawaParameterSpace.{u, v, w} K) :
    N.orbitQuotient = MulAction.orbitRel.Quotient N.WeylGroup N.Space := by rfl

/-- Canonical quotient projection $P \to P / W$. -/
def quotientMk (N : NamikawaParameterSpace.{u, v, w} K) : N.Space → N.orbitQuotient :=
  Quotient.mk''

/-- Definitional unfolding of `quotientMk` on an element of `N.Space`. -/
theorem quotientMk_def (N : NamikawaParameterSpace.{u, v, w} K) (p : N.Space) :
    N.quotientMk p = Quotient.mk (MulAction.orbitRel N.WeylGroup N.Space) p := by rfl

/-- Surjectivity of `quotientMk`. -/
theorem quotientMk_surjective (N : NamikawaParameterSpace.{u, v, w} K) :
    Function.Surjective N.quotientMk :=
  Quotient.mk''_surjective

/-- Characterization of equality in `N.orbitQuotient`. -/
@[grind =]
theorem quotientMk_eq_iff (N : NamikawaParameterSpace.{u, v, w} K) (p q : N.Space) :
    N.quotientMk p = N.quotientMk q ↔ ∃ g : N.WeylGroup, g • q = p := by
  change Quotient.mk'' p = Quotient.mk'' q ↔ _
  rw [Quotient.eq'']
  exact MulAction.orbitRel_apply

/-- The canonical zero orbit $[0] \in P / W$ corresponding to the canonical quantization
parameter $0 \in P$. -/
def zeroOrbit (N : NamikawaParameterSpace.{u, v, w} K) : N.orbitQuotient :=
  N.quotientMk 0

/-- Definitional unfolding of `zeroOrbit`. -/
theorem zeroOrbit_def (N : NamikawaParameterSpace.{u, v, w} K) :
    N.zeroOrbit = N.quotientMk 0 := by rfl

/-- The zero parameter $0 \in P$ is fixed by every element of the Weyl group. -/
theorem smul_zero (N : NamikawaParameterSpace.{u, v, w} K) (g : N.WeylGroup) :
    g • (0 : N.Space) = 0 :=
  _root_.smul_zero g

/-- The zero parameter forms a singleton $W$-orbit: `[p] = [0]` in $P / W$ if and only if
$p = 0$. -/
@[simp, grind =]
theorem quotientMk_eq_zeroOrbit_iff (N : NamikawaParameterSpace.{u, v, w} K) (p : N.Space) :
    N.quotientMk p = N.zeroOrbit ↔ p = 0 := by
  rw [zeroOrbit_def, quotientMk_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    rw [N.smul_zero g] at hg
    exact hg.symm
  · intro hp
    exact ⟨1, by rw [hp, N.smul_zero 1]⟩

/-- Each Weyl group element $g \in W$ acts as a $K$-linear automorphism of $P$. -/
def linearEquiv (N : NamikawaParameterSpace.{u, v, w} K) (g : N.WeylGroup) :
    N.Space ≃ₗ[K] N.Space :=
  DistribMulAction.toLinearEquiv K N.Space g

/-- Action of `linearEquiv` on an element of `N.Space`. -/
@[simp, grind =]
theorem linearEquiv_apply (N : NamikawaParameterSpace.{u, v, w} K) (g : N.WeylGroup)
    (p : N.Space) : N.linearEquiv g p = g • p := by rfl

/-- The $W$-fixed subspace $P^W \subseteq P$. -/
def fixedSubspace (N : NamikawaParameterSpace.{u, v, w} K) : Submodule K N.Space where
  carrier := {p : N.Space | ∀ g : N.WeylGroup, g • p = p}
  add_mem' {p q} hp hq g := by rw [smul_add, hp g, hq g]
  zero_mem' g := N.smul_zero g
  smul_mem' c {p} hp g := by rw [smul_comm, hp g]

/-- Definitional unfolding of `fixedSubspace`. -/
theorem fixedSubspace_def (N : NamikawaParameterSpace.{u, v, w} K) :
    (N.fixedSubspace : Set N.Space) = {p : N.Space | ∀ g : N.WeylGroup, g • p = p} := by rfl

/-- Membership characterization for `fixedSubspace`. -/
@[grind =]
theorem mem_fixedSubspace_iff (N : NamikawaParameterSpace.{u, v, w} K) (p : N.Space) :
    p ∈ N.fixedSubspace ↔ ∀ g : N.WeylGroup, g • p = p := by rfl

/-- A Namikawa parameter space is **essential** if $0$ is the unique $W$-fixed point in $P$, i.e.,
$P^W = \{0\}$. -/
def IsEssential (N : NamikawaParameterSpace.{u, v, w} K) : Prop :=
  N.fixedSubspace = ⊥

/-- Definitional unfolding of `IsEssential`. -/
theorem isEssential_def (N : NamikawaParameterSpace.{u, v, w} K) :
    N.IsEssential = (N.fixedSubspace = ⊥) := by rfl

/-- Characterization of `IsEssential`: every $W$-fixed vector vanishes. -/
@[grind =]
theorem isEssential_iff (N : NamikawaParameterSpace.{u, v, w} K) :
    N.IsEssential ↔ ∀ p : N.Space, (∀ g : N.WeylGroup, g • p = p) → p = 0 := by
  rw [isEssential_def, Submodule.eq_bot_iff]
  rfl

/-- An essential Namikawa parameter space has no nonzero $W$-fixed vector. -/
theorem IsEssential.eq_zero_of_forall_smul {N : NamikawaParameterSpace.{u, v, w} K}
    (hN : N.IsEssential) {p : N.Space} (hp : ∀ g : N.WeylGroup, g • p = p) : p = 0 :=
  (N.isEssential_iff).mp hN p hp

end NamikawaParameterSpace

/-- The **extended parameter space** $P \times Z$ obtained by adjoining a finite-dimensional
central parameter space $Z$ with trivial $W$-action $g \cdot (p, z) = (g \cdot p, z)$. -/
@[expose] def ExtendedParameterSpace {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z] :
    NamikawaParameterSpace.{u, max v z, w} K :=
  let instDMA : DistribMulAction N.WeylGroup (N.Space × Z) :=
    { smul := fun g x ↦ (g • x.1, x.2)
      one_smul := fun x ↦ Prod.ext (one_smul N.WeylGroup x.1) rfl
      mul_smul := fun g h x ↦ Prod.ext (mul_smul g h x.1) rfl
      smul_zero := fun g ↦ Prod.ext (N.smul_zero g) rfl
      smul_add := fun g x y ↦ Prod.ext (smul_add g x.1 y.1) rfl }
  { Space := N.Space × Z
    addCommGroup := inferInstance
    module := inferInstance
    finiteDimensional := inferInstance
    WeylGroup := N.WeylGroup
    group := N.group
    finiteWeyl := N.finiteWeyl
    distribMulAction := instDMA
    smulCommClass :=
      @SMulCommClass.mk N.WeylGroup K (N.Space × Z) instDMA.toSMul inferInstance
        (fun g c x ↦ Prod.ext (smul_comm g c x.1) rfl) }

/-- Action formula for `ExtendedParameterSpace`: $W$ acts on the first factor and trivially on
$Z$. -/
@[simp, grind =]
theorem extendedParameterSpace_smul {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
    (g : (ExtendedParameterSpace N Z).WeylGroup) (x : (ExtendedParameterSpace N Z).Space) :
    g • x = (N.linearEquiv g x.1, x.2) := by rfl

/-- Canonical bijection $(P \times Z) / W \simeq (P / W) \times Z$ separating the $W$-orbit in
$P$ from the $W$-invariant central parameter in $Z$. -/
def extendedOrbitQuotientEquiv {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z] :
    (ExtendedParameterSpace N Z).orbitQuotient ≃ N.orbitQuotient × Z where
  toFun := Quotient.lift (fun x : N.Space × Z ↦ (N.quotientMk x.1, x.2)) fun x y hxy ↦ by
    rcases MulAction.orbitRel_apply.mp hxy with ⟨g, hg⟩
    exact Prod.ext ((N.quotientMk_eq_iff x.1 y.1).mpr ⟨g, (Prod.mk.inj hg).1⟩)
      (Prod.mk.inj hg).2.symm
  invFun q := Quotient.liftOn q.1
    (fun p : N.Space ↦ (ExtendedParameterSpace N Z).quotientMk (p, q.2))
    fun p₁ p₂ hp ↦ by
      rcases MulAction.orbitRel_apply.mp hp with ⟨g, hg⟩
      exact ((ExtendedParameterSpace N Z).quotientMk_eq_iff (p₁, q.2) (p₂, q.2)).mpr
        ⟨g, Prod.ext hg rfl⟩
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := by
    rcases q with ⟨q₁, z₀⟩
    exact Quotient.inductionOn q₁ fun _ ↦ rfl

/-- Evaluation of `extendedOrbitQuotientEquiv` on a quotient class `[(p, z)]`. -/
@[simp, grind =]
theorem extendedOrbitQuotientEquiv_mk {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z] (p : N.Space) (z₀ : Z) :
    extendedOrbitQuotientEquiv N Z ((ExtendedParameterSpace N Z).quotientMk (p, z₀)) =
      (N.quotientMk p, z₀) := by rfl

/-- Evaluation of the inverse of `extendedOrbitQuotientEquiv` on `([p], z)`. -/
@[simp, grind =]
theorem extendedOrbitQuotientEquiv_symm_mk {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z] (p : N.Space) (z₀ : Z) :
    (extendedOrbitQuotientEquiv N Z).symm (N.quotientMk p, z₀) =
      (ExtendedParameterSpace N Z).quotientMk (p, z₀) := by rfl

/-- `extendedOrbitQuotientEquiv` sends the zero orbit `[(0, 0)]` to `([0], 0)`. -/
@[simp, grind =]
theorem extendedOrbitQuotientEquiv_zeroOrbit {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z] :
    extendedOrbitQuotientEquiv N Z (ExtendedParameterSpace N Z).zeroOrbit =
      (N.zeroOrbit, (0 : Z)) := by rfl

/-- Canonical $K$-linear isomorphism $(P \times Z)^W \simeq_K P^W \times Z$. -/
def extendedFixedSubspaceEquiv {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z] :
    (ExtendedParameterSpace N Z).fixedSubspace ≃ₗ[K] N.fixedSubspace × Z where
  toFun x := (⟨x.1.1, fun g ↦ congrArg Prod.fst (x.2 g)⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), fun g ↦ Prod.ext (y.1.2 g) rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `extendedFixedSubspaceEquiv`. -/
theorem extendedFixedSubspaceEquiv_apply {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
    (x : (ExtendedParameterSpace N Z).fixedSubspace) :
    extendedFixedSubspaceEquiv N Z x =
      (⟨x.1.1, (N.mem_fixedSubspace_iff x.1.1).mpr fun g ↦
        congrArg Prod.fst (((ExtendedParameterSpace N Z).mem_fixedSubspace_iff x.1).mp x.2 g)⟩,
        x.1.2) := by rfl

/-- First coordinate of `extendedFixedSubspaceEquiv`. -/
@[simp, grind =]
theorem extendedFixedSubspaceEquiv_fst_coe {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
    (x : (ExtendedParameterSpace N Z).fixedSubspace) :
    ((extendedFixedSubspaceEquiv N Z x).1 : N.Space) = x.1.1 := by rfl

/-- Second coordinate of `extendedFixedSubspaceEquiv`. -/
@[simp, grind =]
theorem extendedFixedSubspaceEquiv_snd {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
    (x : (ExtendedParameterSpace N Z).fixedSubspace) :
    (extendedFixedSubspaceEquiv N Z x).2 = x.1.2 := by rfl

/-- Evaluation of `(extendedFixedSubspaceEquiv N Z).symm`. -/
@[simp, grind =]
theorem extendedFixedSubspaceEquiv_symm_apply {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
    (y : N.fixedSubspace × Z) :
    (extendedFixedSubspaceEquiv N Z).symm y =
      ⟨(y.1.1, y.2), ((ExtendedParameterSpace N Z).mem_fixedSubspace_iff (y.1.1, y.2)).mpr fun g ↦
        Prod.ext ((N.mem_fixedSubspace_iff y.1.1).mp y.1.2 g) rfl⟩ := by rfl

/-- When $N$ is essential ($P^W = 0$), the $W$-fixed subspace of `ExtendedParameterSpace N Z` is
canonically $K$-linearly isomorphic to $Z$. -/
def extendedFixedSubspaceEquivOfEssential {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (hN : N.IsEssential) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z] :
    (ExtendedParameterSpace N Z).fixedSubspace ≃ₗ[K] Z where
  toFun x := x.1.2
  invFun z₀ := ⟨(0, z₀), fun g ↦ Prod.ext (N.smul_zero g) rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact (hN.eq_zero_of_forall_smul fun g ↦ congrArg Prod.fst (x.2 g)).symm
    · rfl
  right_inv _ := rfl

/-- Evaluation of `extendedFixedSubspaceEquivOfEssential`. -/
@[simp, grind =]
theorem extendedFixedSubspaceEquivOfEssential_apply {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (hN : N.IsEssential) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
    (x : (ExtendedParameterSpace N Z).fixedSubspace) :
    extendedFixedSubspaceEquivOfEssential N hN Z x = x.1.2 := by rfl

/-- Evaluation of `(extendedFixedSubspaceEquivOfEssential N hN Z).symm`. -/
@[simp, grind =]
theorem extendedFixedSubspaceEquivOfEssential_symm_apply {K : Type u} [Field K]
    (N : NamikawaParameterSpace.{u, v, w} K) (hN : N.IsEssential) (Z : Type z)
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z] (z₀ : Z) :
    (extendedFixedSubspaceEquivOfEssential N hN Z).symm z₀ =
      ⟨(0, z₀), ((ExtendedParameterSpace N Z).mem_fixedSubspace_iff (0, z₀)).mpr fun g ↦
        Prod.ext (N.smul_zero g) rfl⟩ := by rfl

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Every polynomial ring $R[X_\sigma]$ has a conical standard total-degree grading. -/
theorem isConicalGrading_mvPolynomial (σ : Type*) (R : Type u) [CommRing R] :
    IsConicalGrading (MvPolynomial.homogeneousSubmodule σ R) := by
  intro _ hp
  rwa [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_range] at hp

private lemma isHomogeneous_pderiv_of_zero {R : Type u} [CommRing R] (i : Fin 2)
    {f : MvPolynomial (Fin 2) R} (hf : f.IsHomogeneous 0) :
    MvPolynomial.pderiv i f = 0 := by
  obtain ⟨r, hr⟩ := isConicalGrading_mvPolynomial (Fin 2) R f hf
  rw [← hr, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C]

private lemma isHomogeneous_pderiv_succ {R : Type u} [CommRing R] (i : Fin 2)
    {n : ℕ} {f : MvPolynomial (Fin 2) R} (hf : f.IsHomogeneous (n + 1)) :
    (MvPolynomial.pderiv i f).IsHomogeneous n := by
  intro d hd
  rw [MvPolynomial.coeff_pderiv] at hd
  have hcoeff : f.coeff (d + Finsupp.single i 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hd
    exact hd rfl
  have hdeg := hf hcoeff
  rw [map_add] at hdeg
  have hsingle : Finsupp.weight 1 (Finsupp.single i 1) = 1 := by
    simp [Finsupp.weight_apply]
  rw [hsingle] at hdeg
  omega

/-- The standard **Darboux Poisson bracket** on the affine plane $R[X_0, X_1]$:
$\{f, g\} = \frac{\partial f}{\partial X_0} \frac{\partial g}{\partial X_1} -
\frac{\partial f}{\partial X_1} \frac{\partial g}{\partial X_0}$. -/
noncomputable def darbouxBracket (R : Type u) [CommRing R] :
    MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R :=
  LinearMap.mk₂ R
    (fun f g ↦ MvPolynomial.pderiv (0 : Fin 2) f * MvPolynomial.pderiv (1 : Fin 2) g -
      MvPolynomial.pderiv (1 : Fin 2) f * MvPolynomial.pderiv (0 : Fin 2) g)
    (fun f₁ f₂ g ↦ by simp only [map_add]; ring)
    (fun r f g ↦ by
      rw [(MvPolynomial.pderiv (0 : Fin 2)).map_smul, (MvPolynomial.pderiv (1 : Fin 2)).map_smul,
        smul_mul_assoc, smul_mul_assoc, smul_sub])
    (fun f g₁ g₂ ↦ by simp only [map_add]; ring)
    (fun r f g ↦ by
      rw [(MvPolynomial.pderiv (0 : Fin 2)).map_smul, (MvPolynomial.pderiv (1 : Fin 2)).map_smul,
        mul_smul_comm, mul_smul_comm, smul_sub])

/-- Evaluation formula for `darbouxBracket`. -/
@[simp, grind =]
theorem darbouxBracket_apply (R : Type u) [CommRing R] (f g : MvPolynomial (Fin 2) R) :
    darbouxBracket R f g =
      MvPolynomial.pderiv (0 : Fin 2) f * MvPolynomial.pderiv (1 : Fin 2) g -
        MvPolynomial.pderiv (1 : Fin 2) f * MvPolynomial.pderiv (0 : Fin 2) g := by rfl

/-- The canonical coordinate bracket $\{X_0, X_1\} = 1$ on $\mathbb{A}^2_R$. -/
theorem darbouxBracket_X_zero_X_one (R : Type u) [CommRing R] :
    darbouxBracket R (MvPolynomial.X 0) (MvPolynomial.X 1) = 1 := by
  simp [darbouxBracket_apply]

/-- Over any nontrivial commutative ring $R$, the Darboux Poisson bracket is nonzero. -/
theorem darbouxBracket_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    darbouxBracket R ≠ 0 := by
  intro h0
  have h1 : darbouxBracket R (MvPolynomial.X 0) (MvPolynomial.X 1) = 0 := by
    rw [h0]; rfl
  rw [darbouxBracket_X_zero_X_one] at h1
  exact one_ne_zero h1

/-- The Darboux bracket is a genuine Poisson bracket on $R[X_0, X_1]$. -/
theorem isPoissonBracket_darbouxBracket (R : Type u) [CommRing R] :
    (darbouxBracket R).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ by simp only [darbouxBracket_apply]; ring, ?_, ?_⟩
  · intro f g h
    simp only [darbouxBracket_apply, map_sub, Derivation.leibniz, smul_eq_mul]
    rw [MvPolynomial.pderiv_comm 0 1 f, MvPolynomial.pderiv_comm 0 1 g,
      MvPolynomial.pderiv_comm 0 1 h]
    ring
  · intro f g h
    simp only [darbouxBracket_apply, Derivation.leibniz, smul_eq_mul]
    ring

/-- Positive witness: the symplectic affine plane $\mathbb{A}^2_R = \mathrm{Spec}(R[X_0, X_1])$
with standard total-degree grading and Darboux Poisson bracket of degree $-2$. -/
@[expose] noncomputable def affinePlaneConicalPoisson (R : Type u) [CommRing R] :
    ConicalPoissonAlgebra.{u, u} R where
  Carrier := MvPolynomial (Fin 2) R
  commRing := inferInstance
  algebra := inferInstance
  grading := MvPolynomial.homogeneousSubmodule (Fin 2) R
  gradedAlgebra := MvPolynomial.gradedAlgebra
  isConical := isConicalGrading_mvPolynomial (Fin 2) R
  bracket := darbouxBracket R
  isPoisson := isPoissonBracket_darbouxBracket R
  degree := 2
  one_le_degree := by decide
  bracket_eq_zero_of_lt := fun {i j a b} ha hb hij ↦ by
    rcases i with _ | i
    · rw [darbouxBracket_apply, isHomogeneous_pderiv_of_zero 0 ha,
        isHomogeneous_pderiv_of_zero 1 ha]
      ring
    · rcases j with _ | j
      · rw [darbouxBracket_apply, isHomogeneous_pderiv_of_zero 0 hb,
          isHomogeneous_pderiv_of_zero 1 hb]
        ring
      · omega
  bracket_mem_grading := fun {i j a b} ha hb hij ↦ by
    rcases i with _ | i
    · rw [darbouxBracket_apply, isHomogeneous_pderiv_of_zero 0 ha,
        isHomogeneous_pderiv_of_zero 1 ha]
      simp
    · rcases j with _ | j
      · rw [darbouxBracket_apply, isHomogeneous_pderiv_of_zero 0 hb,
          isHomogeneous_pderiv_of_zero 1 hb]
        simp
      · have heq : i + 1 + (j + 1) - 2 = i + j := by omega
        rw [heq, darbouxBracket_apply]
        exact Submodule.sub_mem _
          ((isHomogeneous_pderiv_succ 0 ha).mul (isHomogeneous_pderiv_succ 1 hb))
          ((isHomogeneous_pderiv_succ 1 ha).mul (isHomogeneous_pderiv_succ 0 hb))

/-- Over any field $K$, the irrelevant origin ideal of `affinePlaneConicalPoisson K` is maximal. -/
theorem affinePlaneConicalPoisson_originIdeal_isMaximal (K : Type u) [Field K] :
    (affinePlaneConicalPoisson K).originIdeal.IsMaximal := by
  have : Nontrivial (affinePlaneConicalPoisson K).Carrier :=
    show Nontrivial (MvPolynomial (Fin 2) K) from inferInstance
  exact (affinePlaneConicalPoisson K).originIdeal_isMaximal

/-- Trivial degree-$0$ grading on the product ring $R \times R$: degree $0$ is all of $R \times R$
and positive degrees vanish. -/
def trivialProdGrading (R : Type u) [CommRing R] : ℕ → Submodule R (R × R)
  | 0 => ⊤
  | _ + 1 => ⊥

/-- Definitional unfolding of `trivialProdGrading`. -/
theorem trivialProdGrading_def (R : Type u) [CommRing R] (n : ℕ) :
    trivialProdGrading R n = match n with | 0 => ⊤ | _ + 1 => ⊥ := by rfl

/-- Degree-$0$ component of `trivialProdGrading R`. -/
@[simp, grind =]
theorem trivialProdGrading_zero (R : Type u) [CommRing R] :
    trivialProdGrading R 0 = ⊤ := by rfl

/-- Positive-degree components of `trivialProdGrading R` vanish. -/
@[simp, grind =]
theorem trivialProdGrading_succ (R : Type u) [CommRing R] (n : ℕ) :
    trivialProdGrading R (n + 1) = ⊥ := by rfl

/-- Negative witness: over any nontrivial commutative ring $R$, the product grading
`trivialProdGrading R` on $R \times R$ is not conical. -/
theorem not_isConicalGrading_trivialProdGrading (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsConicalGrading (trivialProdGrading R) := by
  intro hcon
  obtain ⟨r, hr⟩ := hcon ((1 : R), (0 : R)) (by simp)
  have h1 : r = 1 := congrArg Prod.fst hr
  have h0 : r = 0 := congrArg Prod.snd hr
  exact one_ne_zero (h1.symm.trans h0)

/-- Positive essential Namikawa parameter space witness: the sign action of $\mathbb{Z}^\times$ on
$K$ (which is essential whenever $\mathrm{char}(K) \neq 2$, in particular over $\mathbb{Q}$). -/
@[expose] def signNamikawaSpace (K : Type u) [Field K] : NamikawaParameterSpace.{u, u, 0} K where
  Space := K
  addCommGroup := inferInstance
  module := inferInstance
  finiteDimensional := inferInstance
  WeylGroup := ℤˣ
  group := inferInstance
  finiteWeyl := inferInstance
  distribMulAction := inferInstance
  smulCommClass := inferInstance

/-- Whenever `2 ≠ 0` in `K`, `signNamikawaSpace K` is essential: `0` is the unique fixed point
of the $\mathbb{Z}^\times$-sign action. -/
theorem isEssential_signNamikawaSpace (K : Type u) [Field K] [NeZero (2 : K)] :
    (signNamikawaSpace K).IsEssential := by
  rw [NamikawaParameterSpace.isEssential_iff]
  intro q hq
  let x : K := q
  have hneg : (-1 : ℤˣ) • x = x := hq (-1 : ℤˣ)
  have hneg' : -x = x := by
    simpa [Units.smul_def, neg_smul, one_smul] using hneg
  have h2 : (2 : K) * x = 0 := by
    calc (2 : K) * x = x + x := two_mul x
      _ = x + -x := by rw [hneg']
      _ = 0 := add_neg_cancel x
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))

/-- Over $\mathbb{Q}$, `signNamikawaSpace ℚ` is essential: $0$ is the unique fixed point of the
$\mathbb{Z}^\times$-sign action. -/
theorem isEssential_signNamikawaSpace_rat : (signNamikawaSpace ℚ).IsEssential :=
  isEssential_signNamikawaSpace ℚ

/-- Negative non-essential Namikawa parameter space witness: the trivial group acting trivially on
$K$. -/
@[expose] def trivialNamikawaSpace (K : Type u) [Field K] :
    NamikawaParameterSpace.{u, u, 0} K where
  Space := K
  addCommGroup := inferInstance
  module := inferInstance
  finiteDimensional := inferInstance
  WeylGroup := PUnit
  group := inferInstance
  finiteWeyl := inferInstance
  distribMulAction :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  smulCommClass := { smul_comm := fun _ _ _ ↦ rfl }

/-- Over any field $K$, `trivialNamikawaSpace K` is not essential because $1 \neq 0$ is fixed. -/
theorem not_isEssential_trivialNamikawaSpace (K : Type u) [Field K] :
    ¬ (trivialNamikawaSpace K).IsEssential := by
  rw [NamikawaParameterSpace.isEssential_iff]
  intro h
  have h1 : ((1 : K) : (trivialNamikawaSpace K).Space) = 0 :=
    h ((1 : K) : (trivialNamikawaSpace K).Space) (fun _ ↦ rfl)
  exact one_ne_zero h1

end Witnesses

end PaperLib.AlgebraicGeometry

end
