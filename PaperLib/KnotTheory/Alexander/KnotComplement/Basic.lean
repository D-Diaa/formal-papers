module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import Mathlib.Topology.Homotopy.LocallyContractible
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.AlgebraicTopology.Singular.JordanBrouwer
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Geometry.Manifold.LocallyContractible
public import TauCeti.KnotTheory.SmoothCircle

import Mathlib.Algebra.Module.CharacterModule
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Localization.Module
import TauCeti.Analysis.Complex.Circle

/-!
# Connectivity, Singular Homology, and Homological Double-Commutator Criterion for Knot Complements

Unconditional theory (under standard Lean axioms) for complements of embedded circles
$K \colon S^1 \hookrightarrow S^3$ in the unit $3$-sphere $S^3 \subset \mathbb{R}^4$:

1. Point-set and local homotopy properties of $X_K = S^3 \setminus K(S^1)$: openness, nonemptiness,
   path-connectedness, local path-connectedness, strong local contractibility, and semilocal simple
   connectedness (`prop:knot-complement-connectivity`).
2. Reduced and ordinary singular homology of $X_K$: $\widetilde{H}_i(X_K; M) = 0$ for $i \neq 1$,
   $\widetilde{H}_1(X_K; M) \cong M$, and $H_q(X_K; R) = 0$ for all $q \ge 2$
   (`prop:knot-complement-higher-homology`).
3. Homological double-commutator criterion for cyclic semidirect products
   $G \rtimes_\sigma \mathbb{Z}$: vanishing (respectively torsion) of
   $H_2(G \rtimes_\sigma \mathbb{Z}; \mathbb{Z})$ forces every $\sigma$-fixed element $l_0 \in G$
   to lie in $[G, G]$ (respectively $l_0^r \in [G, G]$ for some $r \ge 1$)
   (`prop:homological-double-commutator`).

## Main declarations

In `PaperLib.KnotTheory.Alexander.KnotComplement`:
- `isZero_reducedSingularHomology_sphere3_one`, `isZero_reducedSingularHomology_sphere3_two`,
  `isZero_reducedSingularHomology_compl_range_circle_sphere3`,
  `reducedSingularHomologyOneComplRangeCircleSphere3Iso`,
  `isZero_singularHomology_compl_range_circle_sphere3`:
  reduced and ordinary singular homology computations for circle complements in $S^3$.
- `isOpen_compl_range_circle_sphere3`, `nonempty_compl_range_circle_sphere3`,
  `pathConnectedSpace_compl_range_circle_sphere3`,
  `stronglyLocallyContractibleSpace_compl_range_circle_sphere3`,
  `locallyPathConnectedSpace_compl_range_circle_sphere3`,
  `semilocallySimplyConnectedSpace_compl_range_circle_sphere3`:
  connectivity and local homotopy properties of circle complements in $S^3$.
- `exists_coboundary_of_cocycle_of_isZero_two`, `exists_coboundary_of_cocycle_of_isTorsion_two`,
  `exists_coboundary_of_isZero_groupHomology_two`,
  `exists_coboundary_of_isTorsion_groupHomology_two`,
  `mem_commutator_of_fixed_of_isZero_groupHomology_two`,
  `exists_pow_mem_commutator_of_fixed_of_isTorsion_groupHomology_two`:
  homological coboundary surjectivity and commutator membership for $G \rtimes_\sigma \mathbb{Z}$.

In `PaperLib.KnotTheory.Alexander.KnotComplement.SmoothCircleEmbedding`:
- `isOpen_compl_range`, `nonempty_compl_range`, `pathConnectedSpace_compl_range`,
  `stronglyLocallyContractibleSpace_compl_range`, `locallyPathConnectedSpace_compl_range`,
  `semilocallySimplyConnectedSpace_compl_range`, `isZero_singularHomology_compl_range`:
  specializations to smooth knots $K \colon S^1 \hookrightarrow S^3$.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 2B.1(b),
  ISBN `0-521-79540-0`.
- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series 7, Publish or Perish, 1976,
  ISBN `0-914098-16-0`.
- R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Graduate Texts in Mathematics 57,
  Springer-Verlag, 1977, `doi:10.1007/978-1-4612-9935-6`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  `doi:10.1017/cbo9781139644136`.
-/

public section

namespace PaperLib.KnotTheory.Alexander.KnotComplement

open CategoryTheory Limits AlgebraicTopology Metric Set Topology TauCeti
open scoped Manifold

/-! ### Reduced and Ordinary Singular Homology of Circle Complements in $S^3$ -/

section Sphere3Homology

/-- Reduced first singular homology of the unit $3$-sphere $S^3 \subset \mathbb{R}^4$ vanishes. -/
theorem isZero_reducedSingularHomology_sphere3_one :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ) (n := 3)
    (by simp) (by decide)

/-- Reduced second singular homology of the unit $3$-sphere $S^3 \subset \mathbb{R}^4$ vanishes. -/
theorem isZero_reducedSingularHomology_sphere3_two :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
  isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℤ ℤ) (n := 3)
    (by simp) (by decide)

/-- For a continuous injective map $K \colon S^1 \to S^3$, the reduced singular homology
$\widetilde{H}_i(S^3 \setminus K(S^1); M)$ vanishes in every degree $i \neq 1$. -/
theorem isZero_reducedSingularHomology_compl_range_circle_sphere3
    {R : Type} [Ring R] (M : ModuleCat.{0} R)
    {K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Continuous K) (hi : Function.Injective K) {i : ℕ} (hi1 : i ≠ 1) :
    IsZero ((reducedSingularHomologyFunctor M i).obj (TopCat.of ↥(range K)ᶜ)) := by
  let h : sphere (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    K ∘ Circle.homeomorphSphere.symm
  have hrange : range h = range K := Circle.homeomorphSphere.symm.surjective.range_comp K
  have hzero : IsZero ((reducedSingularHomologyFunctor M i).obj (TopCat.of ↥(range h)ᶜ)) :=
    isZero_reducedSingularHomologyFunctor_sphere_compl_range_sphere M (n := 3)
      (by simp) (hc.comp Circle.homeomorphSphere.symm.continuous)
      (hi.comp Circle.homeomorphSphere.symm.injective) (by rw [Complex.finrank_real_complex]; omega)
  exact hzero.of_iso ((reducedSingularHomologyFunctor M i).mapIso
    (TopCat.isoOfHomeo (Homeomorph.setCongr (congrArg compl hrange)))).symm

/-- For a continuous injective map $K \colon S^1 \to S^3$, the first reduced singular homology
$\widetilde{H}_1(S^3 \setminus K(S^1); M)$ is isomorphic to $M$. -/
noncomputable def reducedSingularHomologyOneComplRangeCircleSphere3Iso
    {R : Type} [Ring R] (M : ModuleCat.{0} R)
    {K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Continuous K) (hi : Function.Injective K) :
    (reducedSingularHomologyFunctor M 1).obj (TopCat.of ↥(range K)ᶜ) ≅ M := by
  let h : sphere (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    K ∘ Circle.homeomorphSphere.symm
  have hrange : range h = range K := Circle.homeomorphSphere.symm.surjective.range_comp K
  exact (reducedSingularHomologyFunctor M 1).mapIso
      (TopCat.isoOfHomeo (Homeomorph.setCongr (congrArg compl hrange.symm))) ≪≫
    reducedSingularHomologySphereComplRangeSphereIso M (i := 1)
      (by rw [Complex.finrank_real_complex]; simp)
      (hc.comp Circle.homeomorphSphere.symm.continuous)
      (hi.comp Circle.homeomorphSphere.symm.injective)

/-- For every ring $R$ and every degree $q \ge 2$, the ordinary singular homology
$H_q(S^3 \setminus K(S^1); R)$ vanishes for any continuous injective $K \colon S^1 \to S^3$. -/
theorem isZero_singularHomology_compl_range_circle_sphere3
    (R : Type) [Ring R] {K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Continuous K) (hi : Function.Injective K) {q : ℕ} (hq : 2 ≤ q) :
    IsZero (((singularChains R).obj (TopCat.of ↥(range K)ᶜ)).homology q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hred : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of R R) (k + 2)).obj
      (TopCat.of ↥(range K)ᶜ)) :=
    isZero_reducedSingularHomology_compl_range_circle_sphere3 (ModuleCat.of R R) hc hi (by omega)
  exact hred.of_iso ((reducedSingularHomologySuccIso (ModuleCat.of R R) (k + 1)).app
    (TopCat.of ↥(range K)ᶜ)).symm

end Sphere3Homology

/-! ### Connectivity and Local Contractibility of Circle Complements in $S^3$ -/

section Connectivity

/-- The complement of the image of any continuous circle map in $S^3$ is open. -/
theorem isOpen_compl_range_circle_sphere3
    {K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : Continuous K) :
    IsOpen ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  (isCompact_range hc).isClosed.isOpen_compl

/-- The complement of any continuous injective circle $K \colon S^1 \to S^3$ is nonempty. -/
theorem nonempty_compl_range_circle_sphere3
    {K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Continuous K) (hi : Function.Injective K) :
    Nonempty ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
      (TopCat.of ↥(range K)ᶜ)) :=
    isZero_reducedSingularHomologyFunctor_of_isEmpty (ModuleCat.of ℤ ℤ) _ 1
  have hZ : IsZero (ModuleCat.of ℤ ℤ) :=
    h0.of_iso
      (reducedSingularHomologyOneComplRangeCircleSphere3Iso (ModuleCat.of ℤ ℤ) hc hi).symm
  exact not_subsingleton ℤ (ModuleCat.subsingleton_of_isZero hZ)

/-- The complement of any continuous injective circle $K \colon S^1 \to S^3$ is path-connected. -/
theorem pathConnectedSpace_compl_range_circle_sphere3
    {K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Continuous K) (hi : Function.Injective K) :
    PathConnectedSpace ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have : Nonempty ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    nonempty_compl_range_circle_sphere3 hc hi
  exact pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero (K := ℤ)
    (isZero_reducedSingularHomology_compl_range_circle_sphere3 (ModuleCat.of ℤ ℤ) hc hi
      zero_ne_one)

/-- The complement of any continuous circle in $S^3$ is strongly locally contractible. -/
theorem stronglyLocallyContractibleSpace_compl_range_circle_sphere3
    {K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : Continuous K) :
    StronglyLocallyContractibleSpace
      ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have := (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))).stronglyLocallyContractibleSpace
  have : StronglyLocallyContractibleSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.stronglyLocallyContractibleSpace (H := EuclideanSpace ℝ (Fin 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  exact (isOpen_compl_range_circle_sphere3 hc).stronglyLocallyContractibleSpace

/-- The complement of any continuous circle in $S^3$ is locally path-connected. -/
theorem locallyPathConnectedSpace_compl_range_circle_sphere3
    {K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : Continuous K) :
    LocallyPathConnectedSpace ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have := stronglyLocallyContractibleSpace_compl_range_circle_sphere3 hc
  infer_instance

/-- The complement of any continuous circle in $S^3$ is semilocally simply connected. -/
theorem semilocallySimplyConnectedSpace_compl_range_circle_sphere3
    {K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : Continuous K) :
    SemilocallySimplyConnectedSpace
      ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have := stronglyLocallyContractibleSpace_compl_range_circle_sphere3 hc
  infer_instance

end Connectivity

namespace SmoothCircleEmbedding

variable (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- The complement of a smooth knot in $S^3$ is open. -/
theorem isOpen_compl_range :
    IsOpen ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  isOpen_compl_range_circle_sphere3 K.toContinuousMap.continuous

/-- The complement of a smooth knot in $S^3$ is nonempty. -/
theorem nonempty_compl_range :
    Nonempty ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  nonempty_compl_range_circle_sphere3 K.toContinuousMap.continuous
    K.isSmoothEmbedding_toFun.isEmbedding.injective

/-- The complement of a smooth knot in $S^3$ is path-connected. -/
theorem pathConnectedSpace_compl_range :
    PathConnectedSpace ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  pathConnectedSpace_compl_range_circle_sphere3 K.toContinuousMap.continuous
    K.isSmoothEmbedding_toFun.isEmbedding.injective

/-- The complement of a smooth knot in $S^3$ is strongly locally contractible. -/
theorem stronglyLocallyContractibleSpace_compl_range :
    StronglyLocallyContractibleSpace
      ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  stronglyLocallyContractibleSpace_compl_range_circle_sphere3 K.toContinuousMap.continuous

/-- The complement of a smooth knot in $S^3$ is locally path-connected. -/
theorem locallyPathConnectedSpace_compl_range :
    LocallyPathConnectedSpace ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  locallyPathConnectedSpace_compl_range_circle_sphere3 K.toContinuousMap.continuous

/-- The complement of a smooth knot in $S^3$ is semilocally simply connected. -/
theorem semilocallySimplyConnectedSpace_compl_range :
    SemilocallySimplyConnectedSpace
      ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  semilocallySimplyConnectedSpace_compl_range_circle_sphere3 K.toContinuousMap.continuous

/-- Higher ordinary singular homology $H_q(S^3 \setminus K(S^1); R)$ vanishes for $q \ge 2$. -/
theorem isZero_singularHomology_compl_range (R : Type) [Ring R] {q : ℕ} (hq : 2 ≤ q) :
    IsZero (((singularChains R).obj (TopCat.of ↥(range K)ᶜ)).homology q) :=
  isZero_singularHomology_compl_range_circle_sphere3 R K.toContinuousMap.continuous
    K.isSmoothEmbedding_toFun.isEmbedding.injective hq

end SmoothCircleEmbedding

/-! ### Homological Double-Commutator Criterion for Cyclic Semidirect Products -/

section GroupHomologyCoboundary

/-- Universal Coefficient $2$-cocycle triviality into divisible abelian groups: if
$H_2(G; \mathbb{Z}) = 0$, every inhomogeneous $2$-cocycle $c \colon G \times G \to D$ into a
$\mathbb{Z}$-divisible abelian group $D$ is a $2$-coboundary. -/
theorem exists_coboundary_of_cocycle_of_isZero_two
    {G : Type} [Group G] {D : Type*} [AddCommGroup D] [DivisibleBy D ℤ]
    (hH2 : IsZero (groupHomology (Rep.trivial ℤ G ℤ) 2)) (c : G × G → D)
    (hc : ∀ g₁ g₂ g₃ : G, c (g₂, g₃) - c (g₁ * g₂, g₃) + c (g₁, g₂ * g₃) - c (g₁, g₂) = 0) :
    ∃ b : G → D, ∀ g₁ g₂ : G, b g₂ - b (g₁ * g₂) + b g₁ = c (g₁, g₂) := by
  let A₀ : Rep ℤ G := Rep.trivial ℤ G ℤ
  let d₂ : (G × G →₀ A₀) →ₗ[ℤ] (G →₀ A₀) := (groupHomology.d₂₁ A₀).hom
  let d₃ : (G × G × G →₀ A₀) →ₗ[ℤ] (G × G →₀ A₀) := (groupHomology.d₃₂ A₀).hom
  let Φ : (G × G →₀ A₀) →ₗ[ℤ] D := Finsupp.lift D ℤ (G × G) c
  have hΦ_d₃ : Φ ∘ₗ d₃ = 0 := Finsupp.lhom_ext' fun ⟨g₁, g₂, g₃⟩ ↦ LinearMap.ext_ring <| by
    change Φ (d₃ (Finsupp.single (g₁, g₂, g₃) (1 : ℤ))) = 0
    have hd₃ := groupHomology.d₃₂_single (A := A₀) (g₁, g₂, g₃) (1 : ℤ)
    rw [Representation.isTrivial_apply] at hd₃
    rw [hd₃, map_sub, map_add, map_sub]
    simpa [Φ] using hc g₁ g₂ g₃
  have hsub : Subsingleton (groupHomology A₀ 2) := ModuleCat.subsingleton_of_isZero hH2
  have hker : LinearMap.ker d₂ ≤ LinearMap.ker Φ := fun z hz ↦ by
    have hzero : groupHomology.H2π A₀ ⟨z, hz⟩ = 0 := Subsingleton.elim _ _
    obtain ⟨w, hw⟩ := (groupHomology.H2π_eq_zero_iff ⟨z, hz⟩).mp hzero
    have hw' : d₃ w = z := hw
    rw [LinearMap.mem_ker, ← hw']
    exact LinearMap.congr_fun hΦ_d₃ w
  let ψ₀ : LinearMap.range d₂ →ₗ[ℤ] D :=
    Submodule.liftQ (LinearMap.ker d₂) Φ hker ∘ₗ d₂.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible D).extension_property
    (LinearMap.range d₂).subtype Subtype.val_injective ψ₀
  refine ⟨fun g ↦ ψ (Finsupp.single g (1 : ℤ)), fun g₁ g₂ ↦ ?_⟩
  have hψd (x : G × G →₀ A₀) : ψ (d₂ x) = Φ x := by
    change (ψ ∘ₗ (LinearMap.range d₂).subtype) (d₂.rangeRestrict x) = Φ x
    have hq : d₂.quotKerEquivRange.symm (d₂.rangeRestrict x) = Submodule.Quotient.mk x :=
      d₂.quotKerEquivRange.symm_apply_eq.mpr rfl
    rw [hψ]
    simp [ψ₀, hq]
  have hd₂ := groupHomology.d₂₁_single (A := A₀) (g₁, g₂) (1 : ℤ)
  rw [Representation.isTrivial_apply] at hd₂
  have key := hψd (Finsupp.single (g₁, g₂) (1 : ℤ))
  rw [hd₂, map_add, map_sub] at key
  simpa [Φ] using key

/-- Universal Coefficient $2$-cocycle triviality into $\mathbb{Q}$-vector spaces: if
$H_2(G; \mathbb{Z})$ is $\mathbb{Z}$-torsion, every inhomogeneous $2$-cocycle
$c \colon G \times G \to V$ into a $\mathbb{Q}$-vector space $V$ is a $2$-coboundary. -/
theorem exists_coboundary_of_cocycle_of_isTorsion_two
    {G : Type} [Group G] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (hH2 : Module.IsTorsion ℤ (groupHomology (Rep.trivial ℤ G ℤ) 2)) (c : G × G → V)
    (hc : ∀ g₁ g₂ g₃ : G, c (g₂, g₃) - c (g₁ * g₂, g₃) + c (g₁, g₂ * g₃) - c (g₁, g₂) = 0) :
    ∃ b : G → V, ∀ g₁ g₂ : G, b g₂ - b (g₁ * g₂) + b g₁ = c (g₁, g₂) := by
  let A₀ : Rep ℤ G := Rep.trivial ℤ G ℤ
  let d₂ : (G × G →₀ A₀) →ₗ[ℤ] (G →₀ A₀) := (groupHomology.d₂₁ A₀).hom
  let d₃ : (G × G × G →₀ A₀) →ₗ[ℤ] (G × G →₀ A₀) := (groupHomology.d₃₂ A₀).hom
  let Φ : (G × G →₀ A₀) →ₗ[ℤ] V := Finsupp.lift V ℤ (G × G) c
  have hΦ_d₃ : Φ ∘ₗ d₃ = 0 := Finsupp.lhom_ext' fun ⟨g₁, g₂, g₃⟩ ↦ LinearMap.ext_ring <| by
    change Φ (d₃ (Finsupp.single (g₁, g₂, g₃) (1 : ℤ))) = 0
    have hd₃ := groupHomology.d₃₂_single (A := A₀) (g₁, g₂, g₃) (1 : ℤ)
    rw [Representation.isTrivial_apply] at hd₃
    rw [hd₃, map_sub, map_add, map_sub]
    simpa [Φ] using hc g₁ g₂ g₃
  have hker : LinearMap.ker d₂ ≤ LinearMap.ker Φ := fun z hz ↦ by
    obtain ⟨r, hr⟩ := @hH2 (groupHomology.H2π A₀ ⟨z, hz⟩)
    have hn : (r : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp r.2
    have hr' : groupHomology.H2π A₀ ((r : ℤ) • ⟨z, hz⟩) = 0 := by
      have h1 := map_zsmul (groupHomology.H2π A₀).hom (r : ℤ) ⟨z, hz⟩
      have h2 := Int.cast_smul_eq_zsmul ℤ (r : ℤ) (groupHomology.H2π A₀ ⟨z, hz⟩)
      rw [Int.cast_id] at h2
      exact h1.trans (h2.symm.trans hr)
    obtain ⟨w, hw⟩ := (groupHomology.H2π_eq_zero_iff ((r : ℤ) • ⟨z, hz⟩)).mp hr'
    have hΦn : ((r : ℤ) : ℚ) • Φ z = 0 := by
      rw [Int.cast_smul_eq_zsmul ℚ (r : ℤ), ← Φ.map_smul]
      have hw' : d₃ w = (r : ℤ) • z := hw
      rw [← hw']
      exact LinearMap.congr_fun hΦ_d₃ w
    rw [LinearMap.mem_ker]
    calc Φ z = ((r : ℤ) : ℚ)⁻¹ • (((r : ℤ) : ℚ) • Φ z) := by
          rw [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]
      _ = 0 := by rw [hΦn, smul_zero]
  let ψ₀ : LinearMap.range d₂ →ₗ[ℤ] V :=
    Submodule.liftQ (LinearMap.ker d₂) Φ hker ∘ₗ d₂.quotKerEquivRange.symm.toLinearMap
  have hdiv : DivisibleBy V ℤ :=
    { div := fun v n ↦ (n : ℚ)⁻¹ • v
      div_zero := fun v ↦ by simp
      div_cancel := fun {n} v hn ↦ by
        rw [← Int.cast_smul_eq_zsmul ℚ n, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn),
          one_smul] }
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible V).extension_property
    (LinearMap.range d₂).subtype Subtype.val_injective ψ₀
  refine ⟨fun g ↦ ψ (Finsupp.single g (1 : ℤ)), fun g₁ g₂ ↦ ?_⟩
  have hψd (x : G × G →₀ A₀) : ψ (d₂ x) = Φ x := by
    change (ψ ∘ₗ (LinearMap.range d₂).subtype) (d₂.rangeRestrict x) = Φ x
    have hq : d₂.quotKerEquivRange.symm (d₂.rangeRestrict x) = Submodule.Quotient.mk x :=
      d₂.quotKerEquivRange.symm_apply_eq.mpr rfl
    rw [hψ]
    simp [ψ₀, hq]
  have hd₂ := groupHomology.d₂₁_single (A := A₀) (g₁, g₂) (1 : ℤ)
  rw [Representation.isTrivial_apply] at hd₂
  have key := hψd (Finsupp.single (g₁, g₂) (1 : ℤ))
  rw [hd₂, map_add, map_sub] at key
  simpa [Φ] using key

end GroupHomologyCoboundary

section HomologicalDoubleCommutator

variable {G : Type} [Group G] (σ : MulAut G)

/-- Auxiliary automorphism $(g, a) \mapsto (\sigma(g), a \cdot \psi(g))$ of
$G \times \mathrm{Multiplicative}\ A$ associated to a homomorphism
$\psi \colon G \to^* \mathrm{Multiplicative}\ A$. -/
private def twistedProdAut {A : Type*} [AddCommGroup A]
    (ψ : G →* Multiplicative A) : MulAut (G × Multiplicative A) where
  toFun x := (σ x.1, x.2 * ψ x.1)
  invFun x := (σ.symm x.1, x.2 * (ψ (σ.symm x.1))⁻¹)
  left_inv x := Prod.ext (σ.symm_apply_apply x.1) (by simp)
  right_inv x := Prod.ext (σ.apply_symm_apply x.1) (by simp)
  map_mul' x y := Prod.ext (map_mul σ x.1 y.1) (by simp [mul_assoc, mul_left_comm, mul_comm])

/-- Central extension projection
$p \colon (G \times \mathrm{Multiplicative}\ A) \rtimes_\tau \mathbb{Z} \to^*
G \rtimes_\sigma \mathbb{Z}$. -/
private def twistedProj {A : Type*} [AddCommGroup A]
    (ψ : G →* Multiplicative A) :
    (G × Multiplicative A) ⋊[zpowersHom _ (twistedProdAut σ ψ)] Multiplicative ℤ →*
      G ⋊[zpowersHom _ σ] Multiplicative ℤ where
  toFun x := SemidirectProduct.mk x.left.1 x.right
  map_one' := rfl
  map_mul' x y := by
    have hfst : ∀ (n : ℤ) (g : G) (a : Multiplicative A),
        ((twistedProdAut σ ψ ^ n) (g, a)).1 = (σ ^ n) g := fun n ↦ by
      induction n using Int.induction_on with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro g a
        rw [zpow_add_one, MulAut.mul_apply, zpow_add_one, MulAut.mul_apply]
        exact ih (σ g) (a * ψ g)
      | pred m ih =>
        intro g a
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply,
          zpow_add, zpow_neg_one, MulAut.mul_apply]
        exact ih (σ.symm g) (a * (ψ (σ.symm g))⁻¹)
    ext
    · change x.left.1 * ((zpowersHom _ (twistedProdAut σ ψ) x.right) y.left).1 =
        x.left.1 * (zpowersHom _ σ x.right) y.left.1
      congr 1
      simpa [zpowersHom_apply] using hfst (Multiplicative.toAdd x.right) y.left.1 y.left.2
    · rfl

/-- Given a cocycle-coboundary oracle on $G \rtimes_\sigma \mathbb{Z}$ with values in an abelian
group $A$, every homomorphism $\psi \colon G \to^* \mathrm{Multiplicative}\ A$ is a
$\sigma$-coboundary $\psi(g) = \delta(\sigma(g)) \delta(g)^{-1}$. -/
private theorem exists_coboundary_of_cocycle_oracle {A : Type*} [AddCommGroup A]
    (horacle : ∀ c : (G ⋊[zpowersHom _ σ] Multiplicative ℤ) ×
        (G ⋊[zpowersHom _ σ] Multiplicative ℤ) → A,
      (∀ x₁ x₂ x₃, c (x₂, x₃) - c (x₁ * x₂, x₃) + c (x₁, x₂ * x₃) - c (x₁, x₂) = 0) →
      ∃ b : G ⋊[zpowersHom _ σ] Multiplicative ℤ → A,
        ∀ x₁ x₂, b x₂ - b (x₁ * x₂) + b x₁ = c (x₁, x₂))
    (ψ : G →* Multiplicative A) :
    ∃ δ : G →* Multiplicative A, ∀ g : G, ψ g = δ (σ g) * (δ g)⁻¹ := by
  let P := G ⋊[zpowersHom _ σ] Multiplicative ℤ
  let E := (G × Multiplicative A) ⋊[zpowersHom _ (twistedProdAut σ ψ)] Multiplicative ℤ
  let p : E →* P := twistedProj σ ψ
  let t : P → E := fun x ↦ SemidirectProduct.mk (x.left, 1) x.right
  have ht (x : P) : p (t x) = x := rfl
  have hp_central : p.ker ≤ Subgroup.center E := by
    intro z hz
    rw [MonoidHom.mem_ker] at hz
    have hzL : z.left.1 = 1 := congrArg SemidirectProduct.left hz
    have hzR : z.right = 1 := congrArg SemidirectProduct.right hz
    have hfix : ∀ n : ℤ, (twistedProdAut σ ψ ^ n) (1, z.left.2) = (1, z.left.2) := fun n ↦ by
      induction n using Int.induction_on with
      | zero => rfl
      | succ m ih =>
        rw [zpow_add_one, MulAut.mul_apply]
        have hstep : twistedProdAut σ ψ (1, z.left.2) = (1, z.left.2) :=
          Prod.ext (map_one σ) (by simp [twistedProdAut])
        rw [hstep, ih]
      | pred m ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply]
        have hstep : (twistedProdAut σ ψ)⁻¹ (1, z.left.2) = (1, z.left.2) :=
          Prod.ext (map_one σ.symm) (by simp [twistedProdAut])
        rw [hstep, ih]
    rw [Subgroup.mem_center_iff]
    intro y
    have hact : (zpowersHom _ (twistedProdAut σ ψ) y.right) z.left = (1, z.left.2) := by
      have hzl : z.left = (1, z.left.2) := Prod.ext hzL rfl
      rw [hzl]
      simpa [zpowersHom_apply] using hfix (Multiplicative.toAdd y.right)
    apply SemidirectProduct.ext
    · apply Prod.ext
      · change y.left.1 * ((zpowersHom _ (twistedProdAut σ ψ) y.right) z.left).1 =
          z.left.1 * ((zpowersHom _ (twistedProdAut σ ψ) z.right) y.left).1
        rw [hact, hzL, hzR, map_one, MulAut.one_apply, mul_one, one_mul]
      · change y.left.2 * ((zpowersHom _ (twistedProdAut σ ψ) y.right) z.left).2 =
          z.left.2 * ((zpowersHom _ (twistedProdAut σ ψ) z.right) y.left).2
        rw [hact, hzR, map_one, MulAut.one_apply, mul_comm]
    · change y.right * z.right = z.right * y.right
      rw [hzR, mul_one, one_mul]
  let e_ker : p.ker ≃* Multiplicative A :=
    { toFun := fun z ↦ z.1.left.2
      invFun := fun a ↦ ⟨SemidirectProduct.inl (1, a), rfl⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        have hz := MonoidHom.mem_ker.mp z.2
        have hzL : z.1.left.1 = 1 := congrArg SemidirectProduct.left hz
        have hzR : z.1.right = 1 := congrArg SemidirectProduct.right hz
        apply SemidirectProduct.ext
        · exact Prod.ext hzL.symm rfl
        · exact hzR.symm
      right_inv := fun _ ↦ rfl
      map_mul' := fun z₁ z₂ ↦ by
        have hz₁R : z₁.1.right = 1 := congrArg SemidirectProduct.right (MonoidHom.mem_ker.mp z₁.2)
        change (z₁.1 * z₂.1).left.2 = z₁.1.left.2 * z₂.1.left.2
        change z₁.1.left.2 * ((zpowersHom _ (twistedProdAut σ ψ) z₁.1.right) z₂.1.left).2 = _
        rw [hz₁R, map_one, MulAut.one_apply] }
  let kElem (x₁ x₂ : P) : p.ker := ⟨(t (x₁ * x₂))⁻¹ * (t x₁ * t x₂), by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, ht, ht, ht, inv_mul_cancel]⟩
  have ht_mul (x₁ x₂ : P) : t x₁ * t x₂ = t (x₁ * x₂) * (kElem x₁ x₂ : E) := by simp [kElem]
  let c : P × P → A := fun q ↦ Multiplicative.toAdd (e_ker (kElem q.1 q.2))
  have hc (x₁ x₂ x₃ : P) :
      c (x₂, x₃) - c (x₁ * x₂, x₃) + c (x₁, x₂ * x₃) - c (x₁, x₂) = 0 := by
    have hcomm : (kElem x₁ x₂ : E) * t x₃ = t x₃ * (kElem x₁ x₂ : E) :=
      (Subgroup.mem_center_iff.mp (hp_central (kElem x₁ x₂).2) (t x₃)).symm
    have hassoc : t (x₁ * x₂ * x₃) * ((kElem (x₁ * x₂) x₃ * kElem x₁ x₂ : p.ker) : E) =
        t (x₁ * x₂ * x₃) * ((kElem x₁ (x₂ * x₃) * kElem x₂ x₃ : p.ker) : E) := by
      calc t (x₁ * x₂ * x₃) * ((kElem (x₁ * x₂) x₃ : E) * (kElem x₁ x₂ : E))
          = t (x₁ * x₂) * t x₃ * (kElem x₁ x₂ : E) := by rw [← mul_assoc, ← ht_mul]
        _ = t (x₁ * x₂) * ((kElem x₁ x₂ : E) * t x₃) := by rw [mul_assoc, hcomm]
        _ = t x₁ * t x₂ * t x₃ := by rw [← mul_assoc, ← ht_mul]
        _ = t x₁ * (t (x₂ * x₃) * (kElem x₂ x₃ : E)) := by rw [mul_assoc, ht_mul]
        _ = t (x₁ * (x₂ * x₃)) * (kElem x₁ (x₂ * x₃) : E) * (kElem x₂ x₃ : E) := by
            rw [← mul_assoc, ← ht_mul]
        _ = t (x₁ * x₂ * x₃) * ((kElem x₁ (x₂ * x₃) : E) * (kElem x₂ x₃ : E)) := by
            rw [← mul_assoc x₁ x₂ x₃, mul_assoc]
    have hadd := congrArg (fun x ↦ Multiplicative.toAdd (e_ker x))
      (Subtype.ext (mul_left_cancel hassoc))
    simp only [map_mul, toAdd_mul] at hadd
    calc c (x₂, x₃) - c (x₁ * x₂, x₃) + c (x₁, x₂ * x₃) - c (x₁, x₂)
        = (c (x₁, x₂ * x₃) + c (x₂, x₃)) - (c (x₁ * x₂, x₃) + c (x₁, x₂)) := by abel
      _ = 0 := sub_eq_zero.mpr hadd.symm
  obtain ⟨b, hb⟩ := horacle c hc
  let u (x : P) : p.ker := e_ker.symm (Multiplicative.ofAdd (-b x))
  have hu_mul (x₁ x₂ : P) : kElem x₁ x₂ * (u x₁ * u x₂) = u (x₁ * x₂) := by
    apply e_ker.injective
    apply Multiplicative.toAdd.injective
    simp only [u, map_mul, toAdd_mul, e_ker.apply_symm_apply, toAdd_ofAdd]
    change c (x₁, x₂) + (-b x₁ + -b x₂) = -b (x₁ * x₂)
    rw [← hb x₁ x₂]
    abel
  let sFun (x : P) : E := t x * (u x : E)
  have hs_mul (x₁ x₂ : P) : sFun (x₁ * x₂) = sFun x₁ * sFun x₂ := by
    have hcomm : (u x₁ : E) * t x₂ = t x₂ * (u x₁ : E) :=
      (Subgroup.mem_center_iff.mp (hp_central (u x₁).2) (t x₂)).symm
    calc sFun (x₁ * x₂) = t x₁ * t x₂ * ((u x₁ : E) * (u x₂ : E)) := by
          dsimp only [sFun]
          rw [← hu_mul, Subgroup.coe_mul, Subgroup.coe_mul, ← mul_assoc, ← ht_mul]
      _ = t x₁ * (t x₂ * (u x₁ : E)) * (u x₂ : E) := by group
      _ = t x₁ * ((u x₁ : E) * t x₂) * (u x₂ : E) := by rw [← hcomm]
      _ = sFun x₁ * sFun x₂ := by dsimp only [sFun]; group
  let s : P →* E :=
    ⟨⟨sFun, mul_left_cancel ((hs_mul 1 1).symm.trans (by rw [mul_one, mul_one]))⟩, hs_mul⟩
  have hs_sec (x : P) : p (s x) = x := by
    change p (t x * (u x : E)) = x
    rw [map_mul, ht x, MonoidHom.mem_ker.mp (u x).2, mul_one]
  have hs_inl_right (g : G) : (s (SemidirectProduct.inl g)).right = 1 :=
    congrArg SemidirectProduct.right (hs_sec (SemidirectProduct.inl g))
  have hs_inl_left1 (g : G) : (s (SemidirectProduct.inl g)).left.1 = g :=
    congrArg SemidirectProduct.left (hs_sec (SemidirectProduct.inl g))
  have hs_inr_right : (s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).right =
      Multiplicative.ofAdd (1 : ℤ) :=
    congrArg SemidirectProduct.right
      (hs_sec (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))))
  let δ : G →* Multiplicative A :=
    { toFun := fun g ↦ (s (SemidirectProduct.inl g)).left.2
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        rw [map_mul, map_mul]
        change (s (SemidirectProduct.inl g₁)).left.2 *
            ((zpowersHom _ (twistedProdAut σ ψ) (s (SemidirectProduct.inl g₁)).right)
              (s (SemidirectProduct.inl g₂)).left).2 = _
        rw [hs_inl_right g₁, map_one, MulAut.one_apply] }
  refine ⟨δ, fun g ↦ ?_⟩
  have hconj :
      s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) * s (SemidirectProduct.inl g) =
        s (SemidirectProduct.inl (σ g)) *
          s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) := by
    rw [← map_mul, ← map_mul]
    congr 1
    apply SemidirectProduct.ext
    · change 1 * (zpowersHom _ σ (Multiplicative.ofAdd (1 : ℤ))) g =
        σ g * (zpowersHom _ σ 1) 1
      simp [zpowersHom_apply]
    · change Multiplicative.ofAdd (1 : ℤ) * 1 = 1 * Multiplicative.ofAdd (1 : ℤ)
      rw [mul_one, one_mul]
  have h2 := congrArg (fun y : E ↦ y.left.2) hconj
  have hlhs : (s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) *
      s (SemidirectProduct.inl g)).left.2 =
      (s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).left.2 * (δ g * ψ g) := by
    change (s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).left.2 *
        ((zpowersHom _ (twistedProdAut σ ψ)
          (s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).right)
          (s (SemidirectProduct.inl g)).left).2 = _
    rw [hs_inr_right, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    change _ * ((s (SemidirectProduct.inl g)).left.2 * ψ (s (SemidirectProduct.inl g)).left.1) = _
    rw [hs_inl_left1 g]
    rfl
  have hrhs : (s (SemidirectProduct.inl (σ g)) *
      s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).left.2 =
      δ (σ g) * (s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).left.2 := by
    change (s (SemidirectProduct.inl (σ g))).left.2 *
        ((zpowersHom _ (twistedProdAut σ ψ) (s (SemidirectProduct.inl (σ g))).right)
          (s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).left).2 = _
    rw [hs_inl_right (σ g), map_one, MulAut.one_apply]
    rfl
  rw [hlhs, hrhs] at h2
  have h3 : δ g * ψ g = δ (σ g) := by
    apply mul_left_cancel (a := (s (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))).left.2)
    rw [h2, mul_comm]
  exact eq_mul_inv_of_mul_eq (mul_comm (ψ g) (δ g) ▸ h3)

/-- If $H_2(G \rtimes_\sigma \mathbb{Z}; \mathbb{Z}) = 0$, then every homomorphism
$\psi \colon G \to^* \mathrm{Multiplicative}\ D$ into a $\mathbb{Z}$-divisible abelian group $D$
is a $\sigma$-coboundary $\psi(g) = \delta(\sigma(g)) \delta(g)^{-1}$. -/
theorem exists_coboundary_of_isZero_groupHomology_two
    {D : Type*} [AddCommGroup D] [DivisibleBy D ℤ]
    (hH2 : IsZero (groupHomology (Rep.trivial ℤ (G ⋊[zpowersHom _ σ] Multiplicative ℤ) ℤ) 2))
    (ψ : G →* Multiplicative D) :
    ∃ δ : G →* Multiplicative D, ∀ g : G, ψ g = δ (σ g) * (δ g)⁻¹ :=
  exists_coboundary_of_cocycle_oracle σ
    (exists_coboundary_of_cocycle_of_isZero_two hH2) ψ

/-- If $H_2(G \rtimes_\sigma \mathbb{Z}; \mathbb{Z})$ is $\mathbb{Z}$-torsion, then every
homomorphism $\psi \colon G \to^* \mathrm{Multiplicative}\ V$ into a $\mathbb{Q}$-vector space
$V$ is a $\sigma$-coboundary $\psi(g) = \delta(\sigma(g)) \delta(g)^{-1}$. -/
theorem exists_coboundary_of_isTorsion_groupHomology_two
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (hH2 : Module.IsTorsion ℤ
      (groupHomology (Rep.trivial ℤ (G ⋊[zpowersHom _ σ] Multiplicative ℤ) ℤ) 2))
    (ψ : G →* Multiplicative V) :
    ∃ δ : G →* Multiplicative V, ∀ g : G, ψ g = δ (σ g) * (δ g)⁻¹ :=
  exists_coboundary_of_cocycle_oracle σ
    (exists_coboundary_of_cocycle_of_isTorsion_two hH2) ψ

/-- **Homological double-commutator criterion (vanishing form)**: if
$H_2(G \rtimes_\sigma \mathbb{Z}; \mathbb{Z}) = 0$, then every $\sigma$-fixed element $l_0 \in G$
lies in the commutator subgroup $[G, G]$. -/
theorem mem_commutator_of_fixed_of_isZero_groupHomology_two
    (hH2 : IsZero (groupHomology (Rep.trivial ℤ (G ⋊[zpowersHom _ σ] Multiplicative ℤ) ℤ) 2))
    {l₀ : G} (hl₀ : σ l₀ = l₀) : l₀ ∈ commutator G := by
  have hab : Additive.ofMul (Group.Abelianization.of l₀) = 0 := by
    apply CharacterModule.eq_zero_of_character_apply
    intro χ
    let ψ : G →* Multiplicative (AddCircle (1 : ℚ)) :=
      { toFun := fun g ↦ Multiplicative.ofAdd (χ (Additive.ofMul (Group.Abelianization.of g)))
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by simp }
    obtain ⟨δ, hδ⟩ := exists_coboundary_of_isZero_groupHomology_two σ hH2 ψ
    have hψl := hδ l₀
    rw [hl₀, mul_inv_cancel] at hψl
    exact congrArg Multiplicative.toAdd hψl
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
  exact congrArg Additive.toMul hab

/-- **Homological double-commutator criterion (torsion form)**: if
$H_2(G \rtimes_\sigma \mathbb{Z}; \mathbb{Z})$ is $\mathbb{Z}$-torsion, then every $\sigma$-fixed
element $l_0 \in G$ has a positive power $l_0^r \in [G, G]$. -/
theorem exists_pow_mem_commutator_of_fixed_of_isTorsion_groupHomology_two
    (hH2 : Module.IsTorsion ℤ
      (groupHomology (Rep.trivial ℤ (G ⋊[zpowersHom _ σ] Multiplicative ℤ) ℤ) 2))
    {l₀ : G} (hl₀ : σ l₀ = l₀) : ∃ r : ℕ, 0 < r ∧ l₀ ^ r ∈ commutator G := by
  let A := Additive (Group.Abelianization G)
  let V := LocalizedModule (nonZeroDivisors ℤ) A
  let _ : Module ℚ V :=
    Module.compHom V (IsLocalization.algEquiv (nonZeroDivisors ℤ)
      (Localization (nonZeroDivisors ℤ)) ℚ).symm.toRingHom
  let ψ : G →* Multiplicative V :=
    { toFun := fun g ↦
        Multiplicative.ofAdd
          (LocalizedModule.mk (S :=
            nonZeroDivisors ℤ) (Additive.ofMul (Group.Abelianization.of g)) 1)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        simp only [map_mul, ofMul_mul, ← ofAdd_add]
        congr 1
        rw [LocalizedModule.mk_add_mk]
        simp }
  obtain ⟨δ, hδ⟩ := exists_coboundary_of_isTorsion_groupHomology_two σ hH2 ψ
  have hψl := hδ l₀
  rw [hl₀, mul_inv_cancel] at hψl
  have hmk : LocalizedModule.mk (S := nonZeroDivisors ℤ)
      (Additive.ofMul (Group.Abelianization.of l₀)) 1 = (0 : V) :=
    congrArg Multiplicative.toAdd hψl
  have hmk' : LocalizedModule.mk (S := nonZeroDivisors ℤ)
      (Additive.ofMul (Group.Abelianization.of l₀)) 1 =
      LocalizedModule.mk (S := nonZeroDivisors ℤ) (0 : A) 1 := by
    simpa [LocalizedModule.zero_mk] using hmk
  obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp hmk'
  have hc_ne : (c : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
  refine ⟨(c : ℤ).natAbs, Int.natAbs_pos.mpr hc_ne, ?_⟩
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow]
  have hzsmul : (c : ℤ) • Additive.ofMul (Group.Abelianization.of l₀) = 0 := by
    simpa [Submonoid.smul_def] using hc
  have hzpow : Group.Abelianization.of l₀ ^ (c : ℤ) = 1 := by
    have h := congrArg Additive.toMul hzsmul
    simpa [toMul_zsmul] using h
  rcases Int.natAbs_eq (c : ℤ) with hpos | hneg
  · rw [← zpow_natCast, ← hpos]; exact hzpow
  · rw [← zpow_natCast]
    have hneg' : ((c : ℤ).natAbs : ℤ) = -(c : ℤ) := by omega
    rw [hneg', zpow_neg, hzpow, inv_one]

end HomologicalDoubleCommutator

end PaperLib.KnotTheory.Alexander.KnotComplement

end
