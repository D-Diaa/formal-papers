/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelModuliStack
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelVoronoiCone
public import PaperLib.NumberTheory.ShimuraVarieties.SiegelThreeTor
public import PaperLib.NumberTheory.ShimuraVarieties.ToroidalCuspChart

import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveIntegralModels.ChartedIntegralModels

/-!
# Genus-2 Siegel Voronoi Fan and Smooth Integral Affine Toric Boundary Charts

Builds the $\mathrm{GL}_2(\mathbb{Z})$-equivariant genus-$2$ first Voronoi polyhedral cone fan
`siegelVoronoiConeFan` from `SiegelVoronoiCone` and constructs the smooth relative-dimension-$3$
affine toric boundary chart schemes `siegelToricBoundaryChart N hN sigma` over
$\mathrm{Spec}\,\mathbb{Z}[1/(2N)]$ for neat levels $N \ge 3$, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **$\mathrm{GL}_2(\mathbb{Z})$-Equivariant Unimodular Voronoi Fan (`siegelVoronoiConeFan`)**:
   packages the nonempty regular, face-closed, $\mathrm{GL}_2(\mathbb{Z})$-equivariant genus-$2$
   Voronoi fan with pairwise face intersections and positive-semidefinite support.
2. **Smooth Integral Affine Toric Boundary Chart Schemes over $\mathbb{Z}[1/(2N)]$**
   (`siegelToricBoundaryChart`, `smoothOfRelativeDimension_siegelToricBoundaryChart`,
   `siegelToricBoundaryStratum`, `siegelToricChartGL2Iso`,
   `modStackBaseRing_mem_closurePlace_of_goodPrime`): proves `SmoothOfRelativeDimension 3` for
   all maximal and open face charts over $\mathrm{Spec}\,\mathbb{Z}[1/(2N)]$, open immersions of
   face inclusions into maximal cone charts, strict normal crossings (SNC) smoothness of
   codimension-$|J|$ strata (relative dimensions $2, 1, 0$), $\mathrm{GL}_2(\mathbb{Z})$ overlap
   transition isomorphisms with face and scheme-level cocycle compatibility, and good-prime
   `ClosurePlace` integrality and smooth base change for $p \nmid 2N$.
3. **Toroidal / Raynaud / Tube Bridges, Closed Realizations, and 4-Way Sharpness**: connects
   `siegelVoronoiConeFan` and `siegelToricBoundaryChart` to `ToroidalCuspChart`, `SiegelThreeTor`,
   `SemiabelianRaynaudExtension` (injecting `dualToroidalMonoid` via `symIntMatToChar` as the
   even-off-diagonal submonoid of the half-integral dual semigroup, plus the barycenter
   `cartanRankTwoPairing`), and `TubeUniformization`, accompanied by closed realizations and a
   4-way drop-one sharpness suite (index-$2$ singular cone failing `SmoothOfRelativeDimension 3`
   via a $4$-dimensional Zariski tangent space, non-salient line cone failing
   $\simeq_+ \mathbb{N}^3$, bad prime $p \mid 2N$ failing invertibility and `ClosurePlace`
   integrality, and levels $N < 3$ failing neatness).

## Main definitions

* `SiegelPolyhedralFan`, `siegelVoronoiConeFan`.
* `siegelToricCoordRing`, `siegelToricBoundaryChart`, `siegelToricCoordRingMaxEquiv`,
  `siegelToricBoundaryCoord`, `siegelToricCoordRingRestrict`, `siegelFaceComplChar`,
  `siegelToricFaceInclusion`, `siegelBoundaryDivisorMonomial`, `siegelToricBoundaryStratum`,
  `siegelVoronoiConeAct`, `siegelVoronoiDualActEquiv`, `siegelToricChartGL2Iso`,
  `modStackBaseRingToOmega`.
* `vorCharToUpperTri`, `symIntMatToChar`.

## Main results

* `vorPrincipalCone_and_wall_mem_fan`, `isLocalization_away_vorFace`,
  `smoothOfRelativeDimension_siegelToricBoundaryChart`,
  `isOpenImmersion_siegelToricFaceInclusion_max`,
  `smoothOfRelativeDimension_siegelToricBoundaryStratum`.
* `siegelVoronoiConeAct_one`, `siegelVoronoiConeAct_mul`, `siegelVoronoiDualActEquiv_apply`,
  `siegelToricChartGL2Iso_face_compat`, `siegelToricChartGL2Iso_cocycle`,
  `modStackBaseRing_mem_closurePlace_of_goodPrime`, `siegelToricBoundaryChart_goodPrime_reduction`.
* `symIntMatToChar_injective`, `siegelVoronoi_toroidalCuspChart_and_threeTor_bridge`,
  `siegelVoronoi_dualToroidalMonoid_and_cartan_bridge`,
  `siegelVoronoi_tubeUniformization_bridge`,
  `siegelVoronoi_closed_realizations`, `siegelVoronoi_sharpness_four_way`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, ISBN 978-3-662-02632-8,
  MR1083353, Zbl 0744.14031, Ch. IV--V.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, London Math. Soc.
  Monogr. Ser. **36**, Princeton Univ. Press, 2013, ISBN 978-0-691-15654-5,
  MR3186092, Zbl 1284.14004, Ch. 6.
* A. Ash, D. Mumford, M. Rapoport, and Y.-S. Tai, *Smooth Compactifications of Locally Symmetric
  Varieties*, 2nd ed., Cambridge Univ. Press, 2010, ISBN 978-0-521-73955-9,
  MR2590897, Zbl 1209.14001.
* Y. Namikawa, *Toroidal Compactification of Siegel Spaces*, Lecture Notes in Math. **812**,
  Springer, Berlin, 1980, ISBN 978-3-540-10021-8, MR0584625, Zbl 0466.14011.

## Tags

Siegel threefold, Voronoi fan, toroidal compactification, affine toric chart, strict normal
crossings, smooth relative dimension, Raynaud extension, tube uniformization
-/

public section

open AlgebraicGeometry CategoryTheory Limits Matrix Finset
open AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
open TauCeti.Toric
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. The $\mathrm{GL}_2(\mathbb{Z})$-Equivariant Unimodular Voronoi Cone Fan -/

section VoronoiFan

/-- A $\mathrm{GL}_2(\mathbb{Z})$-equivariant smooth unimodular strictly-convex PSD rational
polyhedral fan in $\mathrm{Sym}_2(\mathbb{R})$. -/
structure SiegelPolyhedralFan where
  /-- Cones belonging to the fan. -/
  cones : Set (PointedCone ℝ (Fin 3 → ℝ))
  /-- Every cone in the fan is regular (smooth, unimodular, salient, rational polyhedral). -/
  isRegularCone : ∀ ⦃σ⦄, σ ∈ cones → IsRegularCone vorIntCast σ
  /-- Closure under passing to faces. -/
  mem_of_isFaceOf : ∀ ⦃σ τ⦄, σ ∈ cones → τ.IsFaceOf σ → τ ∈ cones
  /-- Pairwise intersections are faces of both cones. -/
  inf_isFaceOf_left : ∀ ⦃σ τ⦄, σ ∈ cones → τ ∈ cones → (σ ⊓ τ).IsFaceOf σ
  /-- Equivariance under the $\mathrm{GL}_2(\mathbb{Z})$ congruence action. -/
  gl2_equivariant : ∀ (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) ⦃σ⦄,
    σ ∈ cones → PointedCone.map (vorSym2CongrLin γ).toLinearMap σ ∈ cones
  /-- Support lies in the positive-semidefinite cone. -/
  support_psd : ∀ ⦃σ⦄, σ ∈ cones → ∀ x ∈ σ,
    vorSym2Mat x ∈ ShimuraVarieties.positiveSemidefiniteCone 2

/-- **Headline genus-$2$ Voronoi polyhedral cone fan**: the nonempty $\mathrm{GL}_2(\mathbb{Z})$-
equivariant smooth unimodular strictly-convex PSD rational polyhedral fan consisting of all
$\mathrm{GL}_2(\mathbb{Z})$-translates of faces of `vorPrincipalCone` (containing both
`vorPrincipalCone` and `vorPrincipalWall`). -/
@[expose]
noncomputable def siegelVoronoiConeFan : SiegelPolyhedralFan where
  cones := {σ | ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (I : Finset (Fin 3)),
    σ = vorFaceRealCone γ I}
  isRegularCone := by rintro _ ⟨γ, I, rfl⟩; exact isRegularCone_vorFaceRealCone γ I
  mem_of_isFaceOf := by
    rintro _ _ ⟨γ, I, rfl⟩ hτσ
    obtain ⟨J, -, rfl⟩ := exists_subset_eq_of_isFaceOf_vorFaceRealCone γ I hτσ
    exact ⟨γ, J, rfl⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨γ₁, I₁, rfl⟩ ⟨γ₂, I₂, rfl⟩; exact vorFaceRealCone_inf_isFaceOf_left γ₁ γ₂ I₁ I₂
  gl2_equivariant := by
    rintro γ _ ⟨γ₀, I, rfl⟩
    exact ⟨γ * γ₀, I, map_vorSym2CongrLin_vorFaceRealCone γ γ₀ I⟩
  support_psd := by
    rintro _ ⟨γ, I, rfl⟩ _ hx; exact vorSym2Mat_mem_psd_of_mem_vorFaceRealCone γ I hx

/-- The principal cone $\sigma_0$ and its corank-$1$ wall $\tau_{01}$ belong to
`siegelVoronoiConeFan`. -/
theorem vorPrincipalCone_and_wall_mem_fan :
    vorPrincipalCone ∈ siegelVoronoiConeFan.cones ∧
      vorPrincipalWall ∈ siegelVoronoiConeFan.cones :=
  ⟨⟨1, Finset.univ, rfl⟩, ⟨1, {0, 1}, rfl⟩⟩

end VoronoiFan

/-! ### 2. Smooth Integral Affine Toric Boundary Chart Schemes over $\mathbb{Z}[1/(2N)]$ -/

section ToricBoundaryCharts

/-- Affine toric boundary coordinate ring $\mathbb{Z}[1/(2N)][S_{\sigma, N}]$ attached to a cone
$\sigma$ and neat level $N \ge 3$. -/
noncomputable abbrev siegelToricCoordRing (N : ℕ) (hN : 3 ≤ N)
    (σ : PointedCone ℝ (Fin 3 → ℝ)) : Type :=
  AddMonoidAlgebra (modStackBaseRing (2 * N))
    (dualSemigroup (isIntegralLattice_siegelLevel N hN) σ)

/-- **Headline affine toric boundary chart scheme**
$U_{\sigma, N} = \mathrm{Spec}\,\mathbb{Z}[1/(2N)][S_{\sigma, N}]$ over
$\mathrm{Spec}\,\mathbb{Z}[1/(2N)]$ for neat level $N \ge 3$ and cone $\sigma$ of
`siegelVoronoiConeFan`. -/
@[expose]
noncomputable def siegelToricBoundaryChart (N : ℕ) (hN : 3 ≤ N)
    (sigma : siegelVoronoiConeFan.cones) :
    Over (Spec (CommRingCat.of (modStackBaseRing (2 * N)))) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap (modStackBaseRing (2 * N)) (siegelToricCoordRing N hN sigma.1))))

/-- Algebra isomorphism identifying every maximal Voronoi chart ring with
`MvPolynomial (Fin 3) (modStackBaseRing (2 * N))`. -/
@[expose]
noncomputable def siegelToricCoordRingMaxEquiv (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ) ≃ₐ[modStackBaseRing (2 * N)]
      MvPolynomial (Fin 3) (modStackBaseRing (2 * N)) :=
  AddMonoidAlgebra.domCongr (modStackBaseRing (2 * N)) (modStackBaseRing (2 * N))
    (vorMaxConeDualEquiv N hN γ)

/-- Canonical boundary coordinate $q_j$ ($j \in \{0, 1, 2\}$) on the maximal chart
`vorFaceRealCone γ Finset.univ`. -/
@[expose]
noncomputable def siegelToricBoundaryCoord (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (j : Fin 3) :
    siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ) :=
  (siegelToricCoordRingMaxEquiv N hN γ).symm (MvPolynomial.X j)

/-- Image of `siegelToricBoundaryCoord` under `siegelToricCoordRingMaxEquiv`. -/
@[simp]
theorem siegelToricCoordRingMaxEquiv_boundaryCoord (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (j : Fin 3) :
    siegelToricCoordRingMaxEquiv N hN γ (siegelToricBoundaryCoord N hN γ j) =
      MvPolynomial.X j :=
  (siegelToricCoordRingMaxEquiv N hN γ).apply_symm_apply (MvPolynomial.X j)

/-- Face-restriction algebra homomorphism from a larger cone to a smaller cone. -/
@[expose]
noncomputable def siegelToricCoordRingRestrict (N : ℕ) (hN : 3 ≤ N)
    {σ τ : PointedCone ℝ (Fin 3 → ℝ)} (hτσ : τ ≤ σ) :
    siegelToricCoordRing N hN σ →ₐ[modStackBaseRing (2 * N)] siegelToricCoordRing N hN τ :=
  AddMonoidAlgebra.mapDomainAlgHom (modStackBaseRing (2 * N)) (modStackBaseRing (2 * N))
    (AddSubmonoid.inclusion fun _ hm ↦ by
      rw [mem_dualSemigroup] at hm ⊢
      exact fun _ hx ↦ hm (hτσ hx))

/-- Dual character vanishing on rays in $I$ and evaluating to $1$ on rays outside $I$. -/
@[expose]
noncomputable def siegelFaceComplChar (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (I : Finset (Fin 3)) :
    dualSemigroup (isIntegralLattice_siegelLevel N hN) (vorFaceRealCone γ Finset.univ) :=
  (vorMaxConeDualEquiv N hN γ).symm (∑ j ∈ Iᶜ, Finsupp.single j 1)

/-- Every face chart ring `siegelToricCoordRing N hN (vorFaceRealCone γ I)` is the away
localization of the maximal chart ring at the complementary-ray monomial. -/
theorem isLocalization_away_vorFace (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (I : Finset (Fin 3)) :
    let hle : vorFaceRealCone γ I ≤ vorFaceRealCone γ Finset.univ :=
      (vorFaceRealCone_isFaceOf_of_subset γ (Finset.subset_univ I)).le
    let _ := (siegelToricCoordRingRestrict N hN hle).toAlgebra
    IsLocalization.Away
      (AddMonoidAlgebra.single (siegelFaceComplChar N hN γ I) (1 : modStackBaseRing (2 * N)))
      (siegelToricCoordRing N hN (vorFaceRealCone γ I)) := by
  classical
  intro hle
  let _ := (siegelToricCoordRingRestrict N hN hle).toAlgebra
  set R := modStackBaseRing (2 * N)
  set d := siegelFaceComplChar N hN γ I
  set incl := AddSubmonoid.inclusion
    (show dualSemigroup (isIntegralLattice_siegelLevel N hN) (vorFaceRealCone γ Finset.univ) ≤
        dualSemigroup (isIntegralLattice_siegelLevel N hN) (vorFaceRealCone γ I) from
      fun _ hm ↦ by rw [mem_dualSemigroup] at hm ⊢; exact fun _ hx ↦ hm (hle hx))
  have hd_val (j : Fin 3) : d.1 ((vorOrbitMaxCone γ).ray j) = if j ∈ I then 0 else 1 := by
    have hsum : (∑ k ∈ Iᶜ, Finsupp.single k (1 : ℕ)) j = if j ∈ I then 0 else 1 := by
      rw [← Finsupp.applyAddHom_apply, map_sum]
      simp [Finsupp.single_apply, Finset.mem_compl]
    have hray := vorMaxConeDualEquiv_symm_ray N hN γ (∑ k ∈ Iᶜ, Finsupp.single k 1) j
    change ((vorMaxConeDualEquiv N hN γ).symm (∑ k ∈ Iᶜ, Finsupp.single k 1)).1
      ((vorOrbitMaxCone γ).ray j) = _
    rw [hray, hsum]
    split_ifs <;> rfl
  have hneg_mem : -d.1 ∈ dualSemigroup (isIntegralLattice_siegelLevel N hN)
      (vorFaceRealCone γ I) :=
    (mem_dualSemigroup_vorFaceRealCone_iff N hN γ I _).mpr fun j hj ↦ by
      simp [hd_val j, hj]
  have halg_single (m) (c : R) :
      algebraMap (siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ))
        (siegelToricCoordRing N hN (vorFaceRealCone γ I)) (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (incl m) c := by
    change AddMonoidAlgebra.mapDomainAlgHom R R incl (AddMonoidAlgebra.single m c) = _
    simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  have hpow (k : ℕ) : (AddMonoidAlgebra.single d (1 : R)) ^ k =
      AddMonoidAlgebra.single (k • d) (1 : R) := by
    induction k with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ n ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
  refine IsLocalization.Away.mk (AddMonoidAlgebra.single d (1 : R)) ?_ ?_ ?_
  · rw [halg_single]
    have hmul : AddMonoidAlgebra.single (incl d) (1 : R) *
        AddMonoidAlgebra.single ⟨-d.1, hneg_mem⟩ (1 : R) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      have h0 : incl d + ⟨-d.1, hneg_mem⟩ = 0 := Subtype.ext (add_neg_cancel d.1)
      rw [h0]; rfl
    exact ⟨⟨AddMonoidAlgebra.single (incl d) (1 : R),
      AddMonoidAlgebra.single ⟨-d.1, hneg_mem⟩ (1 : R), hmul, (mul_comm _ _).trans hmul⟩, rfl⟩
  · intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add f₁ f₂ h₁ h₂ =>
      rcases h₁ with ⟨k₁, a₁, ha₁⟩
      rcases h₂ with ⟨k₂, a₂, ha₂⟩
      refine ⟨k₁ + k₂, a₁ * (AddMonoidAlgebra.single d (1 : R)) ^ k₂ +
          a₂ * (AddMonoidAlgebra.single d (1 : R)) ^ k₁, ?_⟩
      rw [add_mul, pow_add, ← mul_assoc, ha₁, mul_comm ((algebraMap _ _ _) ^ k₁),
        ← mul_assoc, ha₂, map_add, map_mul, map_mul, map_pow, map_pow]
    | single m c =>
      let k : ℕ := ∑ j ∈ Iᶜ, (-m.1 ((vorOrbitMaxCone γ).ray j)).toNat
      have hshift : m.1 + k • d.1 ∈
          dualSemigroup (isIntegralLattice_siegelLevel N hN) (vorFaceRealCone γ Finset.univ) := by
        refine (mem_dualSemigroup_vorFaceRealCone_iff N hN γ Finset.univ _).mpr fun j _ ↦ ?_
        simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hd_val j]
        by_cases hj : j ∈ I
        · simp [hj, (mem_dualSemigroup_vorFaceRealCone_iff N hN γ I m.1).mp m.2 j hj]
        · have hle1 : (-m.1 ((vorOrbitMaxCone γ).ray j)).toNat ≤ k :=
            Finset.single_le_sum (f := fun l ↦ (-m.1 ((vorOrbitMaxCone γ).ray l)).toNat)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_compl.mpr hj)
          simp only [hj, ↓reduceIte, nsmul_eq_mul, mul_one]
          omega
      refine ⟨k, AddMonoidAlgebra.single ⟨m.1 + k • d.1, hshift⟩ c, ?_⟩
      rw [← map_pow, hpow, halg_single, halg_single, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
  · intro a b hab
    refine ⟨0, ?_⟩
    simp only [pow_zero, one_mul]
    have hinj : Function.Injective incl := fun x y hxy ↦
      Subtype.ext (by simpa [incl] using congrArg Subtype.val hxy)
    change AddMonoidAlgebra.mapDomain incl a = AddMonoidAlgebra.mapDomain incl b at hab
    exact AddMonoidAlgebra.mapDomain_injective hinj hab

/-- **Smoothness of relative dimension $3$**: every affine toric boundary chart
`siegelToricBoundaryChart N hN sigma` ($N \ge 3$) is `SmoothOfRelativeDimension 3` over
$\mathrm{Spec}\,\mathbb{Z}[1/(2N)]$. -/
instance smoothOfRelativeDimension_siegelToricBoundaryChart (N : ℕ) (hN : 3 ≤ N)
    (sigma : siegelVoronoiConeFan.cones) :
    SmoothOfRelativeDimension 3 (siegelToricBoundaryChart N hN sigma).hom := by
  rcases sigma with ⟨σ, γ, I, rfl⟩
  change SmoothOfRelativeDimension 3 (Spec.map (CommRingCat.ofHom
    (algebraMap (modStackBaseRing (2 * N)) (siegelToricCoordRing N hN (vorFaceRealCone γ I)))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 3)]
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 3 (modStackBaseRing (2 * N))
      (siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 3
      (siegelToricCoordRingMaxEquiv N hN γ).symm
  have hle : vorFaceRealCone γ I ≤ vorFaceRealCone γ Finset.univ :=
    (vorFaceRealCone_isFaceOf_of_subset γ (Finset.subset_univ I)).le
  let _ := (siegelToricCoordRingRestrict N hN hle).toAlgebra
  have _ : IsScalarTower (modStackBaseRing (2 * N))
      (siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ))
      (siegelToricCoordRing N hN (vorFaceRealCone γ I)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((siegelToricCoordRingRestrict N hN hle).commutes r).symm
  have _ : IsLocalization.Away
      (AddMonoidAlgebra.single (siegelFaceComplChar N hN γ I) (1 : modStackBaseRing (2 * N)))
      (siegelToricCoordRing N hN (vorFaceRealCone γ I)) :=
    isLocalization_away_vorFace N hN γ I
  have _ : Algebra.IsStandardSmoothOfRelativeDimension 0
      (siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ))
      (siegelToricCoordRing N hN (vorFaceRealCone γ I)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away
      (AddMonoidAlgebra.single (siegelFaceComplChar N hN γ I) (1 : modStackBaseRing (2 * N)))
  have hcomp : Algebra.IsStandardSmoothOfRelativeDimension (3 + 0) (modStackBaseRing (2 * N))
      (siegelToricCoordRing N hN (vorFaceRealCone γ I)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans 3 0 (modStackBaseRing (2 * N))
      (siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ))
      (siegelToricCoordRing N hN (vorFaceRealCone γ I))
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 3).mpr hcomp)

/-- Morphism of affine toric charts attached to a face inclusion $\tau \le \sigma$ (an open
immersion for inclusions into maximal cones by `isOpenImmersion_siegelToricFaceInclusion_max`). -/
@[expose]
noncomputable def siegelToricFaceInclusion (N : ℕ) (hN : 3 ≤ N)
    {σ τ : siegelVoronoiConeFan.cones} (hτσ : τ.1 ≤ σ.1) :
    siegelToricBoundaryChart N hN τ ⟶ siegelToricBoundaryChart N hN σ :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom (siegelToricCoordRingRestrict N hN hτσ).toRingHom))
    (by
      change Spec.map (CommRingCat.ofHom (siegelToricCoordRingRestrict N hN hτσ).toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap (modStackBaseRing (2 * N)) (siegelToricCoordRing N hN σ.1))) =
        Spec.map (CommRingCat.ofHom
          (algebraMap (modStackBaseRing (2 * N)) (siegelToricCoordRing N hN τ.1)))
      rw [← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      exact (siegelToricCoordRingRestrict N hN hτσ).commutes r)

/-- Every face inclusion into a maximal Voronoi cone chart is a Zariski open immersion. -/
theorem isOpenImmersion_siegelToricFaceInclusion_max (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (I : Finset (Fin 3)) :
    let σ : siegelVoronoiConeFan.cones := ⟨vorFaceRealCone γ Finset.univ, γ, Finset.univ, rfl⟩
    let τ : siegelVoronoiConeFan.cones := ⟨vorFaceRealCone γ I, γ, I, rfl⟩
    IsOpenImmersion (siegelToricFaceInclusion N hN
      (σ := σ) (τ := τ) (vorFaceRealCone_isFaceOf_of_subset γ (Finset.subset_univ I)).le).left := by
  intro σ τ
  have hle : τ.1 ≤ σ.1 := (vorFaceRealCone_isFaceOf_of_subset γ (Finset.subset_univ I)).le
  let _ := (siegelToricCoordRingRestrict N hN hle).toAlgebra
  have _ := isLocalization_away_vorFace N hN γ I
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap (siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ))
      (siegelToricCoordRing N hN (vorFaceRealCone γ I)))))
  exact IsOpenImmersion.of_isLocalization
    (AddMonoidAlgebra.single (siegelFaceComplChar N hN γ I) (1 : modStackBaseRing (2 * N)))

/-- Strict normal crossings boundary divisor monomial $q_0 q_1 q_2$ on the maximal chart
`vorFaceRealCone γ Finset.univ`. -/
@[expose]
noncomputable def siegelBoundaryDivisorMonomial (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ) :=
  siegelToricBoundaryCoord N hN γ 0 * siegelToricBoundaryCoord N hN γ 1 *
    siegelToricBoundaryCoord N hN γ 2

/-- Closed SNC boundary stratum $V(q_j : j \in J)$ of codimension $|J|$ inside the maximal chart
`vorFaceRealCone γ Finset.univ`. -/
@[expose]
noncomputable def siegelToricBoundaryStratum (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (J : Finset (Fin 3)) :
    Over (Spec (CommRingCat.of (modStackBaseRing (2 * N)))) :=
  let I_J : Ideal (siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ)) :=
    Ideal.span (siegelToricBoundaryCoord N hN γ '' (J : Set (Fin 3)))
  Over.mk (Spec.map (CommRingCat.ofHom
    ((Ideal.Quotient.mk I_J).comp (algebraMap (modStackBaseRing (2 * N)) _))))

/-- **Strict Normal Crossings (SNC) boundary smoothness**: on every maximal Voronoi chart, the
boundary divisor monomial $q_0 q_1 q_2$ is a non-zero-divisor, and every closed stratum
$V(q_j : j \in J)$ ($J \subseteq \{0, 1, 2\}$) is `SmoothOfRelativeDimension (3 - J.card)` over
$\mathrm{Spec}\,\mathbb{Z}[1/(2N)]$ (corank-$1$ divisors of relative dimension $2$, corank-$2$
curves of relative dimension $1$, and triple-intersection apex points of relative dimension $0$). -/
theorem smoothOfRelativeDimension_siegelToricBoundaryStratum (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (J : Finset (Fin 3)) :
    siegelBoundaryDivisorMonomial N hN γ ∈
        nonZeroDivisors (siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ)) ∧
      SmoothOfRelativeDimension (3 - J.card) (siegelToricBoundaryStratum N hN γ J).hom := by
  classical
  set R := modStackBaseRing (2 * N)
  set A := siegelToricCoordRing N hN (vorFaceRealCone γ Finset.univ)
  set e := siegelToricCoordRingMaxEquiv N hN γ
  have hnz : siegelBoundaryDivisorMonomial N hN γ ∈ nonZeroDivisors A := by
    have _ : IsDomain R :=
      IsLocalization.Away.isDomain (S := R) (x := ((2 * N : ℕ) : ℤ)) (by omega)
    have _ : IsDomain (MvPolynomial (Fin 3) R) := inferInstance
    have hne : e (siegelBoundaryDivisorMonomial N hN γ) ≠ 0 := by
      have heq : e (siegelBoundaryDivisorMonomial N hN γ) =
          MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
        simp [siegelBoundaryDivisorMonomial, e]
      rw [heq]
      exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
        (MvPolynomial.X_ne_zero 2)
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply e.injective
    have hx' : e x * e (siegelBoundaryDivisorMonomial N hN γ) = 0 := by
      rw [← map_mul, hx, map_zero]
    rw [map_zero]
    exact (mul_eq_zero.mp hx').resolve_right hne
  refine ⟨hnz, ?_⟩
  set I_J : Ideal A := Ideal.span (siegelToricBoundaryCoord N hN γ '' (J : Set (Fin 3)))
  let fwd0 : A →ₐ[R] MvPolynomial {j : Fin 3 // j ∉ J} R :=
    (MvPolynomial.aeval fun j : Fin 3 ↦
      if h : j ∉ J then MvPolynomial.X (⟨j, h⟩ : {j : Fin 3 // j ∉ J}) else 0).comp e.toAlgHom
  have hfwd0_coord (j : Fin 3) : fwd0 (siegelToricBoundaryCoord N hN γ j) =
      if h : j ∉ J then MvPolynomial.X ⟨j, h⟩ else 0 := by
    change MvPolynomial.aeval _ (e (siegelToricBoundaryCoord N hN γ j)) = _
    rw [siegelToricCoordRingMaxEquiv_boundaryCoord, MvPolynomial.aeval_X]
  have hker : ∀ a ∈ I_J, fwd0 a = 0 := by
    intro a ha
    have hsub : I_J ≤ RingHom.ker fwd0.toRingHom := Ideal.span_le.mpr (by
      rintro _ ⟨j, hj, rfl⟩
      change fwd0 (siegelToricBoundaryCoord N hN γ j) = 0
      rw [hfwd0_coord]
      simp [Finset.mem_coe.mp hj])
    exact hsub ha
  let fwd : A ⧸ I_J →ₐ[R] MvPolynomial {j : Fin 3 // j ∉ J} R :=
    Ideal.Quotient.liftₐ I_J fwd0 hker
  let bwd : MvPolynomial {j : Fin 3 // j ∉ J} R →ₐ[R] A ⧸ I_J :=
    MvPolynomial.aeval fun j ↦ Ideal.Quotient.mk I_J (siegelToricBoundaryCoord N hN γ j.1)
  let qEquiv : (A ⧸ I_J) ≃ₐ[R] MvPolynomial {j : Fin 3 // j ∉ J} R :=
    AlgEquiv.ofAlgHom fwd bwd
      (MvPolynomial.algHom_ext fun j ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, MvPolynomial.aeval_X]
        change fwd0 (siegelToricBoundaryCoord N hN γ j.1) = MvPolynomial.X j
        rw [hfwd0_coord]; simp [j.2])
      (by
        apply Ideal.Quotient.algHom_ext
        have hmv : (((bwd.comp fwd).comp (Ideal.Quotient.mkₐ R I_J)).comp e.symm.toAlgHom) =
            (Ideal.Quotient.mkₐ R I_J).comp e.symm.toAlgHom := by
          refine MvPolynomial.algHom_ext fun j ↦ ?_
          change bwd (fwd (Ideal.Quotient.mk I_J (siegelToricBoundaryCoord N hN γ j))) =
            Ideal.Quotient.mk I_J (siegelToricBoundaryCoord N hN γ j)
          have hfwd : fwd (Ideal.Quotient.mk I_J (siegelToricBoundaryCoord N hN γ j)) =
              if h : j ∉ J then MvPolynomial.X ⟨j, h⟩ else 0 := hfwd0_coord j
          rw [hfwd]
          by_cases hj : j ∉ J
          · simp [hj, bwd]
          · push Not at hj
            have hmem : siegelToricBoundaryCoord N hN γ j ∈ I_J :=
              Ideal.subset_span ⟨j, hj, rfl⟩
            have hq0 : Ideal.Quotient.mk I_J (siegelToricBoundaryCoord N hN γ j) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr hmem
            simp [hj, hq0]
        apply AlgHom.ext; intro a
        have h := AlgHom.congr_fun hmv (e a)
        simpa using h)
  have hcard : Fintype.card {j : Fin 3 // j ∉ J} = 3 - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have _ : Algebra.IsStandardSmoothOfRelativeDimension (3 - J.card) R
      (MvPolynomial {j : Fin 3 // j ∉ J} R) := by
    have hbase := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial
      (R := R) (ι := {j : Fin 3 // j ∉ J})
    simpa [Nat.card_eq_fintype_card, hcard] using hbase
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension (3 - J.card) R (A ⧸ I_J) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (3 - J.card) qEquiv.symm
  change SmoothOfRelativeDimension (3 - J.card) (Spec.map (CommRingCat.ofHom
    (algebraMap R (A ⧸ I_J))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (3 - J.card))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (3 - J.card)).mpr hstd)

/-- $\mathrm{GL}_2(\mathbb{Z})$ action on the cones of `siegelVoronoiConeFan`. -/
@[expose]
noncomputable def siegelVoronoiConeAct (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (sigma : siegelVoronoiConeFan.cones) : siegelVoronoiConeFan.cones :=
  ⟨PointedCone.map (vorSym2CongrLin γ).toLinearMap sigma.1,
    siegelVoronoiConeFan.gl2_equivariant γ sigma.2⟩

/-- Underlying cone of `siegelVoronoiConeAct`. -/
theorem siegelVoronoiConeAct_coe (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (sigma : siegelVoronoiConeFan.cones) :
    (siegelVoronoiConeAct γ sigma).1 =
      PointedCone.map (vorSym2CongrLin γ).toLinearMap sigma.1 := rfl

/-- Contragredient `AddEquiv` on dual semigroups from $\gamma \in \mathrm{GL}_2(\mathbb{Z})$. -/
@[expose]
noncomputable def siegelVoronoiDualActEquiv (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (sigma : siegelVoronoiConeFan.cones) :
    dualSemigroup (isIntegralLattice_siegelLevel N hN) (siegelVoronoiConeAct γ sigma).1 ≃+
      dualSemigroup (isIntegralLattice_siegelLevel N hN) sigma.1 := by
  have hcompat : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) ℤ)
      (m : IntegralCharacter (Fin 3 → ℤ)) (x : Fin 3 → ℝ),
      (isIntegralLattice_intCast 3).realCharacter (m.comp (vorSym2CongrAddEquiv g).toAddMonoidHom)
        x = (isIntegralLattice_intCast 3).realCharacter m (vorSym2CongrLin g x) := by
    intro g m
    have hL : ((isIntegralLattice_intCast 3).realCharacter m).comp
          (vorSym2CongrLin g).toLinearMap =
        (isIntegralLattice_intCast 3).realCharacter
          (m.comp (vorSym2CongrAddEquiv g).toAddMonoidHom) := by
      refine (isIntegralLattice_intCast 3).eq_realCharacter fun v ↦ ?_
      change (isIntegralLattice_intCast 3).realCharacter m (vorSym2CongrLin g (vorIntCast v)) = _
      rw [vorSym2CongrLin_vorIntCast,
        show vorIntCast _ = ((Int.castAddHom ℝ).compLeft (Fin 3)) _ from rfl,
        (isIntegralLattice_intCast 3).realCharacter_apply]
      rfl
    intro x
    exact (LinearMap.congr_fun hL x).symm
  refine
    { toFun := fun m ↦ ⟨m.1.comp (vorSym2CongrAddEquiv γ).toAddMonoidHom, by
        rw [dualSemigroup_siegelLevel_eq N hN, mem_dualSemigroup]
        intro x hx
        rw [hcompat γ m.1 x]
        have hm1 : m.1 ∈ dualSemigroup (isIntegralLattice_intCast 3)
            (siegelVoronoiConeAct γ sigma).1 :=
          (SetLike.ext_iff.mp (dualSemigroup_siegelLevel_eq N hN _) m.1).mp m.2
        rw [mem_dualSemigroup] at hm1
        exact hm1 (PointedCone.mem_map.mpr ⟨x, hx, rfl⟩)⟩
      invFun := fun m ↦ ⟨m.1.comp (vorSym2CongrAddEquiv γ⁻¹).toAddMonoidHom, by
        rw [dualSemigroup_siegelLevel_eq N hN, mem_dualSemigroup]
        rintro _ ⟨x, hx, rfl⟩
        rw [hcompat γ⁻¹ m.1]
        have hlin : vorSym2CongrLin γ⁻¹
            (((vorSym2CongrLin γ).toLinearMap.restrictScalars (Nonneg ℝ)) x) = x :=
          (vorSym2CongrLin γ).left_inv x
        rw [hlin]
        have hm1 : m.1 ∈ dualSemigroup (isIntegralLattice_intCast 3) sigma.1 :=
          (SetLike.ext_iff.mp (dualSemigroup_siegelLevel_eq N hN _) m.1).mp m.2
        rw [mem_dualSemigroup] at hm1
        exact hm1 hx⟩
      left_inv := fun m ↦ Subtype.ext (AddMonoidHom.ext fun v ↦
        congrArg m.1 ((vorSym2CongrAddEquiv γ).right_inv v))
      right_inv := fun m ↦ Subtype.ext (AddMonoidHom.ext fun v ↦
        congrArg m.1 ((vorSym2CongrAddEquiv γ).left_inv v))
      map_add' := fun _ _ ↦ rfl }

/-- Evaluation lemma for `siegelVoronoiDualActEquiv`. -/
@[simp]
theorem siegelVoronoiDualActEquiv_apply (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (sigma : siegelVoronoiConeFan.cones)
    (m : dualSemigroup (isIntegralLattice_siegelLevel N hN) (siegelVoronoiConeAct γ sigma).1)
    (v : Fin 3 → ℤ) :
    (siegelVoronoiDualActEquiv N hN γ sigma m : IntegralCharacter (Fin 3 → ℤ)) v =
      (m : IntegralCharacter (Fin 3 → ℤ)) (vorSym2CongrMat γ.1 *ᵥ v) := rfl

/-- **$\mathrm{GL}_2(\mathbb{Z})$ chart overlap transition isomorphism**
$U_{\sigma, N} \xrightarrow{\;\sim\;} U_{\gamma \cdot \sigma, N}$ over
$\mathrm{Spec}\,\mathbb{Z}[1/(2N)]$. -/
@[expose]
noncomputable def siegelToricChartGL2Iso (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (sigma : siegelVoronoiConeFan.cones) :
    siegelToricBoundaryChart N hN sigma ≅
      siegelToricBoundaryChart N hN (siegelVoronoiConeAct γ sigma) :=
  let e := AddMonoidAlgebra.domCongr (modStackBaseRing (2 * N)) (modStackBaseRing (2 * N))
    (siegelVoronoiDualActEquiv N hN γ sigma)
  Over.isoMk
    (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op)
    (by
      change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap (modStackBaseRing (2 * N))
              (siegelToricCoordRing N hN (siegelVoronoiConeAct γ sigma).1))) =
        Spec.map (CommRingCat.ofHom
          (algebraMap (modStackBaseRing (2 * N)) (siegelToricCoordRing N hN sigma.1)))
      rw [← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro r
      exact e.commutes r)

private lemma domCongr_toRingHom_single {R M₁ M₂ : Type*} [CommSemiring R] [AddMonoid M₁]
    [AddMonoid M₂] (e : M₁ ≃+ M₂) (m : M₁) (r : R) :
    (AddMonoidAlgebra.domCongr R R e).toRingHom (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single (e m) r := by
  change AddMonoidAlgebra.domCongr R R e (AddMonoidAlgebra.single m r) = _
  simp only [AddMonoidAlgebra.domCongr_single]

/-- Compatibility of `siegelToricChartGL2Iso` with face inclusions $\tau \le \sigma$. -/
theorem siegelToricChartGL2Iso_face_compat (N : ℕ) (hN : 3 ≤ N)
    (γ : Matrix.GeneralLinearGroup (Fin 2) ℤ) {σ τ : siegelVoronoiConeFan.cones}
    (hτσ : τ.1 ≤ σ.1) :
    siegelToricFaceInclusion N hN hτσ ≫ (siegelToricChartGL2Iso N hN γ σ).hom =
      (siegelToricChartGL2Iso N hN γ τ).hom ≫
        siegelToricFaceInclusion N hN (Submodule.map_mono hτσ) := by
  ext1
  let R := modStackBaseRing (2 * N)
  have hγ : (siegelVoronoiConeAct γ τ).1 ≤ (siegelVoronoiConeAct γ σ).1 := Submodule.map_mono hτσ
  change Spec.map (CommRingCat.ofHom (siegelToricCoordRingRestrict N hN hτσ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.domCongr R R
        (siegelVoronoiDualActEquiv N hN γ σ)).toRingHom) =
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.domCongr R R
        (siegelVoronoiDualActEquiv N hN γ τ)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (siegelToricCoordRingRestrict N hN hγ).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_)
    (fun m ↦ ?_))) <;>
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, domCongr_toRingHom_single,
      siegelToricCoordRingRestrict, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single]
  · simp only [map_zero]
  · rfl

/-- Identity law for the $\mathrm{GL}_2(\mathbb{Z})$ action on Voronoi cones. -/
@[simp]
theorem siegelVoronoiConeAct_one (sigma : siegelVoronoiConeFan.cones) :
    siegelVoronoiConeAct 1 sigma = sigma := by
  apply Subtype.ext; rcases sigma with ⟨_, γ₀, I, rfl⟩
  simp only [siegelVoronoiConeAct_coe, map_vorSym2CongrLin_vorFaceRealCone, one_mul]

/-- Associativity law for the $\mathrm{GL}_2(\mathbb{Z})$ action on Voronoi cones. -/
@[simp]
theorem siegelVoronoiConeAct_mul (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (sigma : siegelVoronoiConeFan.cones) :
    siegelVoronoiConeAct γ₁ (siegelVoronoiConeAct γ₂ sigma) =
      siegelVoronoiConeAct (γ₁ * γ₂) sigma := by
  apply Subtype.ext; rcases sigma with ⟨_, γ₀, I, rfl⟩
  simp only [siegelVoronoiConeAct_coe, map_vorSym2CongrLin_vorFaceRealCone, mul_assoc]

private lemma cocycle_cast_eq (N : ℕ) (hN : 3 ≤ N)
    {σ τ ρ : siegelVoronoiConeFan.cones} (h : τ = ρ)
    (φ : siegelToricCoordRing N hN τ.1 →+* siegelToricCoordRing N hN σ.1)
    (ψ : siegelToricCoordRing N hN ρ.1 →+* siegelToricCoordRing N hN σ.1)
    (hφ : ∀ m r, φ (AddMonoidAlgebra.single ⟨m.1, h.symm ▸ m.2⟩ r) =
      ψ (AddMonoidAlgebra.single m r))
    (f : siegelToricBoundaryChart N hN σ ⟶ siegelToricBoundaryChart N hN τ)
    (g : siegelToricBoundaryChart N hN σ ⟶ siegelToricBoundaryChart N hN ρ)
    (hf : f.left = Spec.map (CommRingCat.ofHom φ))
    (hg : g.left = Spec.map (CommRingCat.ofHom ψ)) :
    f ≫ eqToHom (congrArg (siegelToricBoundaryChart N hN) h) = g := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  ext1; rw [hf, hg]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (AddMonoidAlgebra.ringHom_ext (fun r ↦ hφ 0 r) (fun m ↦ hφ m 1)))

/-- **Scheme-level $\mathrm{GL}_2(\mathbb{Z})$ cocycle identities** on `siegelToricChartGL2Iso`:
$1 \in \mathrm{GL}_2(\mathbb{Z})$ induces the identity morphism and composition of overlap
isomorphisms for $\gamma_1$ and $\gamma_2$ equals that for $\gamma_2 \gamma_1$ (up to the
canonical cone-action `eqToHom` casts) in `Over (Spec (CommRingCat.of (modStackBaseRing (2 * N))))`.
-/
theorem siegelToricChartGL2Iso_cocycle (N : ℕ) (hN : 3 ≤ N)
    (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin 2) ℤ) (sigma : siegelVoronoiConeFan.cones) :
    (siegelToricChartGL2Iso N hN 1 sigma).hom ≫
        eqToHom (congrArg (siegelToricBoundaryChart N hN) (siegelVoronoiConeAct_one sigma)) =
      𝟙 (siegelToricBoundaryChart N hN sigma) ∧
    (siegelToricChartGL2Iso N hN γ₁ sigma).hom ≫
        (siegelToricChartGL2Iso N hN γ₂ (siegelVoronoiConeAct γ₁ sigma)).hom ≫
        eqToHom (congrArg (siegelToricBoundaryChart N hN)
          (siegelVoronoiConeAct_mul γ₂ γ₁ sigma)) =
      (siegelToricChartGL2Iso N hN (γ₂ * γ₁) sigma).hom := by
  let R := modStackBaseRing (2 * N)
  refine ⟨cocycle_cast_eq N hN (siegelVoronoiConeAct_one sigma)
      (AddMonoidAlgebra.domCongr R R (siegelVoronoiDualActEquiv N hN 1 sigma)).toRingHom
      (RingHom.id _) (fun m r ↦ ?_) _ _ rfl (Spec.map_id _).symm, ?_⟩
  · rw [domCongr_toRingHom_single, RingHom.id_apply]
    congr 1; refine Subtype.ext (AddMonoidHom.ext fun v ↦ ?_)
    change m.1 (vorSym2CongrMat (1 : Matrix.GeneralLinearGroup (Fin 2) ℤ).1 *ᵥ v) = m.1 v
    rw [Units.val_one, (vorSym2CongrMat_hom_and_det (1 : Matrix (Fin 2) (Fin 2) ℤ) 1).1,
      Matrix.one_mulVec]
  · rw [← Category.assoc]
    refine cocycle_cast_eq N hN (siegelVoronoiConeAct_mul γ₂ γ₁ sigma)
      ((AddMonoidAlgebra.domCongr R R (siegelVoronoiDualActEquiv N hN γ₁ sigma)).toRingHom.comp
        (AddMonoidAlgebra.domCongr R R
          (siegelVoronoiDualActEquiv N hN γ₂ (siegelVoronoiConeAct γ₁ sigma))).toRingHom)
      (AddMonoidAlgebra.domCongr R R (siegelVoronoiDualActEquiv N hN (γ₂ * γ₁) sigma)).toRingHom
      (fun m r ↦ ?_) _ _ (Spec.map_comp _ _).symm rfl
    simp only [RingHom.comp_apply, domCongr_toRingHom_single]
    congr 1; refine Subtype.ext (AddMonoidHom.ext fun v ↦ ?_)
    change m.1 (vorSym2CongrMat γ₂.1 *ᵥ (vorSym2CongrMat γ₁.1 *ᵥ v)) =
      m.1 (vorSym2CongrMat (γ₂ * γ₁).1 *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← (vorSym2CongrMat_hom_and_det γ₂.1 γ₁.1).2.1]; rfl


end ToricBoundaryCharts

/-! ### 3. Toroidal / Raynaud / Tube Bridges, Closed Realizations, and 4-Way Sharpness -/

section BridgesAndSharpness

/-- Bridge mapping an integral character to its upper-triangular matrix representative for
`ToroidalCuspChart.cuspPairing`. -/
@[expose]
def vorCharToUpperTri (m : IntegralCharacter (Fin 3 → ℤ)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![m ![1, 0, 0], m ![0, 1, 0]], ![0, m ![0, 0, 1]]]

/-- Bridge mapping a symmetric integer matrix $T$ to the integral trace character
$v \mapsto \mathrm{tr}(T \cdot \mathrm{vorSym2Mat}(v))$. -/
@[expose]
def symIntMatToChar (T : Matrix (Fin 2) (Fin 2) ℤ) : IntegralCharacter (Fin 3 → ℤ) where
  toFun v := T 0 0 * v 0 + 2 * T 0 1 * v 1 + T 1 1 * v 2
  map_zero' := by simp
  map_add' _ _ := by simp; ring

/-- Coordinate evaluation of `symIntMatToChar`. -/
@[simp]
theorem symIntMatToChar_apply (T : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 3 → ℤ) :
    symIntMatToChar T v = T 0 0 * v 0 + 2 * T 0 1 * v 1 + T 1 1 * v 2 := rfl

/-- `symIntMatToChar` injects symmetric integer matrices into integral characters (with even
middle coefficient $2 T_{01}$). -/
theorem symIntMatToChar_injective {T₁ T₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : T₁.IsSymm) (h₂ : T₂.IsSymm) (heq : symIntMatToChar T₁ = symIntMatToChar T₂) :
    T₁ = T₂ := by
  have h0 : T₁ 0 0 = T₂ 0 0 := by simpa using congrFun (congrArg DFunLike.coe heq) ![1, 0, 0]
  have h1 : 2 * T₁ 0 1 = 2 * T₂ 0 1 := by
    simpa using congrFun (congrArg DFunLike.coe heq) ![0, 1, 0]
  have h2 : T₁ 1 1 = T₂ 1 1 := by simpa using congrFun (congrArg DFunLike.coe heq) ![0, 0, 1]
  have h10₁ : T₁ 1 0 = T₁ 0 1 := congrFun (congrFun h₁.eq 0) 1
  have h10₂ : T₂ 1 0 = T₂ 0 1 := congrFun (congrFun h₂.eq 0) 1
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> omega

/-- **Bridge to `ToroidalCuspChart` and `SiegelThreeTor`**: identifies the rays and dual cone of
`vorPrincipalMaxCone` with `ToroidalCuspChart.siegelFlipCone`, confirms injectivity of formal
completion `coneFormalHom`, and establishes neatness and regularity of all four canonical genus-$2$
cusp strata of `SiegelThreeTor`. -/
theorem siegelVoronoi_toroidalCuspChart_and_threeTor_bridge (N : ℕ) (hN : 3 ≤ N) :
    (∀ j : Fin 3, vorSym2Mat (vorPrincipalMaxCone.ray j) =
        NumberTheory.ShimuraVarieties.siegelFlipCone.ray j) ∧
      (∀ m : IntegralCharacter (Fin 3 → ℤ),
        m ∈ dualSemigroup (isIntegralLattice_siegelLevel N hN) vorPrincipalCone ↔
          NumberTheory.ShimuraVarieties.InDualCone
            NumberTheory.ShimuraVarieties.siegelTwoLattice
            NumberTheory.ShimuraVarieties.siegelFlipCone (vorCharToUpperTri m)) ∧
      Function.Injective
        (NumberTheory.ShimuraVarieties.coneFormalHom 3 (modStackBaseRing (2 * N))) ∧
      (NumberTheory.ShimuraVarieties.SiegelThreeTor.IsNeatLevel N ∧
        NumberTheory.ShimuraVarieties.SiegelThreeTor.IsRegularStrat
          (NumberTheory.ShimuraVarieties.SiegelThreeTor.interiorStrat N) ∧
        NumberTheory.ShimuraVarieties.SiegelThreeTor.IsRegularStrat
          (NumberTheory.ShimuraVarieties.SiegelThreeTor.klingenStrat N) ∧
        NumberTheory.ShimuraVarieties.SiegelThreeTor.IsRegularStrat
          (NumberTheory.ShimuraVarieties.SiegelThreeTor.siegelCornerStrat N) ∧
        NumberTheory.ShimuraVarieties.SiegelThreeTor.IsRegularStrat
          (NumberTheory.ShimuraVarieties.SiegelThreeTor.siegelApexStrat N)) := by
  have hrays : ∀ j : Fin 3, vorSym2Mat (vorPrincipalMaxCone.ray j) =
      NumberTheory.ShimuraVarieties.siegelFlipCone.ray j := fun j ↦ by
    fin_cases j <;> (ext a b; fin_cases a <;> fin_cases b <;> rfl)
  have hdual : ∀ m : IntegralCharacter (Fin 3 → ℤ),
      m ∈ dualSemigroup (isIntegralLattice_siegelLevel N hN) vorPrincipalCone ↔
        NumberTheory.ShimuraVarieties.InDualCone
          NumberTheory.ShimuraVarieties.siegelTwoLattice
          NumberTheory.ShimuraVarieties.siegelFlipCone (vorCharToUpperTri m) := by
    intro m
    rw [vorPrincipalCone_eq_face, mem_dualSemigroup_vorFaceRealCone_iff N hN]
    have hpair (j : Fin 3) :
        NumberTheory.ShimuraVarieties.coneCoord NumberTheory.ShimuraVarieties.siegelTwoLattice
          NumberTheory.ShimuraVarieties.siegelFlipCone (vorCharToUpperTri m) j =
            m ((vorOrbitMaxCone 1).ray j) := by
      rw [vorOrbitMaxCone_one_ray]
      have hdecomp : ∀ v : Fin 3 → ℤ,
          m v = v 0 * m ![1, 0, 0] + v 1 * m ![0, 1, 0] + v 2 * m ![0, 0, 1] := fun v ↦ by
        have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
          ext i; fin_cases i <;> simp
        conv_lhs => rw [hv]
        simp only [map_add, map_zsmul, smul_eq_mul]
      change NumberTheory.ShimuraVarieties.cuspPairing
        NumberTheory.ShimuraVarieties.siegelTwoLattice
        (NumberTheory.ShimuraVarieties.siegelFlipCone.ray j) (vorCharToUpperTri m) = _
      rw [← hrays j, NumberTheory.ShimuraVarieties.cuspPairing_def, hdecomp]
      change Matrix.trace ((vorSym2Mat (vorPrincipalMaxCone.ray j))ᴴ * vorCharToUpperTri m) = _
      fin_cases j <;>
        simp [vorPrincipalMaxCone_rays, vorCharToUpperTri, Matrix.trace, Matrix.mul_apply,
          Fin.sum_univ_two]
      ring
    exact ⟨fun h j ↦ by rw [hpair j]; exact h j (Finset.mem_univ j),
      fun h j _ ↦ by rw [← hpair j]; exact h j⟩
  have hstrata := NumberTheory.ShimuraVarieties.SiegelThreeTor.genus_two_canonical_strata hN
  have hneat := (NumberTheory.ShimuraVarieties.SiegelThreeTor.is_neat_level_iff_three_le
    (by omega)).1.mpr hN
  exact ⟨hrays, hdual,
    NumberTheory.ShimuraVarieties.monoidToFormalChart_injective 3 (modStackBaseRing (2 * N)),
    ⟨hneat, hstrata.1, hstrata.2.1, hstrata.2.2.1, hstrata.2.2.2⟩⟩

/-- **Bridge to `SemiabelianRaynaudExtension` (`dualToroidalMonoid` and `cartanRankTwoPairing`)**:
shows that `symIntMatToChar` pulls back the half-integral dual semigroup `dualSemigroup` to the
integral symmetric `dualToroidalMonoid` (embedding `dualToroidalMonoid` as the index-$2$
even-off-diagonal submonoid), identifies `cartanRankTwoPairing` with the barycenter of
`vorPrincipalCone`, places its Raynaud degeneration ray in `vorPrincipalCone`, and proves
coercivity along that ray. -/
theorem siegelVoronoi_dualToroidalMonoid_and_cartan_bridge (N : ℕ) (hN : 3 ≤ N)
    (sigma : siegelVoronoiConeFan.cones) :
    (∀ T : Matrix (Fin 2) (Fin 2) ℤ, T.IsSymm →
      (T ∈ ShimuraVarieties.dualToroidalMonoid (vorSym2Mat '' (sigma.1 : Set (Fin 3 → ℝ))) ↔
        symIntMatToChar T ∈ dualSemigroup (isIntegralLattice_siegelLevel N hN) sigma.1)) ∧
      ShimuraVarieties.realPeriodMatrix ShimuraVarieties.cartanRankTwoPairing =
        vorSym2Mat (vorIntCast (vorPrincipalMaxCone.ray 0 + vorPrincipalMaxCone.ray 1 +
          vorPrincipalMaxCone.ray 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        matToVorSym2 (ShimuraVarieties.raynaudDegenerationRay
          ShimuraVarieties.cartanRankTwoPairing t) ∈ vorPrincipalCone) ∧
      (∀ T : Matrix (Fin 2) (Fin 2) ℤ,
        (T.map Int.cast : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef → T ≠ 0 →
        Filter.Tendsto
          (fun t : ℝ ↦ ShimuraVarieties.matrixTracePairing (T.map Int.cast)
            (ShimuraVarieties.raynaudDegenerationRay ShimuraVarieties.cartanRankTwoPairing t))
          Filter.atTop Filter.atTop) := by
  have htr : ∀ (T : Matrix (Fin 2) (Fin 2) ℤ), T.IsSymm → ∀ x : Fin 3 → ℝ,
      (isIntegralLattice_intCast 3).realCharacter (symIntMatToChar T) x =
        ShimuraVarieties.matrixTracePairing (T.map Int.cast) (vorSym2Mat x) := by
    intro T hT
    have hT10 : T 1 0 = T 0 1 := congrFun (congrFun hT.eq 0) 1
    let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ShimuraVarieties.matrixTracePairing (T.map Int.cast) (vorSym2Mat x)
        map_add' := fun x y ↦ by
          change Matrix.trace _ = Matrix.trace _ + Matrix.trace _
          simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
        map_smul' := fun c x ↦ by
          change Matrix.trace _ = c * Matrix.trace _
          simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring }
    have hL : φ = (isIntegralLattice_intCast 3).realCharacter (symIntMatToChar T) := by
      refine (isIntegralLattice_intCast 3).eq_realCharacter fun v ↦ ?_
      change Matrix.trace ((T.map Int.cast) * vorSym2Mat (vorIntCast v)) = _
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hT10]; ring
    intro x
    exact (LinearMap.congr_fun hL x).symm
  have hcartan : ShimuraVarieties.realPeriodMatrix ShimuraVarieties.cartanRankTwoPairing =
      vorSym2Mat ![2, -1, 2] := by
    ext i j
    change ((ShimuraVarieties.symmetricPeriodMatrix ShimuraVarieties.cartanRankTwoPairing i j : ℤ) :
      ℝ) = _
    rw [ShimuraVarieties.symmetricPeriodMatrix_cartanRankTwo.1]
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨fun T hT ↦ ?_, ?_, ?_, fun T hTpsd hTne ↦
    ShimuraVarieties.tendsto_tracePairing_raynaudDegenerationRay_atTop
      ShimuraVarieties.isFaltingsChaiPositive_cartanRankTwoPairing hTpsd hTne⟩
  · rw [dualSemigroup_siegelLevel_eq N hN, mem_dualSemigroup]
    change (T.IsSymm ∧ ∀ X ∈ vorSym2Mat '' (sigma.1 : Set (Fin 3 → ℝ)),
        0 ≤ ShimuraVarieties.matrixTracePairing (T.map Int.cast) X) ↔ _
    simp only [hT, true_and, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h x hx ↦ by rw [htr T hT x]; exact h x hx,
      fun h x hx ↦ by rw [← htr T hT x]; exact h hx⟩
  · rw [hcartan]
    rcases vorPrincipalMaxCone_rays with ⟨hr0, hr1, hr2⟩
    rw [hr0, hr1, hr2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro t ht
    rw [vorPrincipalCone_eq_face, mem_vorFaceRealCone_iff]
    refine ⟨fun j ↦ ?_, fun j hj ↦ False.elim (hj (Finset.mem_univ j))⟩
    rw [vorOrbitMaxCone_one_rayMatrix, vorPrincipalMaxCone_unimodular_and_dual.2.2.1]
    have hray : matToVorSym2 (ShimuraVarieties.raynaudDegenerationRay
        ShimuraVarieties.cartanRankTwoPairing t) = t • (![2, -1, 2] : Fin 3 → ℝ) := by
      change matToVorSym2 (t • ShimuraVarieties.realPeriodMatrix
        ShimuraVarieties.cartanRankTwoPairing) = _
      rw [hcartan]
      ext i; fin_cases i <;> rfl
    rw [hray, Matrix.mulVec_smul, vorPrincipalDualMat_mulVec_barycenter]
    fin_cases j <;> simp [ht]

/-- **Bridge to `TubeUniformization`**: characterizes dual semigroup membership by complex norm
boundedness on the level-$N$ Siegel tube and evaluates exponential boundary decay
$\exp(-2\pi t / N)$ along the `cartanRankTwoPairing` barycenter ray. -/
theorem siegelVoronoi_tubeUniformization_bridge (N : ℕ) (hN : 3 ≤ N)
    (sigma : siegelVoronoiConeFan.cones) (y₀ : Fin 3 → ℝ) (m : IntegralCharacter (Fin 3 → ℤ)) :
    (m ∈ dualSemigroup (isIntegralLattice_siegelLevel N hN) sigma.1 ↔
      BddAbove ((fun t : ComplexTorus (Fin 3 → ℤ) ↦ ‖((t m : ℂˣ) : ℂ)‖) ''
        PaperLib.Toric.IsIntegralLattice.siegelTube (isIntegralLattice_siegelLevel N hN)
          ((y₀ + ·) '' (sigma.1 : Set (Fin 3 → ℝ))))) ∧
      ∀ (j : Fin 3) (t : ℝ),
        let uj : IntegralCharacter (Fin 3 → ℤ) :=
          ((vorMaxConeDualEquiv N hN 1).symm (Finsupp.single j 1)).1
        ‖((PaperLib.Toric.IsIntegralLattice.tubeExp (isIntegralLattice_siegelLevel N hN)
            (0, t • ![2, -1, 2]) uj : ℂˣ) : ℂ)‖ = Real.exp (-2 * Real.pi * t / (N : ℝ)) := by
  refine ⟨PaperLib.Toric.IsIntegralLattice.mem_dualSemigroup_iff_bddAbove_siegelTube
      (isIntegralLattice_siegelLevel N hN) sigma.1 y₀ m, fun j t ↦ ?_⟩
  dsimp only
  set uj := ((vorMaxConeDualEquiv N hN 1).symm (Finsupp.single j 1)).1
  rw [PaperLib.Toric.IsIntegralLattice.norm_tubeExp_apply, realCharacter_siegelLevel_eq N hN]
  have h1 : (isIntegralLattice_intCast 3).realCharacter uj (t • ![2, -1, 2]) = t := by
    rw [map_smul, smul_eq_mul]
    have hbary : (![2, -1, 2] : Fin 3 → ℝ) =
        vorIntCast (vorPrincipalMaxCone.ray 0 + vorPrincipalMaxCone.ray 1 +
          vorPrincipalMaxCone.ray 2) := by
      rcases vorPrincipalMaxCone_rays with ⟨hr0, hr1, hr2⟩
      rw [hr0, hr1, hr2]
      ext i; fin_cases i <;> simp
    rw [hbary, show vorIntCast _ = ((Int.castAddHom ℝ).compLeft (Fin 3)) _ from rfl,
      (isIntegralLattice_intCast 3).realCharacter_apply]
    have hval (k : Fin 3) : uj (vorPrincipalMaxCone.ray k) = if k = j then 1 else 0 := by
      rw [← vorOrbitMaxCone_one_ray, vorMaxConeDualEquiv_symm_ray, Finsupp.single_apply]
      by_cases hjk : j = k <;> simp [hjk, eq_comm]
    rw [map_add, map_add, hval 0, hval 1, hval 2]; fin_cases j <;> simp
  rw [h1]; congr 1; ring


private theorem singularCone_not_free_and_not_smooth :
    let S := dualSemigroup (isIntegralLattice_intCast 3) vorSingularCone
    IsEmpty (S ≃+ (Fin 3 →₀ ℕ)) ∧
      ¬ SmoothOfRelativeDimension 3
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ (AddMonoidAlgebra ℚ S)))) := by
  classical
  set S := dualSemigroup (isIntegralLattice_intCast 3) vorSingularCone
  have hchar_ext : ∀ x y : S,
      x.1 ![1, 0, 0] = y.1 ![1, 0, 0] → x.1 ![0, 1, 0] = y.1 ![0, 1, 0] →
        x.1 ![0, 0, 1] = y.1 ![0, 0, 1] → x = y := fun x y h0 h1 h2 ↦ by
    apply Subtype.ext; apply AddMonoidHom.ext; intro v
    have hv : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hv]; simp only [map_add, map_zsmul, h0, h1, h2]
  let deg : S →+ ℤ :=
    { toFun := fun x ↦ x.1 ![1, 0, 0] + x.1 ![0, 1, 0] + x.1 ![0, 0, 1]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp; ring }
  have hdeg_nn : ∀ x : S, 0 ≤ deg x := fun x ↦ by
    have hx := (mem_dualSemigroup_vorSingularCone_iff x.1).mp x.2
    change 0 ≤ x.1 ![1, 0, 0] + x.1 ![0, 1, 0] + x.1 ![0, 0, 1]; omega
  have hdeg_zero : ∀ x : S, deg x = 0 ↔ x = 0 := fun x ↦ ⟨fun h ↦ by
    have hx := (mem_dualSemigroup_vorSingularCone_iff x.1).mp x.2
    change x.1 ![1, 0, 0] + x.1 ![0, 1, 0] + x.1 ![0, 0, 1] = 0 at h
    refine hchar_ext x 0 ?_ ?_ ?_ <;>
      (simp only [ZeroMemClass.coe_zero, AddMonoidHom.zero_apply]; omega),
    fun h ↦ by rw [h, map_zero]⟩
  have hatom_of_deg1 : ∀ u : S, deg u = 1 → IsAddAtom u := fun u hu ↦
    ⟨fun h0 ↦ by rw [h0, map_zero] at hu; omega, fun x y hxy ↦ by
      have hs : deg x + deg y = 1 := by rw [← map_add, hxy, hu]
      have hx := hdeg_nn x; have hy := hdeg_nn y
      have h0 : deg x = 0 ∨ deg y = 0 := by omega
      exact h0.imp (hdeg_zero x).mp (hdeg_zero y).mp⟩
  let atoms : Fin 4 → S :=
    ![⟨mkIntChar 2 (-1) 0, (mem_dualSemigroup_vorSingularCone_iff _).mpr (by simp)⟩,
      ⟨mkIntChar 0 1 0, (mem_dualSemigroup_vorSingularCone_iff _).mpr (by simp)⟩,
      ⟨mkIntChar 1 0 0, (mem_dualSemigroup_vorSingularCone_iff _).mpr (by simp)⟩,
      ⟨mkIntChar 0 0 1, (mem_dualSemigroup_vorSingularCone_iff _).mpr (by simp)⟩]
  have hatoms (k : Fin 4) : IsAddAtom (atoms k) :=
    hatom_of_deg1 _ (by fin_cases k <;> simp [deg, atoms])
  have hatoms_inj : Function.Injective atoms := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h0 := congrArg (fun u : S ↦ u.1 ![1, 0, 0]) hij
      have h1 := congrArg (fun u : S ↦ u.1 ![0, 1, 0]) hij
      have h2 := congrArg (fun u : S ↦ u.1 ![0, 0, 1]) hij
      simp [atoms] at h0 h1 h2
  refine ⟨⟨fun e ↦ ?_⟩, fun hsm ↦ ?_⟩
  · have hmap_atom (k : Fin 4) : ∃ j : Fin 3, e (atoms k) = Finsupp.single j 1 := by
      refine (isAddAtom_finsupp_iff _).mp
        ⟨fun h0 ↦ (hatoms k).1 (e.injective (h0.trans (map_zero e).symm)), fun x y hxy ↦ ?_⟩
      exact ((hatoms k).2 (e.symm x) (e.symm y) (e.injective (by simp [map_add, hxy]))).imp
        (fun h ↦ by simpa using congrArg e h) (fun h ↦ by simpa using congrArg e h)
    choose idx hidx using hmap_atom
    have hle := Fintype.card_le_of_injective idx fun i j hij ↦
      hatoms_inj (e.injective (by rw [hidx i, hidx j, hij]))
    simp at hle
  · rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 3)] at hsm
    rcases hsm with ⟨s, hs, hstd⟩
    let aug : AddMonoidAlgebra ℚ S →ₐ[ℚ] ℚ :=
      AddMonoidAlgebra.lift ℚ ℚ S
        { toFun := fun u ↦ if u.toAdd = 0 then 1 else 0
          map_one' := by simp
          map_mul' := fun x y ↦ by
            simp only [toAdd_mul]
            by_cases hx : x.toAdd = 0
            · simp [hx]
            · by_cases hy : y.toAdd = 0
              · simp [hx, hy]
              · have hxy : x.toAdd + y.toAdd ≠ 0 := fun h0 ↦ by
                  have h1 : deg x.toAdd + deg y.toAdd = 0 := by rw [← map_add, h0, map_zero]
                  have := hdeg_nn x.toAdd; have := hdeg_nn y.toAdd
                  exact hx ((hdeg_zero x.toAdd).mp (by omega))
                simp [hx, hy, hxy] }
    have hnot_ker : ¬ s ⊆ RingHom.ker aug.toRingHom := fun hsub ↦ by
      have htop : Ideal.span s ≤ RingHom.ker aug.toRingHom := Ideal.span_le.mpr hsub
      rw [hs] at htop; have h1 : aug 1 = 0 := htop Submodule.mem_top
      rw [map_one] at h1; exact one_ne_zero h1
    obtain ⟨g, hgs, hg_nz⟩ := Set.not_subset.mp hnot_ker
    set Ag := Localization.Away g
    have hstd_alg : Algebra.IsStandardSmoothOfRelativeDimension 3 ℚ Ag := by
      have h : RingHom.IsStandardSmoothOfRelativeDimension 3
          ((algebraMap (AddMonoidAlgebra ℚ S) Ag).comp (algebraMap ℚ (AddMonoidAlgebra ℚ S))) :=
        hstd g hgs
      rw [← IsScalarTower.algebraMap_eq ℚ (AddMonoidAlgebra ℚ S) Ag] at h
      exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 3).mp h
    let aug_g : Ag →ₐ[ℚ] ℚ :=
      IsLocalization.Away.liftAlgHom (S := Ag) (f := aug) g (isUnit_iff_ne_zero.mpr hg_nz)
    have _ : Nontrivial Ag :=
      ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℚ) (by simpa using congrArg aug_g h)⟩⟩
    have _ : Algebra.IsStandardSmooth ℚ Ag := hstd_alg.isStandardSmooth
    have _ : Module.Free Ag (KaehlerDifferential ℚ Ag) :=
      Algebra.IsStandardSmooth.free_kaehlerDifferential
    have hrank3 : Module.rank Ag (KaehlerDifferential ℚ Ag) = 3 :=
      Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 3
    let _ : Module Ag ℚ := RingHom.toModule aug_g.toRingHom
    have _ : IsScalarTower ℚ Ag ℚ := IsScalarTower.of_algebraMap_smul fun r q ↦ by
      change aug_g (algebraMap ℚ Ag r) * q = r • q; rw [AlgHom.commutes]; rfl
    have hdual_le : Module.finrank ℚ (KaehlerDifferential ℚ Ag →ₗ[Ag] ℚ) ≤ 3 := by
      let bK := Module.Free.chooseBasis Ag (KaehlerDifferential ℚ Ag)
      have hcardK : Cardinal.mk (Module.Free.ChooseBasisIndex Ag (KaehlerDifferential ℚ Ag)) = 3 :=
        by simpa [Cardinal.lift_id] using bK.mk_eq_rank.trans (congrArg Cardinal.lift hrank3)
      have _ : Finite (Module.Free.ChooseBasisIndex Ag (KaehlerDifferential ℚ Ag)) :=
        Cardinal.lt_aleph0_iff_finite.mp (Cardinal.lt_aleph0.mpr ⟨3, hcardK⟩)
      let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex Ag (KaehlerDifferential ℚ Ag))
      have hfin3 : Fintype.card (Module.Free.ChooseBasisIndex Ag (KaehlerDifferential ℚ Ag)) = 3 :=
        by have h := hcardK; rw [Cardinal.mk_fintype] at h; exact_mod_cast h
      let evalB : (KaehlerDifferential ℚ Ag →ₗ[Ag] ℚ) →ₗ[ℚ]
          (Module.Free.ChooseBasisIndex Ag (KaehlerDifferential ℚ Ag) → ℚ) :=
        { toFun := fun φ i ↦ φ (bK i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hle := LinearMap.finrank_le_finrank_of_injective (f := evalB) fun φ₁ φ₂ hφ ↦
        bK.ext fun i ↦ congrFun hφ i
      rwa [Module.finrank_fintype_fun_eq_card, hfin3] at hle
    let mkDualHom (k : Fin 4) : AddMonoidAlgebra ℚ S →ₐ[ℚ] DualNumber ℚ :=
      AddMonoidAlgebra.lift ℚ (DualNumber ℚ) S
        { toFun := fun u ↦
            TrivSqZeroExt.inl (if u.toAdd = 0 then (1 : ℚ) else 0) +
              TrivSqZeroExt.inr (if u.toAdd = atoms k then (1 : ℚ) else 0)
          map_one' := by ext <;> simp [(hatoms k).1.symm]
          map_mul' := fun x y ↦ by
            have hx0 : x.toAdd = 0 ↔ deg x.toAdd = 0 := (hdeg_zero x.toAdd).symm
            have hnnx := hdeg_nn x.toAdd; have hnny := hdeg_nn y.toAdd
            ext
            · simp only [toAdd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
                TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
              by_cases h1 : x.toAdd = 0 <;> by_cases h2 : y.toAdd = 0
              · simp [h1, h2]
              · simp [h1, h2]
              · simp [h1, h2]
              · have h12 : x.toAdd + y.toAdd ≠ 0 := fun h0 ↦ by
                  have hsum0 : deg x.toAdd + deg y.toAdd = 0 := by rw [← map_add, h0, map_zero]
                  exact h1 (hx0.mpr (by omega))
                simp [h1, h2, h12]
            · simp only [toAdd_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add,
                TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add,
                TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, zero_add, smul_eq_mul]
              by_cases h1 : x.toAdd = 0
              · simp [h1, (hatoms k).1.symm]
              · by_cases h2 : y.toAdd = 0
                · simp [h1, h2, (hatoms k).1.symm]
                · have hne : x.toAdd + y.toAdd ≠ atoms k := fun h ↦
                    ((hatoms k).2 _ _ h).elim h1 h2
                  simp [h1, h2, hne] }
    have hfst_dual (k : Fin 4) :
        (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp (mkDualHom k) = aug :=
      AlgHom.ext fun x ↦ by
        induction x using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | single u r =>
          simp only [AlgHom.comp_apply, mkDualHom, aug, AddMonoidAlgebra.lift_single, map_smul,
            MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_add, TrivSqZeroExt.fstHom_apply,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    have hunit_dual (k : Fin 4) : IsUnit (mkDualHom k g) := by
      have hfst : (mkDualHom k g).fst = aug g := AlgHom.congr_fun (hfst_dual k) g
      let a : ℚ := (mkDualHom k g).fst
      let b : ℚ := (mkDualHom k g).snd
      have ha : a ≠ 0 := by rw [show a = aug g from hfst]; exact hg_nz
      let inv_g : DualNumber ℚ := TrivSqZeroExt.inl a⁻¹ + TrivSqZeroExt.inr (-(a⁻¹ * a⁻¹ * b))
      have hmul : mkDualHom k g * inv_g = 1 := by
        ext
        · simp [inv_g, a, mul_inv_cancel₀ ha]
        · simp [inv_g, a, b, smul_eq_mul]; field_simp [ha]; ring
      exact ⟨⟨mkDualHom k g, inv_g, hmul, (mul_comm _ _).trans hmul⟩, rfl⟩
    let liftDual (k : Fin 4) : Ag →ₐ[ℚ] DualNumber ℚ :=
      IsLocalization.Away.liftAlgHom (S := Ag) (f := mkDualHom k) g (hunit_dual k)
    have hfst_lift (k : Fin 4) (a : Ag) : (liftDual k a).fst = aug_g a := by
      have heq : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp (liftDual k) = aug_g :=
        IsLocalization.algHom_ext (Submonoid.powers g) (AlgHom.ext fun x ↦ by
          change (TrivSqZeroExt.fstHom ℚ ℚ ℚ)
              (liftDual k (algebraMap (AddMonoidAlgebra ℚ S) Ag x)) =
            aug_g (algebraMap (AddMonoidAlgebra ℚ S) Ag x)
          rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
            IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
          exact AlgHom.congr_fun (hfst_dual k) x)
      exact AlgHom.congr_fun heq a
    let derivK (k : Fin 4) : KaehlerDifferential ℚ Ag →ₗ[Ag] ℚ :=
      Derivation.liftKaehlerDifferential
        { toFun := fun a ↦ (liftDual k a).snd
          map_add' := fun a b ↦ by rw [map_add]; rfl
          map_smul' := fun c a ↦ by rw [map_smul]; rfl
          map_one_eq_zero' := by change (liftDual k 1).snd = 0; rw [map_one]; rfl
          leibniz' := fun a b ↦ by
            change (liftDual k (a * b)).snd =
              aug_g a * (liftDual k b).snd + aug_g b * (liftDual k a).snd
            rw [map_mul, DualNumber.snd_mul, hfst_lift k a, hfst_lift k b]; ring }
    have hlin : LinearIndependent ℚ derivK := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have heval := congrArg (fun φ : KaehlerDifferential ℚ Ag →ₗ[Ag] ℚ ↦
        φ (KaehlerDifferential.D ℚ Ag (algebraMap (AddMonoidAlgebra ℚ S) Ag
          (AddMonoidAlgebra.single (atoms i) (1 : ℚ))))) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply, derivK] at heval
      have hval (k : Fin 4) :
          (liftDual k (algebraMap (AddMonoidAlgebra ℚ S) Ag
            (AddMonoidAlgebra.single (atoms i) (1 : ℚ)))).snd = if i = k then 1 else 0 := by
        rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
        change (AddMonoidAlgebra.lift ℚ (DualNumber ℚ) S _
          (AddMonoidAlgebra.single (atoms i) (1 : ℚ))).snd = _
        rw [AddMonoidAlgebra.lift_single, one_smul]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik, hatoms_inj.ne hik]
      simp_rw [Derivation.liftKaehlerDifferential_comp_D] at heval
      change ∑ k : Fin 4, c k * (liftDual k (algebraMap (AddMonoidAlgebra ℚ S) Ag
        (AddMonoidAlgebra.single (atoms i) (1 : ℚ)))).snd = 0 at heval
      simp_rw [hval] at heval
      simpa using heval
    have hge4 : 4 ≤ Module.finrank ℚ (KaehlerDifferential ℚ Ag →ₗ[Ag] ℚ) := by
      have := hlin.fintype_card_le_finrank
      simpa using this
    omega


end BridgesAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
