module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.UniversalIncidence
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.HypersurfaceIncidence
public import Mathlib.Topology.KrullDimension

import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.JacobianLocus
/-!
# Projectivization Comparison and Universal Smooth Hypersurface Families

This module provides the canonical coordinate comparison between linear projectivizations `ℙ K V`
and the scheme-theoretic projective space analytification
`(projectiveSpace K M).Analytification K`, bridges algebraic and scheme-theoretic projective zero
loci of homogeneous polynomial tuples, and defines universal smooth degree-`d` hypersurface
families together with fiberwise linear-subspace and complete-intersection subscheme realization
predicates under standard Lean axioms.

## Main declarations

* **Projectivization comparison (`PaperLib.AlgebraicGeometry.projectivizationToProjectiveSpace`,
  `PaperLib.AlgebraicGeometry.projectivizationEquivAnalytification`,
  `PaperLib.AlgebraicGeometry.image_projectivizationEquivAnalytification_projectiveZeroLocus`)**:
  basis-induced canonical bijection `ℙ K V ≃ (projectiveSpace K M).Analytification K` and exact
  identification of algebraic and scheme-theoretic projective zero loci of homogeneous polynomial
  tuples over `ℂ`.
* **Universal hypersurface families and fiberwise realization predicates
  (`PaperLib.AlgebraicGeometry.IsUniversalSmoothHypersurfaceFamily`,
  `PaperLib.AlgebraicGeometry.SmoothHypersurface.RealizesLinearSubspaceInFiber`,
  `PaperLib.AlgebraicGeometry.SmoothHypersurface.RealizesCompleteIntersectionInFiber`)**:
  characterization of universal smooth degree-`d` hypersurface families over open subschemes of
  `|𝒪_{ℙ^N_ℂ}(d)|` and exact realization of projective linear subspaces and homogeneous regular
  complete intersections as integral closed subschemes of fibers.

## References

* C. Voisin, *Hodge Theory and Complex Algebraic Geometry II*, Cambridge University Press, 2003,
  DOI: 10.1017/cbo9780511615177.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, John Wiley & Sons, New York,
  1994, DOI: 10.1002/9781118032527.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics, vol. 52, Springer, 1977,
  DOI: 10.1007/978-1-4757-3849-0.
-/

public section

namespace PaperLib

open CategoryTheory Opposite TopologicalSpace Topology
open _root_.AlgebraicGeometry

open scoped LinearAlgebra.Projectivization

universe u

namespace AlgebraicGeometry

/-! ### 1. Basis comparison between `ℙ K V` and `(projectiveSpace K M).Analytification K` -/

section ProjectivizationComparison

private lemma exists_units_smul_eq_mk_rep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : V) (hv : v ≠ 0) : ∃ c : Kˣ, c • v = (Projectivization.mk K v hv).rep :=
  (Projectivization.mk_eq_mk_iff K (Projectivization.mk K v hv).rep v _ hv).mp
    (Projectivization.mk_rep _)

private lemma exists_coord_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V) (v : V) (hv : v ≠ 0) :
    ∃ i : Fin (M + 1), b.repr v i ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (b.repr.injective (Finsupp.ext fun i ↦ by simp [h i]))

private noncomputable def coordNonzeroIdx {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V) (p : ℙ K V) : Fin (M + 1) :=
  (exists_coord_ne_zero b p.rep p.rep_ne_zero).choose

private lemma coordNonzeroIdx_spec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V) (p : ℙ K V) :
    b.repr p.rep (coordNonzeroIdx b p) ≠ 0 :=
  (exists_coord_ne_zero b p.rep p.rep_ne_zero).choose_spec

private lemma insertNth_div_eq {K : Type*} [Field K] {M : ℕ} (i : Fin (M + 1))
    (v : Fin (M + 1) → K) (hi : v i ≠ 0) (m : Fin (M + 1)) :
    Fin.insertNth (α := fun _ ↦ K) i 1 (fun j ↦ v (i.succAbove j) / v i) m = v m / v i := by
  induction m using i.succAboveCases with
  | x => simp [div_self hi]
  | p j => simp

/-- Canonical map sending points of `ℙ K V` (equipped with a `Fin (M + 1)`-basis `b`) to the
analytification `(projectiveSpace K M).Analytification K`. -/
noncomputable def projectivizationToProjectiveSpace {K : Type u} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V)
    (p : ℙ K V) : (projectiveSpace K M).Analytification K :=
  let i := coordNonzeroIdx b p
  projectiveSpaceChartEmbedding K M i fun j ↦ b.repr p.rep (i.succAbove j) / b.repr p.rep i

/-- Chart characterization of `projectivizationToProjectiveSpace`: there exists a basis coordinate
index `i` where `b.repr p.rep i ≠ 0` and `projectivizationToProjectiveSpace b p` equals the
`i`-th chart embedding of the normalized coordinates. -/
theorem projectivizationToProjectiveSpace_def {K : Type u} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V)
    (p : ℙ K V) :
    ∃ i : Fin (M + 1), b.repr p.rep i ≠ 0 ∧
      projectivizationToProjectiveSpace b p =
        projectiveSpaceChartEmbedding K M i fun j ↦
          b.repr p.rep (i.succAbove j) / b.repr p.rep i :=
  ⟨coordNonzeroIdx b p, coordNonzeroIdx_spec b p, rfl⟩

private lemma chartEmbedding_ratio_eq_of_coord_ne {K : Type u} [Field K] {M : ℕ}
    (v₁ v₂ : Fin (M + 1) → K) {c : K} (hc : c ≠ 0) (hrel : ∀ m, v₁ m = c * v₂ m)
    {i k : Fin (M + 1)} (hi : v₁ i ≠ 0) (hk : v₂ k ≠ 0) :
    projectiveSpaceChartEmbedding K M i (fun j ↦ v₁ (i.succAbove j) / v₁ i) =
      projectiveSpaceChartEmbedding K M k (fun j ↦ v₂ (k.succAbove j) / v₂ k) := by
  rw [projectiveSpaceChartEmbedding_eq_iff]
  have hvk : v₁ k ≠ 0 := by rw [hrel k]; exact mul_ne_zero hc hk
  refine ⟨v₁ k / v₁ i, div_ne_zero hvk hi, funext fun m ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [insertNth_div_eq i v₁ hi m, insertNth_div_eq k v₂ hk m, hrel k, hrel m]
  field_simp [hc, hi, hk]

/-- Chart evaluation of `projectivizationToProjectiveSpace` on any nonzero vector `F` and nonzero
coordinate index `k`. -/
theorem projectivizationToProjectiveSpace_mk {K : Type u} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V)
    (F : V) (hF : F ≠ 0) {k : Fin (M + 1)} (hk : b.repr F k ≠ 0) :
    projectivizationToProjectiveSpace b (Projectivization.mk K F hF) =
      projectiveSpaceChartEmbedding K M k fun j ↦ b.repr F (k.succAbove j) / b.repr F k := by
  obtain ⟨c, hc⟩ := exists_units_smul_eq_mk_rep (K := K) F hF
  have hrel (m : Fin (M + 1)) :
      b.repr (Projectivization.mk K F hF).rep m = (c : K) * b.repr F m := by
    have hsmul :
        b.repr ((c : K) • F) m = b.repr (Projectivization.mk K F hF).rep m :=
      congrArg (fun x ↦ b.repr x m) (hc : (c : K) • F = (Projectivization.mk K F hF).rep)
    rw [← hsmul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact chartEmbedding_ratio_eq_of_coord_ne _ _ c.ne_zero hrel
    (coordNonzeroIdx_spec b (Projectivization.mk K F hF)) hk

/-- Canonical bijection `ℙ K V ≃ (projectiveSpace K M).Analytification K` induced by a
`Fin (M + 1)`-basis `b` of `V`. -/
noncomputable def projectivizationEquivAnalytification {K : Type u} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V) :
    ℙ K V ≃ (projectiveSpace K M).Analytification K :=
  Equiv.ofBijective (projectivizationToProjectiveSpace b)
    ⟨fun p₁ p₂ h ↦ by
      let i₁ := coordNonzeroIdx b p₁
      let i₂ := coordNonzeroIdx b p₂
      have hi₁ : b.repr p₁.rep i₁ ≠ 0 := coordNonzeroIdx_spec b p₁
      have hi₂ : b.repr p₂.rep i₂ ≠ 0 := coordNonzeroIdx_spec b p₂
      change projectiveSpaceChartEmbedding K M i₁ _ =
        projectiveSpaceChartEmbedding K M i₂ _ at h
      rw [projectiveSpaceChartEmbedding_eq_iff] at h
      obtain ⟨c, hc0, hvec⟩ := h
      have hcoord : ∀ m, b.repr p₁.rep m =
          (c * b.repr p₁.rep i₁ / b.repr p₂.rep i₂) * b.repr p₂.rep m := fun m ↦ by
        have hm := congrFun hvec m
        simp only [Pi.smul_apply, smul_eq_mul] at hm
        rw [insertNth_div_eq i₁ (b.repr p₁.rep) hi₁ m,
          insertNth_div_eq i₂ (b.repr p₂.rep) hi₂ m] at hm
        have heq := congrArg (· * b.repr p₁.rep i₁) hm
        field_simp [hi₁, hi₂] at heq ⊢
        linear_combination heq
      let d : K := c * b.repr p₁.rep i₁ / b.repr p₂.rep i₂
      have hd0 : d ≠ 0 := div_ne_zero (mul_ne_zero hc0 hi₁) hi₂
      let u : Kˣ := Units.mk0 d hd0
      have hrep : u • p₂.rep = p₁.rep := b.repr.injective (by
        ext m
        change b.repr ((u : K) • p₂.rep) m = b.repr p₁.rep m
        rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, hcoord m]
        simp only [u, Units.val_mk0, d])
      rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨u, hrep⟩,
    fun t ↦ by
      have ht : t ∈ ⋃ k : Fin (M + 1), Set.range (projectiveSpaceChartEmbedding K M k) := by
        rw [iUnion_range_projectiveSpaceChartEmbedding]; exact Set.mem_univ t
      obtain ⟨k, u, rfl⟩ := Set.mem_iUnion.mp ht
      let F : V := ∑ l : Fin (M + 1), Fin.insertNth (α := fun _ ↦ K) k 1 u l • b l
      have hrepr (m : Fin (M + 1)) :
          b.repr F m = Fin.insertNth (α := fun _ ↦ K) k 1 u m := by
        simp [F, map_sum, Finset.sum_apply, b.repr_self, Finsupp.single_apply]
      have hFk : b.repr F k = 1 := by rw [hrepr k, Fin.insertNth_apply_same]
      have hF : F ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hFk, h0, map_zero, Finsupp.zero_apply])
      refine ⟨Projectivization.mk K F hF, ?_⟩
      rw [projectivizationToProjectiveSpace_mk b F hF (by rw [hFk]; exact one_ne_zero)]
      congr 1; ext j
      rw [hrepr (k.succAbove j), Fin.insertNth_apply_succAbove, hFk, div_one]⟩

/-- Underlying application of `projectivizationEquivAnalytification`. -/
@[simp]
theorem projectivizationEquivAnalytification_apply {K : Type u} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V)
    (p : ℙ K V) :
    projectivizationEquivAnalytification b p = projectivizationToProjectiveSpace b p := by
  rfl

/-- Chart evaluation of `projectivizationEquivAnalytification` on any nonzero vector `F` and
nonzero coordinate index `k`. -/
theorem projectivizationEquivAnalytification_mk {K : Type u} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V)
    (F : V) (hF : F ≠ 0) {k : Fin (M + 1)} (hk : b.repr F k ≠ 0) :
    projectivizationEquivAnalytification b (Projectivization.mk K F hF) =
      projectiveSpaceChartEmbedding K M k fun j ↦ b.repr F (k.succAbove j) / b.repr F k :=
  projectivizationToProjectiveSpace_mk b F hF hk

/-- Inverse action of `projectivizationEquivAnalytification` on a chart point
`projectiveSpaceChartEmbedding K M k u`. -/
theorem projectivizationEquivAnalytification_symm_chartEmbedding {K : Type u} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {M : ℕ} (b : Module.Basis (Fin (M + 1)) K V)
    (k : Fin (M + 1)) (u : Fin M → K)
    (hF : (∑ l : Fin (M + 1), Fin.insertNth (α := fun _ ↦ K) k 1 u l • b l) ≠ 0) :
    (projectivizationEquivAnalytification b).symm (projectiveSpaceChartEmbedding K M k u) =
      Projectivization.mk K
        (∑ l : Fin (M + 1), Fin.insertNth (α := fun _ ↦ K) k 1 u l • b l) hF := by
  apply (projectivizationEquivAnalytification b).injective
  have hrepr (m : Fin (M + 1)) :
      b.repr (∑ l : Fin (M + 1), Fin.insertNth (α := fun _ ↦ K) k 1 u l • b l) m =
        Fin.insertNth (α := fun _ ↦ K) k 1 u m := by
    simp [map_sum, Finset.sum_apply, b.repr_self, Finsupp.single_apply]
  have hFk : b.repr (∑ l : Fin (M + 1), Fin.insertNth (α := fun _ ↦ K) k 1 u l • b l) k = 1 := by
    rw [hrepr k, Fin.insertNth_apply_same]
  rw [Equiv.apply_symm_apply, projectivizationEquivAnalytification_apply,
    projectivizationToProjectiveSpace_mk b _ hF (k := k) (by rw [hFk]; exact one_ne_zero)]
  congr 1; ext j
  rw [hrepr (k.succAbove j), Fin.insertNth_apply_succAbove, hFk, div_one]

/-- Under the standard coordinate comparison `ℙ ℂ (Fin (N + 1) → ℂ) ≃ (ℙ^N_ℂ)^{an}`, the image of
the algebraic projective zero locus of a homogeneous polynomial tuple `F : HomogTupleSpace N deg`
coincides with the scheme-theoretic analytic zero locus
`_root_.AlgebraicGeometry.projectiveZeroLocus F`. -/
theorem image_projectivizationEquivAnalytification_projectiveZeroLocus {N r : ℕ} {deg : Fin r → ℕ}
    (F : _root_.AlgebraicGeometry.HomogTupleSpace N deg) :
    projectivizationEquivAnalytification (Pi.basisFun ℂ (Fin (N + 1))) ''
        MvPolynomial.projectiveZeroLocus ℂ (Set.range fun m : Fin r ↦ (F.component m).1) =
      _root_.AlgebraicGeometry.projectiveZeroLocus F := by
  ext y
  let e := projectivizationEquivAnalytification (Pi.basisFun ℂ (Fin (N + 1)))
  let q := e.symm y
  have hy : y = e q := (e.apply_symm_apply y).symm
  obtain ⟨i, hi⟩ := exists_coord_ne_zero (Pi.basisFun ℂ (Fin (N + 1))) q.rep q.rep_ne_zero
  have hi_rep : q.rep i ≠ 0 := by simpa [Pi.basisFun_repr] using hi
  have hq_pt : e q =
      projectiveSpaceChartEmbedding ℂ N i fun j ↦ q.rep (i.succAbove j) / q.rep i := by
    rw [projectivizationEquivAnalytification_apply]
    conv_lhs => rw [← q.mk_rep]
    simpa [Pi.basisFun_repr] using
      projectivizationToProjectiveSpace_mk (Pi.basisFun ℂ (Fin (N + 1))) q.rep q.rep_ne_zero hi
  rw [hy, e.injective.mem_set_image, hq_pt,
    _root_.AlgebraicGeometry.projectiveSpaceChartEmbedding_mem_projectiveZeroLocus_iff,
    MvPolynomial.mem_projectiveZeroLocus_iff]
  have hins :
      Fin.insertNth (α := fun _ ↦ ℂ) i 1 (fun j ↦ q.rep (i.succAbove j) / q.rep i) =
        (q.rep i)⁻¹ • q.rep := by
    ext m
    rw [insertNth_div_eq i q.rep hi_rep m, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  constructor
  · intro h m
    have hm : q ∈ (F.component m).1.projectiveZeroSet ℂ := h (F.component m).1 ⟨m, rfl⟩
    have hdeg : (F.component m).1.IsHomogeneous (deg m) :=
      (MvPolynomial.mem_homogeneousSubmodule (deg m) _).mp (F.component m).2
    have hzero : MvPolynomial.aeval q.rep (F.component m).1 = 0 :=
      (hdeg.mem_projectiveZeroSet_iff_aeval_rep q).mp hm
    rw [hins, hdeg.aeval_smul_of_algebra, hzero, smul_zero]
  · rintro h _ ⟨m, rfl⟩
    have hdeg : (F.component m).1.IsHomogeneous (deg m) :=
      (MvPolynomial.mem_homogeneousSubmodule (deg m) _).mp (F.component m).2
    rw [hdeg.mem_projectiveZeroSet_iff_aeval_rep]
    have hm := h m
    rw [hins, hdeg.aeval_smul_of_algebra, smul_eq_mul] at hm
    exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ (inv_ne_zero hi_rep))

end ProjectivizationComparison

/-! ### 2. Universal smooth hypersurface families and fiberwise realization predicates -/

/-- The `1`-tuple in `HomogTupleSpace N (fun _ : Fin 1 ↦ d)` attached to a homogeneous degree-`d`
form `F ∈ ℂ[X₀, …, X_N]_d`. -/
abbrev singleHomogTuple {N d : ℕ}
    (F : MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d) :
    _root_.AlgebraicGeometry.HomogTupleSpace N (fun _ : Fin 1 ↦ d) :=
  fun _ ↦ F

/-- Predicate characterizing a **universal smooth degree-`d` hypersurface family in `ℙ^N_ℂ`**: an
open subscheme `j : S ⟶ projectiveSpace ℂ M` (`M + 1 = (d + N).choose N`) over `Spec ℂ` whose
analytification image is `smoothHypersurfaceFormLocus ℂ N d` under `b`, together with a smooth
proper morphism `π : Y ⟶ S` whose fiber `Limits.pullback π t.hom` over every `t ∈ S^{an}` is
isomorphic over `Spec ℂ` to the hypersurface scheme
`homogTupleSubscheme (singleHomogTuple p.rep)` cut out by
`p = (projectivizationEquivAnalytification b).symm (j.analytificationMap t)`. -/
def IsUniversalSmoothHypersurfaceFamily (N d : ℕ)
    (b : Module.Basis (Fin (((d + N).choose N - 1) + 1)) ℂ
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d))
    (Y S : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    (j : S ⟶ projectiveSpace ℂ ((d + N).choose N - 1))
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver j (Spec (.of ℂ))]
    (π : Y ⟶ S) : Prop :=
  IsOpenImmersion j ∧
    Smooth (S ↘ Spec (.of ℂ)) ∧ IsSeparated (S ↘ Spec (.of ℂ)) ∧
    QuasiCompact (S ↘ Spec (.of ℂ)) ∧
    Smooth π ∧ IsProper π ∧
    Set.range (j.analytificationContinuousMap (K := ℂ)) =
      projectivizationEquivAnalytification b '' MvPolynomial.smoothHypersurfaceFormLocus ℂ N d ∧
    ∀ t : S.Analytification ℂ,
      let p := (projectivizationEquivAnalytification b).symm (j.analytificationMap t)
      ∃ e : Limits.pullback π t.hom ≅
        _root_.AlgebraicGeometry.homogTupleSubscheme (singleHomogTuple p.rep),
        e.hom.IsOver (Spec (.of ℂ))

/-- Every base point `t : S.Analytification ℂ` of a universal smooth degree-`d` hypersurface family
maps under `(projectivizationEquivAnalytification b).symm ∘ j.analytificationMap` into
`MvPolynomial.smoothHypersurfaceFormLocus ℂ N d`. -/
theorem IsUniversalSmoothHypersurfaceFamily.mem_smoothHypersurfaceFormLocus {N d : ℕ}
    {b : Module.Basis (Fin (((d + N).choose N - 1) + 1)) ℂ
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)}
    {Y S : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    {j : S ⟶ projectiveSpace ℂ ((d + N).choose N - 1)}
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver j (Spec (.of ℂ))]
    {π : Y ⟶ S} (hU : IsUniversalSmoothHypersurfaceFamily N d b Y S j π)
    (t : S.Analytification ℂ) :
    (projectivizationEquivAnalytification b).symm (j.analytificationMap t) ∈
      MvPolynomial.smoothHypersurfaceFormLocus ℂ N d := by
  have hmem : j.analytificationMap t ∈
      projectivizationEquivAnalytification b '' MvPolynomial.smoothHypersurfaceFormLocus ℂ N d := by
    rw [← hU.2.2.2.2.2.2.1]
    exact ⟨t, rfl⟩
  obtain ⟨p, hp, hpt⟩ := hmem
  rwa [← hpt, Equiv.symm_apply_apply]

namespace SmoothHypersurface

/-- Predicate asserting that a morphism `i : Z ⟶ X₀` into a hypersurface fiber `X₀` realizes the
projective `k`-plane `linearSubspaceProj W` in `ℙ^N_ℂ` as an integral closed subscheme
(`IsClosedImmersion i`, `IsIntegral Z`, `topologicalKrullDim Z = k`, `finrank ℂ W = k + 1`) under
a fiber isomorphism `e : X₀ ≅ homogTupleSubscheme (singleHomogTuple p.rep)`. -/
def RealizesLinearSubspaceInFiber {N d k : ℕ}
    {p : ℙ ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)}
    {X₀ : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over X₀ (Spec (.of ℂ))]
    (e : X₀ ≅ _root_.AlgebraicGeometry.homogTupleSubscheme (singleHomogTuple p.rep))
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver e.hom (Spec (.of ℂ))]
    (W : Submodule ℂ (Fin (N + 1) → ℂ))
    {Z : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over Z (Spec (.of ℂ))]
    (i : Z ⟶ X₀) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver i (Spec (.of ℂ))] : Prop :=
  let ι := _root_.AlgebraicGeometry.homogTupleSubschemeι (singleHomogTuple p.rep)
  IsClosedImmersion i ∧
    IsIntegral Z ∧
    topologicalKrullDim Z = (k : WithBot ℕ∞) ∧
    Module.finrank ℂ W = k + 1 ∧
    Set.range ((i ≫ e.hom ≫ ι).analytificationContinuousMap (K := ℂ)) =
      projectivizationEquivAnalytification (Pi.basisFun ℂ (Fin (N + 1))) ''
        MvPolynomial.linearSubspaceProj W

/-- Predicate asserting that a morphism `i : Z ⟶ X₀` into a hypersurface fiber `X₀` realizes the
codimension-`r` projective complete intersection `V(F₀, …, F_{r-1}) ⊆ ℙ^N_ℂ` as an integral closed
subscheme cut out by a tuple `F : HomogTupleSpace N deg` of positive-degree homogeneous polynomials
forming a regular sequence in `ℂ[X₀, …, X_N]`, with `k + r = N` and `topologicalKrullDim Z = k`,
under a fiber isomorphism `e : X₀ ≅ homogTupleSubscheme (singleHomogTuple p.rep)`. -/
def RealizesCompleteIntersectionInFiber {N d k r : ℕ} {deg : Fin r → ℕ}
    {p : ℙ ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)}
    {X₀ : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over X₀ (Spec (.of ℂ))]
    (e : X₀ ≅ _root_.AlgebraicGeometry.homogTupleSubscheme (singleHomogTuple p.rep))
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver e.hom (Spec (.of ℂ))]
    (F : _root_.AlgebraicGeometry.HomogTupleSpace N deg)
    {Z : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over Z (Spec (.of ℂ))]
    (i : Z ⟶ X₀) [_root_.AlgebraicGeometry.Scheme.Hom.IsOver i (Spec (.of ℂ))] : Prop :=
  let ι := _root_.AlgebraicGeometry.homogTupleSubschemeι (singleHomogTuple p.rep)
  IsClosedImmersion i ∧
    IsIntegral Z ∧
    k + r = N ∧
    (∀ m : Fin r, 0 < deg m) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N + 1)) ℂ)
      (List.ofFn fun m : Fin r ↦ (F.component m).1) ∧
    topologicalKrullDim Z = (k : WithBot ℕ∞) ∧
    Set.range ((i ≫ e.hom ≫ ι).analytificationContinuousMap (K := ℂ)) =
      projectivizationEquivAnalytification (Pi.basisFun ℂ (Fin (N + 1))) ''
        MvPolynomial.projectiveZeroLocus ℂ (Set.range fun m : Fin r ↦ (F.component m).1)

/-- If `i : Z ⟶ X₀` realizes the complete intersection cut out by `F : HomogTupleSpace N deg`,
then the analytification image of `i ≫ e.hom ≫ ι` in `(ℙ^N_ℂ)^{an}` equals the scheme-theoretic
analytic zero locus `_root_.AlgebraicGeometry.projectiveZeroLocus F`. -/
theorem RealizesCompleteIntersectionInFiber.range_eq_projectiveZeroLocus {N d k r : ℕ}
    {deg : Fin r → ℕ}
    {p : ℙ ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)}
    {X₀ : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over X₀ (Spec (.of ℂ))]
    {e : X₀ ≅ _root_.AlgebraicGeometry.homogTupleSubscheme (singleHomogTuple p.rep)}
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver e.hom (Spec (.of ℂ))]
    {F : _root_.AlgebraicGeometry.HomogTupleSpace N deg}
    {Z : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over Z (Spec (.of ℂ))]
    {i : Z ⟶ X₀} [_root_.AlgebraicGeometry.Scheme.Hom.IsOver i (Spec (.of ℂ))]
    (h : RealizesCompleteIntersectionInFiber (k := k) e F i) :
    Set.range ((i ≫ e.hom ≫
        _root_.AlgebraicGeometry.homogTupleSubschemeι
          (singleHomogTuple p.rep)).analytificationContinuousMap (K := ℂ)) =
      _root_.AlgebraicGeometry.projectiveZeroLocus F := by
  rw [h.2.2.2.2.2.2, image_projectivizationEquivAnalytification_projectiveZeroLocus]

/-- The analytification image of any fiberwise complete-intersection realization is closed in
`(projectiveSpace ℂ N).Analytification ℂ`. -/
theorem RealizesCompleteIntersectionInFiber.isClosed_range {N d k r : ℕ} {deg : Fin r → ℕ}
    {p : ℙ ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)}
    {X₀ : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over X₀ (Spec (.of ℂ))]
    {e : X₀ ≅ _root_.AlgebraicGeometry.homogTupleSubscheme (singleHomogTuple p.rep)}
    [_root_.AlgebraicGeometry.Scheme.Hom.IsOver e.hom (Spec (.of ℂ))]
    {F : _root_.AlgebraicGeometry.HomogTupleSpace N deg}
    {Z : Scheme.{0}} [_root_.AlgebraicGeometry.Scheme.Over Z (Spec (.of ℂ))]
    {i : Z ⟶ X₀} [_root_.AlgebraicGeometry.Scheme.Hom.IsOver i (Spec (.of ℂ))]
    (h : RealizesCompleteIntersectionInFiber (k := k) e F i) :
    IsClosed (Set.range ((i ≫ e.hom ≫
      _root_.AlgebraicGeometry.homogTupleSubschemeι
        (singleHomogTuple p.rep)).analytificationContinuousMap (K := ℂ))) := by
  rw [h.range_eq_projectiveZeroLocus]
  exact _root_.AlgebraicGeometry.isClosed_projectiveZeroLocus F

end SmoothHypersurface

section PrivateWitnesses

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma isClosedImmersion_of_isEmpty_source {X Y : Scheme.{0}} [IsEmpty X] (f : X ⟶ Y) :
    IsClosedImmersion f where
  isClosedEmbedding :=
    { toIsInducing := ⟨TopologicalSpace.ext (funext fun s ↦ by
        rw [Set.eq_empty_of_isEmpty s]; simp)⟩
      injective := fun x ↦ isEmptyElim x
      isClosed_range := (Set.range_eq_empty_iff.mpr ‹_›).symm ▸ isClosed_empty }
  stalkMap_surjective x := isEmptyElim x

private lemma iso_of_isEmpty_over {A B : Scheme.{0}}
    [_root_.AlgebraicGeometry.Scheme.Over A (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over B (Spec (.of ℂ))]
    [IsEmpty A] [IsEmpty B] :
    ∃ e : A ≅ B, e.hom.IsOver (Spec (.of ℂ)) := by
  let fA : Spec (.of PUnit) ⟶ A := specPUnitIsInitial.to A
  let fB : Spec (.of PUnit) ⟶ B := specPUnitIsInitial.to B
  have htopA : fA.opensRange = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun a ↦ isEmptyElim a)
  have htopB : fB.opensRange = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun b ↦ isEmptyElim b)
  have : IsIso fA := isIso_of_isOpenImmersion_of_opensRange_eq_top fA htopA
  have : IsIso fB := isIso_of_isOpenImmersion_of_opensRange_eq_top fB htopB
  let e : A ≅ B := (asIso fA).symm ≪≫ asIso fB
  refine ⟨e, ⟨?_⟩⟩
  rw [← cancel_epi fA]
  change (fA ≫ e.hom) ≫ (B ↘ Spec (.of ℂ)) = fA ≫ (A ↘ Spec (.of ℂ))
  have hfe : fA ≫ e.hom = fB := by simp [e]
  rw [hfe]
  exact specPUnitIsInitial.hom_ext _ _

private lemma isHomogeneous_finOne_degOne_eq
    {f : MvPolynomial (Fin 1) ℂ} (hf : f.IsHomogeneous 1) :
    f = MvPolynomial.C (f.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 := by
  ext s
  by_cases hs : s = Finsupp.single 0 1
  · subst hs
    simp [MvPolynomial.coeff_X]
  · have hns : s ∉ f.support := fun hmem ↦ by
      have hdeg := hf (MvPolynomial.mem_support_iff.mp hmem)
      have hs0 : s 0 = 1 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
      exact hs (Finsupp.ext fun i ↦ by fin_cases i; simpa using hs0)
    rw [MvPolynomial.notMem_support_iff.mp hns, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    simp [Ne.symm hs]

private lemma smoothHypersurfaceFormLocus_zero_one_eq_univ :
    MvPolynomial.smoothHypersurfaceFormLocus ℂ 0 1 = Set.univ := by
  ext p
  simp only [MvPolynomial.mem_smoothHypersurfaceFormLocus_iff, Set.mem_univ, iff_true]
  have hne : p.rep.1 ≠ 0 := fun h0 ↦ p.rep_ne_zero (Subtype.ext h0)
  have heq := isHomogeneous_finOne_degOne_eq p.rep.2
  set a : ℂ := p.rep.1.coeff (Finsupp.single 0 1)
  have ha : a ≠ 0 := by
    intro ha0
    apply hne
    rw [heq, ha0, map_zero, zero_mul]
  rw [MvPolynomial.isSmoothHypersurfaceForm_iff]
  refine ⟨p.rep.2, fun v _ _ ↦ ⟨0, ?_⟩⟩
  rw [heq, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one,
    MvPolynomial.eval_C]
  exact ha

private lemma isEmpty_homogTupleSubscheme_zero_one
    (p : ℙ ℂ (MvPolynomial.homogeneousSubmodule (Fin 1) ℂ 1)) :
    IsEmpty (_root_.AlgebraicGeometry.homogTupleSubscheme (singleHomogTuple p.rep)) := by
  have hne : p.rep.1 ≠ 0 := fun h0 ↦ p.rep_ne_zero (Subtype.ext h0)
  have heq := isHomogeneous_finOne_degOne_eq p.rep.2
  set a : ℂ := p.rep.1.coeff (Finsupp.single 0 1)
  have ha : a ≠ 0 := by
    intro ha0
    apply hne
    rw [heq, ha0, map_zero, zero_mul]
  let I := _root_.AlgebraicGeometry.homogTupleIdeal (singleHomogTuple p.rep)
  have hX0 : MvPolynomial.X 0 ∈ I.toIdeal := by
    simp only [I, _root_.AlgebraicGeometry.homogTupleIdeal_toIdeal]
    have hrange :
        (Set.range fun m : Fin 1 ↦ ((singleHomogTuple p.rep).component m).1) = {p.rep.1} := by
      ext f; simp [singleHomogTuple, HomogTupleSpace.component]
    rw [hrange, Ideal.mem_span_singleton]
    refine ⟨MvPolynomial.C a⁻¹, ?_⟩
    rw [heq, mul_comm (MvPolynomial.C a) (MvPolynomial.X 0), mul_assoc, ← map_mul,
      mul_inv_cancel₀ ha, map_one, mul_one]
  refine ⟨fun x ↦ ?_⟩
  have hx : x ∈ (⨆ i : Fin 1,
      Proj.basicOpen I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) := by
    rw [I.iSup_basicOpen_eq_top]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  have hi0 : i = 0 := Subsingleton.elim i 0
  subst hi0
  have hmk : Ideal.Quotient.mk I.toIdeal (MvPolynomial.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hX0
  exact hi (hmk.symm ▸ x.asHomogeneousIdeal.toIdeal.zero_mem)

/-- Non-vacuity witness inhabiting `IsUniversalSmoothHypersurfaceFamily 0 1`. -/
private theorem witness_isUniversalSmoothHypersurfaceFamily_zero_one :
    let M := (1 + 0).choose 0 - 1
    let S := projectiveSpace ℂ M
    let Y := Spec (.of PUnit)
    let π : Y ⟶ S := specPUnitIsInitial.to S
    have : _root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ)) :=
      ⟨π ≫ (S ↘ Spec (.of ℂ))⟩
    ∃ b : Module.Basis (Fin (M + 1)) ℂ
        (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) ℂ 1),
      IsUniversalSmoothHypersurfaceFamily 0 1 b Y S (𝟙 S) π := by
  let M := (1 + 0).choose 0 - 1
  let S := projectiveSpace ℂ M
  let Y := Spec (.of PUnit)
  let π : Y ⟶ S := specPUnitIsInitial.to S
  let _ : _root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ)) :=
    ⟨π ≫ (S ↘ Spec (.of ℂ))⟩
  let e : MvPolynomial.homogeneousSubmodule (Fin 1) ℂ 1 ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun f _ ↦ f.1.coeff (Finsupp.single 0 1)
      map_add' := fun f g ↦ funext fun _ ↦
        congrArg (fun h ↦ h (Finsupp.single 0 1)) (AddMonoidAlgebra.coeff_add f.1 g.1)
      map_smul' := fun c f ↦ funext fun _ ↦ by
        change (c • f.1).coeff _ = _
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        rfl
      invFun := fun v ↦ ⟨MvPolynomial.C (v 0) * MvPolynomial.X 0, by
        simpa [MvPolynomial.smul_eq_C_mul] using
          (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 1)).C_mul (v 0)⟩
      left_inv := fun f ↦ Subtype.ext (isHomogeneous_finOne_degOne_eq f.2).symm
      right_inv := fun v ↦ funext fun i ↦ by
        fin_cases i
        simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] }
  let b : Module.Basis (Fin (M + 1)) ℂ
      (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) ℂ 1) :=
    Module.Basis.ofEquivFun e
  have hClosed : IsClosedImmersion π := isClosedImmersion_of_isEmpty_source π
  have hProper : IsProper π := inferInstance
  have hSmooth : Smooth π :=
    (Smooth.iff_forall_exists_isStandardSmooth π).mpr fun z ↦ isEmptyElim z
  refine ⟨b, inferInstance, inferInstance, inferInstance, inferInstance, hSmooth, hProper, ?_, ?_⟩
  · have hrange_id :
        Set.range (_root_.AlgebraicGeometry.Scheme.Hom.analytificationContinuousMap (K := ℂ)
          (𝟙 S)) = Set.univ := by
      ext x
      simp only [Set.mem_range, Scheme.Hom.analytificationContinuousMap_id,
        ContinuousMap.id_apply, exists_eq, Set.mem_univ]
    rw [hrange_id, smoothHypersurfaceFormLocus_zero_one_eq_univ,
      Set.image_univ_of_surjective (projectivizationEquivAnalytification b).surjective]
  · intro t
    let fst : Limits.pullback π t.hom ⟶ Y := Limits.pullback.fst π t.hom
    have : IsEmpty ↥(Limits.pullback π t.hom) := ⟨fun x ↦ isEmptyElim (fst x)⟩
    let p := (projectivizationEquivAnalytification b).symm
      (_root_.AlgebraicGeometry.Scheme.Hom.analytificationMap (K := ℂ) (𝟙 S) t)
    have : IsEmpty (_root_.AlgebraicGeometry.homogTupleSubscheme (singleHomogTuple p.rep)) :=
      isEmpty_homogTupleSubscheme_zero_one p
    exact iso_of_isEmpty_over

private noncomputable def witnessHyperplaneF₀ :
    MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 1 :=
  ⟨MvPolynomial.X 2, MvPolynomial.isHomogeneous_X ℂ 2⟩

private lemma witnessHyperplaneF₀_ne_zero : witnessHyperplaneF₀ ≠ 0 :=
  fun h0 ↦ (MvPolynomial.X_ne_zero (R := ℂ) (2 : Fin 3)) (congrArg Subtype.val h0)

private noncomputable def witnessHyperplaneP :
    ℙ ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 1) :=
  Projectivization.mk ℂ witnessHyperplaneF₀ witnessHyperplaneF₀_ne_zero

private noncomputable def witnessHyperplaneW : Submodule ℂ (Fin 3 → ℂ) where
  carrier := { v : Fin 3 → ℂ | v 2 = 0 }
  add_mem' {a b} ha hb := by
    change a 2 + b 2 = 0
    rw [show a 2 = 0 from ha, show b 2 = 0 from hb, add_zero]
  zero_mem' := rfl
  smul_mem' r {a} ha := by
    change r * a 2 = 0
    rw [show a 2 = 0 from ha, mul_zero]

private lemma finrank_witnessHyperplaneW : Module.finrank ℂ witnessHyperplaneW = 2 := by
  let e : witnessHyperplaneW ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v j ↦ v.1 j.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ ⟨![w 0, w 1, 0], rfl⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        ext i
        fin_cases i
        · rfl
        · rfl
        · exact (v.2 : v.1 2 = 0).symm
      right_inv := fun w ↦ by
        ext j
        fin_cases j <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma hyperplane_witness_setup :
    let F := singleHomogTuple witnessHyperplaneP.rep
    let X₀ := _root_.AlgebraicGeometry.homogTupleSubscheme F
    ∃ (_ : IsIntegral X₀) (_ : _root_.AlgebraicGeometry.Scheme.Hom.IsOver (Iso.refl X₀).hom
        (Spec (.of ℂ))),
      topologicalKrullDim X₀ = (1 : WithBot ℕ∞) ∧
        Set.range (((𝟙 X₀) ≫ (Iso.refl X₀).hom ≫
            _root_.AlgebraicGeometry.homogTupleSubschemeι F).analytificationContinuousMap
              (K := ℂ)) =
          projectivizationEquivAnalytification (Pi.basisFun ℂ (Fin 3)) ''
            MvPolynomial.projectiveZeroLocus ℂ (Set.range fun m : Fin 1 ↦ (F.component m).1) := by
  let F := singleHomogTuple witnessHyperplaneP.rep
  let X₀ := _root_.AlgebraicGeometry.homogTupleSubscheme F
  obtain ⟨c, hc⟩ := exists_units_smul_eq_mk_rep (K := ℂ) witnessHyperplaneF₀
    witnessHyperplaneF₀_ne_zero
  have hp_eq : witnessHyperplaneP.rep.1 = (c : ℂ) • MvPolynomial.X 2 :=
    (congrArg Subtype.val hc).symm
  have hI_span : (_root_.AlgebraicGeometry.homogTupleIdeal F).toIdeal =
      Ideal.span {MvPolynomial.X 2} := by
    rw [_root_.AlgebraicGeometry.homogTupleIdeal_toIdeal]
    have hrange : (Set.range fun m : Fin 1 ↦ (F.component m).1) = {witnessHyperplaneP.rep.1} := by
      ext f; simp [F, singleHomogTuple, HomogTupleSpace.component]
    rw [hrange]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, hp_eq, MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      refine ⟨MvPolynomial.C (c : ℂ)⁻¹, ?_⟩
      rw [hp_eq, MvPolynomial.smul_eq_C_mul, mul_right_comm, ← map_mul, mul_inv_cancel₀ c.ne_zero,
        map_one, one_mul]
  have hdom : IsDomain
      (MvPolynomial (Fin 3) ℂ ⧸ (_root_.AlgebraicGeometry.homogTupleIdeal F).toIdeal) := by
    rw [hI_span, Ideal.Quotient.isDomain_iff_prime,
      Ideal.span_singleton_prime (MvPolynomial.X_ne_zero (R := ℂ) (2 : Fin 3))]
    exact MvPolynomial.prime_X
  have hInt : IsIntegral X₀ := by
    refine Proj.isIntegral_of_isDomain _ fun hbot ↦ ?_
    have hmk : Ideal.Quotient.mk (_root_.AlgebraicGeometry.homogTupleIdeal F).toIdeal
        (MvPolynomial.X 0) ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, hI_span, Ideal.mem_span_singleton,
        MvPolynomial.X_dvd_X]
      decide
    have hmem := HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
      ((_root_.AlgebraicGeometry.homogTupleIdeal F).mk_X_mem_quotientGrading 0)
    rw [hbot, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hmem
    exact hmk hmem
  have hsm : F ∈ _root_.AlgebraicGeometry.smoothCompleteIntersectionLocus 2
      (fun _ : Fin 1 ↦ 1) := by
    rw [_root_.AlgebraicGeometry.mem_smoothCompleteIntersectionLocus_iff_jacobian
      (hN := by omega) (hd := fun _ ↦ le_rfl)]
    intro z _ _
    set A : Matrix (Fin 1) (Fin 3) ℂ := _root_.AlgebraicGeometry.homogTupleJacobian F z
    have hrank_le : A.rank ≤ 1 := by
      simpa using Matrix.rank_le_height A
    have h02 : A 0 2 = (c : ℂ) := by
      rw [show A 0 2 = _root_.AlgebraicGeometry.homogTupleJacobian F z 0 2 from rfl,
        _root_.AlgebraicGeometry.homogTupleJacobian_apply]
      change MvPolynomial.aeval z (MvPolynomial.pderiv 2 witnessHyperplaneP.rep.1) = (c : ℂ)
      rw [hp_eq, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X,
        Pi.single_eq_same, mul_one, MvPolynomial.aeval_C]
      rfl
    have hrank_ne : A.rank ≠ 0 := by
      intro h0
      have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hmem : A.mulVec (Pi.single (2 : Fin 3) (1 : ℂ)) ∈
          (⊥ : Submodule ℂ (Fin 1 → ℂ)) := by
        rw [← hbot]
        exact ⟨Pi.single (2 : Fin 3) (1 : ℂ), rfl⟩
      have hzero : (A.mulVec (Pi.single (2 : Fin 3) (1 : ℂ))) 0 = 0 :=
        congrFun ((Submodule.mem_bot ℂ).mp hmem) 0
      simp [Matrix.mulVec_single, h02] at hzero
    omega
  obtain ⟨_, hNe, hSmooth⟩ :=
    (_root_.AlgebraicGeometry.mem_smoothCompleteIntersectionLocus_iff 2 _ F).mp hsm
  have hdim : topologicalKrullDim X₀ = (1 : WithBot ℕ∞) := by
    simpa using
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (n := 1) (X₀ ↘ Spec (.of ℂ))
  have heOver : _root_.AlgebraicGeometry.Scheme.Hom.IsOver (Iso.refl X₀).hom (Spec (.of ℂ)) :=
    ⟨by simp⟩
  refine ⟨hInt, heOver, hdim, ?_⟩
  have han : ((𝟙 X₀) ≫ (Iso.refl X₀).hom ≫
      _root_.AlgebraicGeometry.homogTupleSubschemeι F).analytificationContinuousMap (K := ℂ) =
      (_root_.AlgebraicGeometry.homogTupleSubschemeι F).analytificationContinuousMap (K := ℂ) := by
    ext z
    change z.hom ≫ ((𝟙 X₀) ≫ (Iso.refl X₀).hom ≫ _) = _
    simp
  rw [han, image_projectivizationEquivAnalytification_projectiveZeroLocus]
  ext y
  rw [_root_.AlgebraicGeometry.mem_projectiveZeroLocus_iff]
  rfl

/-- Non-vacuity witness inhabiting `SmoothHypersurface.RealizesLinearSubspaceInFiber`
(`N = 2, d = 1, k = 1`). -/
private theorem witness_realizesLinearSubspaceInFiber :
    let X₀ := _root_.AlgebraicGeometry.homogTupleSubscheme
      (singleHomogTuple witnessHyperplaneP.rep)
    ∃ (_ : _root_.AlgebraicGeometry.Scheme.Hom.IsOver (Iso.refl X₀).hom (Spec (.of ℂ))),
      SmoothHypersurface.RealizesLinearSubspaceInFiber (N := 2) (d := 1) (k := 1)
        (Iso.refl X₀) witnessHyperplaneW (𝟙 X₀) := by
  obtain ⟨hInt, heOver, hdim, hrange⟩ := hyperplane_witness_setup
  refine ⟨heOver, inferInstance, hInt, hdim, finrank_witnessHyperplaneW, ?_⟩
  rw [hrange]
  congr 1
  obtain ⟨c, hc⟩ := exists_units_smul_eq_mk_rep (K := ℂ) witnessHyperplaneF₀
    witnessHyperplaneF₀_ne_zero
  have hp_eq : witnessHyperplaneP.rep.1 = (c : ℂ) • MvPolynomial.X 2 :=
    (congrArg Subtype.val hc).symm
  ext q
  rw [MvPolynomial.mem_projectiveZeroLocus_iff, MvPolynomial.mem_linearSubspaceProj_iff_rep]
  have hdeg : witnessHyperplaneP.rep.1.IsHomogeneous 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mp witnessHyperplaneP.rep.2
  constructor
  · intro h
    have hmem := h witnessHyperplaneP.rep.1 ⟨0, rfl⟩
    rw [hdeg.mem_projectiveZeroSet_iff_aeval_rep, hp_eq, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X] at hmem
    exact (mul_eq_zero.mp (by simpa using hmem)).resolve_left c.ne_zero
  · rintro hq _ ⟨m, rfl⟩
    change q ∈ witnessHyperplaneP.rep.1.projectiveZeroSet ℂ
    rw [hdeg.mem_projectiveZeroSet_iff_aeval_rep, hp_eq, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    simp [show q.rep 2 = 0 from hq]

/-- Non-vacuity witness inhabiting `SmoothHypersurface.RealizesCompleteIntersectionInFiber`
(`N = 2, d = 1, k = 1, r = 1`, regular sequence `[X₂]` in `ℂ[X₀, X₁, X₂]`). -/
private theorem witness_realizesCompleteIntersectionInFiber :
    let F := singleHomogTuple witnessHyperplaneP.rep
    let X₀ := _root_.AlgebraicGeometry.homogTupleSubscheme F
    ∃ (_ : _root_.AlgebraicGeometry.Scheme.Hom.IsOver (Iso.refl X₀).hom (Spec (.of ℂ))),
      SmoothHypersurface.RealizesCompleteIntersectionInFiber (N := 2) (d := 1) (k := 1) (r := 1)
        (Iso.refl X₀) F (𝟙 X₀) := by
  obtain ⟨hInt, heOver, hdim, hrange⟩ := hyperplane_witness_setup
  refine ⟨heOver, inferInstance, hInt, by omega, fun _ ↦ Nat.one_pos, ?_, hdim, hrange⟩
  obtain ⟨c, hc⟩ := exists_units_smul_eq_mk_rep (K := ℂ) witnessHyperplaneF₀
    witnessHyperplaneF₀_ne_zero
  have hp_eq : witnessHyperplaneP.rep.1 = (c : ℂ) • MvPolynomial.X 2 :=
    (congrArg Subtype.val hc).symm
  have hp_ne : witnessHyperplaneP.rep.1 ≠ 0 := by
    rw [hp_eq]
    exact smul_ne_zero c.ne_zero (MvPolynomial.X_ne_zero (R := ℂ) (2 : Fin 3))
  change RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℂ) [witnessHyperplaneP.rep.1]
  have hsmul : IsSMulRegular (MvPolynomial (Fin 3) ℂ) witnessHyperplaneP.rep.1 :=
    fun _ _ h ↦ mul_left_cancel₀ hp_ne h
  refine RingTheory.Sequence.IsRegular.cons' hsmul ?_
  have : Nontrivial (QuotSMulTop witnessHyperplaneP.rep.1 (MvPolynomial (Fin 3) ℂ)) := by
    refine ⟨⟨Submodule.Quotient.mk 1, Submodule.Quotient.mk 0, fun h ↦ ?_⟩⟩
    rw [Submodule.Quotient.eq, sub_zero] at h
    obtain ⟨q, _, hq⟩ := (Submodule.mem_smul_pointwise_iff_exists 1 _ ⊤).mp h
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 3 → ℂ)) hq
    simp [hp_eq, MvPolynomial.smul_eq_C_mul] at h0
  exact RingTheory.Sequence.IsRegular.nil _ _

/-- Sharpness witness: the degenerate zero-polynomial `1`-tuple fails
`SmoothHypersurface.RealizesCompleteIntersectionInFiber` because `[0]` is not a regular
sequence. -/
private theorem not_realizesCompleteIntersectionInFiber_zero :
    let X₀ := _root_.AlgebraicGeometry.homogTupleSubscheme
      (singleHomogTuple witnessHyperplaneP.rep)
    let F₀ : _root_.AlgebraicGeometry.HomogTupleSpace 2 (fun _ : Fin 1 ↦ 1) :=
      fun _ ↦ 0
    ∀ [_root_.AlgebraicGeometry.Scheme.Hom.IsOver (Iso.refl X₀).hom (Spec (.of ℂ))],
      ¬ SmoothHypersurface.RealizesCompleteIntersectionInFiber (N := 2) (d := 1) (k := 1) (r := 1)
        (Iso.refl X₀) F₀ (𝟙 X₀) := by
  intro X₀ F₀ _ h
  have hreg :
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℂ) [(0 : MvPolynomial (Fin 3) ℂ)] :=
    h.2.2.2.2.1
  have hsmul : IsSMulRegular (MvPolynomial (Fin 3) ℂ) (0 : MvPolynomial (Fin 3) ℂ) :=
    ((RingTheory.Sequence.isRegular_cons_iff _ _ _).mp hreg).1
  exact one_ne_zero (hsmul (by simp : (0 : MvPolynomial (Fin 3) ℂ) • (1 : MvPolynomial (Fin 3) ℂ) =
    (0 : MvPolynomial (Fin 3) ℂ) • (0 : MvPolynomial (Fin 3) ℂ)))

end PrivateWitnesses

end AlgebraicGeometry

end PaperLib

end
