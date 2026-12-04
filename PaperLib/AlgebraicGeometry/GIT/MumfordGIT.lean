module

public import PaperLib.AlgebraicGeometry.GIT.ChamberFan
public import PaperLib.AlgebraicGeometry.GIT.ProjectiveSemistable
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.PartialMap
public import PaperLib.CategoryTheory.Limits.CategoricalQuotient.Basic

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Mumford Geometric Invariant Theory, Semistable Quotients, and Kirwan VGIT Walls

This module develops global projective Geometric Invariant Theory (GIT) quotients
`X //_L G = Proj (A^G)` of graded group actions on `Proj 𝒜`, the canonical `G`-invariant
semistable quotient morphism `(Proj 𝒜)^ss ⟶ Proj (A^G)` via partial `Proj` functoriality,
Emmy Noether's projective semistability and chart-invariant localization isomorphism for finite
groups, Mumford stable and unstable loci, and character-shifted Hilbert–Mumford numerical weights
with Variation of GIT (VGIT) cones and Kirwan walls.

## Main definitions

- `PaperLib.AlgebraicGeometry.gitInvariantPiece`: degree-`d` homogeneous subgroup `(𝒜 d)^G` of
  `FixedPoints.subring A G`, equipped with `GradedRing` instance
  `PaperLib.AlgebraicGeometry.instGradedRingGitInvariantPiece`.
- `PaperLib.AlgebraicGeometry.gitInvariantInclHom`: canonical graded inclusion
  `gitInvariantPiece G 𝒜 →+*ᵍ 𝒜`.
- `PaperLib.AlgebraicGeometry.gitProjQuotient`: global projective GIT quotient scheme
  `Proj (gitInvariantPiece G 𝒜)`.
- `PaperLib.AlgebraicGeometry.gitSemistableQuotientHom`: canonical global GIT quotient morphism
  `(gitSemistableOpens G 𝒜).toScheme ⟶ gitProjQuotient G 𝒜`.
- `PaperLib.AlgebraicGeometry.gitSemistableActionHom`,
  `PaperLib.AlgebraicGeometry.gitSemistableActionIso`: induced `G`-action automorphisms on
  `(gitSemistableOpens G 𝒜).toScheme`.
- `PaperLib.AlgebraicGeometry.awayInvariantInclHom`,
  `PaperLib.AlgebraicGeometry.awayInvariantRingEquivOfFinite`: invariant homogeneous localization
  map `(A^G)_{(f)} →+* (A_{(f)})^G` and its ring isomorphism for finite `G`.
- `PaperLib.AlgebraicGeometry.gitFiniteProjQuotientHom`: global quotient morphism
  `Proj 𝒜 ⟶ gitProjQuotient G 𝒜` for finite `G`.
- `PaperLib.AlgebraicGeometry.gitUnstableLocus`,
  `PaperLib.AlgebraicGeometry.IsMumfordStableChart`, `PaperLib.AlgebraicGeometry.gitStableOpens`:
  Zariski-closed unstable nullcone and Mumford stable open locus `(Proj 𝒜)^s`.
- `PaperLib.AlgebraicGeometry.vgitWeight`, `PaperLib.AlgebraicGeometry.IsVGITSemistable`,
  `PaperLib.AlgebraicGeometry.IsVGITStable`,
  `PaperLib.AlgebraicGeometry.IsVGITStrictlySemistable`,
  `PaperLib.AlgebraicGeometry.vgitSemistableSet`, `PaperLib.AlgebraicGeometry.IsKirwanWall`:
  character-shifted Hilbert–Mumford weights, VGIT semistable cones, and Kirwan walls.

## Main results

- `PaperLib.AlgebraicGeometry.smul_proj_eq`,
  `PaperLib.AlgebraicGeometry.mem_fixedPoints_iff_forall_proj`,
  `PaperLib.AlgebraicGeometry.map_irrelevant_gitInvariantInclHom`: commutation of homogeneous
  projection with `G`-action and identification of the image of the invariant irrelevant ideal
  with `gitNullconeIdeal G 𝒜`.
- `PaperLib.AlgebraicGeometry.gitSemistableDomainEq`,
  `PaperLib.AlgebraicGeometry.gitSemistableActionIso_comp_quotientHom`: coincidence of the
  partial `Proj` domain with `gitSemistableOpens G 𝒜` and `G`-invariance of the quotient morphism.
- `PaperLib.AlgebraicGeometry.awayInvariantInclHom_injective`,
  `PaperLib.AlgebraicGeometry.irrelevant_le_radical_gitNullconeIdeal_of_finite`,
  `PaperLib.AlgebraicGeometry.gitSemistableOpens_eq_top_of_finite`,
  `PaperLib.AlgebraicGeometry.isGInvariantHom_gitFiniteProjQuotientHom`: Noether's projective
  semistability and finite-group quotient theorems in arbitrary characteristic.
- `PaperLib.AlgebraicGeometry.gitUnstableLocus_eq_zeroLocus`,
  `PaperLib.AlgebraicGeometry.isClosed_gitUnstableLocus`,
  `PaperLib.AlgebraicGeometry.gitStableOpens_le_gitSemistableOpens`,
  `PaperLib.AlgebraicGeometry.projActionIso_hom_preimage_gitStableOpens`: topological and
  equivariance properties of the unstable and Mumford stable loci.
- `PaperLib.AlgebraicGeometry.convex_vgitSemistableSet`,
  `PaperLib.AlgebraicGeometry.isVGITSemistable_iff_isVGITStable_of_not_isKirwanWall`,
  `PaperLib.AlgebraicGeometry.vgit_wall_crossing_flip`,
  `PaperLib.AlgebraicGeometry.isVGITSemistable_iff_mem_convexHull`,
  `PaperLib.AlgebraicGeometry.isVGITStable_iff_mem_interior_convexHull`: VGIT parameter convexity,
  wall-complement stability dichotomy, wall-crossing flips, and Euclidean convex-hull criteria.

## References

- D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer-Verlag,
  Berlin, 1994, DOI `10.1007/978-3-642-57916-5`.
- M. Thaddeus, *Geometric invariant theory and flips*, J. Amer. Math. Soc. **9** (1996), no. 3,
  691–723, DOI `10.1090/s0894-0347-96-00204-4`.
- I. V. Dolgachev and Y. Hu, *Variation of geometric invariant theory quotients*, Publ. Math. IHÉS
  **87** (1998), 5–56, DOI `10.1007/bf02698859`.
-/

public section

open CategoryTheory AlgebraicGeometry Set Polynomial HomogeneousLocalization

namespace PaperLib

namespace AlgebraicGeometry

/-! ### 1. Invariant Graded Subring and Global Projective GIT Quotient `Proj (A^G)` -/

section InvariantPieces

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : Type*) [Monoid G] [MulSemiringAction G A] (𝒜 : ℕ → σ)

/-- Degree-`d` homogeneous additive subgroup `(𝒜 d)^G` of the invariant subring
`FixedPoints.subring A G`. -/
@[expose]
def gitInvariantPiece (d : ℕ) : AddSubgroup (FixedPoints.subring A G) where
  carrier := {x : FixedPoints.subring A G | (x : A) ∈ 𝒜 d}
  add_mem' hx hy := add_mem hx hy
  zero_mem' := zero_mem (𝒜 d)
  neg_mem' hx := neg_mem hx

/-- Definitional unfolding of the carrier of `gitInvariantPiece G 𝒜 d`. -/
theorem gitInvariantPiece_def (d : ℕ) :
    (gitInvariantPiece G 𝒜 d : Set (FixedPoints.subring A G)) =
      {x : FixedPoints.subring A G | (x : A) ∈ 𝒜 d} := rfl

/-- Membership in `gitInvariantPiece G 𝒜 d` is membership of the underlying element in `𝒜 d`. -/
@[simp, grind =]
theorem mem_gitInvariantPiece_iff {d : ℕ} {x : FixedPoints.subring A G} :
    x ∈ gitInvariantPiece G 𝒜 d ↔ (x : A) ∈ 𝒜 d := Iff.rfl

/-- Canonical graded ring inclusion `(FixedPoints.subring A G, gitInvariantPiece G 𝒜) →+*ᵍ 𝒜`. -/
@[expose]
def gitInvariantInclHom : gitInvariantPiece G 𝒜 →+*ᵍ 𝒜 where
  toRingHom := (FixedPoints.subring A G).subtype
  map_mem hx := hx

/-- Evaluation of `gitInvariantInclHom G 𝒜` on an invariant element `x`. -/
@[simp, grind =]
theorem gitInvariantInclHom_apply (x : FixedPoints.subring A G) :
    gitInvariantInclHom G 𝒜 x = (x : A) := rfl

end InvariantPieces

section InvariantGradedRing

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : Type*) [Monoid G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [IsGradedMulSemiringAction G 𝒜]

/-- Homogeneous projection `GradedRing.proj 𝒜 d` commutes with a degree-preserving action of `G`. -/
theorem smul_proj_eq (g : G) (d : ℕ) (a : A) :
    g • GradedRing.proj 𝒜 d a = GradedRing.proj 𝒜 d (g • a) := by
  classical
  have hsum := DirectSum.sum_support_decompose 𝒜 a
  conv_rhs => rw [← hsum, Finset.smul_sum]
  rw [map_sum]
  have hterm : ∀ i ∈ (DirectSum.decompose 𝒜 a).support,
      GradedRing.proj 𝒜 d (g • (DirectSum.decompose 𝒜 a i : A)) =
        if i = d then g • (DirectSum.decompose 𝒜 a d : A) else 0 := by
    intro i _
    have hmem : g • (DirectSum.decompose 𝒜 a i : A) ∈ 𝒜 i :=
      IsGradedMulSemiringAction.smul_mem g i (DirectSum.decompose 𝒜 a i).2
    by_cases hid : i = d
    · subst hid
      simpa [GradedRing.proj_apply] using DirectSum.decompose_of_mem_same 𝒜 hmem
    · simpa [GradedRing.proj_apply, hid] using
        DirectSum.decompose_of_mem_ne 𝒜 hmem hid
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · have hzero : (DirectSum.decompose 𝒜 a d : A) = 0 := by
      have := DFinsupp.notMem_support_iff.mp hd
      exact congrArg Subtype.val this
    simp [GradedRing.proj_apply, hzero]

/-- If `a` is `G`-invariant, then every homogeneous component `GradedRing.proj 𝒜 d a` is
`G`-invariant. -/
theorem proj_mem_fixedPoints_of_mem_fixedPoints {a : A} (ha : a ∈ FixedPoints.subring A G)
    (d : ℕ) : GradedRing.proj 𝒜 d a ∈ FixedPoints.subring A G := fun g ↦ by
  rw [smul_proj_eq G 𝒜 g d a, ha g]

/-- An element of `A` is `G`-invariant if and only if all of its homogeneous components are
`G`-invariant. -/
theorem mem_fixedPoints_iff_forall_proj {a : A} :
    a ∈ FixedPoints.subring A G ↔ ∀ d : ℕ, GradedRing.proj 𝒜 d a ∈ FixedPoints.subring A G := by
  refine ⟨proj_mem_fixedPoints_of_mem_fixedPoints G 𝒜, fun h g ↦ ?_⟩
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
  conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ h d g

omit [IsGradedMulSemiringAction G 𝒜] in
/-- Multiplicative graded monoid structure on `gitInvariantPiece G 𝒜`. -/
instance instGradedMonoidGitInvariantPiece :
    SetLike.GradedMonoid (gitInvariantPiece G 𝒜) where
  one_mem := show (1 : A) ∈ 𝒜 0 from SetLike.GradedOne.one_mem
  mul_mem _ _ _ _ hx hy := show _ * _ ∈ 𝒜 _ from SetLike.mul_mem_graded hx hy

/-- Direct-sum homogeneous decomposition of `FixedPoints.subring A G` into `gitInvariantPiece`. -/
noncomputable instance instDecompositionGitInvariantPiece :
    DirectSum.Decomposition (gitInvariantPiece G 𝒜) where
  decompose' x :=
    let _ : ∀ i (z : 𝒜 i), Decidable (z ≠ 0) := fun _ _ ↦ Classical.propDecidable _
    ∑ d ∈ (DirectSum.decompose 𝒜 (x : A)).support,
      DirectSum.of (fun i ↦ gitInvariantPiece G 𝒜 i) d
        ⟨⟨(DirectSum.decompose 𝒜 (x : A) d : A),
          proj_mem_fixedPoints_of_mem_fixedPoints G 𝒜 x.2 d⟩,
          (DirectSum.decompose 𝒜 (x : A) d).2⟩
  left_inv x := by
    let _ : ∀ i (z : 𝒜 i), Decidable (z ≠ 0) := fun _ _ ↦ Classical.propDecidable _
    ext
    rw [map_sum]
    push_cast
    simpa [DirectSum.coeAddMonoidHom_of] using DirectSum.sum_support_decompose 𝒜 (x : A)
  right_inv y := by
    let _ : ∀ i (z : 𝒜 i), Decidable (z ≠ 0) := fun _ _ ↦ Classical.propDecidable _
    have hsum_apply : ∀ (s : Finset ℕ)
        (g : ℕ → DirectSum ℕ (fun i ↦ gitInvariantPiece G 𝒜 i)) (d : ℕ),
        (∑ b ∈ s, g b) d = ∑ b ∈ s, g b d := by
      intro s g d
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => simp [Finset.sum_insert ha, DirectSum.add_apply, ih]
    have hval : ∀ (w : FixedPoints.subring A G) (d : ℕ),
        (∑ b ∈ (DirectSum.decompose 𝒜 (w : A)).support,
          DirectSum.of (fun i ↦ gitInvariantPiece G 𝒜 i) b
            ⟨⟨(DirectSum.decompose 𝒜 (w : A) b : A),
              proj_mem_fixedPoints_of_mem_fixedPoints G 𝒜 w.2 b⟩,
              (DirectSum.decompose 𝒜 (w : A) b).2⟩) d =
        ⟨⟨(DirectSum.decompose 𝒜 (w : A) d : A),
          proj_mem_fixedPoints_of_mem_fixedPoints G 𝒜 w.2 d⟩,
          (DirectSum.decompose 𝒜 (w : A) d).2⟩ := fun w d ↦ by
      rw [hsum_apply]
      by_cases hd : d ∈ (DirectSum.decompose 𝒜 (w : A)).support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hbd
          exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hbd)
        · intro hnot
          exact absurd hd hnot
      · rw [Finset.sum_eq_zero]
        · have h0 : DirectSum.decompose 𝒜 (w : A) d = 0 := DFinsupp.notMem_support_iff.mp hd
          ext
          simp [h0]
        · intro b hb
          have hbd : d ≠ b := fun h ↦ hd (h ▸ hb)
          exact DirectSum.of_eq_of_ne _ _ _ hbd
    induction y using DirectSum.induction_on with
    | zero =>
      ext d : 2
      rw [hval]
      simp
    | of i z =>
      have hz : (z.1 : A) ∈ 𝒜 i := (mem_gitInvariantPiece_iff G 𝒜).mp z.2
      ext d : 3
      rw [hval, DirectSum.coeAddMonoidHom_of]
      change ((DirectSum.decompose 𝒜 (z.1 : A)) d : A) =
        (((DirectSum.of (fun j ↦ gitInvariantPiece G 𝒜 j) i z) d : gitInvariantPiece G 𝒜 d) : A)
      by_cases hdi : i = d
      · subst hdi
        rw [DirectSum.decompose_of_mem_same 𝒜 hz, DirectSum.of_eq_same]
      · rw [DirectSum.decompose_of_mem_ne 𝒜 hz hdi, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hdi)]
        simp
    | add u v hu hv =>
      ext d : 2
      have hu_d := congrArg (fun w : DirectSum ℕ (fun i ↦ gitInvariantPiece G 𝒜 i) ↦ w d) hu
      have hv_d := congrArg (fun w : DirectSum ℕ (fun i ↦ gitInvariantPiece G 𝒜 i) ↦ w d) hv
      rw [hval] at hu_d hv_d ⊢
      rw [DirectSum.add_apply, ← hu_d, ← hv_d]
      ext
      simp [map_add]

/-- Canonical `ℕ`-graded ring structure on the invariant subring `FixedPoints.subring A G`. -/
noncomputable instance instGradedRingGitInvariantPiece :
    GradedRing (gitInvariantPiece G 𝒜) where

/-- Mapping the irrelevant ideal of `gitInvariantPiece G 𝒜` along `gitInvariantInclHom G 𝒜`
produces `gitNullconeIdeal G 𝒜`. -/
theorem map_irrelevant_gitInvariantInclHom :
    (HomogeneousIdeal.irrelevant (gitInvariantPiece G 𝒜)).map (gitInvariantInclHom G 𝒜) =
      gitNullconeIdeal G 𝒜 := by
  apply le_antisymm
  · rw [HomogeneousIdeal.map_le_iff_le_comap, HomogeneousIdeal.irrelevant_le]
    intro d hd x hxd
    change (x : A) ∈ (gitNullconeIdeal G 𝒜).toIdeal
    rw [toIdeal_gitNullconeIdeal]
    exact Ideal.subset_span ((mem_posHomogeneousInvariants_iff G 𝒜).mpr ⟨d, hd, hxd, x.2⟩)
  · rw [← toIdeal_le_toIdeal_iff, toIdeal_gitNullconeIdeal, Ideal.span_le]
    intro b hb
    rcases (mem_posHomogeneousInvariants_iff G 𝒜).mp hb with ⟨d, hd, hbd, hinv⟩
    rw [HomogeneousIdeal.toIdeal_map]
    exact Ideal.mem_map_of_mem (FixedPoints.subring A G).subtype
      (HomogeneousIdeal.mem_irrelevant_of_mem (gitInvariantPiece G 𝒜) hd (x := ⟨b, hinv⟩) hbd)

end InvariantGradedRing

/-! ### 2. Global Projective GIT Quotient Scheme and Finite-Group Noether Theorems -/

section GlobalGITQuotient

universe u v

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : Type v) [Monoid G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [IsGradedMulSemiringAction G 𝒜]

/-- Global projective GIT quotient scheme `X //_L G := Proj (gitInvariantPiece G 𝒜)`. -/
noncomputable abbrev gitProjQuotient : Scheme.{u} :=
  Proj (gitInvariantPiece G 𝒜)

/-- The domain open of `gitInvariantInclHom G 𝒜` in `Proj 𝒜` coincides with
`gitSemistableOpens G 𝒜`. -/
theorem gitSemistableDomainEq :
    Proj.domainOpen (gitInvariantInclHom G 𝒜) = gitSemistableOpens G 𝒜 := by
  ext x
  simp only [SetLike.mem_coe]
  rw [Proj.mem_domainOpen_iff_exists, mem_gitSemistableOpens_iff_exists]
  constructor
  · rintro ⟨d, hd, f, hfd, hx⟩
    exact ⟨(f : A), (mem_posHomogeneousInvariants_iff G 𝒜).mpr ⟨d, hd, hfd, f.2⟩, hx⟩
  · rintro ⟨f, hf, hx⟩
    rcases (mem_posHomogeneousInvariants_iff G 𝒜).mp hf with ⟨d, hd, hfd, hinv⟩
    exact ⟨d, hd, ⟨f, hinv⟩, hfd, hx⟩

/-- Canonical global GIT quotient morphism
`(gitSemistableOpens G 𝒜).toScheme ⟶ gitProjQuotient G 𝒜` from the semistable open subscheme of
`Proj 𝒜` to `Proj (A^G)`. -/
noncomputable def gitSemistableQuotientHom :
    (gitSemistableOpens G 𝒜).toScheme ⟶ gitProjQuotient G 𝒜 :=
  ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜).symm).hom ≫
    Proj.partialMap (gitInvariantInclHom G 𝒜)

/-- Definitional unfolding of `gitSemistableQuotientHom`. -/
theorem gitSemistableQuotientHom_def :
    gitSemistableQuotientHom G 𝒜 =
      ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜).symm).hom ≫
        Proj.partialMap (gitInvariantInclHom G 𝒜) := by rfl

/-- Canonical ring homomorphism `Away (gitInvariantPiece G 𝒜) f →+* (Away 𝒜 f)^G` on an
invariant homogeneous localization chart of degree `d`. -/
noncomputable def awayInvariantInclHom {d : ℕ} (f : FixedPoints.subring A G)
    (hfd : f ∈ gitInvariantPiece G 𝒜 d) :
    let := Proj.awayMulSemiringAction 𝒜 f.2
    Away (gitInvariantPiece G 𝒜) f →+* FixedPoints.subring (Away 𝒜 (f : A)) G :=
  let := Proj.awayMulSemiringAction 𝒜 f.2
  (Away.map (gitInvariantInclHom G 𝒜) f).codRestrict
    (FixedPoints.subring (Away 𝒜 (f : A)) G) fun z g ↦ by
      obtain ⟨m, r, hr, rfl⟩ := Away.mk_surjective (gitInvariantPiece G 𝒜) hfd z
      rw [Away.map_mk]
      change g • Away.mk 𝒜 hfd m (r : A) hr = Away.mk 𝒜 hfd m (r : A) hr
      rw [Proj.awaySMul_mk 𝒜 f.2 hfd g m (r : A) hr]
      congr 1
      exact r.2 g

/-- Underlying fraction value of `awayInvariantInclHom`. -/
theorem coe_awayInvariantInclHom_apply {d : ℕ} (f : FixedPoints.subring A G)
    (hfd : f ∈ gitInvariantPiece G 𝒜 d) (z : Away (gitInvariantPiece G 𝒜) f) :
    let := Proj.awayMulSemiringAction 𝒜 f.2
    (awayInvariantInclHom G 𝒜 f hfd z : Away 𝒜 (f : A)) =
      Away.map (gitInvariantInclHom G 𝒜) f z := by rfl

/-- The invariant homogeneous localization map `Away (A^G) f →+* (Away A f)^G` is unconditionally
injective for every monoid `G` and every commutative ring `A`. -/
theorem awayInvariantInclHom_injective {d : ℕ} (f : FixedPoints.subring A G)
    (hfd : f ∈ gitInvariantPiece G 𝒜 d) :
    Function.Injective (awayInvariantInclHom G 𝒜 f hfd) := by
  let := Proj.awayMulSemiringAction 𝒜 f.2
  intro z₁ z₂ hz
  obtain ⟨c₁, rfl⟩ := mk_surjective z₁
  obtain ⟨c₂, rfl⟩ := mk_surjective z₂
  have hval : (Away.map (gitInvariantInclHom G 𝒜) f (mk c₁)).val =
      (Away.map (gitInvariantInclHom G 𝒜) f (mk c₂)).val :=
    congrArg (fun w : FixedPoints.subring (Away 𝒜 (f : A)) G ↦ w.1.val) hz
  rw [Away.map, HomogeneousLocalization.map_mk, HomogeneousLocalization.map_mk, val_mk, val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
  rcases hval with ⟨⟨_, k, rfl⟩, hk⟩
  apply HomogeneousLocalization.val_injective
  rw [val_mk, val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨⟨f ^ k, k, rfl⟩, Subtype.ext ?_⟩
  simpa [gitInvariantInclHom_apply] using hk

/-- Over any finite monoid `G`, `(Away (A^G) f) ≃+* (Away A f)^G` is a ring isomorphism in every
characteristic and without nonzerodivisor hypotheses. -/
noncomputable def awayInvariantRingEquivOfFinite [Finite G] {d : ℕ}
    (f : FixedPoints.subring A G) (hfd : f ∈ gitInvariantPiece G 𝒜 d) :
    let := Proj.awayMulSemiringAction 𝒜 f.2
    Away (gitInvariantPiece G 𝒜) f ≃+* FixedPoints.subring (Away 𝒜 (f : A)) G := by
  let := Proj.awayMulSemiringAction 𝒜 f.2
  refine RingEquiv.ofBijective (awayInvariantInclHom G 𝒜 f hfd)
    ⟨awayInvariantInclHom_injective G 𝒜 f hfd, fun z ↦ ?_⟩
  classical
  have _ : Fintype G := Fintype.ofFinite G
  have hfdA : (f : A) ∈ 𝒜 d := hfd
  obtain ⟨m, r, hr, hcz⟩ := Away.mk_surjective 𝒜 hfdA z.1
  have hrel : ∀ g : G, ∃ k : ℕ, (f : A) ^ k * ((f : A) ^ m * (g • r) - (f : A) ^ m * r) = 0 :=
    fun g ↦ by
      have hgz : g • Away.mk 𝒜 hfdA m r hr = Away.mk 𝒜 hfdA m r hr := by
        rw [hcz]; exact z.2 g
      rw [Proj.awaySMul_mk 𝒜 f.2 hfdA g m r hr] at hgz
      have hval := congrArg HomogeneousLocalization.val hgz
      rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
      rcases hval with ⟨⟨_, k, rfl⟩, hk⟩
      exact ⟨k, by rw [mul_sub]; exact sub_eq_zero.mpr hk⟩
  choose kFn hkFn using hrel
  let M : ℕ := Finset.univ.sup kFn + m
  have hrinv : (f : A) ^ M * r ∈ FixedPoints.subring A G := fun g ↦ by
    have hk_le : kFn g ≤ Finset.univ.sup kFn := Finset.le_sup (Finset.mem_univ g)
    have hzero : (f : A) ^ M * (g • r - r) = 0 := by
      have hexp : M = (Finset.univ.sup kFn - kFn g) + kFn g + m := by omega
      calc (f : A) ^ M * (g • r - r)
          = (f : A) ^ (Finset.univ.sup kFn - kFn g) *
              ((f : A) ^ kFn g * ((f : A) ^ m * (g • r) - (f : A) ^ m * r)) := by
              rw [hexp, pow_add, pow_add]
              ring
        _ = 0 := by rw [hkFn g, mul_zero]
    calc g • ((f : A) ^ M * r)
        = (f : A) ^ M * (g • r) := by rw [smul_mul', smul_pow', f.2 g]
      _ = (f : A) ^ M * r + (f : A) ^ M * (g • r - r) := by ring
      _ = (f : A) ^ M * r := by rw [hzero, add_zero]
  have hpowM : (f : A) ^ M ∈ 𝒜 (M * d) := by simpa using SetLike.pow_mem_graded M hfdA
  have hr_mem : (⟨(f : A) ^ M * r, hrinv⟩ : FixedPoints.subring A G) ∈
      gitInvariantPiece G 𝒜 ((M + m) • d) := by
    change (f : A) ^ M * r ∈ 𝒜 ((M + m) • d)
    have hexp : (M + m) • d = M * d + m • d := by simp [smul_eq_mul, add_mul]
    rw [hexp]
    exact SetLike.mul_mem_graded hpowM hr
  refine ⟨Away.mk (gitInvariantPiece G 𝒜) hfd (M + m) ⟨(f : A) ^ M * r, hrinv⟩ hr_mem,
    Subtype.ext ?_⟩
  rw [coe_awayInvariantInclHom_apply, Away.map_mk, ← hcz]
  apply HomogeneousLocalization.val_injective
  have hr_memA : (f : A) ^ M * r ∈ 𝒜 ((M + m) • d) := hr_mem
  change (Away.mk 𝒜 hfdA (M + m) ((f : A) ^ M * r) hr_memA).val =
    (Away.mk 𝒜 hfdA m r hr).val
  rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨⟨1, 0, pow_zero _⟩, ?_⟩
  simp only [pow_add]
  ring

/-- Evaluation of `awayInvariantRingEquivOfFinite` agrees with `awayInvariantInclHom`. -/
theorem awayInvariantRingEquivOfFinite_apply [Finite G] {d : ℕ}
    (f : FixedPoints.subring A G) (hfd : f ∈ gitInvariantPiece G 𝒜 d)
    (z : Away (gitInvariantPiece G 𝒜) f) :
    let := Proj.awayMulSemiringAction 𝒜 f.2
    awayInvariantRingEquivOfFinite G 𝒜 f hfd z = awayInvariantInclHom G 𝒜 f hfd z := by rfl

end GlobalGITQuotient

section GroupGITQuotient

universe u v

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [IsGradedMulSemiringAction G 𝒜]

/-- Induced `G`-action endomorphism on `(gitSemistableOpens G 𝒜).toScheme`. -/
noncomputable def gitSemistableActionHom (g : G) :
    (gitSemistableOpens G 𝒜).toScheme ⟶ (gitSemistableOpens G 𝒜).toScheme :=
  IsOpenImmersion.lift (gitSemistableOpens G 𝒜).ι
    ((gitSemistableOpens G 𝒜).ι ≫ (projActionIso G 𝒜 g).hom) <| by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    change (projActionIso G 𝒜 g).hom ((gitSemistableOpens G 𝒜).ι x) ∈ gitSemistableOpens G 𝒜
    rw [← Scheme.Hom.mem_preimage, projActionIso_hom_preimage_gitSemistableOpens]
    have hx : (gitSemistableOpens G 𝒜).ι x ∈ (gitSemistableOpens G 𝒜).ι.opensRange := ⟨x, rfl⟩
    rwa [(gitSemistableOpens G 𝒜).opensRange_ι] at hx

/-- `gitSemistableActionHom G 𝒜 g` commutes with the open immersion `(gitSemistableOpens G 𝒜).ι`
and `(projActionIso G 𝒜 g).hom`. -/
@[simp]
theorem gitSemistableActionHom_ι (g : G) :
    gitSemistableActionHom G 𝒜 g ≫ (gitSemistableOpens G 𝒜).ι =
      (gitSemistableOpens G 𝒜).ι ≫ (projActionIso G 𝒜 g).hom :=
  IsOpenImmersion.lift_fac _ _ _

/-- Induced `G`-action scheme automorphism on `(gitSemistableOpens G 𝒜).toScheme`. -/
noncomputable def gitSemistableActionIso (g : G) :
    (gitSemistableOpens G 𝒜).toScheme ≅ (gitSemistableOpens G 𝒜).toScheme where
  hom := gitSemistableActionHom G 𝒜 g
  inv := gitSemistableActionHom G 𝒜 g⁻¹
  hom_inv_id := by
    rw [← cancel_mono (gitSemistableOpens G 𝒜).ι, Category.assoc, gitSemistableActionHom_ι,
      ← Category.assoc, gitSemistableActionHom_ι, Category.id_comp, Category.assoc]
    have hinv : (projActionIso G 𝒜 g⁻¹).hom = (projActionIso G 𝒜 g).inv := by
      rw [← projActionIso_symm]; rfl
    rw [hinv, Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_mono (gitSemistableOpens G 𝒜).ι, Category.assoc, gitSemistableActionHom_ι,
      ← Category.assoc, gitSemistableActionHom_ι, Category.id_comp, Category.assoc]
    have hinv : (projActionIso G 𝒜 g⁻¹).hom = (projActionIso G 𝒜 g).inv := by
      rw [← projActionIso_symm]; rfl
    rw [hinv, Iso.inv_hom_id, Category.comp_id]

/-- Forward morphism of `gitSemistableActionIso G 𝒜 g`. -/
@[simp]
theorem gitSemistableActionIso_hom (g : G) :
    (gitSemistableActionIso G 𝒜 g).hom = gitSemistableActionHom G 𝒜 g := by rfl

/-- Inverse morphism of `gitSemistableActionIso G 𝒜 g`. -/
@[simp]
theorem gitSemistableActionIso_inv (g : G) :
    (gitSemistableActionIso G 𝒜 g).inv = gitSemistableActionHom G 𝒜 g⁻¹ := by rfl

/-- The global GIT quotient morphism `gitSemistableQuotientHom G 𝒜` is `G`-invariant with respect
to any open-subscheme lift `φ` of `projActionIso G 𝒜 g`. -/
theorem gitSemistableActionIso_comp_quotientHom (g : G)
    (φ : (gitSemistableOpens G 𝒜).toScheme ⟶ (gitSemistableOpens G 𝒜).toScheme)
    (hφ : φ ≫ (gitSemistableOpens G 𝒜).ι =
      (gitSemistableOpens G 𝒜).ι ≫ (projActionIso G 𝒜 g).hom) :
    φ ≫ gitSemistableQuotientHom G 𝒜 = gitSemistableQuotientHom G 𝒜 := by
  have hgen : ∀ (α : 𝒜 →+*ᵍ 𝒜) (hα : HomogeneousIdeal.irrelevant 𝒜 ≤
        (HomogeneousIdeal.irrelevant 𝒜).map α)
      (k : gitInvariantPiece G 𝒜 →+*ᵍ 𝒜) (_ : α.comp (gitInvariantInclHom G 𝒜) = k)
      (ψ : (Proj.domainOpen k).toScheme ⟶
        (Proj.domainOpen (gitInvariantInclHom G 𝒜)).toScheme),
      ψ ≫ (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι =
        (Proj.domainOpen k).ι ≫ Proj.map α hα →
      ψ ≫ Proj.partialMap (gitInvariantInclHom G 𝒜) = Proj.partialMap k := by
    rintro α hα _ rfl ψ hψ
    refine Proj.domainAffineOpenCover_hom_ext (α.comp (gitInvariantInclHom G 𝒜))
      fun {d} hd f hfd ↦ ?_
    have hι : (Proj.domainAwayι (α.comp (gitInvariantInclHom G 𝒜)) hd f hfd ≫ ψ) ≫
        (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι =
        (Spec.map (CommRingCat.ofHom (Away.map α (gitInvariantInclHom G 𝒜 f))) ≫
          Proj.domainAwayι (gitInvariantInclHom G 𝒜) hd f hfd) ≫
        (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι := by
      rw [Category.assoc, hψ, Proj.domainAwayι_ι_assoc, Category.assoc, Proj.domainAwayι_ι]
      exact Proj.awayι_comp_map α hα hd (gitInvariantInclHom G 𝒜 f)
        (Graded.map_mem (gitInvariantInclHom G 𝒜) hfd)
    have hchart := (cancel_mono (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι).mp hι
    have hassoc1 : Proj.domainAwayι (α.comp (gitInvariantInclHom G 𝒜)) hd f hfd ≫
        (ψ ≫ Proj.partialMap (gitInvariantInclHom G 𝒜)) =
        Spec.map (CommRingCat.ofHom (Away.map α (gitInvariantInclHom G 𝒜 f))) ≫
          (Proj.domainAwayι (gitInvariantInclHom G 𝒜) hd f hfd ≫
            Proj.partialMap (gitInvariantInclHom G 𝒜)) := by
      rw [← Category.assoc, hchart]
      exact Category.assoc (Spec.map (CommRingCat.ofHom (Away.map α (gitInvariantInclHom G 𝒜 f))))
        (Proj.domainAwayι (gitInvariantInclHom G 𝒜) hd f hfd)
        (Proj.partialMap (gitInvariantInclHom G 𝒜))
    rw [hassoc1, Proj.domainAwayι_partialMap, Proj.domainAwayι_partialMap]
    have hring : CommRingCat.ofHom (Away.map (α.comp (gitInvariantInclHom G 𝒜)) f) =
        (CommRingCat.ofHom (Away.map (gitInvariantInclHom G 𝒜) f) :
          CommRingCat.of (Away (gitInvariantPiece G 𝒜) f) ⟶
            CommRingCat.of (Away 𝒜 (gitInvariantInclHom G 𝒜 f))) ≫
        (CommRingCat.ofHom (Away.map α (gitInvariantInclHom G 𝒜 f)) :
          CommRingCat.of (Away 𝒜 (gitInvariantInclHom G 𝒜 f)) ⟶
            CommRingCat.of (Away 𝒜 ((α.comp (gitInvariantInclHom G 𝒜)) f))) :=
      CommRingCat.hom_ext (Away.map_comp (gitInvariantInclHom G 𝒜) α f)
    rw [hring, Spec.map_comp_assoc]
    rfl
  have hcomp : (gradedActionHom 𝒜 g⁻¹).comp (gitInvariantInclHom G 𝒜) =
      gitInvariantInclHom G 𝒜 :=
    DFunLike.ext _ _ fun (x : FixedPoints.subring A G) ↦
      (gradedActionHom_apply 𝒜 g⁻¹ (x : A)).trans (x.2 g⁻¹)
  let ψ : (Proj.domainOpen (gitInvariantInclHom G 𝒜)).toScheme ⟶
      (Proj.domainOpen (gitInvariantInclHom G 𝒜)).toScheme :=
    ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜)).hom ≫ φ ≫
      ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜).symm).hom
  have hψ : ψ ≫ (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι =
      (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι ≫
        Proj.map (gradedActionHom 𝒜 g⁻¹) (irrelevant_le_map_gradedActionHom 𝒜 g⁻¹) := by
    rw [← projActionIso_hom_def]
    calc (((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜)).hom ≫ φ ≫
          ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜).symm).hom) ≫
          (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι
        = ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜)).hom ≫
            (φ ≫ (((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜).symm).hom ≫
              (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι)) := by
            simp only [Category.assoc]
      _ = ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜)).hom ≫
            (gitSemistableOpens G 𝒜).ι ≫ (projActionIso G 𝒜 g).hom := by
            rw [Scheme.isoOfEq_hom_ι, hφ]
      _ = (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι ≫ (projActionIso G 𝒜 g).hom := by
            rw [← Category.assoc, Scheme.isoOfEq_hom_ι]
  have heq := hgen (gradedActionHom 𝒜 g⁻¹) (irrelevant_le_map_gradedActionHom 𝒜 g⁻¹)
    (gitInvariantInclHom G 𝒜) hcomp ψ hψ
  have hid : ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜)).hom ≫
      ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜).symm).hom = 𝟙 _ := by
    rw [← cancel_mono (Proj.domainOpen (gitInvariantInclHom G 𝒜)).ι]
    simp [Scheme.isoOfEq_hom_ι]
  rw [gitSemistableQuotientHom_def, ← cancel_epi ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜)).hom]
  calc (((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜)).hom ≫ φ) ≫
        ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜).symm).hom ≫
          Proj.partialMap (gitInvariantInclHom G 𝒜)
      = ψ ≫ Proj.partialMap (gitInvariantInclHom G 𝒜) := by simp only [ψ, Category.assoc]
    _ = Proj.partialMap (gitInvariantInclHom G 𝒜) := heq
    _ = (((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜)).hom ≫
          ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜).symm).hom) ≫
          Proj.partialMap (gitInvariantInclHom G 𝒜) := by rw [hid, Category.id_comp]
    _ = ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜)).hom ≫
          ((Proj 𝒜).isoOfEq (gitSemistableDomainEq G 𝒜).symm).hom ≫
            Proj.partialMap (gitInvariantInclHom G 𝒜) := by rw [Category.assoc]

end GroupGITQuotient

section FiniteGroupGIT

universe u v

/-- **Noether's Projective Semistability Lemma**: for any finite group `G` acting
degree-preservingly on `𝒜`, `𝒜₊` lies in `(gitNullconeIdeal G 𝒜).radical`. -/
theorem irrelevant_le_radical_gitNullconeIdeal_of_finite
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [IsGradedMulSemiringAction G 𝒜] [Finite G] :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (gitNullconeIdeal G 𝒜).radical := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  rw [HomogeneousIdeal.irrelevant_le]
  intro d hd x hxd
  change x ∈ (gitNullconeIdeal G 𝒜).toIdeal.radical
  rw [toIdeal_gitNullconeIdeal]
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨1, ?_⟩
    rw [Subsingleton.elim (x ^ 1) 0]
    exact zero_mem _
  have horbit : ∀ (S : Finset G) (k : ℕ),
      (∏ g ∈ S, (Polynomial.X - Polynomial.C (g • x))).coeff k ∈ 𝒜 ((S.card - k) * d) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [SetLike.GradedOne.one_mem]
      · simp [Polynomial.coeff_one, hk, zero_mem]
    | @insert g₀ T hg₀ ih =>
      intro k
      rw [Finset.prod_insert hg₀, Finset.card_insert_of_notMem hg₀,
        sub_mul, Polynomial.X_mul, Polynomial.C_mul', Polynomial.coeff_sub]
      have h2 : ((g₀ • x) • ∏ g ∈ T, (Polynomial.X - Polynomial.C (g • x))).coeff k ∈
          𝒜 ((T.card + 1 - k) * d) := by
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        by_cases hk : k ≤ T.card
        · have hexp : d + (T.card - k) * d = (T.card + 1 - k) * d := by
            have : T.card + 1 - k = 1 + (T.card - k) := by omega
            rw [this, add_mul, one_mul]
          exact hexp ▸ SetLike.mul_mem_graded (IsGradedMulSemiringAction.smul_mem g₀ d hxd) (ih k)
        · have hdeg : (∏ g ∈ T, (Polynomial.X - Polynomial.C (g • x))).natDegree ≤ T.card :=
            (Polynomial.natDegree_prod_le _ _).trans <|
              (Finset.sum_le_card_nsmul T
                (fun g ↦ (Polynomial.X - Polynomial.C (g • x)).natDegree) 1
                fun g _ ↦ Polynomial.natDegree_X_sub_C_le (g • x)).trans (by simp)
          have hzero : (∏ g ∈ T, (Polynomial.X - Polynomial.C (g • x))).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero, mul_zero]
          exact zero_mem _
      have h1 : ((∏ g ∈ T, (Polynomial.X - Polynomial.C (g • x))) * Polynomial.X).coeff k ∈
          𝒜 ((T.card + 1 - k) * d) := by
        rcases k with _ | k'
        · simp [zero_mem]
        · simpa [Nat.succ_sub_succ_eq_sub] using ih k'
      exact sub_mem h1 h2
  let P : A[X] := ∏ g : G, (Polynomial.X - Polynomial.C (g • x))
  have hmonic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun g _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = Fintype.card G := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun g _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have heval : Polynomial.eval x P = 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
    simp
  have hinv_coeff : ∀ k : ℕ, ∀ h : G, h • P.coeff k = P.coeff k := fun k h ↦ by
    have hmap : P.map (MulSemiringAction.toRingHom G A h) = P := by
      simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
      simp [mul_smul]
    calc h • P.coeff k
        = (P.map (MulSemiringAction.toRingHom G A h)).coeff k := by
            rw [Polynomial.coeff_map]; rfl
      _ = P.coeff k := by rw [hmap]
  refine ⟨Fintype.card G, ?_⟩
  have hexpand : Polynomial.eval x P =
      ∑ k ∈ Finset.range (Fintype.card G + 1), P.coeff k * x ^ k := by
    rw [Polynomial.eval_eq_sum_range, hdeg]
  rw [Finset.sum_range_succ, ← hdeg, hmonic.coeff_natDegree, one_mul, hdeg] at hexpand
  have hxpow : x ^ Fintype.card G =
      -∑ k ∈ Finset.range (Fintype.card G), P.coeff k * x ^ k :=
    eq_neg_of_add_eq_zero_right (hexpand.symm.trans heval)
  rw [hxpow]
  refine neg_mem (Submodule.sum_mem _ fun k hk ↦ ?_)
  have hk_lt : k < Fintype.card G := Finset.mem_range.mp hk
  have hmem_pos : P.coeff k ∈ posHomogeneousInvariants G 𝒜 := by
    rw [mem_posHomogeneousInvariants_iff]
    refine ⟨(Fintype.card G - k) * d, Nat.mul_pos (by omega) hd, ?_, hinv_coeff k⟩
    simpa [P] using horbit Finset.univ k
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span hmem_pos)

/-- **Noether's Projective GIT Semistability Theorem**: for any finite group `G`, every point of
`Proj 𝒜` is GIT semistable (`gitSemistableOpens G 𝒜 = ⊤`). -/
theorem gitSemistableOpens_eq_top_of_finite
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [IsGradedMulSemiringAction G 𝒜] [Finite G] :
    gitSemistableOpens G 𝒜 = ⊤ := by
  rw [← gitSemistableDomainEq G 𝒜, Proj.domainOpen_eq_top_iff, map_irrelevant_gitInvariantInclHom]
  exact irrelevant_le_radical_gitNullconeIdeal_of_finite G 𝒜

/-- Global finite-group projective GIT quotient morphism `Proj 𝒜 ⟶ gitProjQuotient G 𝒜`, defined
on all of `Proj 𝒜` via Noether's radicality lemma. -/
noncomputable def gitFiniteProjQuotientHom
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [IsGradedMulSemiringAction G 𝒜] [Finite G] :
    Proj 𝒜 ⟶ gitProjQuotient G 𝒜 :=
  Proj.mapOfIrrelevantLERadical (gitInvariantInclHom G 𝒜)
    ((map_irrelevant_gitInvariantInclHom G 𝒜).symm ▸
      irrelevant_le_radical_gitNullconeIdeal_of_finite G 𝒜)

/-- Definitional unfolding of `gitFiniteProjQuotientHom`. -/
theorem gitFiniteProjQuotientHom_def
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [IsGradedMulSemiringAction G 𝒜] [Finite G] :
    gitFiniteProjQuotientHom G 𝒜 =
      Proj.mapOfIrrelevantLERadical (gitInvariantInclHom G 𝒜)
        ((map_irrelevant_gitInvariantInclHom G 𝒜).symm ▸
          irrelevant_le_radical_gitNullconeIdeal_of_finite G 𝒜) := by rfl

/-- `gitFiniteProjQuotientHom G 𝒜` is `G`-invariant under `projActionIso G 𝒜`. -/
theorem isGInvariantHom_gitFiniteProjQuotientHom
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [IsGradedMulSemiringAction G 𝒜] [Finite G] :
    PaperLib.CategoryTheory.IsGInvariantHom (fun g : G ↦ (projActionIso G 𝒜 g).hom)
      (gitFiniteProjQuotientHom G 𝒜) := by
  rw [PaperLib.CategoryTheory.isGInvariantHom_iff]
  intro g
  have hmap_eq : (projActionIso G 𝒜 g).hom =
      Proj.mapOfIrrelevantLERadical (gradedActionHom 𝒜 g⁻¹)
        ((irrelevant_le_map_gradedActionHom 𝒜 g⁻¹).trans fun _ hx ↦ Ideal.le_radical hx) := by
    rw [projActionIso_hom_def, Proj.mapOfIrrelevantLERadical_eq_map]
  rw [hmap_eq, gitFiniteProjQuotientHom, ← Proj.mapOfIrrelevantLERadical_comp]
  refine Proj.mapOfIrrelevantLERadical_congr ?_ _ _
  exact DFunLike.ext _ _ fun (x : FixedPoints.subring A G) ↦
    (gradedActionHom_apply 𝒜 g⁻¹ (x : A)).trans (x.2 g⁻¹)

end FiniteGroupGIT

/-! ### 3. Unstable Nullcone and Mumford GIT Stable Open Locus -/

section UnstableAndStableLoci

universe u v

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Projective GIT unstable locus (nullcone) `Proj 𝒜 \ (Proj 𝒜)^ss`. -/
noncomputable def gitUnstableLocus : Set (Proj 𝒜) :=
  (gitSemistableOpens G 𝒜 : Set (Proj 𝒜))ᶜ

/-- Definitional unfolding of `gitUnstableLocus`. -/
theorem gitUnstableLocus_def :
    gitUnstableLocus G 𝒜 = (gitSemistableOpens G 𝒜 : Set (Proj 𝒜))ᶜ := by rfl

/-- Membership in `gitUnstableLocus G 𝒜` holds iff every positive-degree homogeneous invariant
vanishes at `x`. -/
@[simp, grind =]
theorem mem_gitUnstableLocus_iff {x : Proj 𝒜} :
    x ∈ gitUnstableLocus G 𝒜 ↔ x ∉ gitSemistableOpens G 𝒜 := Iff.rfl

/-- `gitUnstableLocus G 𝒜` equals the projective zero locus of `posHomogeneousInvariants G 𝒜`. -/
theorem gitUnstableLocus_eq_zeroLocus :
    gitUnstableLocus G 𝒜 = ProjectiveSpectrum.zeroLocus 𝒜 (posHomogeneousInvariants G 𝒜) := by
  ext x
  simp only [mem_gitUnstableLocus_iff, mem_gitSemistableOpens_iff_exists, Proj.mem_basicOpen,
    not_exists, not_and, Classical.not_not]
  exact ⟨fun h f hf ↦ h f hf, fun h f hf ↦ h hf⟩

/-- The projective GIT unstable nullcone is Zariski-closed in `Proj 𝒜`. -/
theorem isClosed_gitUnstableLocus : IsClosed (gitUnstableLocus G 𝒜) :=
  (gitSemistableOpens G 𝒜).isOpen.isClosed_compl

variable [IsGradedMulSemiringAction G 𝒜]

/-- For any finite group `G`, the unstable nullcone `gitUnstableLocus G 𝒜` is empty. -/
theorem gitUnstableLocus_eq_empty_of_finite [Finite G] :
    gitUnstableLocus G 𝒜 = ∅ := by
  rw [gitUnstableLocus_def, gitSemistableOpens_eq_top_of_finite G 𝒜]
  simp

/-- Induced `MulAction` of `G` on `Proj 𝒜` via `projectiveSpectrumActionHomeomorph`. -/
@[expose, instance_reducible]
def projPointMulAction : MulAction G (Proj 𝒜) where
  smul g x := projectiveSpectrumActionHomeomorph 𝒜 g x
  one_smul x := by
    change (projectiveSpectrumActionHomeomorph (G := G) 𝒜 1) x = x
    rw [projectiveSpectrumActionHomeomorph_one]
    rfl
  mul_smul g h x := by
    change (projectiveSpectrumActionHomeomorph 𝒜 (g * h)) x =
      projectiveSpectrumActionHomeomorph 𝒜 g (projectiveSpectrumActionHomeomorph 𝒜 h x)
    rw [projectiveSpectrumActionHomeomorph_mul]
    rfl

/-- A positive-degree homogeneous `G`-invariant `f` defines a **Mumford stable affine chart**
`D_+(f)` if every `G`-orbit in `D_+(f)` is relatively closed in `D_+(f)` and every point of
`D_+(f)` has finite stabilizer in `G`. -/
def IsMumfordStableChart (f : A) : Prop :=
  let := projPointMulAction G 𝒜
  f ∈ posHomogeneousInvariants G 𝒜 ∧
    (∀ y ∈ Proj.basicOpen 𝒜 f,
      IsClosed ((Subtype.val : Proj.basicOpen 𝒜 f → Proj 𝒜) ⁻¹' MulAction.orbit G y)) ∧
    MulAction.HasFiniteStabilizersOn G (Proj.basicOpen 𝒜 f : Set (Proj 𝒜))

/-- Definitional unfolding of `IsMumfordStableChart`. -/
theorem isMumfordStableChart_def (f : A) :
    IsMumfordStableChart G 𝒜 f =
      (let := projPointMulAction G 𝒜
       f ∈ posHomogeneousInvariants G 𝒜 ∧
         (∀ y ∈ Proj.basicOpen 𝒜 f,
           IsClosed ((Subtype.val : Proj.basicOpen 𝒜 f → Proj 𝒜) ⁻¹' MulAction.orbit G y)) ∧
         MulAction.HasFiniteStabilizersOn G (Proj.basicOpen 𝒜 f : Set (Proj 𝒜))) := by rfl

/-- Mumford GIT stable open locus `(Proj 𝒜)^s`, defined as the union of all Mumford stable
invariant affine charts `D_+(f)`. -/
noncomputable def gitStableOpens : (Proj 𝒜).Opens :=
  ⨆ (f : A) (_ : IsMumfordStableChart G 𝒜 f), Proj.basicOpen 𝒜 f

/-- Definitional unfolding of `gitStableOpens`. -/
theorem gitStableOpens_def :
    gitStableOpens G 𝒜 =
      ⨆ (f : A) (_ : IsMumfordStableChart G 𝒜 f), Proj.basicOpen 𝒜 f := by rfl

/-- Every Mumford GIT stable point is GIT semistable
(`gitStableOpens G 𝒜 ≤ gitSemistableOpens G 𝒜`). -/
theorem gitStableOpens_le_gitSemistableOpens :
    gitStableOpens G 𝒜 ≤ gitSemistableOpens G 𝒜 :=
  iSup₂_le fun _ hf ↦ basicOpen_le_gitSemistableOpens hf.1

/-- `projActionIso G 𝒜 g` stabilizes `gitStableOpens G 𝒜`. -/
@[simp]
theorem projActionIso_hom_preimage_gitStableOpens (g : G) :
    (projActionIso G 𝒜 g).hom ⁻¹ᵁ gitStableOpens G 𝒜 = gitStableOpens G 𝒜 := by
  ext x
  simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, gitStableOpens_def,
    TopologicalSpace.Opens.mem_iSup, exists_prop]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  rcases (mem_posHomogeneousInvariants_iff G 𝒜).mp hf.1 with ⟨_, _, _, hinv⟩
  rw [← Scheme.Hom.mem_preimage, projActionIso_hom_def, Proj.map_preimage_basicOpen,
    gradedActionHom_apply, hinv g⁻¹]

/-- For a finite group `G` acting trivially on a T1 `Proj 𝒜`, every point is Mumford GIT stable
(`gitStableOpens G 𝒜 = ⊤`). -/
theorem gitStableOpens_eq_top_of_trivial [Finite G] [T1Space (Proj 𝒜)]
    (htriv : ∀ (g : G) (a : A), g • a = a) :
    gitStableOpens G 𝒜 = ⊤ := by
  let := projPointMulAction G 𝒜
  apply le_antisymm le_top
  rw [← gitSemistableOpens_eq_top_of_trivial htriv, gitSemistableOpens_def]
  refine iSup₂_le fun f hf ↦ ?_
  have hchart : IsMumfordStableChart G 𝒜 f := by
    refine ⟨hf, fun y _ ↦ ?_, fun _ _ ↦ inferInstance⟩
    have horb : MulAction.orbit G y = {y} := by
      ext z
      simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun hzy ↦ ⟨1, by simp [hzy]⟩⟩
      rintro ⟨g, rfl⟩
      exact ProjectiveSpectrum.ext <| HomogeneousIdeal.ext <| Ideal.ext fun a ↦ by
        change a ∈ (projectiveSpectrumActionHomeomorph 𝒜 g y).asHomogeneousIdeal ↔
          a ∈ y.asHomogeneousIdeal
        simp [htriv g⁻¹ a]
    rw [horb]
    exact isClosed_singleton.preimage continuous_subtype_val
  exact le_iSup₂_of_le f hchart le_rfl

end UnstableAndStableLoci

/-! ### 4. Character-Shifted VGIT Numerical Criterion and Kirwan Walls -/

section VGITAndKirwanWalls

variable {k M N : Type*} [CommRing k] [LinearOrder k]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- Character-shifted Hilbert–Mumford numerical weight
`μ^{L(θ)}(S, l) = max_{m ∈ S} ⟨θ - m, l⟩ = hilbertMumfordWeight B S hS l + B θ l` for a
linearization character `θ : M` and finite state support `S : Finset M`. -/
def vgitWeight (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) (hS : S.Nonempty) (l : N) : k :=
  hilbertMumfordWeight B S hS l + B θ l

/-- Definitional unfolding of `vgitWeight`. -/
theorem vgitWeight_def (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) (hS : S.Nonempty)
    (l : N) : vgitWeight B θ S hS l = hilbertMumfordWeight B S hS l + B θ l := by rfl

/-- Character-shifted VGIT semistability of a support `S` with respect to polarization `θ : M`. -/
def IsVGITSemistable (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) : Prop :=
  ∃ hS : S.Nonempty, ∀ l : N, 0 ≤ vgitWeight B θ S hS l

/-- Definitional unfolding of `IsVGITSemistable`. -/
theorem isVGITSemistable_def (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) :
    IsVGITSemistable B θ S = ∃ hS : S.Nonempty, ∀ l : N, 0 ≤ vgitWeight B θ S hS l := by rfl

/-- Character-shifted VGIT stability of a support `S` with respect to polarization `θ : M`. -/
def IsVGITStable (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) : Prop :=
  ∃ hS : S.Nonempty, ∀ l : N, l ≠ 0 → 0 < vgitWeight B θ S hS l

/-- Definitional unfolding of `IsVGITStable`. -/
theorem isVGITStable_def (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) :
    IsVGITStable B θ S = ∃ hS : S.Nonempty, ∀ l : N, l ≠ 0 → 0 < vgitWeight B θ S hS l := by rfl

/-- Strict VGIT semistability (`semistable` and not `stable`) at character `θ`. -/
def IsVGITStrictlySemistable (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) : Prop :=
  IsVGITSemistable B θ S ∧ ¬ IsVGITStable B θ S

/-- Definitional unfolding of `IsVGITStrictlySemistable`. -/
theorem isVGITStrictlySemistable_def (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) :
    IsVGITStrictlySemistable B θ S = (IsVGITSemistable B θ S ∧ ¬ IsVGITStable B θ S) := by rfl

/-- VGIT semistable polarization locus `{θ : M | IsVGITSemistable B θ S}` in character space. -/
def vgitSemistableSet (B : M →ₗ[k] N →ₗ[k] k) (S : Finset M) : Set M :=
  {θ : M | IsVGITSemistable B θ S}

/-- Membership in `vgitSemistableSet B S`. -/
@[simp, grind =]
theorem mem_vgitSemistableSet_iff {B : M →ₗ[k] N →ₗ[k] k} {S : Finset M} {θ : M} :
    θ ∈ vgitSemistableSet B S ↔ IsVGITSemistable B θ S := Iff.rfl

/-- A polarization `θ : M` lies on a **Kirwan / VGIT wall** relative to ambient weights `Ω` if some
subset `S ⊆ Ω` is strictly VGIT semistable at `θ`. -/
def IsKirwanWall (B : M →ₗ[k] N →ₗ[k] k) (Ω : Finset M) (θ : M) : Prop :=
  ∃ S ⊆ Ω, IsVGITStrictlySemistable B θ S

/-- Definitional unfolding of `IsKirwanWall`. -/
theorem isKirwanWall_def (B : M →ₗ[k] N →ₗ[k] k) (Ω : Finset M) (θ : M) :
    IsKirwanWall B Ω θ = ∃ S ⊆ Ω, IsVGITStrictlySemistable B θ S := by rfl

variable [IsStrictOrderedRing k]

/-- Supremum formula `vgitWeight B θ S hS l = S.sup' hS (fun m ↦ B (θ - m) l)`. -/
theorem vgitWeight_eq_sup' (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) (hS : S.Nonempty)
    (l : N) : vgitWeight B θ S hS l = S.sup' hS fun m ↦ B (θ - m) l := by
  rw [vgitWeight_def, hilbertMumfordWeight_def]
  apply le_antisymm
  · have hsup : (S.sup' hS fun m ↦ -B m l) ≤ (S.sup' hS fun m ↦ B (θ - m) l) - B θ l := by
      rw [Finset.sup'_le_iff]
      intro m hm
      have hle : B (θ - m) l ≤ S.sup' hS fun m' ↦ B (θ - m') l :=
        Finset.le_sup' (fun m' ↦ B (θ - m') l) hm
      have hsub : B (θ - m) l = B θ l - B m l := by simp [map_sub]
      linarith [hle, hsub]
    linarith
  · rw [Finset.sup'_le_iff]
    intro m hm
    have hle : -B m l ≤ S.sup' hS fun m' ↦ -B m' l := Finset.le_sup' (fun m' ↦ -B m' l) hm
    have hsub : B (θ - m) l = B θ l - B m l := by simp [map_sub]
    linarith [hle, hsub]

/-- Nonnegative ray homogeneity of `vgitWeight`. -/
theorem vgitWeight_smul_of_nonneg (B : M →ₗ[k] N →ₗ[k] k) (θ : M) (S : Finset M) (hS : S.Nonempty)
    (l : N) {c : k} (hc : 0 ≤ c) :
    vgitWeight B θ S hS (c • l) = c * vgitWeight B θ S hS l := by
  rw [vgitWeight_def, hilbertMumfordWeight_smul_of_nonneg B S hS l hc, map_smul, smul_eq_mul,
    ← mul_add, ← vgitWeight_def]

/-- Existential weight characterization of `IsVGITSemistable`. -/
@[grind =]
theorem isVGITSemistable_iff {B : M →ₗ[k] N →ₗ[k] k} {θ : M} {S : Finset M} :
    IsVGITSemistable B θ S ↔ S.Nonempty ∧ ∀ l : N, ∃ m ∈ S, B m l ≤ B θ l := by
  constructor
  · rintro ⟨hS, h⟩
    refine ⟨hS, fun l ↦ ?_⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hS fun m' ↦ B (θ - m') l
    have h0 := h l
    rw [vgitWeight_eq_sup', hmax, map_sub, LinearMap.sub_apply] at h0
    exact ⟨m, hm, by linarith⟩
  · rintro ⟨hS, h⟩
    refine ⟨hS, fun l ↦ ?_⟩
    obtain ⟨m, hm, hle⟩ := h l
    rw [vgitWeight_eq_sup']
    refine le_trans ?_ (Finset.le_sup' (fun m' ↦ B (θ - m') l) hm)
    simp only [map_sub, LinearMap.sub_apply]
    linarith

/-- Existential weight characterization of `IsVGITStable`. -/
@[grind =]
theorem isVGITStable_iff {B : M →ₗ[k] N →ₗ[k] k} {θ : M} {S : Finset M} :
    IsVGITStable B θ S ↔ S.Nonempty ∧ ∀ l : N, l ≠ 0 → ∃ m ∈ S, B m l < B θ l := by
  constructor
  · rintro ⟨hS, h⟩
    refine ⟨hS, fun l hl ↦ ?_⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hS fun m' ↦ B (θ - m') l
    have hpos := h l hl
    rw [vgitWeight_eq_sup', hmax, map_sub, LinearMap.sub_apply] at hpos
    exact ⟨m, hm, by linarith⟩
  · rintro ⟨hS, h⟩
    refine ⟨hS, fun l hl ↦ ?_⟩
    obtain ⟨m, hm, hlt⟩ := h l hl
    rw [vgitWeight_eq_sup']
    refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun m' ↦ B (θ - m') l) hm)
    simp only [map_sub, LinearMap.sub_apply]
    linarith

omit [IsStrictOrderedRing k] in
/-- Every VGIT stable support is VGIT semistable. -/
theorem IsVGITStable.isVGITSemistable {B : M →ₗ[k] N →ₗ[k] k} {θ : M} {S : Finset M}
    (h : IsVGITStable B θ S) : IsVGITSemistable B θ S := by
  rcases h with ⟨hS, h⟩
  refine ⟨hS, fun l ↦ ?_⟩
  by_cases hl : l = 0
  · subst hl; simp [vgitWeight_def]
  · exact (h l hl).le

/-- At `θ = 0`, `IsVGITSemistable` agrees with `IsHilbertMumfordSemistable`. -/
@[simp]
theorem isVGITSemistable_zero_iff (B : M →ₗ[k] N →ₗ[k] k) (S : Finset M) :
    IsVGITSemistable B 0 S ↔ IsHilbertMumfordSemistable B S := by
  simp [isVGITSemistable_iff, isHilbertMumfordSemistable_iff]

/-- At `θ = 0`, `IsVGITStable` agrees with `IsHilbertMumfordStable`. -/
@[simp]
theorem isVGITStable_zero_iff (B : M →ₗ[k] N →ₗ[k] k) (S : Finset M) :
    IsVGITStable B 0 S ↔ IsHilbertMumfordStable B S := by
  simp [isVGITStable_iff, isHilbertMumfordStable_iff]

/-- **Convexity of the VGIT Semistable Parameter Polytope**: for any finite weight support `S`,
`vgitSemistableSet B S` is convex over `k`. -/
theorem convex_vgitSemistableSet (B : M →ₗ[k] N →ₗ[k] k) (S : Finset M) :
    Convex k (vgitSemistableSet B S) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rcases hθ₁ with ⟨hS, h₁⟩
  rcases hθ₂ with ⟨_, h₂⟩
  refine ⟨hS, fun l ↦ ?_⟩
  have hlin : vgitWeight B (a • θ₁ + b • θ₂) S hS l =
      a * vgitWeight B θ₁ S hS l + b * vgitWeight B θ₂ S hS l := by
    have hab1 : hilbertMumfordWeight B S hS l =
        (a + b) * hilbertMumfordWeight B S hS l := by rw [hab, one_mul]
    simp only [vgitWeight_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    linarith
  rw [hlin]
  exact add_nonneg (mul_nonneg ha (h₁ l)) (mul_nonneg hb (h₂ l))

/-- Positive cone scaling of VGIT polarizations: for `0 < c`, scaling both `θ` and `S` preserves
membership in `vgitSemistableSet`. -/
theorem vgitSemistableSet_smul_mem_of_pos [DecidableEq M] (B : M →ₗ[k] N →ₗ[k] k) (S : Finset M)
    {θ : M} {c : k} (hc : 0 < c) (hθ : θ ∈ vgitSemistableSet B S) :
    c • θ ∈ vgitSemistableSet B (S.image (c • ·)) := by
  rw [mem_vgitSemistableSet_iff, isVGITSemistable_iff] at hθ ⊢
  rcases hθ with ⟨hS, h⟩
  refine ⟨hS.image _, fun l ↦ ?_⟩
  obtain ⟨m, hm, hml⟩ := h l
  refine ⟨c • m, Finset.mem_image_of_mem _ hm, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hml hc.le

omit [IsStrictOrderedRing k] in
/-- **Kirwan Wall-Complement Dichotomy**: when `θ` does not lie on any Kirwan wall for `Ω`, VGIT
semistability and VGIT stability coincide for every support `S ⊆ Ω`. -/
theorem isVGITSemistable_iff_isVGITStable_of_not_isKirwanWall {B : M →ₗ[k] N →ₗ[k] k}
    {Ω : Finset M} {θ : M} (hwall : ¬ IsKirwanWall B Ω θ) {S : Finset M} (hSΩ : S ⊆ Ω) :
    IsVGITSemistable B θ S ↔ IsVGITStable B θ S := by
  refine ⟨fun hss ↦ Classical.byContradiction fun hns ↦ hwall ⟨S, hSΩ, hss, hns⟩, fun hs ↦ ?_⟩
  rcases hs with ⟨hS, hs⟩
  refine ⟨hS, fun l ↦ ?_⟩
  by_cases hl : l = 0
  · subst hl; simp [vgitWeight_def]
  · exact (hs l hl).le

/-- **Wall-Crossing 1-PS Sign Flip**: if `S` has critical one-parameter subgroup `l₀` satisfying
`vgitWeight B θ₀ S hS l₀ = 0` and `δ : M` satisfies `0 < B δ l₀`, then for every `ε > 0`, `l₀` has
strictly positive weight at `θ₀ + ε • δ` whereas `l₀` destabilizes `S` at `θ₀ - ε • δ`. -/
theorem vgit_wall_crossing_flip (B : M →ₗ[k] N →ₗ[k] k) {θ₀ δ : M} {S : Finset M}
    (hS : S.Nonempty) {l₀ : N} (hcrit : vgitWeight B θ₀ S hS l₀ = 0)
    (hδ : 0 < B δ l₀) {ε : k} (hε : 0 < ε) :
    0 < vgitWeight B (θ₀ + ε • δ) S hS l₀ ∧ ¬ IsVGITSemistable B (θ₀ - ε • δ) S := by
  have hpos : 0 < vgitWeight B (θ₀ + ε • δ) S hS l₀ := by
    have hadd : vgitWeight B (θ₀ + ε • δ) S hS l₀ =
        vgitWeight B θ₀ S hS l₀ + ε * B δ l₀ := by
      simp only [vgitWeight_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      ring
    rw [hadd, hcrit, zero_add]
    exact mul_pos hε hδ
  refine ⟨hpos, fun ⟨_, hneg_ss⟩ ↦ ?_⟩
  have hsub : vgitWeight B (θ₀ - ε • δ) S hS l₀ =
      vgitWeight B θ₀ S hS l₀ - ε * B δ l₀ := by
    simp only [vgitWeight_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  have hle := hneg_ss l₀
  rw [hsub, hcrit, zero_sub] at hle
  linarith [mul_pos hε hδ]

end VGITAndKirwanWalls

section EuclideanVGITConvexHull

/-- Over a normed real vector space `E`, `IsVGITSemistable` with respect to dual evaluation holds if
and only if the polarization `θ` belongs to the convex hull `convexHull ℝ (S : Set E)`
(without requiring `DecidableEq E`). -/
theorem isVGITSemistable_iff_mem_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : E) (S : Finset E) :
    IsVGITSemistable (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) θ S ↔
      θ ∈ convexHull ℝ (S : Set E) := by
  classical
  have hshift : IsVGITSemistable (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) θ S ↔
      IsHilbertMumfordSemistable (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))
        (S.image fun m ↦ m - θ) := by
    rw [isVGITSemistable_iff, isHilbertMumfordSemistable_iff, Finset.image_nonempty]
    refine and_congr_right fun _ ↦ forall_congr' fun l ↦ ?_
    simp only [Finset.mem_image, exists_exists_and_eq_and, LinearMap.applyₗ_apply_apply,
      map_sub, sub_nonpos]
  rw [hshift, isHilbertMumfordSemistable_iff_zero_mem_convexHull, Finset.coe_image]
  let φ : E →ᵃ[ℝ] E := AffineMap.id ℝ E - AffineMap.const ℝ E θ
  have hφ : (fun m : E ↦ m - θ) = φ := by
    ext m
    simp [φ]
  rw [hφ, ← AffineMap.image_convexHull]
  constructor
  · rintro ⟨x, hx, hx0⟩
    have hxθ : x = θ := sub_eq_zero.mp (by simpa [φ] using hx0)
    exact hxθ ▸ hx
  · intro hθ
    exact ⟨θ, hθ, by simp [φ]⟩

/-- Over a finite-dimensional real normed space `E`, `IsVGITStable` with respect to dual evaluation
holds if and only if the polarization `θ` lies in `interior (convexHull ℝ (S : Set E))`. -/
theorem isVGITStable_iff_mem_interior_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (θ : E) (S : Finset E) :
    IsVGITStable (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) θ S ↔
      θ ∈ interior (convexHull ℝ (S : Set E)) := by
  classical
  have hshift : IsVGITStable (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) θ S ↔
      IsHilbertMumfordStable (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))
        (S.image fun m ↦ m - θ) := by
    rw [isVGITStable_iff, isHilbertMumfordStable_iff, Finset.image_nonempty]
    refine and_congr_right fun _ ↦ forall_congr' fun l ↦ imp_congr_right fun _ ↦ ?_
    simp only [Finset.mem_image, exists_exists_and_eq_and, LinearMap.applyₗ_apply_apply,
      map_sub, sub_neg]
  rw [hshift, isHilbertMumfordStable_iff_zero_mem_interior_convexHull, Finset.coe_image]
  let e : E ≃ₜ E := Homeomorph.subRight θ
  let φ : E →ᵃ[ℝ] E := AffineMap.id ℝ E - AffineMap.const ℝ E θ
  have hconv : e '' convexHull ℝ (S : Set E) =
      convexHull ℝ ((fun m : E ↦ m - θ) '' (S : Set E)) := by
    change φ '' convexHull ℝ (S : Set E) = convexHull ℝ (φ '' (S : Set E))
    exact AffineMap.image_convexHull φ (S : Set E)
  rw [← hconv, ← e.image_interior]
  constructor
  · rintro ⟨x, hx, hx0⟩
    have hxθ : x = θ := sub_eq_zero.mp hx0
    exact hxθ ▸ hx
  · intro hθ
    exact ⟨θ, hθ, sub_self θ⟩

/-- Concrete three-weight Kirwan wall-and-chamber witness on `ℚ`: for ambient weights `{-1, 0, 1}`,
`θ = 0` lies on a Kirwan wall (with `{0}` strictly semistable and `{-1, 1}` stable), whereas
`θ = 1 / 2` lies in the positive open chamber outside all Kirwan walls (with `{0, 1}` stable and
`{-1, 0}` unstable), and `θ = 2` lies outside `vgitSemistableSet`. -/
private theorem vgit_threeWeight_kirwan_witness :
    let B := LinearMap.mul ℚ ℚ
    let Ω : Finset ℚ := {-1, 0, 1}
    IsKirwanWall B Ω 0 ∧
      IsVGITStable B 0 ({-1, 1} : Finset ℚ) ∧
      ¬ IsKirwanWall B Ω (1 / 2 : ℚ) ∧
      IsVGITStable B (1 / 2 : ℚ) ({0, 1} : Finset ℚ) ∧
      ¬ IsVGITSemistable B (1 / 2 : ℚ) ({-1, 0} : Finset ℚ) ∧
      (2 : ℚ) ∉ vgitSemistableSet B Ω := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{0}, by intro x hx; simp at hx; simp [hx], ?_, ?_⟩
    · rw [isVGITSemistable_iff]
      exact ⟨Finset.singleton_nonempty 0, fun l ↦ ⟨0, Finset.mem_singleton_self 0, by simp⟩⟩
    · rw [isVGITStable_iff]
      rintro ⟨_, h⟩
      obtain ⟨m, hm, hlt⟩ := h 1 one_ne_zero
      rw [Finset.mem_singleton.mp hm] at hlt
      simp at hlt
  · rw [isVGITStable_iff]
    refine ⟨⟨-1, by simp⟩, fun l hl ↦ ?_⟩
    rcases lt_trichotomy l 0 with hlt | rfl | hgt
    · exact ⟨1, by simp, by simp; linarith⟩
    · exact absurd rfl hl
    · exact ⟨-1, by simp, by simp; linarith⟩
  · rintro ⟨S, hSΩ, hss, hns⟩
    apply hns
    rw [isVGITSemistable_iff] at hss
    rw [isVGITStable_iff]
    refine ⟨hss.1, fun l hl ↦ ?_⟩
    rcases lt_trichotomy l 0 with hlt | rfl | hgt
    · obtain ⟨m, hmS, hml⟩ := hss.2 (-1)
      have hmΩ := hSΩ hmS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmΩ
      simp only [LinearMap.mul_apply'] at hml
      have hm1 : m = 1 := by
        rcases hmΩ with rfl | rfl | rfl
        · norm_num at hml
        · norm_num at hml
        · rfl
      subst hm1
      refine ⟨1, hmS, ?_⟩
      change (1 : ℚ) * l < (1 / 2 : ℚ) * l
      nlinarith
    · exact absurd rfl hl
    · obtain ⟨m, hmS, hml⟩ := hss.2 1
      have hmΩ := hSΩ hmS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmΩ
      simp only [LinearMap.mul_apply'] at hml
      have hm_le : m ≤ 0 := by
        rcases hmΩ with rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num at hml
      refine ⟨m, hmS, ?_⟩
      change m * l < (1 / 2 : ℚ) * l
      nlinarith
  · rw [isVGITStable_iff]
    refine ⟨⟨0, by simp⟩, fun l hl ↦ ?_⟩
    rcases lt_trichotomy l 0 with hlt | rfl | hgt
    · exact ⟨1, by simp, by change (1 : ℚ) * l < (1 / 2 : ℚ) * l; nlinarith⟩
    · exact absurd rfl hl
    · exact ⟨0, by simp, by change (0 : ℚ) * l < (1 / 2 : ℚ) * l; nlinarith⟩
  · rw [isVGITSemistable_iff]
    rintro ⟨_, h⟩
    obtain ⟨m, hm, hml⟩ := h (-1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [LinearMap.mul_apply'] at hml
    rcases hm with rfl | rfl <;> norm_num at hml
  · rw [mem_vgitSemistableSet_iff, isVGITSemistable_iff]
    rintro ⟨_, h⟩
    obtain ⟨m, hm, hml⟩ := h (-1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [LinearMap.mul_apply'] at hml
    rcases hm with rfl | rfl | rfl <;> norm_num at hml

end EuclideanVGITConvexHull

end AlgebraicGeometry

end PaperLib
