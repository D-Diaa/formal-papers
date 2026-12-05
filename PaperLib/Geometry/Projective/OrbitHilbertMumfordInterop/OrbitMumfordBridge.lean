module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Scheme
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Closure
public import PaperLib.AlgebraicGeometry.GIT.HilbertMumford
public import PaperLib.AlgebraicGeometry.GIT.ProjectiveSemistable

import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Uniqueness
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.LocallyClosed
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Proper
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.FixedPoint
import TauCeti.AlgebraicGeometry.GroupAction.LocallyClosed
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import TauCeti.CategoryTheory.Monoidal.Cartesian.FixedPoint
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orbit Schemes, Orbit Closures, and the Hilbert–Mumford Numerical Criterion

This module connects the locally closed orbit scheme `orbitScheme` and scheme-theoretic orbit
closure `orbitClosureScheme` with GIT stability criteria (`mumfordMinWeight`, `mumfordMaxWeight`,
`IsPairingSemistable`, `IsPairingStable`, `IsPairingUnstable`, and the projective binary quadric
discriminant locus).

1. **Factorization of `orbitScheme` through `orbitClosureScheme`**: Over an algebraically closed
   field `k`, the locally closed orbit scheme `orbitScheme G x` admits a canonical open immersion
   `orbitToClosure G x : orbitScheme G x ⟶ orbitClosureScheme G x` that is also
   scheme-theoretically dominant, intertwines `toOrbit`, `orbitToBase`, and `orbitTranslation`,
   has complement equal to the preimage of `orbitBoundary G x`, and is an isomorphism (and
   equivalently proper over `Spec k` when `X` is proper) if and only if `orbit G x` is closed.
2. **Sign duality and stability criteria for Mumford weights**: Joint negation duality linking
   `mumfordMinWeight`, `mumfordMaxWeight`, `mumfordMinStateWeight`, and `mumfordStateWeight`,
   opposite-cocharacter identities, sum bounds, and maximal-weight reformulations of pairing
   semistability and stability.
3. **Diagonal multiplicative group action on affine space**: Explicit construction of `gmScheme K`
   acting on `diagTorusAffineScheme K n` with weights `w : Fin (n + 1) → ℤ`, the destabilizing
   weight criterion characterizing when the origin lies in `orbitBoundary`, and an exact
   closedness criterion for the diagonal torus orbit.
4. **Binary quadratic examples**: Connection of the projective discriminant locus on `ℙ²_K` with
   the combinatorial Mumford weights of `X₀² + X₁²`, `X₀ X₁`, and `X₀²` and their affine
   `gmScheme`-orbits.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open TauCeti TauCeti.SchemeAction

namespace AlgebraicGeometry.OrbitMumfordGITInterop

universe u

/-! ### 1. Factorization of `orbitScheme` through `orbitClosureScheme` -/

section OrbitToClosure
private theorem isNoetherian_source {k : Type u} [Field k] (G : Over (Spec (.of k)))
    [LocallyOfFiniteType G.hom] [CompactSpace G.left] : IsNoetherian G.left := by
  have : IsLocallyNoetherian (Spec (.of k)) := inferInstance
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  exact ⟨⟩

private theorem quasiCompact_orbitMap_left {k : Type u} [Field k] (G : Over (Spec (.of k)))
    {X : Over (Spec (.of k))} [MonObj G] [ModObj G X] [LocallyOfFiniteType G.hom]
    [CompactSpace G.left] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    QuasiCompact (orbitMap G x).left := by
  have := isNoetherian_source G; exact quasiCompact_of_noetherianSpace_source (orbitMap G x).left

variable {k : Type u} [Field k] [IsAlgClosed k]
  (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [CompactSpace G.left] [LocallyOfFiniteType X.hom]
    [CompactSpace X.left]
  (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

private theorem existsUnique_orbitToClosure :
    ∃! l : orbitScheme G x ⟶ orbitClosureScheme G x, l ≫ orbitClosureι G x = orbitι G x := by
  have := quasiCompact_orbitMap_left G x
  exact (orbitClosureι G x).existsUnique_lift_of_surjective_of_isSchemeTheoreticallyDominant
    (orbitι G x) (toOrbit G x) (toOrbitClosure G x) (by rw [toOrbitClosure_ι, toOrbit_ι])

/-- The canonical morphism from the locally closed orbit scheme `orbitScheme G x` to the
scheme-theoretic orbit closure `orbitClosureScheme G x` over `Spec k`. -/
def orbitToClosure : orbitScheme G x ⟶ orbitClosureScheme G x :=
  (existsUnique_orbitToClosure G x).exists.choose

/-- Composing `orbitToClosure G x` with `orbitClosureι G x` recovers `orbitι G x`. -/
@[reassoc (attr := simp)]
theorem orbitToClosure_ι : orbitToClosure G x ≫ orbitClosureι G x = orbitι G x :=
  (existsUnique_orbitToClosure G x).exists.choose_spec

/-- Uniqueness of the factorization `orbitToClosure G x` over `orbitClosureι G x`. -/
theorem orbitToClosure_unique {l : orbitScheme G x ⟶ orbitClosureScheme G x}
    (hl : l ≫ orbitClosureι G x = orbitι G x) : l = orbitToClosure G x :=
  (existsUnique_orbitToClosure G x).unique hl (orbitToClosure_ι G x)

/-- The orbit map factorization `toOrbit G x` followed by `orbitToClosure G x` equals
`toOrbitClosure G x`. -/
@[reassoc (attr := simp)]
theorem toOrbit_comp_closureImmersion_eq : toOrbit G x ≫ orbitToClosure G x =
    toOrbitClosure G x := by
  have := quasiCompact_orbitMap_left G x
  apply (cancel_mono (orbitClosureι G x)).mp
  rw [Category.assoc, orbitToClosure_ι, toOrbit_ι, toOrbitClosure_ι]

/-- `orbitToClosure G x` is a morphism over `Spec (.of k)`. -/
@[reassoc (attr := simp)]
theorem orbitToClosure_toBase : orbitToClosure G x ≫ orbitClosureToBase G x = orbitToBase G x := by
  rw [orbitClosureToBase_def, orbitToBase_def, orbitToClosure_ι_assoc]

/-- `orbitToClosure G x` is an open immersion of schemes. -/
instance isOpenImmersion_orbitToClosure : IsOpenImmersion (orbitToClosure G x) := by
  have := quasiCompact_orbitMap_left G x
  let f : G.left ⟶ X.left := (orbitMap G x).left
  let h : IsLocallyClosed (Set.range f) := isLocallyClosed_range_orbitMap G x
  let U : X.left.Opens := f.coborderRangeOfIsLocallyClosed h
  let V : (orbitClosureScheme G x).Opens := orbitClosureι G x ⁻¹ᵁ U
  have hrange_sub : Set.range (toOrbitClosure G x) ⊆ Set.range V.ι := by
    rintro _ ⟨g, rfl⟩; rw [Scheme.Opens.range_ι]
    change (orbitClosureι G x) (toOrbitClosure G x g) ∈ U
    rw [← Scheme.Hom.comp_apply, toOrbitClosure_ι, ← SetLike.mem_coe,
      Scheme.Hom.coe_coborderRangeOfIsLocallyClosed]
    exact subset_coborder ⟨g, rfl⟩
  let p : G.left ⟶ V.toScheme := IsOpenImmersion.lift V.ι (toOrbitClosure G x) hrange_sub
  have hp_ι : p ≫ V.ι = toOrbitClosure G x := IsOpenImmersion.lift_fac _ _ _
  have hp_surj_fn : Function.Surjective p := by
    intro z
    have hz_mem_U : orbitClosureι G x (V.ι z) ∈ coborder (orbit G x) := by
      have hzV_r : V.ι z ∈ V.ι.opensRange := Scheme.Hom.mem_opensRange.mpr ⟨z, rfl⟩
      rw [V.opensRange_ι] at hzV_r; change orbitClosureι G x (V.ι z) ∈ U at hzV_r
      rwa [← SetLike.mem_coe, Scheme.Hom.coe_coborderRangeOfIsLocallyClosed, ← orbit_def] at hzV_r
    have hz_mem_cl : orbitClosureι G x (V.ι z) ∈ closure (orbit G x) := by
      rw [← orbitClosure_def, ← range_orbitClosureι G x]; exact ⟨V.ι z, rfl⟩
    have hz_orb : orbitClosureι G x (V.ι z) ∈ orbit G x := by
      by_contra hnot; exact hz_mem_U ⟨hz_mem_cl, hnot⟩
    obtain ⟨g, hg⟩ := (mem_orbit G x _).mp hz_orb
    refine ⟨g, V.ι.isOpenEmbedding.injective ((orbitClosureι G x).isClosedEmbedding.injective ?_)⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc, hp_ι,
      toOrbitClosure_ι]; exact hg
  have : Surjective p := ⟨hp_surj_fn⟩
  have : IsSchemeTheoreticallyDominant p :=
    IsOpenImmersion.isSchemeTheoreticallyDominant_lift V.ι (toOrbitClosure G x) hrange_sub
  let i : V.toScheme ⟶ X.left := V.ι ≫ orbitClosureι G x
  have : IsImmersion i := inferInstance
  have hfac : p ≫ i = f := by rw [← Category.assoc, hp_ι, toOrbitClosure_ι]
  let e : orbitScheme G x ≅ V.toScheme := f.locallyClosedImageIsoOfFactorization h p i hfac
  have heq : orbitToClosure G x = e.hom ≫ V.ι := by
    refine (orbitToClosure_unique G x ?_).symm; rw [Category.assoc]
    exact (f.locallyClosedImageIsoOfFactorization_hom_ι h p i hfac).trans (orbitι_def G x).symm
  rw [heq]; infer_instance

/-- `orbitToClosure G x` is an immersion of schemes. -/
theorem isImmersion_orbitToClosure : IsImmersion (orbitToClosure G x) := by
  have := isOpenImmersion_orbitToClosure G x; infer_instance

/-- `orbitToClosure G x` is scheme-theoretically dominant. -/
instance isSchemeTheoreticallyDominant_orbitToClosure :
    IsSchemeTheoreticallyDominant (orbitToClosure G x) := by
  have := quasiCompact_orbitMap_left G x
  have : IsSchemeTheoreticallyDominant (toOrbit G x ≫ orbitToClosure G x) := by
    rw [toOrbit_comp_closureImmersion_eq]; infer_instance
  exact IsSchemeTheoreticallyDominant.of_comp (toOrbit G x) (orbitToClosure G x)

/-- The topological range of `orbitToClosure G x` is the preimage of `orbit G x` under
`orbitClosureι G x`. -/
theorem range_orbitToClosure : Set.range (orbitToClosure G x) =
    orbitClosureι G x ⁻¹' orbit G x := by
  have := quasiCompact_orbitMap_left G x; ext z; refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, orbitToClosure_ι, ← range_orbitι G x]
    exact ⟨w, rfl⟩
  · rw [Set.mem_preimage, ← range_orbitι G x] at hz; obtain ⟨w, hw⟩ := hz
    refine ⟨w, (orbitClosureι G x).isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, orbitToClosure_ι]; exact hw

/-- Pushing forward the range of `orbitToClosure G x` along `orbitClosureι G x` yields
`orbit G x`. -/
theorem image_orbitClosureι_range_orbitToClosure :
    orbitClosureι G x '' Set.range (orbitToClosure G x) = orbit G x := by
  rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, orbitToClosure_ι, range_orbitι]

/-- The complement of the range of `orbitToClosure G x` is the preimage of `orbitBoundary G x`
under `orbitClosureι G x`. -/
theorem compl_range_orbitToClosure :
    (Set.range (orbitToClosure G x))ᶜ = orbitClosureι G x ⁻¹' orbitBoundary G x := by
  have := quasiCompact_orbitMap_left G x; ext z
  rw [Set.mem_compl_iff, range_orbitToClosure, Set.mem_preimage, Set.mem_preimage,
    mem_orbitBoundary]
  exact ⟨fun hnot ↦ ⟨by rw [← range_orbitClosureι G x]; exact ⟨z, rfl⟩, hnot⟩, fun h ↦ h.2⟩

/-- `orbitToClosure G x` is surjective if and only if `orbit G x` is closed. -/
theorem surjective_orbitToClosure_iff_isClosed :
    Surjective (orbitToClosure G x) ↔ IsClosed (orbit G x) := by
  have := quasiCompact_orbitMap_left G x
  rw [surjective_iff, ← Set.range_eq_univ, ← Set.compl_empty_iff, compl_range_orbitToClosure,
    Set.preimage_eq_empty_iff, isClosed_orbit_iff_orbitBoundary_eq_empty]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact Set.empty_disjoint _⟩
  rw [Set.eq_empty_iff_forall_notMem]; intro p hp
  exact Set.disjoint_left.mp h hp
    (by rw [range_orbitClosureι G x]; exact orbitBoundary_subset_orbitClosure G x hp)

/-- `orbitToClosure G x` is an isomorphism if and only if `orbit G x` is closed. -/
theorem isIso_orbitToClosure_iff_isClosed : IsIso (orbitToClosure G x) ↔ IsClosed (orbit G x) := by
  have := isOpenImmersion_orbitToClosure G x
  rw [isIso_iff_isOpenImmersion_and_surjective, surjective_orbitToClosure_iff_isClosed]
  exact and_iff_right this

/-- `orbitToClosure G x` is an isomorphism if and only if `orbitBoundary G x = ∅`. -/
theorem isIso_orbitToClosure_iff_orbitBoundary_eq_empty :
    IsIso (orbitToClosure G x) ↔ orbitBoundary G x = ∅ :=
  (isIso_orbitToClosure_iff_isClosed G x).trans (isClosed_orbit_iff_orbitBoundary_eq_empty G x)

/-- When `orbit G x` is closed, `orbitToClosure G x` promotes to a canonical scheme isomorphism
`orbitScheme G x ≅ orbitClosureScheme G x`. -/
def orbitSchemeClosureIso (hc : IsClosed (orbit G x)) : orbitScheme G x ≅ orbitClosureScheme G x :=
  have : IsIso (orbitToClosure G x) := (isIso_orbitToClosure_iff_isClosed G x).mpr hc
  asIso (orbitToClosure G x)

/-- The forward morphism of `orbitSchemeClosureIso G x hc` is `orbitToClosure G x`. -/
@[simp] theorem orbitSchemeClosureIso_hom (hc : IsClosed (orbit G x)) :
    (orbitSchemeClosureIso G x hc).hom = orbitToClosure G x := (rfl)

/-- Composing the inverse of `orbitSchemeClosureIso G x hc` with `orbitι G x` recovers
`orbitClosureι G x`. -/
@[reassoc (attr := simp)] theorem orbitSchemeClosureIso_inv_ι (hc : IsClosed (orbit G x)) :
    (orbitSchemeClosureIso G x hc).inv ≫ orbitι G x = orbitClosureι G x := by
  rw [Iso.inv_comp_eq, orbitSchemeClosureIso_hom, orbitToClosure_ι]

/-- `orbitTranslation` intertwines ambient `translation` across `orbitToClosure ≫ orbitClosureι`. -/
@[reassoc] theorem orbitTranslation_hom_orbitToClosure_ι (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (orbitTranslation G x g).hom ≫ orbitToClosure G x ≫ orbitClosureι G x =
      orbitToClosure G x ≫ orbitClosureι G x ≫ (translation X g).hom.left := by
  rw [orbitToClosure_ι_assoc, orbitToClosure_ι, orbitTranslation_hom_ι]

/-- Every orbit closure contains a rational point whose `orbitToClosure` is an isomorphism. -/
theorem exists_isIso_orbitToClosure_subset_orbitClosure :
    ∃ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      IsIso (orbitToClosure G y) ∧ orbit G y ⊆ orbitClosure G x := by
  obtain ⟨y, hy, hsub⟩ := exists_isClosed_orbit_subset_orbitClosure G x
  exact ⟨y, (isIso_orbitToClosure_iff_isClosed G y).mpr hy, hsub⟩
end OrbitToClosure

section ProperOrbitToClosure
variable {k : Type u} [Field k] [IsAlgClosed k] (G : Over (Spec (.of k)))
  {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X] [LocallyOfFiniteType G.hom]
  [CompactSpace G.left] [IsProper X.hom] [CompactSpace X.left]

/-- In a proper ambient scheme over `Spec k`, `orbitToBase G x` is proper if and only if
`orbitToClosure G x` is an isomorphism. -/
theorem isProper_orbitToBase_iff_isIso_orbitToClosure (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    IsProper (orbitToBase G x) ↔ IsIso (orbitToClosure G x) :=
  (isProper_orbitToBase_iff G x).trans (isIso_orbitToClosure_iff_isClosed G x).symm
end ProperOrbitToClosure

/-! ### 2. Sign Duality and Stability Criteria for Mumford Weights -/

section MumfordSignDuality
section OrderedGroup
variable {M Λ k : Type*} [AddCommGroup k] [LinearOrder k] [IsOrderedAddMonoid k]

/-- Joint negation duality connecting `mumfordMaxWeight`, `mumfordMinWeight`, `mumfordStateWeight`,
and `mumfordMinStateWeight` under negated weight pairings. -/
theorem mumfordMinMaxWeight_negation_duality {F : Type*} [Zero F] (pairing : M → Λ → k)
    (S : Finset M) (hS : S.Nonempty) (x : M →₀ F) (hx : x.support.Nonempty) (l : Λ) :
    mumfordMaxWeight pairing S hS l = -mumfordMinWeight (fun m w ↦ -pairing m w) S hS l ∧
    mumfordMinWeight pairing S hS l = -mumfordMaxWeight (fun m w ↦ -pairing m w) S hS l ∧
    mumfordStateWeight pairing x hx l = -mumfordMinStateWeight (fun m w ↦ -pairing m w) x hx l ∧
    mumfordMinStateWeight pairing x hx l = -mumfordStateWeight (fun m w ↦ -pairing m w) x hx l :=
  ⟨mumfordMaxWeight_eq_neg_mumfordMinWeight pairing S hS l,
    mumfordMinWeight_eq_neg_mumfordMaxWeight pairing S hS l,
    mumfordStateWeight_eq_neg_mumfordMinStateWeight pairing x hx l,
    mumfordMinStateWeight_eq_neg_mumfordStateWeight pairing x hx l⟩

/-- For any nonempty support, `mumfordMinWeight ≤ mumfordMaxWeight`. -/
theorem mumfordMinWeight_le_mumfordMaxWeight {k' : Type*} [LinearOrder k']
    (pairing : M → Λ → k') (S : Finset M) (hS : S.Nonempty) (l : Λ) :
    mumfordMinWeight pairing S hS l ≤ mumfordMaxWeight pairing S hS l :=
  have ⟨_, hm⟩ := hS
  (mumfordMinWeight_le_of_mem pairing hS l hm).trans (le_mumfordMaxWeight_of_mem pairing hS l hm)

/-- For any nonzero state vector, `mumfordMinStateWeight ≤ mumfordStateWeight`. -/
theorem mumfordMinStateWeight_le_mumfordStateWeight {k' F : Type*} [LinearOrder k'] [Zero F]
    (pairing : M → Λ → k') (x : M →₀ F) (hx : x.support.Nonempty) (l : Λ) :
    mumfordMinStateWeight pairing x hx l ≤ mumfordStateWeight pairing x hx l :=
  mumfordMinWeight_le_mumfordMaxWeight pairing x.support hx l

section OppositeCochar
variable [Neg Λ]

/-- Under an odd cocharacter pairing on `S`, `μ(S, -λ) = -λ_max(S, λ)`. -/
theorem mumfordMinWeight_neg_cochar (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) (hodd : ∀ m ∈ S, pairing m (-l) = -pairing m l) :
    mumfordMinWeight pairing S hS (-l) = -mumfordMaxWeight pairing S hS l := by
  rw [mumfordMaxWeight_eq_neg_mumfordMinWeight, neg_neg, mumfordMinWeight_def, mumfordMinWeight_def]
  exact Finset.inf'_congr hS rfl fun m hm ↦ hodd m hm

/-- Under an odd cocharacter pairing on `S`, `λ_max(S, -λ) = -μ(S, λ)`. -/
theorem mumfordMaxWeight_neg_cochar (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) (hodd : ∀ m ∈ S, pairing m (-l) = -pairing m l) :
    mumfordMaxWeight pairing S hS (-l) = -mumfordMinWeight pairing S hS l := by
  rw [mumfordMinWeight_eq_neg_mumfordMaxWeight, neg_neg, mumfordMaxWeight_def, mumfordMaxWeight_def]
  exact Finset.sup'_congr hS rfl fun m hm ↦ hodd m hm

/-- Under an odd cocharacter pairing on the active support of `x`,
`μ(x, -λ) = -λ_max(x, λ)`. -/
theorem mumfordMinStateWeight_neg_cochar {F : Type*} [Zero F] (pairing : M → Λ → k)
    (x : M →₀ F) (hx : x.support.Nonempty) (l : Λ)
    (hodd : ∀ m ∈ x.support, pairing m (-l) = -pairing m l) :
    mumfordMinStateWeight pairing x hx (-l) = -mumfordStateWeight pairing x hx l :=
  mumfordMinWeight_neg_cochar pairing x.support hx l hodd

/-- Under an odd cocharacter pairing on the active support of `x`,
`λ_max(x, -λ) = -μ(x, λ)`. -/
theorem mumfordStateWeight_neg_cochar {F : Type*} [Zero F] (pairing : M → Λ → k)
    (x : M →₀ F) (hx : x.support.Nonempty) (l : Λ)
    (hodd : ∀ m ∈ x.support, pairing m (-l) = -pairing m l) :
    mumfordStateWeight pairing x hx (-l) = -mumfordMinStateWeight pairing x hx l :=
  mumfordMaxWeight_neg_cochar pairing x.support hx l hodd

/-- Under an odd cocharacter pairing on `S`, `μ(S, λ) + μ(S, -λ) ≤ 0`. -/
theorem mumfordMinWeight_add_neg_le_zero (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) (hodd : ∀ m ∈ S, pairing m (-l) = -pairing m l) :
    mumfordMinWeight pairing S hS l + mumfordMinWeight pairing S hS (-l) ≤ 0 := by
  rw [mumfordMinWeight_neg_cochar pairing S hS l hodd, add_neg_le_iff_le_add, zero_add]
  exact mumfordMinWeight_le_mumfordMaxWeight pairing S hS l

/-- Under an odd cocharacter pairing on `S`, `0 ≤ λ_max(S, λ) + λ_max(S, -λ)`. -/
theorem mumfordMaxWeight_add_neg_nonneg (pairing : M → Λ → k) (S : Finset M) (hS : S.Nonempty)
    (l : Λ) (hodd : ∀ m ∈ S, pairing m (-l) = -pairing m l) :
    0 ≤ mumfordMaxWeight pairing S hS l + mumfordMaxWeight pairing S hS (-l) := by
  rw [mumfordMaxWeight_neg_cochar pairing S hS l hodd, le_add_neg_iff_add_le, zero_add]
  exact mumfordMinWeight_le_mumfordMaxWeight pairing S hS l

/-- Pairing semistability of an odd cocharacter pairing is equivalent to universal
nonnegativity of `mumfordMaxWeight`. -/
theorem isPairingSemistable_iff_forall_mumfordMaxWeight_nonneg (pairing : M → Λ → k)
    (S : Finset M) (hS : S.Nonempty)
    (hodd : ∀ m ∈ S, ∀ l : Λ, pairing m (-l) = -pairing m l) :
    IsPairingSemistable pairing S hS ↔ ∀ l : Λ, 0 ≤ mumfordMaxWeight pairing S hS l := by
  rw [isPairingSemistable_iff]; refine ⟨fun h l ↦ ?_, fun h l ↦ ?_⟩
  · have hneg := h (-l)
    rwa [mumfordMinWeight_neg_cochar pairing S hS l fun m hm ↦ hodd m hm l, neg_nonpos] at hneg
  · have hpos := h (-l)
    rwa [mumfordMaxWeight_neg_cochar pairing S hS l fun m hm ↦ hodd m hm l, neg_nonneg] at hpos

/-- Pairing stability of an odd cocharacter pairing on an additive group is equivalent to strict
positivity of `mumfordMaxWeight` on all nonzero cocharacters. -/
theorem isPairingStable_iff_forall_mumfordMaxWeight_pos {Λ' : Type*} [AddGroup Λ']
    (pairing : M → Λ' → k) (S : Finset M) (hS : S.Nonempty)
    (hodd : ∀ m ∈ S, ∀ l : Λ', pairing m (-l) = -pairing m l) :
    IsPairingStable pairing S hS ↔ ∀ l : Λ', l ≠ 0 → 0 < mumfordMaxWeight pairing S hS l := by
  rw [isPairingStable_iff]; refine ⟨fun h l hl ↦ ?_, fun h l hl ↦ ?_⟩
  · have hneg := h (-l) (neg_ne_zero.mpr hl)
    rwa [mumfordMinWeight_neg_cochar pairing S hS l fun m hm ↦ hodd m hm l, neg_lt_zero] at hneg
  · have hpos := h (-l) (neg_ne_zero.mpr hl)
    rwa [mumfordMaxWeight_neg_cochar pairing S hS l fun m hm ↦ hodd m hm l, neg_pos] at hpos
end OppositeCochar
end OrderedGroup

section BilinearOpposite
variable {R M N : Type*} [CommRing R] [LinearOrder R]
  [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

/-- Evaluation of `hilbertMumfordWeight` at `-λ` equals `mumfordMaxWeight` at `λ`. -/
theorem hilbertMumfordWeight_neg_cochar_eq_mumfordMaxWeight (B : M →ₗ[R] N →ₗ[R] R)
    (S : Finset M) (hS : S.Nonempty) (l : N) :
    hilbertMumfordWeight B S hS (-l) = mumfordMaxWeight (fun m w ↦ B m w) S hS l := by
  rw [hilbertMumfordWeight_def, mumfordMaxWeight_def]
  exact Finset.sup'_congr hS rfl fun m _ ↦ by rw [map_neg, neg_neg]
end BilinearOpposite
end MumfordSignDuality

/-! ### 3. Diagonal `𝔾ₘ` Affine Action, Orbit Boundary, and Destabilizing Weight Criterion -/

section DiagTorusAction
open scoped TensorProduct

private abbrev gmRing (K : Type u) [CommRing K] : Type u := MonoidAlgebra K (Multiplicative ℤ)

private abbrev diagAffineRing (K : Type u) [CommRing K] (n : ℕ) : Type u :=
  MvPolynomial (Fin (n + 1)) K

/-- The multiplicative group scheme `𝔾ₘ = Spec K[Multiplicative ℤ]` over `Spec K`. -/
def gmScheme (K : Type u) [CommRing K] : Over (Spec (.of K)) :=
  (Spec (CommRingCat.of.{u} (MonoidAlgebra K (Multiplicative ℤ)))).asOver (Spec (.of K))

/-- `GrpObj` bundle on `gmScheme K` inherited from the Hopf algebra
`MonoidAlgebra K (Multiplicative ℤ)`. -/
@[instance_reducible] def gmGrpObj (K : Type u) [CommRing K] : GrpObj (gmScheme K) :=
  @instGrpObjSpecAsOverSpec (CommRingCat.of.{u} K)
    (CommRingCat.of.{u} (MonoidAlgebra K (Multiplicative ℤ))) _

/-- Group-object structure on `gmScheme K` inherited from `MonoidAlgebra K (Multiplicative ℤ)`. -/
instance instGrpObjGmScheme (K : Type u) [CommRing K] : GrpObj (gmScheme K) := gmGrpObj K

private theorem finiteType_monoidAlgebra_multiplicativeInt (K : Type u) [CommRing K] :
    Algebra.FiniteType K (gmRing K) := by
  let S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1 : ℤ)}
  have hS : Submonoid.closure S = ⊤ := by
    rw [eq_top_iff]; rintro x -; rw [show x = Multiplicative.ofAdd x.toAdd from rfl]
    rcases le_total 0 x.toAdd with hpos | hneg
    · rw [show Multiplicative.ofAdd x.toAdd = (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd.toNat by
        rw [← ofAdd_nsmul, nsmul_eq_mul, _root_.mul_one, Int.toNat_of_nonneg hpos]]
      exact pow_mem (Submonoid.subset_closure (Or.inl rfl)) _
    · rw [show Multiplicative.ofAdd x.toAdd = (Multiplicative.ofAdd (-1 : ℤ)) ^ (-x.toAdd).toNat by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_neg_one, Int.toNat_of_nonneg (neg_nonneg.mpr hneg),
          neg_neg]]
      exact pow_mem (Submonoid.subset_closure (Or.inr rfl)) _
  have : Finite S := Set.Finite.to_subtype ((Set.finite_singleton _).insert _)
  exact Algebra.FiniteType.of_surjective _
    (MonoidAlgebra.mvPolynomial_aeval_of_surjective_of_closure (R := K) hS)

/-- `gmScheme K` is locally of finite type over `Spec (.of K)`. -/
instance instLocallyOfFiniteTypeGmScheme (K : Type u) [CommRing K] :
    LocallyOfFiniteType (gmScheme K).hom := by
  change LocallyOfFiniteType (Spec (CommRingCat.of.{u} (gmRing K)) ↘ Spec (.of K))
  rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
    CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]
  exact finiteType_monoidAlgebra_multiplicativeInt K

/-- The underlying scheme of `gmScheme K` is quasi-compact. -/
instance instCompactSpaceGmScheme (K : Type u) [CommRing K] : CompactSpace (gmScheme K).left :=
  inferInstanceAs (CompactSpace (Spec (CommRingCat.of.{u} (MonoidAlgebra K (Multiplicative ℤ)))))

/-- Affine `(n + 1)`-space `𝔸^{n+1}_K = Spec K[X₀, …, Xₙ]` over `Spec (.of K)`. -/
def diagTorusAffineScheme (K : Type u) [CommRing K] (n : ℕ) : Over (Spec (.of K)) :=
  (Spec (CommRingCat.of.{u} (MvPolynomial (Fin (n + 1)) K))).asOver (Spec (.of K))

private theorem finiteType_mvPolynomial_fin (K : Type u) [CommRing K] (n : ℕ) :
    Algebra.FiniteType K (diagAffineRing K n) := by
  let S : Set (diagAffineRing K n) := Set.range MvPolynomial.X
  have : Finite S := Set.Finite.to_subtype (Set.finite_range _)
  refine Algebra.FiniteType.of_surjective (Subalgebra.val (Algebra.adjoin K S)) fun p ↦ ?_
  suffices p ∈ Algebra.adjoin K S from ⟨⟨p, this⟩, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C a => exact algebraMap_mem _ a | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- `diagTorusAffineScheme K n` is locally of finite type over `Spec (.of K)`. -/
instance instLocallyOfFiniteTypeDiagTorusAffineScheme (K : Type u) [CommRing K] (n : ℕ) :
    LocallyOfFiniteType (diagTorusAffineScheme K n).hom := by
  change LocallyOfFiniteType (Spec (CommRingCat.of.{u} (diagAffineRing K n)) ↘ Spec (.of K))
  rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
    CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]
  exact finiteType_mvPolynomial_fin K n

/-- The underlying scheme of `diagTorusAffineScheme K n` is quasi-compact. -/
instance instCompactSpaceDiagTorusAffineScheme (K : Type u) [CommRing K] (n : ℕ) :
    CompactSpace (diagTorusAffineScheme K n).left :=
  inferInstanceAs (CompactSpace (Spec (CommRingCat.of.{u} (MvPolynomial (Fin (n + 1)) K))))

/-- `diagTorusAffineScheme K n` is separated over `Spec (.of K)`. -/
instance instIsSeparatedDiagTorusAffineScheme (K : Type u) [CommRing K] (n : ℕ) :
    IsSeparated (diagTorusAffineScheme K n).hom := by
  change IsSeparated (Spec (CommRingCat.of.{u} (diagAffineRing K n)) ↘ Spec (.of K))
  rw [specOverSpec_over]; infer_instance

private def gmLeftIso (K : Type u) [Field K] :
    (gmScheme K).left ≅ Spec (CommRingCat.of.{u} (gmRing K)) := Iso.refl _

private def diagLeftIso (K : Type u) [CommRing K] (n : ℕ) :
    (diagTorusAffineScheme K n).left ≅ Spec (CommRingCat.of.{u} (diagAffineRing K n)) := Iso.refl _

private theorem gmLeftIso_hom_spec (K : Type u) [Field K] :
    (gmLeftIso K).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (gmRing K))) =
      (gmScheme K).hom := Category.id_comp _

private theorem diagLeftIso_hom_spec (K : Type u) [CommRing K] (n : ℕ) :
    (diagLeftIso K n).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (diagAffineRing K n))) =
      (diagTorusAffineScheme K n).hom := Category.id_comp _

private theorem one_gmScheme_left (K : Type u) [Field K] :
    η[gmScheme K].left =
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom K (gmRing K)).toRingHom) ≫
        (gmLeftIso K).inv :=
  (one_spec_asOver_spec_left (R := CommRingCat.of.{u} K)
    (A := CommRingCat.of.{u} (gmRing K))).trans (Category.comp_id _).symm

section SpecTensor
variable {K : Type u} [Field K] {X Y : Over (Spec (.of K))} {A B : Type u}
  [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
private def specTensorPullbackIso (eX : X.left ≅ Spec (.of A)) (eY : Y.left ≅ Spec (.of B))
    (hX : eX.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = X.hom)
    (hY : eY.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = Y.hom) :
    (X ⊗ Y).left ≅ Spec (.of (A ⊗[K] B)) where
  hom := Limits.pullback.lift (Limits.pullback.fst X.hom Y.hom ≫ eX.hom)
    (Limits.pullback.snd X.hom Y.hom ≫ eY.hom)
    (by rw [Category.assoc, hX, Category.assoc, hY, Limits.pullback.condition]) ≫
      (pullbackSpecIso K A B).hom
  inv := (pullbackSpecIso K A B).inv ≫ Limits.pullback.lift
    (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K B))) ≫ eX.inv)
    (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K B))) ≫ eY.inv)
    (by rw [Category.assoc, (Iso.inv_comp_eq _).mpr hX.symm,
      Category.assoc, (Iso.inv_comp_eq _).mpr hY.symm, Limits.pullback.condition])
  hom_inv_id := by rw [Category.assoc, Iso.hom_inv_id_assoc]; apply Limits.pullback.hom_ext <;> simp
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (Limits.pullback.lift _ _ _)]
    refine (Iso.inv_comp_eq _).mpr ?_
    rw [Category.comp_id, ← Category.id_comp (pullbackSpecIso K A B).hom]
    congr 1; apply Limits.pullback.hom_ext <;> simp

@[reassoc] private theorem specTensorPullbackIso_inv_fst
    (eX : X.left ≅ Spec (.of A)) (eY : Y.left ≅ Spec (.of B))
    (hX : eX.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = X.hom)
    (hY : eY.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = Y.hom) :
    (specTensorPullbackIso eX eY hX hY).inv ≫ Limits.pullback.fst X.hom Y.hom =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ eX.inv := by
  dsimp [specTensorPullbackIso]; rw [Category.assoc, Limits.pullback.lift_fst,
    pullbackSpecIso_inv_fst_assoc]

@[reassoc] private theorem specTensorPullbackIso_inv_snd
    (eX : X.left ≅ Spec (.of A)) (eY : Y.left ≅ Spec (.of B))
    (hX : eX.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = X.hom)
    (hY : eY.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = Y.hom) :
    (specTensorPullbackIso eX eY hX hY).inv ≫ Limits.pullback.snd X.hom Y.hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        B →ₐ[K] A ⊗[K] B).toRingHom) ≫ eY.inv := by
  dsimp [specTensorPullbackIso]; rw [Category.assoc, Limits.pullback.lift_snd,
    pullbackSpecIso_inv_snd_assoc]

private theorem specTensorPullbackIso_hom_spec
    {eX : X.left ≅ Spec (.of A)} {eY : Y.left ≅ Spec (.of B)}
    (hX : eX.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = X.hom)
    (hY : eY.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = Y.hom) :
    (specTensorPullbackIso eX eY hX hY).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (A ⊗[K] B))) = (X ⊗ Y).hom := by
  apply (cancel_epi (specTensorPullbackIso eX eY hX hY).inv).mp
  rw [Iso.inv_hom_id_assoc, Over.tensorObj_hom, ← Category.assoc, specTensorPullbackIso_inv_fst,
    Category.assoc, ← hX, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem specTensorPullback_lift_eq
    (eX : X.left ≅ Spec (.of A)) (eY : Y.left ≅ Spec (.of B))
    (hX : eX.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = X.hom)
    (hY : eY.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = Y.hom)
    {Z : Scheme.{u}} {D : Type u} [CommRing D] [Algebra K D]
    (f : Z ⟶ (X ⊗ Y).left) (g : Z ⟶ Spec (.of D)) (φ : A ⊗[K] B →ₐ[K] D)
    (hfst : f ≫ Limits.pullback.fst X.hom Y.hom = g ≫
      Spec.map (CommRingCat.ofHom (φ.comp Algebra.TensorProduct.includeLeft).toRingHom) ≫ eX.inv)
    (hsnd : f ≫ Limits.pullback.snd X.hom Y.hom = g ≫
      Spec.map (CommRingCat.ofHom (φ.comp Algebra.TensorProduct.includeRight).toRingHom) ≫ eY.inv) :
    f = g ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      (specTensorPullbackIso eX eY hX hY).inv := by
  apply Limits.pullback.hom_ext
  · rw [hfst, Category.assoc, Category.assoc, specTensorPullbackIso_inv_fst,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; rfl
  · rw [hsnd, Category.assoc, Category.assoc, specTensorPullbackIso_inv_snd,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; rfl
end SpecTensor

private def gmPairPullbackIso (K : Type u) [Field K] :
    (gmScheme K ⊗ gmScheme K).left ≅ Spec (.of (gmRing K ⊗[K] gmRing K)) :=
  specTensorPullbackIso (gmLeftIso K) (gmLeftIso K) (gmLeftIso_hom_spec K) (gmLeftIso_hom_spec K)

private theorem mul_gmScheme_left (K : Type u) [Field K] :
    μ[gmScheme K].left = (gmPairPullbackIso K).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom K (gmRing K)).toRingHom) ≫
        (gmLeftIso K).inv := by
  have hmul : μ[gmScheme K].left = (pullbackSpecIso K (gmRing K) (gmRing K)).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom K (gmRing K)).toRingHom) :=
    mul_spec_asOver_spec_left (R := CommRingCat.of.{u} K) (A := CommRingCat.of.{u} (gmRing K))
  refine hmul.trans ?_; dsimp [gmPairPullbackIso, specTensorPullbackIso, gmLeftIso]
  have hlift : Limits.pullback.lift (Limits.pullback.fst (gmScheme K).hom (gmScheme K).hom ≫ 𝟙 _)
      (Limits.pullback.snd (gmScheme K).hom (gmScheme K).hom ≫ 𝟙 _)
      (by simpa using Limits.pullback.condition) = 𝟙 _ := by apply Limits.pullback.hom_ext <;> simp
  erw [hlift, Category.id_comp, Category.comp_id]; rfl

private def gmDiagPullbackIso (K : Type u) [Field K] (n : ℕ) :
    (gmScheme K ⊗ diagTorusAffineScheme K n).left ≅
      Spec (.of (gmRing K ⊗[K] diagAffineRing K n)) :=
  specTensorPullbackIso (gmLeftIso K) (diagLeftIso K n)
    (gmLeftIso_hom_spec K) (diagLeftIso_hom_spec K n)

private def diagTorusCoact (K : Type u) [CommRing K] {n : ℕ} (w : Fin (n + 1) → ℤ) :
    diagAffineRing K n →ₐ[K] gmRing K ⊗[K] diagAffineRing K n :=
  MvPolynomial.aeval fun i ↦
    (MonoidAlgebra.single (Multiplicative.ofAdd (w i)) (1 : K)) ⊗ₜ[K] MvPolynomial.X i

@[simp] private theorem diagTorusCoact_X (K : Type u) [CommRing K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (i : Fin (n + 1)) : diagTorusCoact K w (MvPolynomial.X i) =
      (MonoidAlgebra.single (Multiplicative.ofAdd (w i)) (1 : K)) ⊗ₜ[K] MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

private def diagTorusSmul (K : Type u) [Field K] {n : ℕ} (w : Fin (n + 1) → ℤ) :
    gmScheme K ⊗ diagTorusAffineScheme K n ⟶ diagTorusAffineScheme K n :=
  Over.homMk ((gmDiagPullbackIso K n).hom ≫
      Spec.map (CommRingCat.ofHom (diagTorusCoact K w).toRingHom) ≫ (diagLeftIso K n).inv) (by
    rw [Category.assoc, Category.assoc, (Iso.inv_comp_eq _).mpr (diagLeftIso_hom_spec K n).symm,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (diagTorusCoact K w).toRingHom.comp (algebraMap K (diagAffineRing K n)) =
        algebraMap K (gmRing K ⊗[K] diagAffineRing K n) by ext r; simp]
    exact specTensorPullbackIso_hom_spec (gmLeftIso_hom_spec K) (diagLeftIso_hom_spec K n))

private theorem diagTorusSmul_left (K : Type u) [Field K] {n : ℕ} (w : Fin (n + 1) → ℤ) :
    (diagTorusSmul K w).left = (gmDiagPullbackIso K n).hom ≫
      Spec.map (CommRingCat.ofHom (diagTorusCoact K w).toRingHom) ≫ (diagLeftIso K n).inv := rfl

private theorem gmDiagPullback_comp_smul {K : Type u} [Field K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    {D : Type u} [CommRing D] [Algebra K D] (φ : gmRing K ⊗[K] diagAffineRing K n →ₐ[K] D) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (gmDiagPullbackIso K n).inv) ≫
        (diagTorusSmul K w).left =
      Spec.map (CommRingCat.ofHom (φ.comp (diagTorusCoact K w)).toRingHom) ≫
        (diagLeftIso K n).inv := by
  rw [diagTorusSmul_left, Category.assoc, Iso.inv_hom_id_assoc,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; rfl

@[reassoc] private theorem over_leftUnitor_inv_fst {S : Scheme.{u}} (Y : Over S) :
    (λ_ Y).inv.left ≫ Limits.pullback.fst (𝟙_ (Over S)).hom Y.hom = Y.hom :=
  Over.leftUnitor_inv_left_fst Y

private theorem over_leftUnitor_inv_snd {S : Scheme.{u}} (Y : Over S) :
    (λ_ Y).inv.left ≫ Limits.pullback.snd (𝟙_ (Over S)).hom Y.hom = 𝟙 Y.left :=
  Over.leftUnitor_inv_left_snd Y

private theorem over_assoc_fst {S : Scheme.{u}} (R T U : Over S) :
    (α_ R T U).hom.left ≫ Limits.pullback.fst R.hom (T ⊗ U).hom =
      Limits.pullback.fst (R ⊗ T).hom U.hom ≫ Limits.pullback.fst R.hom T.hom :=
  Over.associator_hom_left_fst R T U

private theorem over_assoc_snd_fst {S : Scheme.{u}} (R T U : Over S) :
    (α_ R T U).hom.left ≫ Limits.pullback.snd R.hom (T ⊗ U).hom ≫ Limits.pullback.fst T.hom U.hom =
      Limits.pullback.fst (R ⊗ T).hom U.hom ≫ Limits.pullback.snd R.hom T.hom :=
  Over.associator_hom_left_snd_fst R T U

private theorem over_assoc_snd_snd {S : Scheme.{u}} (R T U : Over S) :
    (α_ R T U).hom.left ≫ Limits.pullback.snd R.hom (T ⊗ U).hom ≫ Limits.pullback.snd T.hom U.hom =
      Limits.pullback.snd (R ⊗ T).hom U.hom :=
  Over.associator_hom_left_snd_snd R T U

private theorem diagTorusSmul_one_smul (K : Type u) [Field K] {n : ℕ} (w : Fin (n + 1) → ℤ) :
    η[gmScheme K] ▷ diagTorusAffineScheme K n ≫ diagTorusSmul K w =
      (λ_ (diagTorusAffineScheme K n)).hom := by
  apply (cancel_epi (λ_ (diagTorusAffineScheme K n)).inv).mp
  rw [Iso.inv_hom_id, ← Category.assoc]; apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, Over.id_left]
  let εA : gmRing K ⊗[K] diagAffineRing K n →ₐ[K] diagAffineRing K n :=
    Algebra.TensorProduct.lift ((Algebra.ofId K _).comp (Bialgebra.counitAlgHom K _))
      (AlgHom.id K _) (fun _ _ ↦ Commute.all _ _)
  have hlift : ((λ_ (diagTorusAffineScheme K n)).inv ≫
        η[gmScheme K] ▷ diagTorusAffineScheme K n).left =
      (diagLeftIso K n).hom ≫ Spec.map (CommRingCat.ofHom εA.toRingHom) ≫
        (gmDiagPullbackIso K n).inv := by
    refine specTensorPullback_lift_eq (gmLeftIso K) (diagLeftIso K n)
      (gmLeftIso_hom_spec K) (diagLeftIso_hom_spec K n) _ (diagLeftIso K n).hom εA ?_ ?_
    · rw [Over.comp_left, Category.assoc, Over.whiskerRight_left_fst,
        over_leftUnitor_inv_fst_assoc, one_gmScheme_left, ← diagLeftIso_hom_spec K n,
        Category.assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      congr 4; exact RingHom.ext fun x ↦ by simp [εA]
    · rw [Over.comp_left, Category.assoc, Over.whiskerRight_left_snd, over_leftUnitor_inv_snd]
      have hid : (εA.comp Algebra.TensorProduct.includeRight).toRingHom =
          RingHom.id (diagAffineRing K n) := RingHom.ext fun x ↦ by simp [εA]
      rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Iso.hom_inv_id]
  rw [← Over.comp_left, hlift, Category.assoc, gmDiagPullback_comp_smul]
  have hid : (εA.comp (diagTorusCoact K w)).toRingHom = RingHom.id (diagAffineRing K n) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [εA]
    · intro i; dsimp only [εA]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, diagTorusCoact_X,
        Algebra.TensorProduct.lift_tmul, Bialgebra.counitAlgHom_apply, MonoidAlgebra.counit_single,
        Bialgebra.counit_one, AlgHom.id_apply, map_one, _root_.one_mul, RingHom.id_apply]
  rw [hid, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Iso.hom_inv_id]

private theorem diagTorusSmul_mul_smul (K : Type u) [Field K] {n : ℕ} (w : Fin (n + 1) → ℤ) :
    μ[gmScheme K] ▷ diagTorusAffineScheme K n ≫ diagTorusSmul K w =
      (α_ (gmScheme K) (gmScheme K) (diagTorusAffineScheme K n)).hom ≫
        (gmScheme K ◁ diagTorusSmul K w) ≫ diagTorusSmul K w := by
  apply Over.OverMorphism.ext
  let H := gmRing K; let A := diagAffineRing K n; let G := gmScheme K
  let X := diagTorusAffineScheme K n; let P := (H ⊗[K] H) ⊗[K] A
  let ι₁ : H →ₐ[K] P :=
    (Algebra.TensorProduct.includeLeft : H ⊗[K] H →ₐ[K] P).comp Algebra.TensorProduct.includeLeft
  let ι₂ : H →ₐ[K] P :=
    (Algebra.TensorProduct.includeLeft : H ⊗[K] H →ₐ[K] P).comp Algebra.TensorProduct.includeRight
  let ι₃ : A →ₐ[K] P := Algebra.TensorProduct.includeRight
  let e12 := gmPairPullbackIso K
  have he12_hom : e12.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (H ⊗[K] H))) = (G ⊗ G).hom :=
    specTensorPullbackIso_hom_spec (gmLeftIso_hom_spec K) (gmLeftIso_hom_spec K)
  let e3 := specTensorPullbackIso e12 (diagLeftIso K n) he12_hom (diagLeftIso_hom_spec K n)
  have he3_1 : e3.inv ≫ Limits.pullback.fst (G ⊗ G).hom X.hom ≫ Limits.pullback.fst G.hom G.hom =
      Spec.map (CommRingCat.ofHom ι₁.toRingHom) ≫ (gmLeftIso K).inv := by
    rw [← Category.assoc, specTensorPullbackIso_inv_fst, Category.assoc]
    dsimp only [e12, gmPairPullbackIso]
    rw [specTensorPullbackIso_inv_fst, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; rfl
  have he3_2 : e3.inv ≫ Limits.pullback.fst (G ⊗ G).hom X.hom ≫ Limits.pullback.snd G.hom G.hom =
      Spec.map (CommRingCat.ofHom ι₂.toRingHom) ≫ (gmLeftIso K).inv := by
    rw [← Category.assoc, specTensorPullbackIso_inv_fst, Category.assoc]
    dsimp only [e12, gmPairPullbackIso]
    rw [specTensorPullbackIso_inv_snd, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]; rfl
  have he3_3 : e3.inv ≫ Limits.pullback.snd (G ⊗ G).hom X.hom =
      Spec.map (CommRingCat.ofHom ι₃.toRingHom) ≫ (diagLeftIso K n).inv :=
    specTensorPullbackIso_inv_snd e12 (diagLeftIso K n) he12_hom (diagLeftIso_hom_spec K n)
  rw [← cancel_epi e3.inv]; simp only [Over.comp_left]
  let mapComul' : H ⊗[K] A →ₐ[K] P := Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : H ⊗[K] H →ₐ[K] P).comp (Bialgebra.comulAlgHom K H))
    ι₃ (fun _ _ ↦ Commute.all _ _)
  have hlhs_lift : e3.inv ≫ (μ[G] ▷ X).left =
      Spec.map (CommRingCat.ofHom mapComul'.toRingHom) ≫ (gmDiagPullbackIso K n).inv := by
    refine specTensorPullback_lift_eq (gmLeftIso K) (diagLeftIso K n)
      (gmLeftIso_hom_spec K) (diagLeftIso_hom_spec K n) _ (𝟙 _) mapComul' ?_ ?_
    · rw [Category.assoc, Over.whiskerRight_left_fst, Category.id_comp, mul_gmScheme_left,
        ← Category.assoc _ _ (Spec.map _ ≫ _), ← Category.assoc e3.inv,
        specTensorPullbackIso_inv_fst_assoc, Iso.inv_hom_id, Category.comp_id,
        ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      congr 3; exact RingHom.ext fun x ↦ by simp [mapComul']; rfl
    · rw [Category.assoc, Over.whiskerRight_left_snd, he3_3, Category.id_comp]
      congr 3; exact RingHom.ext fun x ↦ by simp [mapComul', ι₃]
  let φ23 : H ⊗[K] A →ₐ[K] P := Algebra.TensorProduct.lift ι₂ ι₃ (fun _ _ ↦ Commute.all _ _)
  have hrhs_mid : e3.inv ≫ (α_ G G X).hom.left ≫ Limits.pullback.snd G.hom (G ⊗ X).hom =
      Spec.map (CommRingCat.ofHom φ23.toRingHom) ≫ (gmDiagPullbackIso K n).inv := by
    refine specTensorPullback_lift_eq (gmLeftIso K) (diagLeftIso K n)
      (gmLeftIso_hom_spec K) (diagLeftIso_hom_spec K n) _ (𝟙 _) φ23 ?_ ?_
    · rw [Category.assoc, Category.assoc, over_assoc_snd_fst, he3_2, Category.id_comp]
      congr 3; exact RingHom.ext fun x ↦ by simp [φ23, ι₂]
    · rw [Category.assoc, Category.assoc, over_assoc_snd_snd, he3_3, Category.id_comp]
      congr 3; exact RingHom.ext fun x ↦ by simp [φ23, ι₃]
  let φ123 : H ⊗[K] A →ₐ[K] P :=
    Algebra.TensorProduct.lift ι₁ (φ23.comp (diagTorusCoact K w)) (fun _ _ ↦ Commute.all _ _)
  have hrhs_lift : e3.inv ≫ (α_ G G X).hom.left ≫ (G ◁ diagTorusSmul K w).left =
      Spec.map (CommRingCat.ofHom φ123.toRingHom) ≫ (gmDiagPullbackIso K n).inv := by
    refine specTensorPullback_lift_eq (gmLeftIso K) (diagLeftIso K n)
      (gmLeftIso_hom_spec K) (diagLeftIso_hom_spec K n) _ (𝟙 _) φ123 ?_ ?_
    · rw [Category.assoc, Category.assoc, Over.whiskerLeft_left_fst, over_assoc_fst, he3_1,
        Category.id_comp]
      congr 3; exact RingHom.ext fun x ↦ by simp [φ123, ι₁]
    · rw [Category.assoc, Category.assoc, Over.whiskerLeft_left_snd, Category.id_comp,
        ← Category.assoc _ (Limits.pullback.snd _ _), ← Category.assoc e3.inv, hrhs_mid,
        gmDiagPullback_comp_smul]
      congr 3; exact RingHom.ext fun x ↦ by simp [φ123]
  have hL : e3.inv ≫ (μ[G] ▷ X).left ≫ (diagTorusSmul K w).left =
      Spec.map (CommRingCat.ofHom (mapComul'.comp (diagTorusCoact K w)).toRingHom) ≫
        (diagLeftIso K n).inv := by rw [← Category.assoc, hlhs_lift, gmDiagPullback_comp_smul]
  have hR : e3.inv ≫ (α_ G G X).hom.left ≫ (G ◁ diagTorusSmul K w).left ≫
      (diagTorusSmul K w).left =
      Spec.map (CommRingCat.ofHom (φ123.comp (diagTorusCoact K w)).toRingHom) ≫
        (diagLeftIso K n).inv := by
    rw [← Category.assoc (α_ G G X).hom.left, ← Category.assoc e3.inv, hrhs_lift,
      gmDiagPullback_comp_smul]
  refine hL.trans (Eq.trans ?_ hR.symm)
  congr 3; apply congrArg AlgHom.toRingHom; apply MvPolynomial.algHom_ext; intro i
  have hgl := (MonoidAlgebra.isGroupLikeElem_single_one (R := K) (A := K)
    (Multiplicative.ofAdd (w i))).comul_eq_tmul_self
  change mapComul' (diagTorusCoact K w (MvPolynomial.X i)) =
    φ123 (diagTorusCoact K w (MvPolynomial.X i))
  rw [diagTorusCoact_X]; dsimp only [mapComul', φ123, φ23, ι₁, ι₂, ι₃]
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
    AlgHom.comp_apply, AlgHom.comp_apply, diagTorusCoact_X, Algebra.TensorProduct.lift_tmul,
    Bialgebra.comulAlgHom_apply]
  erw [hgl]
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply]
  rw [← _root_.mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    _root_.mul_one, _root_.one_mul, _root_.mul_one]

/-- Diagonal `ModObj` action of `gmScheme K` on `diagTorusAffineScheme K n` with integer weights
`w : Fin (n + 1) → ℤ`, corresponding to the coaction `Xᵢ ↦ t^{wᵢ} ⊗ Xᵢ`. -/
@[instance_reducible] def diagTorusModObj (K : Type u) [Field K] {n : ℕ} (w : Fin (n + 1) → ℤ) :
    ModObj (gmScheme K) (diagTorusAffineScheme K n) where
  smul := diagTorusSmul K w; one_smul := diagTorusSmul_one_smul K w
  mul_smul := diagTorusSmul_mul_smul K w

/-- The canonical closed point of `Spec (.of K)` typed as `(𝟙_ (Over (Spec (.of K)))).left`. -/
def specBasePoint (K : Type u) [Field K] : (𝟙_ (Over (Spec (.of K)))).left :=
  IsLocalRing.closedPoint K

/-- Identification of `specBasePoint K` with `IsLocalRing.closedPoint K`. -/
theorem specBasePoint_eq_closedPoint (K : Type u) [Field K] :
    (specBasePoint K : PrimeSpectrum K) = IsLocalRing.closedPoint K := (rfl)

/-- The `K`-rational point section `Spec K ⟶ diagTorusAffineScheme K n` evaluating `Xᵢ ↦ vᵢ`. -/
def affineRaySection (K : Type u) [CommRing K] {n : ℕ} (v : Fin (n + 1) → K) :
    𝟙_ (Over (Spec (.of K))) ⟶ diagTorusAffineScheme K n :=
  Over.homMk (Spec.map (CommRingCat.ofHom (MvPolynomial.eval v))) (by
    change Spec.map (CommRingCat.ofHom (MvPolynomial.eval v)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (diagAffineRing K n))) = 𝟙 (Spec (.of K))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (MvPolynomial.eval v).comp (algebraMap K (diagAffineRing K n)) = RingHom.id K by
        ext r; simp, CommRingCat.ofHom_id, Spec.map_id])

private theorem affineRaySection_left (K : Type u) [CommRing K] {n : ℕ} (v : Fin (n + 1) → K) :
    (affineRaySection K v).left =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval v)) ≫ (diagLeftIso K n).inv :=
  (Category.comp_id _).symm

/-- The origin `K`-rational point section `Spec K ⟶ diagTorusAffineScheme K n` evaluating
`Xᵢ ↦ 0`. -/
def affineZeroSection (K : Type u) [CommRing K] (n : ℕ) :
    𝟙_ (Over (Spec (.of K))) ⟶ diagTorusAffineScheme K n :=
  affineRaySection K (0 : Fin (n + 1) → K)

private theorem isClosedImmersion_affineRaySection (K : Type u) [CommRing K] {n : ℕ}
    (v : Fin (n + 1) → K) : IsClosedImmersion (affineRaySection K v).left :=
  IsClosedImmersion.spec_of_surjective _ fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩

/-- The Hilbert–Mumford weight pairing `⟨i, r⟩_w = wᵢ · r` attached to diagonal `𝔾ₘ`-weights
`w : Fin (n + 1) → ℤ`. -/
def diagTorusAffinePairing {n : ℕ} (w : Fin (n + 1) → ℤ) (i : Fin (n + 1)) (r : ℤ) : ℤ := w i * r

/-- Definitional unfolding of `diagTorusAffinePairing`. -/
theorem diagTorusAffinePairing_def {n : ℕ} (w : Fin (n + 1) → ℤ) (i : Fin (n + 1)) (r : ℤ) :
    diagTorusAffinePairing w i r = w i * r := (rfl)

/-- Evaluation formula for `diagTorusAffinePairing`. -/
@[simp, grind =] theorem diagTorusAffinePairing_apply {n : ℕ} (w : Fin (n + 1) → ℤ)
    (i : Fin (n + 1)) (r : ℤ) : diagTorusAffinePairing w i r = w i * r := (rfl)

/-- The active coordinate support `{i : Fin (n + 1) | vᵢ ≠ 0}` of a point
`v : Fin (n + 1) → K`. -/
def diagTorusAffineSupport {n : ℕ} {K : Type*} [Zero K] (v : Fin (n + 1) → K) :
    Finset (Fin (n + 1)) := by classical exact Finset.univ.filter fun i ↦ v i ≠ 0

/-- Membership characterization for `diagTorusAffineSupport`. -/
@[simp, grind =] theorem mem_diagTorusAffineSupport_iff {n : ℕ} {K : Type*} [Zero K]
    (v : Fin (n + 1) → K) (i : Fin (n + 1)) : i ∈ diagTorusAffineSupport v ↔ v i ≠ 0 := by
  classical simp [diagTorusAffineSupport]

/-- Any nonzero vector `v : Fin (n + 1) → K` has nonempty `diagTorusAffineSupport v`. -/
theorem diagTorusAffineSupport_nonempty {n : ℕ} {K : Type*} [Zero K] (v : Fin (n + 1) → K)
    (hv : ∃ i, v i ≠ 0) : (diagTorusAffineSupport v).Nonempty :=
  let ⟨i, hi⟩ := hv; ⟨i, (mem_diagTorusAffineSupport_iff v i).mpr hi⟩

private def diagTorusOrbitAlgHom (K : Type u) [CommRing K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (v : Fin (n + 1) → K) : diagAffineRing K n →ₐ[K] gmRing K :=
  MvPolynomial.aeval fun i ↦ MonoidAlgebra.single (Multiplicative.ofAdd (w i)) (v i)

@[simp] private theorem diagTorusOrbitAlgHom_X (K : Type u) [CommRing K] {n : ℕ}
    (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K) (i : Fin (n + 1)) :
    diagTorusOrbitAlgHom K w v (MvPolynomial.X i) =
      MonoidAlgebra.single (Multiplicative.ofAdd (w i)) (v i) := MvPolynomial.aeval_X _ i

private theorem monoidAlgebra_single_pow {K : Type u} [CommRing K] (m : ℤ) (a : K) (k : ℕ) :
    (MonoidAlgebra.single (Multiplicative.ofAdd m) a) ^ k =
      MonoidAlgebra.single (Multiplicative.ofAdd ((k : ℤ) * m)) (a ^ k) := by
  induction k with
  | zero => simp [MonoidAlgebra.one_def]
  | succ j hj =>
    rw [pow_succ, hj, MonoidAlgebra.single_mul_single, ← ofAdd_add, ← pow_succ]
    congr 2; push_cast; ring

private theorem orbitMap_diagTorus_left (K : Type u) [Field K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (v : Fin (n + 1) → K) :
    (@TauCeti.orbitMap _ _ _ (gmScheme K) _ _ (diagTorusModObj K w) (affineRaySection K v)).left =
      Spec.map (CommRingCat.ofHom (diagTorusOrbitAlgHom K w v).toRingHom) := by
  let _ := diagTorusModObj K w; let H := gmRing K; let A := diagAffineRing K n; let G := gmScheme K
  let ψ : A →ₐ[K] H := (Algebra.ofId K H).comp (MvPolynomial.aeval v)
  let χ : H ⊗[K] A →ₐ[K] H :=
    Algebra.TensorProduct.lift (AlgHom.id K H) ψ (fun _ _ ↦ Commute.all _ _)
  have hlift : (lift (𝟙 G) (toUnit G ≫ affineRaySection K v)).left = (gmLeftIso K).hom ≫
      Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ (gmDiagPullbackIso K n).inv := by
    refine specTensorPullback_lift_eq (gmLeftIso K) (diagLeftIso K n)
      (gmLeftIso_hom_spec K) (diagLeftIso_hom_spec K n) _ (gmLeftIso K).hom χ ?_ ?_
    · rw [Over.lift_left, Limits.pullback.lift_fst, Over.id_left,
        show (χ.comp Algebra.TensorProduct.includeLeft).toRingHom = RingHom.id H from
          RingHom.ext fun x ↦ by simp [χ],
        CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Iso.hom_inv_id]
    · rw [Over.lift_left, Limits.pullback.lift_snd, Over.comp_left, Over.toUnit_left,
        ← gmLeftIso_hom_spec K, Category.assoc, affineRaySection_left, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp]
      congr 4; apply MvPolynomial.ringHom_ext
      · intro a; simp only [RingHom.comp_apply, MvPolynomial.eval_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply]
        dsimp only [χ, ψ]; rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          MvPolynomial.aeval_C, Algebra.ofId_apply, _root_.one_mul]; rfl
      · intro a; simp only [RingHom.comp_apply, MvPolynomial.eval_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply]
        dsimp only [χ, ψ]; rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          MvPolynomial.aeval_X, Algebra.ofId_apply, _root_.one_mul]
  rw [← Category.id_comp (TauCeti.orbitMap G (affineRaySection K v)), TauCeti.comp_orbitMap,
    CategoryTheory.Hom.smul_def]
  change (lift (𝟙 G) (toUnit G ≫ affineRaySection K v) ≫ diagTorusSmul K w).left = _
  rw [Over.comp_left, hlift, Category.assoc, gmDiagPullback_comp_smul,
    show (χ.comp (diagTorusCoact K w)).toRingHom = (diagTorusOrbitAlgHom K w v).toRingHom from
      congrArg AlgHom.toRingHom (by
        apply MvPolynomial.algHom_ext; intro i
        rw [AlgHom.comp_apply, diagTorusCoact_X, diagTorusOrbitAlgHom_X]; dsimp only [χ, ψ]
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply,
          MvPolynomial.aeval_X, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
          MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, _root_.mul_one,
          MonoidAlgebra.single_mul_single, _root_.mul_one, _root_.one_mul] :
        χ.comp (diagTorusCoact K w) = diagTorusOrbitAlgHom K w v)]; rfl

private theorem smul_affineRaySection (K : Type u) [Field K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (v : Fin (n + 1) → K) (g : 𝟙_ (Over (Spec (.of K))) ⟶ gmScheme K) :
    let _ := diagTorusModObj K w
    ∃ u : Kˣ, g • affineRaySection K v = affineRaySection K (fun i ↦ (u : K) ^ w i * v i) := by
  let _ := diagTorusModObj K w; let H := gmRing K; let A := diagAffineRing K n
  let φ : H →ₐ[K] K := Spec.homEquivAlgHom ⟨g.left ≫ (gmLeftIso K).hom, by
    have hw := g.w; rw [Spec.algebraMap, Spec.algebraMap, Algebra.algebraMap_self,
      CommRingCat.ofHom_id, Spec.map_id, Category.assoc, gmLeftIso_hom_spec]; exact hw⟩
  have hg_left : g.left = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (gmLeftIso K).inv :=
    (Iso.eq_comp_inv _).mpr ((Spec.homEquivAlgHom_symm_apply_val φ).symm.trans
      (congrArg Subtype.val (Equiv.symm_apply_apply Spec.homEquivAlgHom _))).symm
  let t1 : K := φ (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1)
  let tm1 : K := φ (MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1)
  have hmul : t1 * tm1 = 1 := by
    dsimp [t1, tm1]; rw [← map_mul, MonoidAlgebra.single_mul_single, _root_.mul_one, mul_inv_cancel,
      ← MonoidAlgebra.one_def, map_one]
  let u : Kˣ := ⟨t1, tm1, hmul, (mul_comm _ _).trans hmul⟩
  have htm1 : tm1 = (u : K)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  have hu_pow (m : ℤ) : φ (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) = (u : K) ^ m := by
    rcases le_total 0 m with hm | hm
    · have hp := monoidAlgebra_single_pow (K := K) 1 1 m.toNat
      rw [one_pow, _root_.mul_one, Int.toNat_of_nonneg hm] at hp
      rw [← hp, map_pow, show φ _ = (u : K) from rfl, ← zpow_natCast, Int.toNat_of_nonneg hm]
    · have hp := monoidAlgebra_single_pow (K := K) (-1) 1 (-m).toNat
      rw [one_pow, mul_neg_one, Int.toNat_of_nonneg (neg_nonneg.mpr hm), neg_neg] at hp
      rw [← hp, map_pow, show φ _ = tm1 from rfl, htm1, inv_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr hm), zpow_neg, inv_inv]
  refine ⟨u, Over.OverMorphism.ext ?_⟩
  let χ : H ⊗[K] A →ₐ[K] K :=
    Algebra.TensorProduct.lift φ (MvPolynomial.aeval v) (fun _ _ ↦ Commute.all _ _)
  have hlift : (lift g (affineRaySection K v)).left =
      Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ (gmDiagPullbackIso K n).inv := by
    refine specTensorPullback_lift_eq (gmLeftIso K) (diagLeftIso K n)
      (gmLeftIso_hom_spec K) (diagLeftIso_hom_spec K n) _ (𝟙 _) χ ?_ ?_
    · rw [Over.lift_left, Limits.pullback.lift_fst, hg_left, Category.id_comp]
      congr 3; exact RingHom.ext fun x ↦ by simp [χ]
    · rw [Over.lift_left, Limits.pullback.lift_snd, affineRaySection_left, Category.id_comp]
      congr 3; apply MvPolynomial.ringHom_ext <;> simp [χ]
  change (lift g (affineRaySection K v) ≫ diagTorusSmul K w).left =
    (affineRaySection K fun i ↦ (u : K) ^ w i * v i).left
  rw [Over.comp_left, hlift, gmDiagPullback_comp_smul, affineRaySection_left]
  congr 3; apply MvPolynomial.ringHom_ext
  · intro r; simp [χ]
  · intro i; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, diagTorusCoact_X,
      MvPolynomial.eval_X]; dsimp only [χ]; rw [Algebra.TensorProduct.lift_tmul, hu_pow,
      MvPolynomial.aeval_X]

private theorem coeff_one_diagTorusOrbitAlgHom_eq_eval {K : Type u} [CommRing K] {n : ℕ}
    (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K) {r : ℤ} (hr : r ≠ 0)
    (hsign : ∀ i ∈ diagTorusAffineSupport v, 0 ≤ w i * r) (f : diagAffineRing K n) :
    (diagTorusOrbitAlgHom K w v f).coeff (1 : Multiplicative ℤ) =
      MvPolynomial.eval (fun i ↦ if w i = 0 then v i else 0) f := by
  classical
  let v' : Fin (n + 1) → K := fun i ↦ if w i = 0 then v i else 0
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [diagTorusOrbitAlgHom, MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
    have hprod : (m.prod fun i e ↦ (MonoidAlgebra.single (Multiplicative.ofAdd (w i)) (v i)) ^ e) =
        MonoidAlgebra.single (Multiplicative.ofAdd (m.sum fun i e ↦ (e : ℤ) * w i))
          (m.prod fun i e ↦ v i ^ e) := by
      induction m using Finsupp.induction with
      | zero => simp [MonoidAlgebra.one_def]
      | single_add i e m' hi _ ih =>
        rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
          Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
          Finsupp.sum_add_index' (by simp) (by intro _ _ _; push_cast; ring),
          Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
          Finsupp.sum_single_index (by simp), ih, monoidAlgebra_single_pow,
          MonoidAlgebra.single_mul_single, ← ofAdd_add]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, _root_.one_mul, hprod,
      MonoidAlgebra.smul_single, smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hmv : ∃ i ∈ m.support, v i = 0
    · obtain ⟨i, him, hvi⟩ := hmv
      have hm1 : (m.prod fun j e ↦ v j ^ e) = 0 := Finset.prod_eq_zero him
        (by dsimp only; rw [hvi, zero_pow (Finsupp.mem_support_iff.mp him)])
      have hm2 : (m.prod fun j e ↦ (if w j = 0 then v j else 0) ^ e) = 0 := Finset.prod_eq_zero
        him (by dsimp only; simp [hvi, zero_pow (Finsupp.mem_support_iff.mp him)])
      rw [hm1, hm2, mul_zero, ite_self]
    · push Not at hmv; by_cases hmw : ∀ i ∈ m.support, w i = 0
      · have hsum0 : (m.sum fun i e ↦ (e : ℤ) * w i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by dsimp only; rw [hmw i hi, mul_zero]
        have hv' : (m.prod fun i e ↦ v' i ^ e) = m.prod fun i e ↦ v i ^ e :=
          Finset.prod_congr rfl fun i hi ↦ by simp [v', hmw i hi]
        rw [hsum0, ofAdd_zero, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hv']
      · push Not at hmw; obtain ⟨i₀, hi₀, hwi₀⟩ := hmw
        have hmem_supp : ∀ i ∈ m.support, i ∈ diagTorusAffineSupport v := fun i hi ↦
          (mem_diagTorusAffineSupport_iff v i).mpr (hmv i hi)
        have hsum_pos : 0 < (m.sum fun i e ↦ (e : ℤ) * w i) * r := by
          rw [Finsupp.sum, Finset.sum_mul]
          refine Finset.sum_pos' (fun i hi ↦ by
            rw [_root_.mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) (hsign i (hmem_supp i hi)))
            ⟨i₀, hi₀, by
              rw [_root_.mul_assoc]; exact mul_pos
                (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)))
                (lt_of_le_of_ne (hsign i₀ (hmem_supp i₀ hi₀)) (mul_ne_zero hwi₀ hr).symm)⟩
        have hsum_ne : (m.sum fun i e ↦ (e : ℤ) * w i) ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul] at hsum_pos; exact lt_irrefl 0 hsum_pos
        have hm2 : (m.prod fun i e ↦ (if w i = 0 then v i else 0) ^ e) = 0 := Finset.prod_eq_zero
          hi₀ (by dsimp only; simp [hwi₀, zero_pow (Finsupp.mem_support_iff.mp hi₀)])
        rw [hm2, mul_zero, ite_eq_right_iff]; intro h
        exact (hsum_ne (congrArg Multiplicative.toAdd h)).elim
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]

private theorem eval_eq_zero_of_mem_comap_closedPoint {K : Type u} [Field K] {n : ℕ}
    {v : Fin (n + 1) → K} {f : diagAffineRing K n}
    (hf : f ∈ (PrimeSpectrum.comap (MvPolynomial.eval v) (IsLocalRing.closedPoint K)).asIdeal) :
    MvPolynomial.eval v f = 0 := by
  change f ∈ Ideal.comap (MvPolynomial.eval v) (IsLocalRing.maximalIdeal K) at hf
  rwa [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hf

private theorem raySection_mem_orbitClosure_of_sign {K : Type u} [Field K]
    {n : ℕ} (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K) {r : ℤ} (hr : r ≠ 0)
    (hsign : ∀ i ∈ diagTorusAffineSupport v, 0 ≤ w i * r) :
    (affineRaySection K (fun i ↦ if w i = 0 then v i else 0)).left (specBasePoint K) ∈
      @TauCeti.SchemeAction.orbitClosure _ (gmScheme K) (diagTorusAffineScheme K n) _
        (diagTorusModObj K w) (affineRaySection K v) := by
  let _ := diagTorusModObj K w; let v' : Fin (n + 1) → K := fun i ↦ if w i = 0 then v i else 0
  rw [orbitClosure_def, orbit_def, orbitMap_diagTorus_left]
  change PrimeSpectrum.comap (MvPolynomial.eval v') (IsLocalRing.closedPoint K) ∈
    closure (Set.range (PrimeSpectrum.comap (diagTorusOrbitAlgHom K w v).toRingHom))
  rw [PrimeSpectrum.closure_range_comap, PrimeSpectrum.mem_zeroLocus]; intro f hf
  rw [SetLike.mem_coe, RingHom.mem_ker] at hf
  change f ∈ Ideal.comap (MvPolynomial.eval v') (IsLocalRing.maximalIdeal K)
  rw [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot,
    ← coeff_one_diagTorusOrbitAlgHom_eq_eval w v hr hsign f,
    show diagTorusOrbitAlgHom K w v f = 0 from hf, MonoidAlgebra.coeff_zero]; rfl

private theorem raySection_notMem_orbit_of_ne {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (w : Fin (n + 1) → ℤ) (v v' : Fin (n + 1) → K)
    (hne : ∀ u : Kˣ, ∃ i, (u : K) ^ w i * v i ≠ v' i) :
    (affineRaySection K v').left (specBasePoint K) ∉
      @TauCeti.SchemeAction.orbit _ (gmScheme K) (diagTorusAffineScheme K n) _
        (diagTorusModObj K w) (affineRaySection K v) := by
  let _ := diagTorusModObj K w; rw [left_apply_mem_orbit_iff]; rintro ⟨g, hg⟩
  obtain ⟨u, hu⟩ := smul_affineRaySection K w v g; rw [hu] at hg; obtain ⟨i, hi⟩ := hne u; apply hi
  have hleft := congrArg (fun s : 𝟙_ (Over (Spec (.of K))) ⟶ diagTorusAffineScheme K n ↦
    Spec.preimage s.left) hg
  change Spec.preimage (Spec.map (CommRingCat.ofHom (MvPolynomial.eval _))) =
    Spec.preimage (Spec.map (CommRingCat.ofHom (MvPolynomial.eval v'))) at hleft
  rw [Spec.preimage_map, Spec.preimage_map] at hleft
  simpa using congrArg (fun φ : CommRingCat.of (diagAffineRing K n) ⟶ CommRingCat.of K ↦
    φ.hom (MvPolynomial.X i)) hleft

/-- **Destabilizing Weight Criterion for Diagonal `𝔾ₘ`-Orbits on `𝔸^{n+1}_K`**:
For a nonzero point `v` (`∃ i, v i ≠ 0`), the origin lies in `orbitBoundary` if and only if
`diagTorusAffineSupport v` is `IsPairingUnstable` with respect to `diagTorusAffinePairing w`. -/
theorem orbitBoundary_destabilizingWeight_criterion (K : Type u) [Field K] [IsAlgClosed K]
    {n : ℕ} (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K) (hv : ∃ i, v i ≠ 0) :
    (affineZeroSection K n).left (specBasePoint K) ∈
        @TauCeti.SchemeAction.orbitBoundary _ (gmScheme K) (diagTorusAffineScheme K n) _
          (diagTorusModObj K w) (affineRaySection K v) ↔
      IsPairingUnstable (diagTorusAffinePairing w) (diagTorusAffineSupport v)
        (diagTorusAffineSupport_nonempty v hv) := by
  let _ := diagTorusModObj K w; let S := diagTorusAffineSupport v
  have hS : S.Nonempty := diagTorusAffineSupport_nonempty v hv
  have hnot_orb : (affineZeroSection K n).left (specBasePoint K) ∉
      TauCeti.SchemeAction.orbit (gmScheme K) (affineRaySection K v) :=
    raySection_notMem_orbit_of_ne w v 0 fun _ ↦
      let ⟨i₀, hi₀⟩ := hv; ⟨i₀, by simp [Units.ne_zero, hi₀, zpow_ne_zero]⟩
  rw [mem_orbitBoundary, and_iff_left hnot_orb]; constructor
  · intro hcl; rw [orbitClosure_def, orbit_def, orbitMap_diagTorus_left] at hcl
    change PrimeSpectrum.comap (MvPolynomial.eval (0 : Fin (n + 1) → K))
        (IsLocalRing.closedPoint K) ∈
      closure (Set.range (PrimeSpectrum.comap (diagTorusOrbitAlgHom K w v).toRingHom)) at hcl
    rw [PrimeSpectrum.closure_range_comap, PrimeSpectrum.mem_zeroLocus] at hcl
    by_contra hss; rw [isPairingUnstable_iff, not_not] at hss
    obtain ⟨i_neg, hi_neg, hw_neg⟩ :=
      (mumfordMinWeight_nonpos_iff (diagTorusAffinePairing w) S hS 1).mp (hss 1)
    obtain ⟨i_pos, hi_pos, hw_pos⟩ :=
      (mumfordMinWeight_nonpos_iff (diagTorusAffinePairing w) S hS (-1)).mp (hss (-1))
    simp only [diagTorusAffinePairing_apply, _root_.mul_one, mul_neg_one,
      neg_nonpos] at hw_neg hw_pos
    have hwi_ne : ∀ i ∈ S, w i ≠ 0 := fun i hi hw0 ↦ by
      let f : diagAffineRing K n := MvPolynomial.X i - MvPolynomial.C (v i)
      have hf_ker : f ∈ RingHom.ker (diagTorusOrbitAlgHom K w v).toRingHom := by
        rw [RingHom.mem_ker]; change diagTorusOrbitAlgHom K w v f = 0
        simp [f, hw0, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
          MonoidAlgebra.smul_single]
      have hf_m0 := eval_eq_zero_of_mem_comap_closedPoint (hcl hf_ker)
      simp [f, (mem_diagTorusAffineSupport_iff v i).mp hi] at hf_m0
    have hneg_lt : w i_neg < 0 := lt_of_le_of_ne hw_neg (hwi_ne i_neg hi_neg)
    have hpos_gt : 0 < w i_pos := lt_of_le_of_ne hw_pos (hwi_ne i_pos hi_pos).symm
    let a : ℕ := (-w i_neg).toNat; let b : ℕ := (w i_pos).toNat
    have ha : 0 < a := by dsimp [a]; omega
    have hb : 0 < b := by dsimp [b]; omega
    have hbal : (a : ℤ) * w i_pos + (b : ℤ) * w i_neg = 0 := by
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr hw_neg), Int.toNat_of_nonneg hw_pos]; ring
    let f : diagAffineRing K n := MvPolynomial.X i_pos ^ a * MvPolynomial.X i_neg ^ b -
      MvPolynomial.C (v i_pos ^ a * v i_neg ^ b)
    have hexp : Multiplicative.ofAdd (w i_pos) ^ a * Multiplicative.ofAdd (w i_neg) ^ b = 1 := by
      rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul, nsmul_eq_mul, hbal, ofAdd_zero]
    have hf_ker : f ∈ RingHom.ker (diagTorusOrbitAlgHom K w v).toRingHom := by
      rw [RingHom.mem_ker]; change diagTorusOrbitAlgHom K w v f = 0
      simp [f, MonoidAlgebra.single_mul_single, hexp, Algebra.algebraMap_eq_smul_one,
        MonoidAlgebra.smul_single, MonoidAlgebra.one_def]
    have hf_m0 := eval_eq_zero_of_mem_comap_closedPoint (hcl hf_ker)
    simp [f, zero_pow ha.ne', zero_pow hb.ne', (mem_diagTorusAffineSupport_iff v i_pos).mp hi_pos,
      (mem_diagTorusAffineSupport_iff v i_neg).mp hi_neg] at hf_m0
  · intro hun
    obtain ⟨r, hr⟩ := (isPairingUnstable_iff_exists_pos (diagTorusAffinePairing w) S hS).mp hun
    rw [lt_mumfordMinWeight_iff] at hr
    have hr_ne : r ≠ 0 := by rintro rfl; obtain ⟨i, hi⟩ := hS; have h0 := hr i hi; simp at h0
    have hzero_fn : (fun i ↦ if w i = 0 then v i else 0) = (0 : Fin (n + 1) → K) := by
      ext i; split_ifs with hw0
      · by_contra hvi; have h0 := hr i ((mem_diagTorusAffineSupport_iff v i).mpr hvi)
        simp [hw0] at h0
      · rfl
    have hmem := raySection_mem_orbitClosure_of_sign w v hr_ne fun i hi ↦ (hr i hi).le
    rwa [hzero_fn] at hmem

/-- Equivalence showing that the origin lies in `orbitClosure` iff it lies in `orbitBoundary`
for any nonzero ray `v`. -/
theorem mem_orbitClosure_zero_iff_mem_orbitBoundary (K : Type u) [Field K] [IsAlgClosed K]
    {n : ℕ} (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K) (hv : ∃ i, v i ≠ 0) :
    (affineZeroSection K n).left (specBasePoint K) ∈
        @TauCeti.SchemeAction.orbitClosure _ (gmScheme K) (diagTorusAffineScheme K n) _
          (diagTorusModObj K w) (affineRaySection K v) ↔
      (affineZeroSection K n).left (specBasePoint K) ∈
        @TauCeti.SchemeAction.orbitBoundary _ (gmScheme K) (diagTorusAffineScheme K n) _
          (diagTorusModObj K w) (affineRaySection K v) := by
  let _ := diagTorusModObj K w
  refine ⟨fun hcl ↦ (mem_orbitBoundary _ _ _).mpr ⟨hcl, raySection_notMem_orbit_of_ne w v 0
    fun _ ↦ let ⟨i₀, hi₀⟩ := hv; ⟨i₀, by simp [Units.ne_zero, hi₀, zpow_ne_zero]⟩⟩,
    fun h ↦ orbitBoundary_subset_orbitClosure _ _ h⟩

/-- Equivalence characterizing instability of `diagTorusAffinePairing w` on `S` via existence of
a cocharacter `r : ℤ` with `0 < mumfordMinWeight`. -/
theorem isPairingUnstable_diagTorusAffinePairing_iff_exists_pos {n : ℕ} (w : Fin (n + 1) → ℤ)
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    IsPairingUnstable (diagTorusAffinePairing w) S hS ↔
      ∃ r : ℤ, 0 < mumfordMinWeight (diagTorusAffinePairing w) S hS r :=
  isPairingUnstable_iff_exists_pos (diagTorusAffinePairing w) S hS

/-- Equivalence characterizing instability of `diagTorusAffinePairing w` on `S` as all active
weights sharing a strict sign. -/
theorem isPairingUnstable_diagTorusAffinePairing_iff_strictSign {n : ℕ} (w : Fin (n + 1) → ℤ)
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    IsPairingUnstable (diagTorusAffinePairing w) S hS ↔
      (∀ i ∈ S, 0 < w i) ∨ (∀ i ∈ S, w i < 0) := by
  rw [isPairingUnstable_iff_exists_pos]; constructor
  · rintro ⟨r, hr⟩; rw [lt_mumfordMinWeight_iff] at hr
    rcases lt_trichotomy 0 r with hpos | rfl | hneg
    · left; intro i hi
      have h1 := hr i hi; simp only [diagTorusAffinePairing_apply] at h1; nlinarith
    · obtain ⟨i, hi⟩ := hS; have := hr i hi; simp at this
    · right; intro i hi
      have h1 := hr i hi; simp only [diagTorusAffinePairing_apply] at h1; nlinarith
  · rintro (hpos | hneg)
    · exact ⟨1, (lt_mumfordMinWeight_iff _ _ _ _).mpr fun i hi ↦ by simpa using hpos i hi⟩
    · exact ⟨-1, (lt_mumfordMinWeight_iff _ _ _ _).mpr fun i hi ↦ by simpa using hneg i hi⟩

private theorem not_isClosed_diagTorusOrbit_of_sign_witness {K : Type u} [Field K] [IsAlgClosed K]
    {n : ℕ} (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K) {r : ℤ} (hr : r ≠ 0)
    (hge : ∀ i ∈ diagTorusAffineSupport v, 0 ≤ w i * r)
    {i₁ : Fin (n + 1)} (hi₁ : i₁ ∈ diagTorusAffineSupport v) (hwi₁ : w i₁ ≠ 0) :
    (affineRaySection K (fun i ↦ if w i = 0 then v i else 0)).left (specBasePoint K) ∈
      @TauCeti.SchemeAction.orbitBoundary _ (gmScheme K) (diagTorusAffineScheme K n) _
        (diagTorusModObj K w) (affineRaySection K v) ∧
    ¬ IsClosed (@TauCeti.SchemeAction.orbit _ (gmScheme K) (diagTorusAffineScheme K n) _
      (diagTorusModObj K w) (affineRaySection K v)) := by
  let _ := diagTorusModObj K w
  have hmem_bd : (affineRaySection K (fun i ↦ if w i = 0 then v i else 0)).left (specBasePoint K) ∈
      TauCeti.SchemeAction.orbitBoundary (gmScheme K) (affineRaySection K v) :=
    (mem_orbitBoundary _ _ _).mpr ⟨raySection_mem_orbitClosure_of_sign w v hr hge,
      raySection_notMem_orbit_of_ne w v (fun i ↦ if w i = 0 then v i else 0) fun u ↦
        ⟨i₁, by simp [hwi₁, zpow_ne_zero, (mem_diagTorusAffineSupport_iff v i₁).mp hi₁]⟩⟩
  refine ⟨hmem_bd, fun hc ↦ ?_⟩
  rw [isClosed_orbit_iff_orbitBoundary_eq_empty] at hc; rw [hc] at hmem_bd; exact hmem_bd

/-- Boundary witness and non-closedness of the diagonal `𝔾ₘ`-orbit whenever active weights all
share a weak sign and at least one active weight is nonzero. -/
theorem not_isClosed_diagTorusOrbit_of_same_sign_exists_ne_zero (K : Type u) [Field K]
    [IsAlgClosed K] {n : ℕ} (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K)
    (hsign : ((∀ i ∈ diagTorusAffineSupport v, 0 ≤ w i) ∧
        ∃ i ∈ diagTorusAffineSupport v, 0 < w i) ∨
      ((∀ i ∈ diagTorusAffineSupport v, w i ≤ 0) ∧
        ∃ i ∈ diagTorusAffineSupport v, w i < 0)) :
    (affineRaySection K (fun i ↦ if w i = 0 then v i else 0)).left (specBasePoint K) ∈
      @TauCeti.SchemeAction.orbitBoundary _ (gmScheme K) (diagTorusAffineScheme K n) _
        (diagTorusModObj K w) (affineRaySection K v) ∧
    ¬ IsClosed (@TauCeti.SchemeAction.orbit _ (gmScheme K) (diagTorusAffineScheme K n) _
      (diagTorusModObj K w) (affineRaySection K v)) := by
  rcases hsign with ⟨hge, ⟨i₁, hi₁, hwi₁⟩⟩ | ⟨hle, ⟨i₁, hi₁, hwi₁⟩⟩
  · exact not_isClosed_diagTorusOrbit_of_sign_witness w v (r := 1) one_ne_zero
      (fun i hi ↦ by simpa using hge i hi) hi₁ hwi₁.ne'
  · exact not_isClosed_diagTorusOrbit_of_sign_witness w v (r := -1) (by decide)
      (fun i hi ↦ by simpa using hle i hi) hi₁ hwi₁.ne

private theorem isIntegral_single_unit {K : Type u} [Field K] {n : ℕ} (w : Fin (n + 1) → ℤ)
    (v : Fin (n + 1) → K) {i₀ : Fin (n + 1)} (hi₀ : v i₀ ≠ 0) {s : ℤ} {m : ℕ} (hm : 0 < m)
    (hwm : (m : ℤ) * s = w i₀) :
    let _ := (diagTorusOrbitAlgHom K w v).toRingHom.toAlgebra
    _root_.IsIntegral (diagAffineRing K n)
      (MonoidAlgebra.single (Multiplicative.ofAdd s) (1 : K)) := by
  let _ := (diagTorusOrbitAlgHom K w v).toRingHom.toAlgebra
  refine ⟨Polynomial.X ^ m - Polynomial.C (MvPolynomial.C (v i₀)⁻¹ * MvPolynomial.X i₀),
    Polynomial.monic_X_pow_sub_C _ hm.ne', ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have hpow : (MonoidAlgebra.single (Multiplicative.ofAdd s) (1 : K)) ^ m =
      MonoidAlgebra.single (Multiplicative.ofAdd (w i₀)) (1 : K) := by
    rw [monoidAlgebra_single_pow, hwm, one_pow]
  have hmap : algebraMap (diagAffineRing K n) (gmRing K)
        (MvPolynomial.C (v i₀)⁻¹ * MvPolynomial.X i₀) =
      MonoidAlgebra.single (Multiplicative.ofAdd (w i₀)) (1 : K) := by
    change diagTorusOrbitAlgHom K w v (MvPolynomial.C (v i₀)⁻¹ * MvPolynomial.X i₀) = _
    simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.smul_single, MonoidAlgebra.one_def,
      MonoidAlgebra.single_mul_single, inv_mul_cancel₀ hi₀]
  rw [hpow, hmap, sub_self]

private theorem isIntegral_diagTorusOrbitAlgHom_of_pos_neg {K : Type u} [Field K] {n : ℕ}
    (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K)
    {i_pos i_neg : Fin (n + 1)} (hi_pos : v i_pos ≠ 0) (hi_neg : v i_neg ≠ 0)
    (hw_pos : 0 < w i_pos) (hw_neg : w i_neg < 0) :
    (diagTorusOrbitAlgHom K w v).toRingHom.IsIntegral := by
  let _ := (diagTorusOrbitAlgHom K w v).toRingHom.toAlgebra
  change (algebraMap (diagAffineRing K n) (gmRing K)).IsIntegral; rw [algebraMap_isIntegral_iff]
  let t1 : gmRing K := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1
  let tm1 : gmRing K := MonoidAlgebra.single (Multiplicative.ofAdd (-1 : ℤ)) 1
  have ht1 : _root_.IsIntegral (diagAffineRing K n) t1 := isIntegral_single_unit w v hi_pos
    (Int.pos_iff_toNat_pos.mp hw_pos) (by rw [_root_.mul_one, Int.toNat_of_nonneg hw_pos.le])
  have htm1 : _root_.IsIntegral (diagAffineRing K n) tm1 := isIntegral_single_unit w v hi_neg
    (Int.pos_iff_toNat_pos.mp (neg_pos.mpr hw_neg))
    (by rw [mul_neg_one, Int.toNat_of_nonneg (neg_nonneg.mpr hw_neg.le), neg_neg])
  have hmem_adjoin : ∀ x : gmRing K,
      x ∈ Algebra.adjoin (diagAffineRing K n) ({t1, tm1} : Set _) := by
    intro x; induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _ | add _ _ ha hb => exact add_mem ha hb
    | single g c =>
      have hc : c • MonoidAlgebra.single (1 : Multiplicative ℤ) (1 : K) =
          algebraMap (diagAffineRing K n) (gmRing K) (MvPolynomial.C c) := by
        change c • (1 : gmRing K) = diagTorusOrbitAlgHom K w v (MvPolynomial.C c)
        simp [Algebra.algebraMap_eq_smul_one]
      have hsingle : MonoidAlgebra.single g c =
          (c • MonoidAlgebra.single (1 : Multiplicative ℤ) (1 : K)) * MonoidAlgebra.single g 1 := by
        rw [MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single, _root_.one_mul,
          _root_.mul_one, smul_eq_mul, _root_.mul_one]
      rw [hsingle, hc]; refine mul_mem (Subalgebra.algebraMap_mem _ _) ?_
      rw [show g = Multiplicative.ofAdd g.toAdd from rfl]
      rcases le_total 0 g.toAdd with hpos | hneg
      · rw [show MonoidAlgebra.single (Multiplicative.ofAdd g.toAdd) (1 : K) = t1 ^ g.toAdd.toNat by
          rw [monoidAlgebra_single_pow, _root_.mul_one, one_pow, Int.toNat_of_nonneg hpos]]
        exact pow_mem (Algebra.subset_adjoin (Or.inl rfl)) _
      · rw [show MonoidAlgebra.single (Multiplicative.ofAdd g.toAdd) (1 : K) =
            tm1 ^ (-g.toAdd).toNat by rw [monoidAlgebra_single_pow, mul_neg_one, one_pow,
          Int.toNat_of_nonneg (neg_nonneg.mpr hneg), neg_neg]]
        exact pow_mem (Algebra.subset_adjoin (Or.inr rfl)) _
  exact ⟨fun x ↦ (mem_integralClosure_iff (diagAffineRing K n) (gmRing K)).mp
    (Algebra.adjoin_le (by rintro z (rfl | rfl) <;> assumption) (hmem_adjoin x))⟩

private theorem isFixedPoint_affineRaySection_of_weights_zero {K : Type u} [Field K] {n : ℕ}
    (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K)
    (hzero : ∀ i ∈ diagTorusAffineSupport v, w i = 0) :
    @TauCeti.IsFixedPoint _ _ _ (gmScheme K) _ _ (diagTorusModObj K w) (affineRaySection K v) := by
  let _ := diagTorusModObj K w; rw [isFixedPoint_iff]; apply Over.OverMorphism.ext
  rw [orbitMap_diagTorus_left, Over.comp_left, Over.toUnit_left]
  change Spec.map (CommRingCat.ofHom (diagTorusOrbitAlgHom K w v).toRingHom) =
    Spec.map (CommRingCat.ofHom (algebraMap K (gmRing K))) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval v))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; by_cases hvi : v i = 0
    · simp [diagTorusOrbitAlgHom_X, hvi]
    · simp [diagTorusOrbitAlgHom_X, hzero i ((mem_diagTorusAffineSupport_iff v i).mpr hvi)]

/-- **Closed Orbit Criterion for Diagonal `𝔾ₘ`-Actions on `𝔸^{n+1}_K`**:
For a nonzero point `v` (`∃ i, v i ≠ 0`), `orbit (gmScheme K) (affineRaySection K v)` is
Zariski-closed if and only if either all active weights vanish (fixed point) or the active support
is `IsPairingStable` (having both strictly positive and strictly negative active weights). -/
theorem isClosed_diagTorusOrbit_iff (K : Type u) [Field K] [IsAlgClosed K] {n : ℕ}
    (w : Fin (n + 1) → ℤ) (v : Fin (n + 1) → K) (hv : ∃ i, v i ≠ 0) :
    IsClosed (@TauCeti.SchemeAction.orbit _ (gmScheme K) (diagTorusAffineScheme K n) _
        (diagTorusModObj K w) (affineRaySection K v)) ↔
      (∀ i ∈ diagTorusAffineSupport v, w i = 0) ∨
        IsPairingStable (diagTorusAffinePairing w) (diagTorusAffineSupport v)
          (diagTorusAffineSupport_nonempty v hv) := by
  let _ := diagTorusModObj K w; let S := diagTorusAffineSupport v
  have hS : S.Nonempty := diagTorusAffineSupport_nonempty v hv
  constructor
  · intro hc; by_contra hnot; rw [not_or] at hnot; obtain ⟨hnot0, hnotst⟩ := hnot
    push Not at hnot0; obtain ⟨i₁, hi₁, hwi₁⟩ := hnot0
    rw [isPairingStable_iff] at hnotst; push Not at hnotst; obtain ⟨r, hr_ne, hr_le⟩ := hnotst
    rw [mumfordMinWeight_nonneg_iff] at hr_le
    rcases lt_trichotomy 0 r with hr_pos | rfl | hr_neg
    · have hge : ∀ i ∈ S, 0 ≤ w i := fun i hi ↦ by
        have h1 := hr_le i hi; simp only [diagTorusAffinePairing_apply] at h1; nlinarith
      exact (not_isClosed_diagTorusOrbit_of_same_sign_exists_ne_zero K w v
        (Or.inl ⟨hge, i₁, hi₁, lt_of_le_of_ne (hge i₁ hi₁) hwi₁.symm⟩)).2 hc
    · exact (hr_ne rfl).elim
    · have hle : ∀ i ∈ S, w i ≤ 0 := fun i hi ↦ by
        have h1 := hr_le i hi; simp only [diagTorusAffinePairing_apply] at h1; nlinarith
      exact (not_isClosed_diagTorusOrbit_of_same_sign_exists_ne_zero K w v
        (Or.inr ⟨hle, i₁, hi₁, lt_of_le_of_ne (hle i₁ hi₁) hwi₁⟩)).2 hc
  · rintro (hzero | hstab)
    · have := isClosedImmersion_affineRaySection K v
      exact isClosed_orbit_of_isFixedPoint (gmScheme K)
        (isFixedPoint_affineRaySection_of_weights_zero w v hzero)
    · obtain ⟨i_neg, hi_neg, hw_neg⟩ :=
        (mumfordMinWeight_neg_iff (diagTorusAffinePairing w) S hS 1).mp (hstab 1 one_ne_zero)
      obtain ⟨i_pos, hi_pos, hw_pos⟩ :=
        (mumfordMinWeight_neg_iff (diagTorusAffinePairing w) S hS (-1)).mp (hstab (-1) (by decide))
      simp only [diagTorusAffinePairing_apply, _root_.mul_one, mul_neg_one,
        neg_lt_zero] at hw_neg hw_pos
      have hint := isIntegral_diagTorusOrbitAlgHom_of_pos_neg w v
        ((mem_diagTorusAffineSupport_iff v i_pos).mp hi_pos)
        ((mem_diagTorusAffineSupport_iff v i_neg).mp hi_neg) hw_pos hw_neg
      rw [orbit_def, orbitMap_diagTorus_left]
      exact (PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hint).isClosed_range
end DiagTorusAction

/-! ### 4. Projective and Affine Binary Quadratic Witnesses -/

section BinaryQuadraticWitnesses
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Coincidence of `diagTorusAffinePairing ![2, 0, -2]` with `binaryFormPairing 2`. -/
theorem diagTorusAffinePairing_binaryQuadricWeights (i : Fin 3) (r : ℤ) :
    diagTorusAffinePairing ![(2 : ℤ), 0, -2] i r = binaryFormPairing 2 i.val r := by
  fin_cases i <;> simp [diagTorusAffinePairing_apply, binaryFormPairing_apply]

/-- Over every field `K` with `(2 : K) ≠ 0`, the projective binary quadratic forms
`[1 : 0 : 1]` (`X₀² + X₁²`), `[0 : 1 : 0]` (`X₀ X₁`), and `[1 : 0 : 0]` (`X₀²`) on `ℙ²_K`
witness respectively `IsPairingStable`, `IsPairingStrictlySemistable`, and `IsPairingUnstable`
along with explicit `mumfordMinWeight`, `mumfordMaxWeight`, `mumfordMinStateWeight`, and
`mumfordStateWeight` evaluations. -/
theorem binaryForm_mumfordWeight_witness (K : Type u) [Field K] (hchar : (2 : K) ≠ 0) :
    mvProjRayPoint K ![1, 0, 1] ⟨0, one_ne_zero⟩ ∈ binaryQuadricSemistableOpen K ∧
    rayCoordSupport (![(1 : K), 0, 1]) = stableQuadraticSupport ∧
    IsPairingStable (binaryFormPairing 2) (rayCoordSupport (![(1 : K), 0, 1]))
      (by rw [(nondegenerateQuadricPoint_mem_semistableOpen K hchar).2]
          exact stableQuadraticSupport_nonempty) ∧
    (∀ r : ℤ, r ≠ 0 →
      mumfordMinWeight (binaryFormPairing 2) stableQuadraticSupport
        stableQuadraticSupport_nonempty r < 0 ∧
      0 < mumfordMaxWeight (binaryFormPairing 2) stableQuadraticSupport
        stableQuadraticSupport_nonempty r ∧
      mumfordMinStateWeight (binaryFormPairing 2) stableQuadraticState
        stableQuadraticState_support_nonempty r < 0 ∧
      0 < mumfordStateWeight (binaryFormPairing 2) stableQuadraticState
        stableQuadraticState_support_nonempty r) ∧
    mvProjRayPoint K ![0, 1, 0] ⟨1, one_ne_zero⟩ ∈ binaryQuadricSemistableOpen K ∧
    rayCoordSupport (![(0 : K), 1, 0]) = strictlySemistableQuadraticSupport ∧
    IsPairingStrictlySemistable (binaryFormPairing 2) (rayCoordSupport (![(0 : K), 1, 0]))
      (by rw [(hyperbolicQuadricPoint_mem_semistableOpen K).2]
          exact strictlySemistableQuadraticSupport_nonempty) ∧
    mvProjRayPoint K ![1, 0, 0] ⟨0, one_ne_zero⟩ ∈
      Proj.nullcone (MvPolynomial.homogeneousSubmodule (Fin 3) K)
        {binaryQuadricDiscriminant K} ∧
    rayCoordSupport (![(1 : K), 0, 0]) = unstableQuadraticSupport ∧
    IsPairingUnstable (binaryFormPairing 2) (rayCoordSupport (![(1 : K), 0, 0]))
      (by rw [(doubleRootQuadricPoint_mem_nullcone K).2.2]
          exact unstableQuadraticSupport_nonempty) := by
  have h101 := nondegenerateQuadricPoint_mem_semistableOpen K hchar
  have h010 := hyperbolicQuadricPoint_mem_semistableOpen K
  have h100 := doubleRootQuadricPoint_mem_nullcone K
  refine ⟨h101.1, h101.2, ?_, ?_, h010.1, h010.2, ?_, h100.1, h100.2.2, ?_⟩
  · convert isPairingStable_stableQuadraticSupport using 1; exact h101.2
  · intro r hr
    have hmax : 0 < mumfordMaxWeight (binaryFormPairing 2) stableQuadraticSupport
        stableQuadraticSupport_nonempty r := by
      have hneg := isPairingStable_stableQuadraticSupport (-r) (neg_ne_zero.mpr hr)
      rwa [mumfordMinWeight_neg_cochar (binaryFormPairing 2) stableQuadraticSupport
        stableQuadraticSupport_nonempty r (fun j _ ↦ binaryFormPairing_neg_right 2 j r),
        neg_lt_zero] at hneg
    have hsmax : 0 < mumfordStateWeight (binaryFormPairing 2) stableQuadraticState
        stableQuadraticState_support_nonempty r := by
      have hneg := mumfordMinStateWeight_stableQuadraticState_neg_of_ne_zero (neg_ne_zero.mpr hr)
      rwa [mumfordMinStateWeight_neg_cochar (binaryFormPairing 2) stableQuadraticState
        stableQuadraticState_support_nonempty r (fun j _ ↦ binaryFormPairing_neg_right 2 j r),
        neg_lt_zero] at hneg
    exact ⟨isPairingStable_stableQuadraticSupport r hr, hmax,
      mumfordMinStateWeight_stableQuadraticState_neg_of_ne_zero hr, hsmax⟩
  · convert isPairingStrictlySemistable_strictlySemistableQuadraticSupport using 1; exact h010.2
  · convert isPairingUnstable_unstableQuadraticSupport using 1; exact h100.2.2

/-- Over any algebraically closed field `K`, under the diagonal `𝔾ₘ`-action on
`diagTorusAffineScheme K 2` with binary quadratic weights `![2, 0, -2]`:
(a) `![1, 0, 1]` has closed `gmScheme`-orbit and empty `orbitBoundary`;
(b) `![0, 1, 0]` is fixed (`orbitMap = toUnit ≫ x`) with closed singleton `orbit`;
(c) `![1, 0, 0]` has the origin in `orbitBoundary`, non-closed `orbit`, and non-surjective
    `orbitToClosure`. -/
theorem binaryQuadric_diagTorusOrbit_witness (K : Type u) [Field K] [IsAlgClosed K] :
    (IsClosed (@TauCeti.SchemeAction.orbit _ (gmScheme K) (diagTorusAffineScheme K 2) _
        (diagTorusModObj K ![(2 : ℤ), 0, -2]) (affineRaySection K ![(1 : K), 0, 1])) ∧
      @TauCeti.SchemeAction.orbitBoundary _ (gmScheme K) (diagTorusAffineScheme K 2) _
        (diagTorusModObj K ![(2 : ℤ), 0, -2]) (affineRaySection K ![(1 : K), 0, 1]) = ∅ ∧
      IsIso (@orbitToClosure _ _ _ (gmScheme K) (diagTorusAffineScheme K 2) _
        (diagTorusModObj K ![(2 : ℤ), 0, -2]) _ _ _ _ (affineRaySection K ![(1 : K), 0, 1]))) ∧
    (@TauCeti.orbitMap _ _ _ (gmScheme K) _ _ (diagTorusModObj K ![(2 : ℤ), 0, -2])
        (affineRaySection K ![(0 : K), 1, 0]) =
      toUnit (gmScheme K) ≫ affineRaySection K ![(0 : K), 1, 0] ∧
      @TauCeti.SchemeAction.orbit _ (gmScheme K) (diagTorusAffineScheme K 2) _
        (diagTorusModObj K ![(2 : ℤ), 0, -2]) (affineRaySection K ![(0 : K), 1, 0]) =
        {(affineRaySection K ![(0 : K), 1, 0]).left (specBasePoint K)} ∧
      IsClosed (@TauCeti.SchemeAction.orbit _ (gmScheme K) (diagTorusAffineScheme K 2) _
        (diagTorusModObj K ![(2 : ℤ), 0, -2]) (affineRaySection K ![(0 : K), 1, 0]))) ∧
    ((affineZeroSection K 2).left (specBasePoint K) ∈
        @TauCeti.SchemeAction.orbitBoundary _ (gmScheme K) (diagTorusAffineScheme K 2) _
          (diagTorusModObj K ![(2 : ℤ), 0, -2]) (affineRaySection K ![(1 : K), 0, 0]) ∧
      ¬ IsClosed (@TauCeti.SchemeAction.orbit _ (gmScheme K) (diagTorusAffineScheme K 2) _
        (diagTorusModObj K ![(2 : ℤ), 0, -2]) (affineRaySection K ![(1 : K), 0, 0])) ∧
      ¬ Surjective (@orbitToClosure _ _ _ (gmScheme K) (diagTorusAffineScheme K 2) _
        (diagTorusModObj K ![(2 : ℤ), 0, -2]) _ _ _ _ (affineRaySection K ![(1 : K), 0, 0]))) := by
  let w : Fin 3 → ℤ := ![(2 : ℤ), 0, -2]; let _ := diagTorusModObj K w
  have hc1 : IsClosed (TauCeti.SchemeAction.orbit (gmScheme K)
      (affineRaySection K ![(1 : K), 0, 1])) := by
    refine (isClosed_diagTorusOrbit_iff K w _ ⟨0, one_ne_zero⟩).mpr (Or.inr ?_)
    rw [isPairingStable_iff]; intro r hr; rw [mumfordMinWeight_lt_iff]
    rcases lt_trichotomy 0 r with hpos | rfl | hneg
    · exact ⟨2, (mem_diagTorusAffineSupport_iff _ 2).mpr one_ne_zero, by
        simp [diagTorusAffinePairing_apply, w]; omega⟩
    · exact (hr rfl).elim
    · exact ⟨0, (mem_diagTorusAffineSupport_iff _ 0).mpr one_ne_zero, by
        simp [diagTorusAffinePairing_apply, w]; omega⟩
  have hfix2 : TauCeti.IsFixedPoint (gmScheme K) (affineRaySection K ![(0 : K), 1, 0]) :=
    isFixedPoint_affineRaySection_of_weights_zero w _ fun i hi ↦ by
      rw [mem_diagTorusAffineSupport_iff] at hi; fin_cases i <;> simp [w] at hi ⊢
  have hbd3 : (affineZeroSection K 2).left (specBasePoint K) ∈
      TauCeti.SchemeAction.orbitBoundary (gmScheme K) (affineRaySection K ![(1 : K), 0, 0]) := by
    refine (orbitBoundary_destabilizingWeight_criterion K w _ ⟨0, one_ne_zero⟩).mpr ?_
    rw [isPairingUnstable_diagTorusAffinePairing_iff_strictSign]
    left; intro i hi; rw [mem_diagTorusAffineSupport_iff] at hi; fin_cases i <;> simp [w] at hi ⊢
  have hnc3 : ¬ IsClosed (TauCeti.SchemeAction.orbit (gmScheme K)
      (affineRaySection K ![(1 : K), 0, 0])) := by
    rw [isClosed_orbit_iff_orbitBoundary_eq_empty]; intro hemp; rw [hemp] at hbd3; exact hbd3
  have := isClosedImmersion_affineRaySection K ![(0 : K), 1, 0]
  refine ⟨⟨hc1, (isClosed_orbit_iff_orbitBoundary_eq_empty _ _).mp hc1,
      (isIso_orbitToClosure_iff_isClosed _ _).mpr hc1⟩,
    ⟨isFixedPoint_iff.mp hfix2, orbit_eq_singleton_of_isFixedPoint (gmScheme K) hfix2 _,
      isClosed_orbit_of_isFixedPoint (gmScheme K) hfix2⟩,
    ⟨hbd3, hnc3, (surjective_orbitToClosure_iff_isClosed _ _).not.mpr hnc3⟩⟩
end BinaryQuadraticWitnesses
end AlgebraicGeometry.OrbitMumfordGITInterop
