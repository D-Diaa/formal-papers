module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.AlgebraicGeometry.SpecialFiber.Components

/-!
# Topology, Affine Coordinate Presentations, and Nakayama Nonemptiness of Special Fibers

For a scheme morphism `toBase : X ⟶ Spec (.of R)` over a local commutative ring `(R, 𝔪_R)` with
residue field `ResidueField R` and closed point `closedPoint R`, this module develops the Zariski
topology, closed-morphism nonemptiness and surjectivity criteria, affine coordinate presentations,
Nakayama nonemptiness equivalence, and discrete-valuation-ring witnesses for the special fiber
`X_s = (TauCeti.specialFiber R toBase).left`:

1. **Closed-point specialization in `Spec R`**: every point specializes to `closedPoint R`, so a
   closed subset `Z ⊆ Spec (.of R)` is nonempty iff `closedPoint R ∈ Z`, and over an integral
   domain `Z = Set.univ` iff `genericPoint (Spec (.of R)) ∈ Z`.
2. **Subspace homeomorphism and invariants**: `specialFiberHomeomorphPreimage R toBase` identifies
   `X_s` homeomorphically with `toBase ⁻¹' {closedPoint R}` and transfers emptiness, nonemptiness,
   preconnectedness, connectedness, irreducibility, and quasi-compactness.
3. **Closed, universally closed, proper, and finite morphisms**: for closed `toBase`, `X_s` is
   nonempty iff `X` is nonempty; for proper Noetherian integral `X` over one-dimensional `R` with
   `toBase (genericPoint X) ≠ closedPoint R`, the special-fiber component finset is nonempty; and
   over a local domain, closed `toBase` is surjective iff `genericPoint (Spec (.of R))` lies in its
   range (yielding surjectivity and `Nonempty X_s` under flatness or nonempty generic fiber).
4. **Affine presentations, Nakayama nonemptiness, and `PowerSeries k` witnesses**: explicit ring
   isomorphism `specialFiberTensorEquivQuotient R A` and scheme isomorphisms
   `specSpecialFiberIsoQuotient R A` and `specSpecialFiberIsoQuotientSpan`, Nakayama equivalence
   `Nonempty (Spec A)_s ↔ Nontrivial A` for module-finite `A`, self-fiber identification
   `specSpecialFiberSelfIsoResidueField R`, principal-localization emptiness
   `isEmpty_specSpecialFiber_localizationAway`, and `[Nontrivial]` / flatness witnesses on
   `PowerSeries k` and `Localization.Away PowerSeries.X` over an arbitrary field `k`.

## Main declarations

* `PaperLib.IsLocalRing.closedPoint_mem_closure_singleton`,
  `PaperLib.IsLocalRing.primeSpectrum_nonempty_iff_closedPoint_mem_of_isClosed`,
  `PaperLib.IsLocalRing.spec_closedPoint_mem_closure_singleton`,
  `PaperLib.IsLocalRing.nonempty_iff_closedPoint_mem_of_isClosed`,
  `PaperLib.IsLocalRing.eq_empty_iff_closedPoint_notMem_of_isClosed`,
  `PaperLib.IsLocalRing.eq_univ_iff_genericPoint_mem_of_isClosed`
* `PaperLib.AlgebraicGeometry.isClosed_preimage_closedPoint`,
  `PaperLib.AlgebraicGeometry.toBase_specialFiberι_apply`,
  `PaperLib.AlgebraicGeometry.toBase_pullback_fst_residue_apply`,
  `PaperLib.AlgebraicGeometry.specialFiberι_mem_preimage_closedPoint`,
  `PaperLib.AlgebraicGeometry.pullbackResidueHomeomorphPreimage`,
  `PaperLib.AlgebraicGeometry.specialFiberHomeomorphPreimage`,
  `PaperLib.AlgebraicGeometry.specialFiberHomeomorphPreimage_def`,
  `PaperLib.AlgebraicGeometry.specialFiberHomeomorphPreimage_apply_coe`,
  `PaperLib.AlgebraicGeometry.pullbackResidueHomeomorphPreimage_apply_coe`,
  `PaperLib.AlgebraicGeometry.specialFiberHomeomorphPreimage_apply`,
  `PaperLib.AlgebraicGeometry.specialFiberι_specialFiberHomeomorphPreimage_symm`,
  `PaperLib.AlgebraicGeometry.pullback_fst_pullbackResidueHomeomorphPreimage_symm`,
  `PaperLib.AlgebraicGeometry.specialFiberHomeomorphPreimage_symm_specialFiberι`,
  `PaperLib.AlgebraicGeometry.pullbackResidueHomeomorphPreimage_symm_pullback_fst`,
  `PaperLib.AlgebraicGeometry.isEmpty_specialFiber_iff`,
  `PaperLib.AlgebraicGeometry.nonempty_specialFiber_iff`,
  `PaperLib.AlgebraicGeometry.preconnectedSpace_specialFiber_iff`,
  `PaperLib.AlgebraicGeometry.connectedSpace_specialFiber_iff`,
  `PaperLib.AlgebraicGeometry.irreducibleSpace_specialFiber_iff`,
  `PaperLib.AlgebraicGeometry.compactSpace_specialFiber_iff`,
  `PaperLib.AlgebraicGeometry.compactSpace_specialFiber`
* `PaperLib.AlgebraicGeometry.nonempty_of_nonempty_specialFiber`,
  `PaperLib.AlgebraicGeometry.nonempty_specialFiber_iff_of_isClosedMap`,
  `PaperLib.AlgebraicGeometry.isEmpty_specialFiber_iff_of_isClosedMap`,
  `PaperLib.AlgebraicGeometry.nonempty_specialFiber_iff_of_universallyClosed`,
  `PaperLib.AlgebraicGeometry.isEmpty_specialFiber_iff_of_universallyClosed`,
  `PaperLib.AlgebraicGeometry.nonempty_specialFiber_iff_of_isProper`,
  `PaperLib.AlgebraicGeometry.isEmpty_specialFiber_iff_of_isProper`,
  `PaperLib.AlgebraicGeometry.nonempty_specialFiber_iff_of_isFinite`,
  `PaperLib.AlgebraicGeometry.isEmpty_specialFiber_iff_of_isFinite`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.nonempty_specialFiberComponents_of_isProper`,
  `PaperLib.AlgebraicGeometry.surjective_iff_genericPoint_mem_range_of_isClosedMap`,
  `PaperLib.AlgebraicGeometry.surjective_iff_genericPoint_mem_range_of_universallyClosed`,
  `PaperLib.AlgebraicGeometry.surjective_iff_genericPoint_mem_range_of_isProper`,
  `PaperLib.AlgebraicGeometry.genericPoint_mem_range_of_flat`,
  `PaperLib.AlgebraicGeometry.surjective_of_isClosedMap_of_flat`,
  `PaperLib.AlgebraicGeometry.nonempty_specialFiber_of_isClosedMap_of_flat`,
  `PaperLib.AlgebraicGeometry.surjective_and_nonempty_specialFiber_of_isClosedMap_of_flat`,
  `PaperLib.AlgebraicGeometry.surjective_and_nonempty_specialFiber_of_universallyClosed_of_flat`,
  `PaperLib.AlgebraicGeometry.surjective_and_nonempty_specialFiber_of_isProper_of_flat`,
  `PaperLib.AlgebraicGeometry.genericPoint_mem_range_of_nonempty_genericFiber`,
  `PaperLib.AlgebraicGeometry.surjective_of_isClosedMap_of_nonempty_genericFiber`,
  `PaperLib.AlgebraicGeometry.nonempty_specialFiber_of_isClosedMap_of_nonempty_genericFiber`,
  and in `PaperLib.AlgebraicGeometry`:
  `surjective_and_nonempty_specialFiber_of_isClosedMap_of_nonempty_genericFiber`,
  `surjective_and_nonempty_specialFiber_of_universallyClosed_of_nonempty_genericFiber`,
  `surjective_and_nonempty_specialFiber_of_isProper_of_nonempty_genericFiber`
* `PaperLib.AlgebraicGeometry.specialFiberResidueToQuotient`,
  `PaperLib.AlgebraicGeometry.specialFiberResidueToQuotient_residue`,
  `PaperLib.AlgebraicGeometry.specialFiberTensorEquivQuotient`,
  `PaperLib.AlgebraicGeometry.specialFiberTensorEquivQuotient_def`,
  `PaperLib.AlgebraicGeometry.specialFiberTensorEquivQuotient_tmul`,
  `PaperLib.AlgebraicGeometry.specialFiberTensorEquivQuotient_symm_mk`,
  `PaperLib.AlgebraicGeometry.isPullback_specSpecialFiberQuotient`,
  `PaperLib.AlgebraicGeometry.specSpecialFiberIsoQuotient`,
  `PaperLib.AlgebraicGeometry.specSpecialFiberIsoQuotient_def`,
  `PaperLib.AlgebraicGeometry.specSpecialFiberIsoQuotient_hom_ι`,
  `PaperLib.AlgebraicGeometry.specSpecialFiberIsoQuotient_inv_specialFiberι`,
  `PaperLib.AlgebraicGeometry.specSpecialFiberIsoQuotientSpan`,
  `PaperLib.AlgebraicGeometry.specSpecialFiberIsoQuotientSpan_def`,
  `PaperLib.AlgebraicGeometry.specSpecialFiberIsoQuotientSpan_hom_ι`,
  `PaperLib.AlgebraicGeometry.specSpecialFiberIsoQuotientSpan_inv_specialFiberι`,
  `PaperLib.AlgebraicGeometry.isEmpty_specSpecialFiber_iff`,
  `PaperLib.AlgebraicGeometry.nonempty_specSpecialFiber_iff`,
  `PaperLib.AlgebraicGeometry.ideal_map_maximalIdeal_eq_top_iff_subsingleton`,
  `PaperLib.AlgebraicGeometry.isEmpty_specSpecialFiber_iff_subsingleton`,
  `PaperLib.AlgebraicGeometry.nonempty_specSpecialFiber_iff_nontrivial`,
  `PaperLib.AlgebraicGeometry.specSpecialFiberSelfIsoResidueField`,
  `PaperLib.AlgebraicGeometry.nonempty_specSpecialFiber_self`,
  `PaperLib.AlgebraicGeometry.connectedSpace_specSpecialFiber_self`,
  `PaperLib.AlgebraicGeometry.isReduced_specSpecialFiber_self`,
  `PaperLib.AlgebraicGeometry.isEmpty_specSpecialFiber_localizationAway`,
  `PaperLib.AlgebraicGeometry.nontrivial_spec_powerSeries`,
  `PaperLib.AlgebraicGeometry.specialFiber_powerSeries_self`,
  `PaperLib.AlgebraicGeometry.isEmpty_specSpecialFiber_localizationAway_X_powerSeries`,
  `PaperLib.AlgebraicGeometry.specialFiber_localizationAway_X_powerSeries`

## References

* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, doi:10.1007/978-3-642-51438-8.
* D. Eisenbud and J. Harris, *The Geometry of Schemes*, Graduate Texts in Mathematics 197,
  Springer, 2000, doi:10.1007/b97680.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  doi:10.1007/978-1-4757-3849-0.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics 6,
  Oxford University Press, 2002, doi:10.1093/oso/9780198502845.001.0001.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge
  University Press, 1987, doi:10.1017/cbo9781139171762.

## Tags

scheme, special fiber, closed point, specialization, proper morphism, flat morphism, Nakayama
-/

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct PowerSeries

universe u

/-! ### Closed-point specialization in the spectrum of a local ring -/

namespace PaperLib.IsLocalRing

open _root_.IsLocalRing _root_.AlgebraicGeometry

section PrimeSpectrumSpecialization
variable {R : Type u} [CommSemiring R] [IsLocalRing R]

/-- Every prime ideal point `y : PrimeSpectrum R` of a local commutative semiring contains the
closed point `closedPoint R` in the Zariski closure of `{y}`. -/
public theorem closedPoint_mem_closure_singleton (y : PrimeSpectrum R) :
    closedPoint R ∈ closure ({y} : Set (PrimeSpectrum R)) :=
  specializes_iff_mem_closure.mp (specializes_closedPoint y)

/-- A Zariski-closed subset `Z ⊆ PrimeSpectrum R` of the prime spectrum of a local commutative
semiring is nonempty if and only if it contains `closedPoint R`. -/
public theorem primeSpectrum_nonempty_iff_closedPoint_mem_of_isClosed {Z : Set (PrimeSpectrum R)}
    (hZ : IsClosed Z) : Z.Nonempty ↔ closedPoint R ∈ Z :=
  ⟨fun ⟨y, hy⟩ ↦ (specializes_closedPoint y).mem_closed hZ hy, fun h ↦ ⟨closedPoint R, h⟩⟩
end PrimeSpectrumSpecialization

section SpecSpecialization
variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- For every point `y : Spec (.of R)` over a local commutative ring `R`, the closed point
`closedPoint R` belongs to the Zariski closure `closure {y}`. -/
public theorem spec_closedPoint_mem_closure_singleton (y : Spec (.of R)) :
    (closedPoint R : Spec (.of R)) ∈ closure ({y} : Set (Spec (.of R))) :=
  specializes_iff_mem_closure.mp (specializes_closedPoint y)

/-- A Zariski-closed subset `Z : Set (Spec (.of R))` of the spectrum of a local commutative ring
`R` is nonempty if and only if `closedPoint R ∈ Z`. -/
public theorem nonempty_iff_closedPoint_mem_of_isClosed {Z : Set (Spec (.of R))} (hZ : IsClosed Z) :
    Z.Nonempty ↔ (closedPoint R : Spec (.of R)) ∈ Z :=
  ⟨fun ⟨y, hy⟩ ↦ (specializes_closedPoint y).mem_closed hZ hy,
    fun h ↦ ⟨closedPoint R, h⟩⟩

/-- A Zariski-closed subset `Z : Set (Spec (.of R))` of the spectrum of a local commutative ring
`R` is empty if and only if `closedPoint R ∉ Z`. -/
public theorem eq_empty_iff_closedPoint_notMem_of_isClosed {Z : Set (Spec (.of R))}
    (hZ : IsClosed Z) :
    Z = ∅ ↔ (closedPoint R : Spec (.of R)) ∉ Z := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_iff_closedPoint_mem_of_isClosed hZ]
end SpecSpecialization

section DomainGenericSpecialization
variable {R : Type u} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, a Zariski-closed subset `Z : Set (Spec (.of R))` equals
`Set.univ` if and only if it contains `genericPoint (Spec (.of R))`. -/
public theorem eq_univ_iff_genericPoint_mem_of_isClosed {Z : Set (Spec (.of R))} (hZ : IsClosed Z) :
    Z = Set.univ ↔ genericPoint (Spec (.of R)) ∈ Z :=
  ⟨fun h ↦ h ▸ Set.mem_univ _,
    fun h ↦ Set.eq_univ_of_forall fun y ↦ (genericPoint_specializes y).mem_closed hZ h⟩
end DomainGenericSpecialization

end PaperLib.IsLocalRing

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.IsLocalRing

/-! ### Subspace homeomorphism and topological invariants of the special fiber -/

section SubspaceHomeomorphism
variable (R : Type u) [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- The closed preimage `toBase ⁻¹' {closedPoint R}` of the closed point of `Spec (.of R)` is
Zariski-closed in `X`. -/
public theorem isClosed_preimage_closedPoint : IsClosed (toBase ⁻¹' {closedPoint R}) :=
  (isClosed_singleton_closedPoint R).preimage toBase.continuous

/-- Every point in the image of `TauCeti.specialFiberι R toBase` maps under `toBase` to
`closedPoint R`. -/
@[grind =]
public theorem toBase_specialFiberι_apply (z : (TauCeti.specialFiber R toBase).left) :
    toBase (TauCeti.specialFiberι R toBase z) = (closedPoint R : Spec (.of R)) := by
  have hz : TauCeti.specialFiberι R toBase z ∈ Set.range (TauCeti.specialFiberι R toBase) :=
    Set.mem_range_self z
  rw [TauCeti.range_specialFiberι R toBase] at hz
  exact hz

/-- Simp-normal form of `toBase_specialFiberι_apply`: every point in the image of the pullback
projection along `residue R` maps under `toBase` to `closedPoint R`. -/
@[simp, grind =]
public theorem toBase_pullback_fst_residue_apply
    (z : ↥(pullback toBase (Spec.map (CommRingCat.ofHom (residue R))))) :
    toBase (pullback.fst toBase (Spec.map (CommRingCat.ofHom (residue R))) z) =
      (closedPoint R : Spec (.of R)) :=
  toBase_specialFiberι_apply R toBase z

/-- Every point of `(TauCeti.specialFiber R toBase).left` maps via `TauCeti.specialFiberι R
toBase` into the closed preimage `toBase ⁻¹' {closedPoint R}`. -/
public theorem specialFiberι_mem_preimage_closedPoint (z : (TauCeti.specialFiber R toBase).left) :
    TauCeti.specialFiberι R toBase z ∈ toBase ⁻¹' {closedPoint R} :=
  toBase_specialFiberι_apply R toBase z

/-- Underlying homeomorphism `↥(pullback toBase (Spec.map (CommRingCat.ofHom (residue R)))) ≃ₜ
(toBase ⁻¹' {closedPoint R})` obtained by restricting the closed embedding `TauCeti.specialFiberι R
toBase` onto its range `toBase ⁻¹' {closedPoint R}`. -/
public def pullbackResidueHomeomorphPreimage :
    ↥(pullback toBase (Spec.map (CommRingCat.ofHom (residue R)))) ≃ₜ
      (toBase ⁻¹' {closedPoint R} : Set X) :=
  (TauCeti.isClosedImmersion_specialFiberι R
    toBase).isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (TauCeti.range_specialFiberι R toBase))

/-- Canonical homeomorphism `(TauCeti.specialFiber R toBase).left ≃ₜ (toBase ⁻¹' {closedPoint R})`
obtained by restricting the closed embedding `TauCeti.specialFiberι R toBase` onto its range
`toBase ⁻¹' {closedPoint R}`. -/
public abbrev specialFiberHomeomorphPreimage :
    (TauCeti.specialFiber R toBase).left ≃ₜ (toBase ⁻¹' {closedPoint R} : Set X) :=
  pullbackResidueHomeomorphPreimage R toBase

/-- Explicit embedding-restriction formula for `specialFiberHomeomorphPreimage`. -/
public theorem specialFiberHomeomorphPreimage_def :
    specialFiberHomeomorphPreimage R toBase =
      (TauCeti.isClosedImmersion_specialFiberι R
        toBase).isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr (TauCeti.range_specialFiberι R toBase)) := by
  rw [specialFiberHomeomorphPreimage, pullbackResidueHomeomorphPreimage]

/-- Coercion to `X` of `specialFiberHomeomorphPreimage R toBase z` recovers `TauCeti.specialFiberι`.
-/
@[grind =]
public theorem specialFiberHomeomorphPreimage_apply_coe
    (z : (TauCeti.specialFiber R toBase).left) :
    ((specialFiberHomeomorphPreimage R toBase z : (toBase ⁻¹' {closedPoint R} : Set X)) : X) =
      TauCeti.specialFiberι R toBase z := by
  unfold specialFiberHomeomorphPreimage pullbackResidueHomeomorphPreimage; rfl

/-- Simp-normal form of `specialFiberHomeomorphPreimage_apply_coe`: coercion to `X` recovers the
first pullback projection along `residue R`. -/
@[simp, grind =]
public theorem pullbackResidueHomeomorphPreimage_apply_coe
    (z : ↥(pullback toBase (Spec.map (CommRingCat.ofHom (residue R))))) :
    ((pullbackResidueHomeomorphPreimage R toBase z : (toBase ⁻¹' {closedPoint R} : Set X)) : X) =
      pullback.fst toBase (Spec.map (CommRingCat.ofHom (residue R))) z := by
  unfold pullbackResidueHomeomorphPreimage; rfl

/-- Evaluation of `specialFiberHomeomorphPreimage` as a subtype element of `toBase ⁻¹'
{closedPoint R}`. -/
public theorem specialFiberHomeomorphPreimage_apply (z : (TauCeti.specialFiber R toBase).left) :
    specialFiberHomeomorphPreimage R toBase z =
      ⟨TauCeti.specialFiberι R toBase z, specialFiberι_mem_preimage_closedPoint R toBase z⟩ := by
  unfold specialFiberHomeomorphPreimage pullbackResidueHomeomorphPreimage; rfl

/-- Applying `TauCeti.specialFiberι` to `(specialFiberHomeomorphPreimage R toBase).symm x` recovers
`x`. -/
@[grind =]
public theorem specialFiberι_specialFiberHomeomorphPreimage_symm
    (x : (toBase ⁻¹' {closedPoint R} : Set X)) :
    TauCeti.specialFiberι R toBase ((specialFiberHomeomorphPreimage R toBase).symm x) = x :=
  congrArg Subtype.val ((specialFiberHomeomorphPreimage R toBase).apply_symm_apply x)

/-- Simp-normal form of `specialFiberι_specialFiberHomeomorphPreimage_symm`: applying the first
pullback projection along `residue R` to the inverse homeomorphism recovers `x`. -/
@[simp, grind =]
public theorem pullback_fst_pullbackResidueHomeomorphPreimage_symm
    (x : (toBase ⁻¹' {closedPoint R} : Set X)) :
    pullback.fst toBase (Spec.map (CommRingCat.ofHom (residue R)))
        ((pullbackResidueHomeomorphPreimage R toBase).symm x) = x :=
  congrArg Subtype.val ((pullbackResidueHomeomorphPreimage R toBase).apply_symm_apply x)

/-- Inverse of `specialFiberHomeomorphPreimage` on the image of `z` under
`TauCeti.specialFiberι`. -/
@[grind =]
public theorem specialFiberHomeomorphPreimage_symm_specialFiberι
    (z : (TauCeti.specialFiber R toBase).left) :
    (specialFiberHomeomorphPreimage R toBase).symm
        ⟨TauCeti.specialFiberι R toBase z, specialFiberι_mem_preimage_closedPoint R toBase z⟩ = z :=
  (specialFiberHomeomorphPreimage R toBase).symm_apply_apply z

/-- Simp-normal form of `specialFiberHomeomorphPreimage_symm_specialFiberι`: left inverse of
`pullbackResidueHomeomorphPreimage` on images of the first pullback projection. -/
@[simp, grind =]
public theorem pullbackResidueHomeomorphPreimage_symm_pullback_fst
    (z : ↥(pullback toBase (Spec.map (CommRingCat.ofHom (residue R))))) (hz) :
    (pullbackResidueHomeomorphPreimage R toBase).symm
        ⟨pullback.fst toBase (Spec.map (CommRingCat.ofHom (residue R))) z, hz⟩ = z :=
  (pullbackResidueHomeomorphPreimage R toBase).symm_apply_apply z

/-- The special fiber `(TauCeti.specialFiber R toBase).left` is empty if and only if the closed
preimage `toBase ⁻¹' {closedPoint R}` is empty. -/
public theorem isEmpty_specialFiber_iff :
    IsEmpty (TauCeti.specialFiber R toBase).left ↔ toBase ⁻¹' {closedPoint R} = ∅ := by
  rw [(specialFiberHomeomorphPreimage R toBase).toEquiv.isEmpty_congr, Set.isEmpty_coe_sort]

/-- The special fiber `(TauCeti.specialFiber R toBase).left` is nonempty if and only if the closed
preimage `toBase ⁻¹' {closedPoint R}` is nonempty. -/
public theorem nonempty_specialFiber_iff :
    Nonempty (TauCeti.specialFiber R toBase).left ↔ (toBase ⁻¹' {closedPoint R}).Nonempty := by
  rw [(specialFiberHomeomorphPreimage R toBase).toEquiv.nonempty_congr, Set.nonempty_coe_sort]

/-- The special fiber `(TauCeti.specialFiber R toBase).left` is a preconnected topological space if
and only if `toBase ⁻¹' {closedPoint R}` is a preconnected subset of `X`. -/
public theorem preconnectedSpace_specialFiber_iff :
    PreconnectedSpace (TauCeti.specialFiber R toBase).left ↔
      _root_.IsPreconnected (toBase ⁻¹' {closedPoint R}) := by
  let h := specialFiberHomeomorphPreimage R toBase
  rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_univ, preconnectedSpace_iff_univ,
    ← h.isPreconnected_image, Set.image_univ, h.surjective.range_eq]

/-- The special fiber `(TauCeti.specialFiber R toBase).left` is a connected topological space if and
only if `toBase ⁻¹' {closedPoint R}` is a connected subset of `X`. -/
public theorem connectedSpace_specialFiber_iff :
    ConnectedSpace (TauCeti.specialFiber R toBase).left ↔
      _root_.IsConnected (toBase ⁻¹' {closedPoint R}) := by
  let h := specialFiberHomeomorphPreimage R toBase
  rw [isConnected_iff_connectedSpace]
  exact ⟨fun _ ↦ h.surjective.connectedSpace h.continuous,
    fun _ ↦ h.symm.surjective.connectedSpace h.symm.continuous⟩

/-- The special fiber `(TauCeti.specialFiber R toBase).left` is an irreducible topological space if
and only if `toBase ⁻¹' {closedPoint R}` is an irreducible subset of `X`. -/
public theorem irreducibleSpace_specialFiber_iff :
    IrreducibleSpace (TauCeti.specialFiber R toBase).left ↔
      IsIrreducible (toBase ⁻¹' {closedPoint R}) := by
  let h := specialFiberHomeomorphPreimage R toBase
  rw [isIrreducible_iff_irreducibleSpace]
  exact ⟨fun _ ↦ h.surjective.irreducibleSpace h.continuous,
    fun _ ↦ h.symm.surjective.irreducibleSpace h.symm.continuous⟩

/-- The special fiber `(TauCeti.specialFiber R toBase).left` is quasi-compact if and only if the
closed preimage `toBase ⁻¹' {closedPoint R}` is a quasi-compact subset of `X`. -/
public theorem compactSpace_specialFiber_iff :
    CompactSpace (TauCeti.specialFiber R toBase).left ↔
      IsCompact (toBase ⁻¹' {closedPoint R}) := by
  let h := specialFiberHomeomorphPreimage R toBase
  rw [isCompact_iff_compactSpace]
  exact ⟨fun _ ↦ h.compactSpace, fun _ ↦ h.symm.compactSpace⟩

/-- Whenever the total space `X` is quasi-compact, its special fiber `(TauCeti.specialFiber R
toBase).left` is quasi-compact. -/
public theorem compactSpace_specialFiber [CompactSpace X] :
    CompactSpace (TauCeti.specialFiber R toBase).left :=
  (compactSpace_specialFiber_iff R toBase).mpr
    (isClosed_preimage_closedPoint R toBase).isCompact
end SubspaceHomeomorphism

/-! ### Nonemptiness and surjectivity for closed morphisms over local rings -/

section ClosedMorphisms

section LocalRingBase
variable (R : Type u) [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- Unconditionally on `toBase : X ⟶ Spec (.of R)`, nonemptiness of the special fiber implies
nonemptiness of the total space `X`. -/
public theorem nonempty_of_nonempty_specialFiber
    (h : Nonempty (TauCeti.specialFiber R toBase).left) :
    Nonempty X :=
  h.map (TauCeti.specialFiberι R toBase)

/-- If `toBase : X ⟶ Spec (.of R)` is a closed map on underlying topological spaces over a local
ring `R`, then the special fiber `(TauCeti.specialFiber R toBase).left` is nonempty if and only if
`X` is nonempty. -/
public theorem nonempty_specialFiber_iff_of_isClosedMap (hc : IsClosedMap toBase) :
    Nonempty (TauCeti.specialFiber R toBase).left ↔ Nonempty X := by
  refine ⟨nonempty_of_nonempty_specialFiber R toBase, fun ⟨x⟩ ↦ ?_⟩
  have hcl : IsClosed (Set.range toBase) := hc.isClosed_range
  have hmem : (closedPoint R : Spec (.of R)) ∈ Set.range toBase :=
    (PaperLib.IsLocalRing.nonempty_iff_closedPoint_mem_of_isClosed hcl).mp
      ⟨toBase x, Set.mem_range_self x⟩
  rcases hmem with ⟨x₀, hx₀⟩
  exact (nonempty_specialFiber_iff R toBase).mpr ⟨x₀, hx₀⟩

/-- If `toBase : X ⟶ Spec (.of R)` is a closed map on underlying topological spaces over a local
ring `R`, then the special fiber `(TauCeti.specialFiber R toBase).left` is empty if and only if `X`
is empty. -/
public theorem isEmpty_specialFiber_iff_of_isClosedMap (hc : IsClosedMap toBase) :
    IsEmpty (TauCeti.specialFiber R toBase).left ↔ IsEmpty X := by
  rw [← not_nonempty_iff, ← not_nonempty_iff, nonempty_specialFiber_iff_of_isClosedMap R toBase hc]

/-- For a universally closed morphism `toBase : X ⟶ Spec (.of R)` over a local ring `R`, the
special fiber is nonempty if and only if `X` is nonempty. -/
public theorem nonempty_specialFiber_iff_of_universallyClosed [UniversallyClosed toBase] :
    Nonempty (TauCeti.specialFiber R toBase).left ↔ Nonempty X :=
  nonempty_specialFiber_iff_of_isClosedMap R toBase toBase.isClosedMap

/-- For a universally closed morphism `toBase : X ⟶ Spec (.of R)` over a local ring `R`, the
special fiber is empty if and only if `X` is empty. -/
public theorem isEmpty_specialFiber_iff_of_universallyClosed [UniversallyClosed toBase] :
    IsEmpty (TauCeti.specialFiber R toBase).left ↔ IsEmpty X :=
  isEmpty_specialFiber_iff_of_isClosedMap R toBase toBase.isClosedMap

/-- For a proper morphism `toBase : X ⟶ Spec (.of R)` over a local ring `R`, the special fiber
is nonempty if and only if `X` is nonempty. -/
public theorem nonempty_specialFiber_iff_of_isProper [IsProper toBase] :
    Nonempty (TauCeti.specialFiber R toBase).left ↔ Nonempty X :=
  nonempty_specialFiber_iff_of_universallyClosed R toBase

/-- For a proper morphism `toBase : X ⟶ Spec (.of R)` over a local ring `R`, the special fiber
is empty if and only if `X` is empty. -/
public theorem isEmpty_specialFiber_iff_of_isProper [IsProper toBase] :
    IsEmpty (TauCeti.specialFiber R toBase).left ↔ IsEmpty X :=
  isEmpty_specialFiber_iff_of_universallyClosed R toBase

/-- For a finite morphism `toBase : X ⟶ Spec (.of R)` over a local ring `R`, the special fiber
is nonempty if and only if `X` is nonempty. -/
public theorem nonempty_specialFiber_iff_of_isFinite [IsFinite toBase] :
    Nonempty (TauCeti.specialFiber R toBase).left ↔ Nonempty X :=
  nonempty_specialFiber_iff_of_universallyClosed R toBase

/-- For a finite morphism `toBase : X ⟶ Spec (.of R)` over a local ring `R`, the special fiber
is empty if and only if `X` is empty. -/
public theorem isEmpty_specialFiber_iff_of_isFinite [IsFinite toBase] :
    IsEmpty (TauCeti.specialFiber R toBase).left ↔ IsEmpty X :=
  isEmpty_specialFiber_iff_of_universallyClosed R toBase
end LocalRingBase

section ProperSpecialFiberComponents
variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X] [IsProper toBase]

namespace Scheme.Hom

/-- For a proper Noetherian integral scheme `X` over a local ring `R` of Krull dimension at most
one whose generic point does not map to `closedPoint R`, the finite set of codimension-one
points of `X` lying in the special fiber is nonempty. -/
public theorem nonempty_specialFiberComponents_of_isProper
    (hη : toBase (genericPoint X) ≠ closedPoint R) :
    (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset.Nonempty := by
  have hsf : Nonempty (TauCeti.specialFiber R toBase).left :=
    (nonempty_specialFiber_iff_of_isProper R toBase).mpr inferInstance
  obtain ⟨x₀, hx₀⟩ := (nonempty_specialFiber_iff R toBase).mp hsf
  rw [← toBase.biUnion_closure_eq_preimage_closedPoint hη] at hx₀
  obtain ⟨η, hη_mem, -⟩ := Set.mem_iUnion₂.mp hx₀
  exact ⟨η, (Set.Finite.mem_toFinset _).mpr hη_mem⟩

end Scheme.Hom
end ProperSpecialFiberComponents

section DomainGenericRange
variable (R : Type u) [CommRing R] [IsDomain R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- If `X` is nonempty and flat over an integral domain `R`, then `genericPoint (Spec (.of R))`
lies in `Set.range toBase` by flat going-down (`Flat.generalizingMap`). -/
public theorem genericPoint_mem_range_of_flat [Nonempty X] [Flat toBase] :
    genericPoint (Spec (.of R)) ∈ Set.range toBase := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨x', _, hx'⟩ := Flat.generalizingMap toBase (genericPoint_specializes (toBase x))
  exact ⟨x', hx'⟩

/-- Over an integral domain `R` with fraction field `K`, if the generic fiber
`(TauCeti.genericFiber R K toBase).left` is nonempty, then `genericPoint (Spec (.of R))` belongs to
`Set.range toBase`. -/
public theorem genericPoint_mem_range_of_nonempty_genericFiber (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] (hK : Nonempty (TauCeti.genericFiber R K toBase).left) :
    genericPoint (Spec (.of R)) ∈ Set.range toBase := by
  obtain ⟨z⟩ := hK
  have hz : toBase (TauCeti.genericFiberι R K toBase z) ∈
      ({genericPoint (Spec (.of R))} : Set _) := by
    rw [← Set.mem_preimage, ← toBase.range_fiberι,
      ← TauCeti.genericFiberIsoFiberGenericPoint_hom_fiberι (R := .of R) (K := K) toBase,
      Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  exact ⟨TauCeti.genericFiberι R K toBase z, Set.mem_singleton_iff.mp hz⟩

/-- Over an integral domain `R`, a closed morphism `toBase : X ⟶ Spec (.of R)` is surjective if
and only if its range contains `genericPoint (Spec (.of R))`. -/
public theorem surjective_iff_genericPoint_mem_range_of_isClosedMap (hc : IsClosedMap toBase) :
    Function.Surjective toBase ↔ genericPoint (Spec (.of R)) ∈ Set.range toBase := by
  rw [← Set.range_eq_univ,
    PaperLib.IsLocalRing.eq_univ_iff_genericPoint_mem_of_isClosed hc.isClosed_range]

/-- Over an integral domain `R`, a universally closed morphism `toBase : X ⟶ Spec (.of R)` is
surjective if and only if its range contains `genericPoint (Spec (.of R))`. -/
public theorem surjective_iff_genericPoint_mem_range_of_universallyClosed
    [UniversallyClosed toBase] :
    Function.Surjective toBase ↔ genericPoint (Spec (.of R)) ∈ Set.range toBase :=
  surjective_iff_genericPoint_mem_range_of_isClosedMap R toBase toBase.isClosedMap

/-- Over an integral domain `R`, a proper morphism `toBase : X ⟶ Spec (.of R)` is surjective if
and only if its range contains `genericPoint (Spec (.of R))`. -/
public theorem surjective_iff_genericPoint_mem_range_of_isProper [IsProper toBase] :
    Function.Surjective toBase ↔ genericPoint (Spec (.of R)) ∈ Set.range toBase :=
  surjective_iff_genericPoint_mem_range_of_universallyClosed R toBase

/-- Over an integral domain `R`, every closed flat morphism from a nonempty scheme `X` to `Spec
(.of R)` is surjective. -/
public theorem surjective_of_isClosedMap_of_flat [Nonempty X] [Flat toBase]
    (hc : IsClosedMap toBase) :
    Function.Surjective toBase :=
  (surjective_iff_genericPoint_mem_range_of_isClosedMap R toBase hc).mpr
    (genericPoint_mem_range_of_flat R toBase)

/-- Over an integral domain `R` with fraction field `K`, if `toBase` is a closed map and the
generic fiber `(TauCeti.genericFiber R K toBase).left` is nonempty, then `toBase` is surjective.
-/
public theorem surjective_of_isClosedMap_of_nonempty_genericFiber (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (hc : IsClosedMap toBase)
    (hK : Nonempty (TauCeti.genericFiber R K toBase).left) :
    Function.Surjective toBase :=
  (surjective_iff_genericPoint_mem_range_of_isClosedMap R toBase hc).mpr
    (genericPoint_mem_range_of_nonempty_genericFiber R toBase K hK)
end DomainGenericRange

section LocalDomainSurjectivity
variable (R : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- Over a local integral domain `R`, every closed flat morphism from a nonempty scheme `X` to
`Spec (.of R)` has nonempty special fiber. -/
public theorem nonempty_specialFiber_of_isClosedMap_of_flat [Nonempty X] [Flat toBase]
    (hc : IsClosedMap toBase) :
    Nonempty (TauCeti.specialFiber R toBase).left := by
  obtain ⟨x, hx⟩ := surjective_of_isClosedMap_of_flat R toBase hc (closedPoint R)
  exact (nonempty_specialFiber_iff R toBase).mpr ⟨x, hx⟩

/-- Over a local integral domain `R`, every closed flat morphism from a nonempty scheme `X` to
`Spec (.of R)` is surjective and has nonempty special fiber. -/
public theorem surjective_and_nonempty_specialFiber_of_isClosedMap_of_flat
    [Nonempty X] [Flat toBase] (hc : IsClosedMap toBase) :
    Function.Surjective toBase ∧ Nonempty (TauCeti.specialFiber R toBase).left :=
  ⟨surjective_of_isClosedMap_of_flat R toBase hc,
    nonempty_specialFiber_of_isClosedMap_of_flat R toBase hc⟩

/-- Over a local integral domain `R`, every universally closed flat morphism from a nonempty
scheme `X` to `Spec (.of R)` is surjective and has nonempty special fiber. -/
public theorem surjective_and_nonempty_specialFiber_of_universallyClosed_of_flat [Nonempty X]
    [Flat toBase] [UniversallyClosed toBase] :
    Function.Surjective toBase ∧ Nonempty (TauCeti.specialFiber R toBase).left :=
  surjective_and_nonempty_specialFiber_of_isClosedMap_of_flat R toBase toBase.isClosedMap

/-- Over a local integral domain `R`, every proper flat morphism from a nonempty scheme `X` to
`Spec (.of R)` is surjective and has nonempty special fiber. -/
public theorem surjective_and_nonempty_specialFiber_of_isProper_of_flat [Nonempty X] [Flat toBase]
    [IsProper toBase] :
    Function.Surjective toBase ∧ Nonempty (TauCeti.specialFiber R toBase).left :=
  surjective_and_nonempty_specialFiber_of_universallyClosed_of_flat R toBase

/-- Over a local integral domain `R` with fraction field `K`, if `toBase` is a closed map and
the generic fiber `(TauCeti.genericFiber R K toBase).left` is nonempty, then the special fiber
`(TauCeti.specialFiber R toBase).left` is nonempty. -/
public theorem nonempty_specialFiber_of_isClosedMap_of_nonempty_genericFiber (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (hc : IsClosedMap toBase)
    (hK : Nonempty (TauCeti.genericFiber R K toBase).left) :
    Nonempty (TauCeti.specialFiber R toBase).left := by
  obtain ⟨x, hx⟩ := surjective_of_isClosedMap_of_nonempty_genericFiber R toBase K hc hK
    (closedPoint R)
  exact (nonempty_specialFiber_iff R toBase).mpr ⟨x, hx⟩

/-- Over a local integral domain `R` with fraction field `K`, if `toBase` is a closed map and
the generic fiber `(TauCeti.genericFiber R K toBase).left` is nonempty, then `toBase` is surjective
and the special fiber `(TauCeti.specialFiber R toBase).left` is nonempty. -/
public theorem surjective_and_nonempty_specialFiber_of_isClosedMap_of_nonempty_genericFiber
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] (hc : IsClosedMap toBase)
    (hK : Nonempty (TauCeti.genericFiber R K toBase).left) :
    Function.Surjective toBase ∧ Nonempty (TauCeti.specialFiber R toBase).left :=
  ⟨surjective_of_isClosedMap_of_nonempty_genericFiber R toBase K hc hK,
    nonempty_specialFiber_of_isClosedMap_of_nonempty_genericFiber R toBase K hc hK⟩

/-- Over a local integral domain `R` with fraction field `K`, if `toBase` is universally closed
and the generic fiber `(TauCeti.genericFiber R K toBase).left` is nonempty, then `toBase` is
surjective and the special fiber `(TauCeti.specialFiber R toBase).left` is nonempty. -/
public theorem surjective_and_nonempty_specialFiber_of_universallyClosed_of_nonempty_genericFiber
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] [UniversallyClosed toBase]
    (hK : Nonempty (TauCeti.genericFiber R K toBase).left) :
    Function.Surjective toBase ∧ Nonempty (TauCeti.specialFiber R toBase).left :=
  surjective_and_nonempty_specialFiber_of_isClosedMap_of_nonempty_genericFiber R toBase K
    toBase.isClosedMap hK

/-- Over a local integral domain `R` with fraction field `K`, if `toBase` is proper and the
generic fiber `(TauCeti.genericFiber R K toBase).left` is nonempty, then `toBase` is surjective and
the special fiber `(TauCeti.specialFiber R toBase).left` is nonempty. -/
public theorem surjective_and_nonempty_specialFiber_of_isProper_of_nonempty_genericFiber
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] [IsProper toBase]
    (hK : Nonempty (TauCeti.genericFiber R K toBase).left) :
    Function.Surjective toBase ∧ Nonempty (TauCeti.specialFiber R toBase).left :=
  surjective_and_nonempty_specialFiber_of_universallyClosed_of_nonempty_genericFiber R toBase K hK
end LocalDomainSurjectivity

end ClosedMorphisms

/-! ### Affine coordinate presentation and Nakayama nonemptiness of special fibers -/

section AffineSpecialFiber
variable (R A : Type u) [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]

/-- Canonical `R`-algebra homomorphism `ResidueField R →ₐ[R] A ⧸ Ideal.map (algebraMap R A) 𝔪_R`
induced on the residue field by `algebraMap R A`. -/
public def specialFiberResidueToQuotient :
    ResidueField R →ₐ[R] A ⧸ Ideal.map (algebraMap R A) (maximalIdeal R) where
  toRingHom := Ideal.Quotient.lift (maximalIdeal R)
    ((Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R))).comp (algebraMap R A))
    fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap R A) hr)
  commutes' _ := rfl

/-- Evaluation of `specialFiberResidueToQuotient R A` on the residue class `residue R r`. -/
@[simp, grind =]
public theorem specialFiberResidueToQuotient_residue (r : R) :
    specialFiberResidueToQuotient R A (residue R r) =
      Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R)) (algebraMap R A r) := by
  unfold specialFiberResidueToQuotient; rfl

/-- Explicit ring isomorphism `A ⊗[R] ResidueField R ≃+* A ⧸ Ideal.map (algebraMap R A)
(maximalIdeal R)` sending `a ⊗ₜ residue R r` to `Ideal.Quotient.mk _ (algebraMap R A r * a)`
with inverse sending `Ideal.Quotient.mk _ a` to `a ⊗ₜ 1`. -/
public def specialFiberTensorEquivQuotient :
    A ⊗[R] ResidueField R ≃+* A ⧸ Ideal.map (algebraMap R A) (maximalIdeal R) :=
  RingEquiv.ofRingHom
    (Algebra.TensorProduct.lift
      (Ideal.Quotient.mkₐ R (Ideal.map (algebraMap R A) (maximalIdeal R)))
      (specialFiberResidueToQuotient R A)
      fun _ _ ↦ Commute.all _ _).toRingHom
    (Ideal.Quotient.lift (Ideal.map (algebraMap R A) (maximalIdeal R))
      Algebra.TensorProduct.includeLeftRingHom fun x hx ↦ by
        refine Submodule.span_induction ?_ (map_zero _)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
          (fun a y _ hy ↦ by rw [smul_eq_mul, map_mul, hy, mul_zero]) hx
        rintro _ ⟨r, hr, rfl⟩
        calc Algebra.TensorProduct.includeLeftRingHom (algebraMap R A r)
            = (r • (1 : A)) ⊗ₜ[R] (1 : ResidueField R) := by rw [Algebra.smul_def, mul_one]; rfl
          _ = (1 : A) ⊗ₜ[R] (r • (1 : ResidueField R)) := TensorProduct.smul_tmul _ _ _
          _ = 0 := by
            have h0 : (r • (1 : ResidueField R)) = 0 := by
              rw [Algebra.smul_def, mul_one, ResidueField.algebraMap_eq, residue_eq_zero_iff]
              exact hr
            rw [h0, TensorProduct.tmul_zero])
    (RingHom.ext fun q ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      simp only [RingHom.comp_apply, RingHom.id_apply, Ideal.Quotient.lift_mk]
      change Ideal.Quotient.mk _ a * specialFiberResidueToQuotient R A 1 = _
      rw [map_one, mul_one])
    (RingHom.ext fun z ↦ by
      refine TensorProduct.inductionOn z (fun a y ↦ ?_)
        (fun u v hu hv ↦ by simp only [map_add] at hu hv ⊢; rw [hu, hv])
      obtain ⟨r, rfl⟩ := residue_surjective y
      simp only [RingHom.comp_apply, RingHom.id_apply]
      have hphi : (Algebra.TensorProduct.lift
          (Ideal.Quotient.mkₐ R (Ideal.map (algebraMap R A) (maximalIdeal R)))
          (specialFiberResidueToQuotient R A)
          fun _ _ ↦ Commute.all _ _).toRingHom (a ⊗ₜ[R] residue R r) =
          Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R))
            (algebraMap R A r * a) := by
        change Ideal.Quotient.mk _ a * specialFiberResidueToQuotient R A (residue R r) = _
        rw [specialFiberResidueToQuotient_residue, ← map_mul, mul_comm]
      rw [hphi, Ideal.Quotient.lift_mk]
      calc Algebra.TensorProduct.includeLeftRingHom (algebraMap R A r * a)
          = (r • a) ⊗ₜ[R] (1 : ResidueField R) := by rw [Algebra.smul_def]; rfl
        _ = a ⊗ₜ[R] (r • (1 : ResidueField R)) := TensorProduct.smul_tmul _ _ _
        _ = a ⊗ₜ[R] residue R r := by
          rw [Algebra.smul_def, mul_one, ResidueField.algebraMap_eq])

/-- Explicit underlying ring homomorphism of `specialFiberTensorEquivQuotient`. -/
public theorem specialFiberTensorEquivQuotient_def :
    (specialFiberTensorEquivQuotient R A).toRingHom =
      (Algebra.TensorProduct.lift
        (Ideal.Quotient.mkₐ R (Ideal.map (algebraMap R A) (maximalIdeal R)))
        (specialFiberResidueToQuotient R A)
        fun _ _ ↦ Commute.all _ _).toRingHom := by
  unfold specialFiberTensorEquivQuotient; rfl

/-- Evaluation of `specialFiberTensorEquivQuotient R A` on a pure tensor
`a ⊗ₜ[R] residue R r`. -/
@[simp, grind =]
public theorem specialFiberTensorEquivQuotient_tmul (a : A) (r : R) :
    specialFiberTensorEquivQuotient R A (a ⊗ₜ[R] residue R r) =
      Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R)) (algebraMap R A r * a) := by
  change Ideal.Quotient.mk _ a * specialFiberResidueToQuotient R A (residue R r) = _
  rw [specialFiberResidueToQuotient_residue, ← map_mul, mul_comm]

/-- Evaluation of `(specialFiberTensorEquivQuotient R A).symm` on the quotient class of `a`. -/
@[simp, grind =]
public theorem specialFiberTensorEquivQuotient_symm_mk (a : A) :
    (specialFiberTensorEquivQuotient R A).symm
        (Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R)) a) =
      a ⊗ₜ[R] 1 := by
  unfold specialFiberTensorEquivQuotient; rfl

/-- The quotient spectrum `Spec (A ⧸ 𝔪_R A)` forms a pullback square of `Spec A ⟶ Spec R` along
`Spec (ResidueField R) ⟶ Spec R`. -/
public theorem isPullback_specSpecialFiberQuotient :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R)))))
      (Spec.map (CommRingCat.ofHom (specialFiberResidueToQuotient R A).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))) := by
  let e : Spec (.of (A ⊗[R] ResidueField R)) ≅
      Spec (.of (A ⧸ Ideal.map (algebraMap R A) (maximalIdeal R))) :=
    Scheme.Spec.mapIso (specialFiberTensorEquivQuotient R A).symm.toCommRingCatIso.op
  have hp : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] ResidueField R))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        ResidueField R →ₐ[R] A ⊗[R] ResidueField R).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))) :=
    (IsPullback.of_hasPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))).of_iso
      (pullbackSpecIso R A (ResidueField R)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (pullbackSpecIso_hom_fst' R A (ResidueField R)).symm)
      ((Category.comp_id _).trans (pullbackSpecIso_hom_snd R A (ResidueField R)).symm)
      (by simp) (by simp)
  refine hp.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]; dsimp [e]; rw [← Spec.map_comp]; congr 1
  · rw [Iso.refl_hom, Category.comp_id]; dsimp [e]; rw [← Spec.map_comp]; congr 1
    ext x
    obtain ⟨r, rfl⟩ := residue_surjective x
    change (1 : A) ⊗ₜ[R] residue R r =
      (specialFiberTensorEquivQuotient R A).symm
        ((specialFiberResidueToQuotient R A).toRingHom (residue R r))
    apply (specialFiberTensorEquivQuotient R A).injective
    rw [RingEquiv.apply_symm_apply, specialFiberTensorEquivQuotient_tmul, mul_one]
    rfl

/-- Canonical isomorphism of schemes between the special fiber of `Spec A ⟶ Spec R` over a local
ring `R` and `Spec (A ⧸ Ideal.map (algebraMap R A) (maximalIdeal R))`. -/
public def specSpecialFiberIsoQuotient :
    (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R A)))).left ≅
      Spec (.of (A ⧸ Ideal.map (algebraMap R A) (maximalIdeal R))) :=
  (TauCeti.isPullback_specialFiber R
    (Spec.map (CommRingCat.ofHom (algebraMap R A)))).isoIsPullback _ _
    (isPullback_specSpecialFiberQuotient R A)

/-- Characterization of `specSpecialFiberIsoQuotient` via `isPullback_specSpecialFiberQuotient`. -/
public theorem specSpecialFiberIsoQuotient_def :
    specSpecialFiberIsoQuotient R A =
      (TauCeti.isPullback_specialFiber R
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))).isoIsPullback _ _
        (isPullback_specSpecialFiberQuotient R A) := by
  unfold specSpecialFiberIsoQuotient; rfl

/-- Composing `(specSpecialFiberIsoQuotient R A).hom` with the closed immersion `Spec (A ⧸ 𝔪_R
A) ⟶ Spec A` recovers `TauCeti.specialFiberι`. -/
@[reassoc (attr := simp)]
public theorem specSpecialFiberIsoQuotient_hom_ι :
    (specSpecialFiberIsoQuotient R A).hom ≫
        Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R)))) =
      TauCeti.specialFiberι R (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  (TauCeti.isPullback_specialFiber R _).isoIsPullback_hom_fst _ _
    (isPullback_specSpecialFiberQuotient R A)

/-- Composing `(specSpecialFiberIsoQuotient R A).inv` with `TauCeti.specialFiberι` recovers the
quotient spectrum morphism `Spec (A ⧸ 𝔪_R A) ⟶ Spec A`. -/
@[reassoc (attr := simp)]
public theorem specSpecialFiberIsoQuotient_inv_specialFiberι :
    (specSpecialFiberIsoQuotient R A).inv ≫
        TauCeti.specialFiberι R (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R)))) :=
  (TauCeti.isPullback_specialFiber R _).isoIsPullback_inv_fst _ _
    (isPullback_specSpecialFiberQuotient R A)

variable {R} in
/-- Principal-maximal-ideal variant of `specSpecialFiberIsoQuotient`: when `maximalIdeal R =
Ideal.span {π}`, `(Spec A)_s` is canonically isomorphic to `Spec (A ⧸ Ideal.span {algebraMap R A
π})`. -/
public def specSpecialFiberIsoQuotientSpan {π : R} (hπ : maximalIdeal R = Ideal.span {π}) :
    (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R A)))).left ≅
      Spec (.of (A ⧸ Ideal.span {algebraMap R A π})) :=
  specSpecialFiberIsoQuotient R A ≪≫
    Scheme.Spec.mapIso
      (Ideal.quotEquivOfEq
        (by rw [hπ, Ideal.map_span, Set.image_singleton])).symm.toCommRingCatIso.op

variable {R} in
/-- Explicit composition formula for `specSpecialFiberIsoQuotientSpan`. -/
public theorem specSpecialFiberIsoQuotientSpan_def {π : R}
    (hπ : maximalIdeal R = Ideal.span {π}) :
    specSpecialFiberIsoQuotientSpan A hπ =
      specSpecialFiberIsoQuotient R A ≪≫
        Scheme.Spec.mapIso
          (Ideal.quotEquivOfEq
            (by rw [hπ, Ideal.map_span, Set.image_singleton])).symm.toCommRingCatIso.op := by
  unfold specSpecialFiberIsoQuotientSpan; rfl

variable {R} in
/-- Compatibility of `(specSpecialFiberIsoQuotientSpan A hπ).hom` with
`TauCeti.specialFiberι`. -/
@[reassoc (attr := simp)]
public theorem specSpecialFiberIsoQuotientSpan_hom_ι {π : R}
    (hπ : maximalIdeal R = Ideal.span {π}) :
    (specSpecialFiberIsoQuotientSpan A hπ).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {algebraMap R A π}))) =
      TauCeti.specialFiberι R (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  rw [specSpecialFiberIsoQuotientSpan_def, Iso.trans_hom, Category.assoc]
  have hmap : (Scheme.Spec.mapIso
        (Ideal.quotEquivOfEq
          (by rw [hπ, Ideal.map_span, Set.image_singleton])).symm.toCommRingCatIso.op).hom ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {algebraMap R A π}))) =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.map (algebraMap R A) (maximalIdeal R)))) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
  rw [hmap, specSpecialFiberIsoQuotient_hom_ι]

variable {R} in
/-- Compatibility of `(specSpecialFiberIsoQuotientSpan A hπ).inv` with
`TauCeti.specialFiberι`. -/
@[reassoc (attr := simp)]
public theorem specSpecialFiberIsoQuotientSpan_inv_specialFiberι {π : R}
    (hπ : maximalIdeal R = Ideal.span {π}) :
    (specSpecialFiberIsoQuotientSpan A hπ).inv ≫
        TauCeti.specialFiberι R (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {algebraMap R A π}))) := by
  rw [Iso.inv_comp_eq, specSpecialFiberIsoQuotientSpan_hom_ι]

/-- The special fiber of `Spec A ⟶ Spec R` is empty if and only if the extended ideal `Ideal.map
(algebraMap R A) (maximalIdeal R)` equals `⊤`. -/
public theorem isEmpty_specSpecialFiber_iff :
    IsEmpty (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R A)))).left ↔
      Ideal.map (algebraMap R A) (maximalIdeal R) = ⊤ := by
  rw [(Scheme.homeoOfIso (specSpecialFiberIsoQuotient R A)).toEquiv.isEmpty_congr]
  change IsEmpty (PrimeSpectrum (A ⧸ Ideal.map (algebraMap R A) (maximalIdeal R))) ↔ _
  rw [PrimeSpectrum.isEmpty_iff_subsingleton, Ideal.Quotient.subsingleton_iff]

/-- The special fiber of `Spec A ⟶ Spec R` is nonempty if and only if the extended ideal
`Ideal.map (algebraMap R A) (maximalIdeal R)` is a proper ideal (`≠ ⊤`). -/
public theorem nonempty_specSpecialFiber_iff :
    Nonempty (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R A)))).left ↔
      Ideal.map (algebraMap R A) (maximalIdeal R) ≠ ⊤ := by
  rw [← not_isEmpty_iff, isEmpty_specSpecialFiber_iff]

/-- **Nakayama's lemma for extended maximal ideals.** For a module-finite commutative
`R`-algebra `A` over a local ring `R`, `Ideal.map (algebraMap R A) (maximalIdeal R) = ⊤` if and
only if `A` is the zero ring (`Subsingleton A`). -/
public theorem ideal_map_maximalIdeal_eq_top_iff_subsingleton [Module.Finite R A] :
    Ideal.map (algebraMap R A) (maximalIdeal R) = ⊤ ↔ Subsingleton A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ Subsingleton.elim _ _⟩
  have htop : (⊤ : Submodule R A) ≤ maximalIdeal R • (⊤ : Submodule R A) := by
    rw [Ideal.smul_top_eq_map, h]
    exact le_rfl
  have hjac : maximalIdeal R ≤ Ring.jacobson R := by
    have hle := maximalIdeal_le_jacobson (⊥ : Ideal R)
    rwa [Ideal.jacobson_bot] at hle
  have hbot : (⊤ : Submodule R A) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal R) ⊤ Module.Finite.fg_top htop hjac
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top)
  have hy : y = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_top)
  exact hx.trans hy.symm

/-- For a module-finite commutative `R`-algebra `A` over a local ring `R`, the special fiber of
`Spec A ⟶ Spec R` is empty if and only if `Subsingleton A`. -/
public theorem isEmpty_specSpecialFiber_iff_subsingleton [Module.Finite R A] :
    IsEmpty (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R A)))).left ↔
      Subsingleton A := by
  rw [isEmpty_specSpecialFiber_iff, ideal_map_maximalIdeal_eq_top_iff_subsingleton R A]

/-- **Nakayama nonemptiness of affine special fibers.** For a module-finite commutative
`R`-algebra `A` over a local ring `R`, the special fiber of `Spec A ⟶ Spec R` is nonempty if and
only if `Nontrivial A`. -/
public theorem nonempty_specSpecialFiber_iff_nontrivial [Module.Finite R A] :
    Nonempty (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R A)))).left ↔
      Nontrivial A := by
  rw [nonempty_specSpecialFiber_iff, ne_eq, ideal_map_maximalIdeal_eq_top_iff_subsingleton R A,
    not_subsingleton_iff_nontrivial]
end AffineSpecialFiber

/-! ### Self-fibers, localization emptiness, and `PowerSeries k` witnesses -/

section GeneralSpecialFiberWitnesses

section LocalRingFibers
variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- For any local commutative ring `R`, the special fiber of the identity morphism
`Spec (.of R) ⟶ Spec (.of R)` is canonically isomorphic to `Spec (.of (ResidueField R))`. -/
public def specSpecialFiberSelfIsoResidueField :
    (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R R)))).left ≅
      Spec (.of (ResidueField R)) :=
  specSpecialFiberIsoQuotient R R ≪≫
    Scheme.Spec.mapIso
      (Ideal.quotEquivOfEq
        (by rw [Algebra.algebraMap_self, Ideal.map_id])).symm.toCommRingCatIso.op

/-- For any local commutative ring `R`, the special fiber of `Spec (.of R) ⟶ Spec (.of R)` is
nonempty. -/
public theorem nonempty_specSpecialFiber_self :
    Nonempty (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R R)))).left :=
  (nonempty_specSpecialFiber_iff_nontrivial R R).mpr inferInstance

/-- For any local commutative ring `R`, the special fiber of `Spec (.of R) ⟶ Spec (.of R)` is a
connected topological space. -/
public theorem connectedSpace_specSpecialFiber_self :
    ConnectedSpace
      (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R R)))).left := by
  let h := Scheme.homeoOfIso (specSpecialFiberSelfIsoResidueField R).symm
  exact h.surjective.connectedSpace h.continuous

/-- For any local commutative ring `R`, the special fiber of `Spec (.of R) ⟶ Spec (.of R)` is a
reduced scheme. -/
public theorem isReduced_specSpecialFiber_self :
    IsReduced (TauCeti.specialFiber R (Spec.map (CommRingCat.ofHom (algebraMap R R)))).left :=
  (ObjectProperty.prop_iff_of_iso (IsReduced ·)
    (specSpecialFiberSelfIsoResidueField R)).mpr inferInstance

end LocalRingFibers

/-- When the maximal ideal of a local commutative ring `R` is generated by a single element `π`,
localizing away from `π` produces an empty special fiber. -/
public theorem isEmpty_specSpecialFiber_localizationAway {R : Type u} [CommRing R] [IsLocalRing R]
    {π : R} (hπ : maximalIdeal R = Ideal.span {π}) :
    IsEmpty (TauCeti.specialFiber R
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away π))))).left := by
  rw [isEmpty_specSpecialFiber_iff, hπ, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_eq_top]
  exact IsLocalization.Away.algebraMap_isUnit π

section PowerSeriesFieldWitnesses
variable (k : Type u) [Field k]

/-- For any field `k`, `Spec (.of (PowerSeries k))` is a `[Nontrivial]` topological space: its
generic prime `(0)` and its closed point `(X)` are distinct. -/
public theorem nontrivial_spec_powerSeries : Nontrivial (Spec (.of (PowerSeries k))) := by
  refine ⟨⟨(⟨⊥, inferInstance⟩ : PrimeSpectrum (PowerSeries k)),
    closedPoint (PowerSeries k), fun h ↦ ?_⟩⟩
  have h' : (⊥ : Ideal (PowerSeries k)) = maximalIdeal (PowerSeries k) :=
    congrArg PrimeSpectrum.asIdeal h
  rw [PowerSeries.maximalIdeal_eq_span_X] at h'
  exact PowerSeries.X_ne_zero (Ideal.span_singleton_eq_bot.mp h'.symm)

/-- Positive `[Nontrivial]` witness over `R = PowerSeries k` for an arbitrary field `k`:
`Spec (.of R)` is nontrivial, `R` is nontrivial and module-finite over itself, and `(Spec R)_s` is
nonempty, connected, and reduced. -/
public theorem specialFiber_powerSeries_self :
    Nontrivial (Spec (.of (PowerSeries k))) ∧
      Nonempty (TauCeti.specialFiber (PowerSeries k)
        (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) (PowerSeries k))))).left ∧
      ConnectedSpace (TauCeti.specialFiber (PowerSeries k)
        (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) (PowerSeries k))))).left ∧
      IsReduced (TauCeti.specialFiber (PowerSeries k)
        (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) (PowerSeries k))))).left :=
  ⟨nontrivial_spec_powerSeries k, nonempty_specSpecialFiber_self (PowerSeries k),
    connectedSpace_specSpecialFiber_self (PowerSeries k),
    isReduced_specSpecialFiber_self (PowerSeries k)⟩

/-- Over `R = PowerSeries k` for an arbitrary field `k`, the localized algebra
`A' = Localization.Away PowerSeries.X` has empty special fiber `(Spec A')_s` because `PowerSeries.X`
becomes a unit in `A'`. -/
public theorem isEmpty_specSpecialFiber_localizationAway_X_powerSeries :
    IsEmpty (TauCeti.specialFiber (PowerSeries k)
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k)
        (Localization.Away (PowerSeries.X : PowerSeries k)))))).left :=
  isEmpty_specSpecialFiber_localizationAway PowerSeries.maximalIdeal_eq_span_X

/-- Negative `[Nontrivial]` witness over `R = PowerSeries k` for an arbitrary field `k`: without
module-finiteness (or closedness of `Spec A' ⟶ Spec R`),
`A' = Localization.Away (PowerSeries.X : PowerSeries k)` is nontrivial and flat over `R` yet its
special fiber `(Spec A')_s` is empty. -/
public theorem specialFiber_localizationAway_X_powerSeries :
    Nontrivial (Localization.Away (PowerSeries.X : PowerSeries k)) ∧
      Module.Flat (PowerSeries k) (Localization.Away (PowerSeries.X : PowerSeries k)) ∧
      IsEmpty (TauCeti.specialFiber (PowerSeries k)
        (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k)
          (Localization.Away (PowerSeries.X : PowerSeries k)))))).left := by
  have hdom : IsDomain (Localization.Away (PowerSeries.X : PowerSeries k)) :=
    IsLocalization.isDomain_localization
      (M := Submonoid.powers (PowerSeries.X : PowerSeries k)) fun _ ⟨n, hn⟩ ↦ by
        rw [← hn]
        exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (PowerSeries.X_ne_zero (R := k)))
  exact ⟨hdom.toNontrivial,
    IsLocalization.flat (Localization.Away (PowerSeries.X : PowerSeries k))
      (Submonoid.powers (PowerSeries.X : PowerSeries k)),
    isEmpty_specSpecialFiber_localizationAway_X_powerSeries k⟩

end PowerSeriesFieldWitnesses

end GeneralSpecialFiberWitnesses

end PaperLib.AlgebraicGeometry
