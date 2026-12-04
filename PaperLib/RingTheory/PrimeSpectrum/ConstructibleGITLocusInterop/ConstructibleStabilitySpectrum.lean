/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.GIT.ConstructibleStability
public import TauCeti.AlgebraicGeometry.Quotient.Affine
public import TauCeti.RingTheory.Spectrum.Prime.Action

import PaperLib.RingTheory.Spectrum.Constructible
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Constructible Weight Stability, Orbit-Closure Specialization, and Prime-Spectrum Bridges

This module bridges Geometric Invariant Theory (GIT) stability predicates (`IsGroupWeightStable`,
`IsTorusWeightStable`), Chevalley constructibility (`Topology.IsConstructibleImageMap`,
`Topology.IsTopConstructible`), and Zariski prime-spectrum orbit closures (`PrimeSpectrum`,
`TauCeti.AffineInvariantQuotient`):

1. **Group-weight vs. torus-weight stability and orbit invariance**:
   Implication `IsGroupWeightStable → IsTorusWeightStable`, orbit invariance
   `isGroupWeightStable_smul_iff`, `G`-invariance and `orbitSaturation` idempotence of stable loci,
   finite-group closedness and subspace openness `torusWeightStable_orbitSaturation_closed`, and the
   non-finite Chevalley counterpart `isTopConstructible_orbitSaturation_torusUnstable`.
2. **Constructibility permanence under pullback, finite unions, and Chevalley maps**:
   Identity and composition for `Topology.IsConstructibleImageMap`, finite union preservation,
   arbitrary `PrimeSpectrum.comap` topological-constructibility pullback permanence
   (`isTopConstructible_preimage_comap_primeSpectrum`, complementing retrocompact
   pullback permanence), and Noetherian finite-presentation image permanence
   `isTopConstructible_image_biUnion_comap_of_finitePresentation`.
3. **Zariski orbit closures on affine prime spectra and constructible compatibility**:
   `PrimeSpectrum.comap` realization of scalar action and
   `TauCeti.AffineInvariantQuotient.specAction` (reusing `TauCeti.RingTheory.Spectrum.Prime.Action`
   for `ContinuousConstSMul G (PrimeSpectrum R)`), specialization characterization of finite-group
   orbit closures `closure_primeSpectrum_orbit_of_finite`, invariant zero-locus containment,
   specialization monotonicity along `FixedPoints.subring R G →+* R` and
   `TauCeti.AffineInvariantQuotient.projection`, and equivariant/spectral orbit-closure
   compatibility.
4. **Sign-involution example on `PrimeSpectrum ℚ[X]`**:
   Explicit construction of the finite-presentation invariant inclusion `ℚ[Y] →+* ℚ[X]`
   (`Y ↦ X ^ 2`) under `Multiplicative (ZMod 2)` (`X ↦ -X`), verification of the 2-point orbit
   `{⟨X - 1⟩, ⟨X + 1⟩}` and fixed ideal `⟨X⟩`, Zariski orbit closures, an orbit-invariant
   `IsGroupWeightStable` configuration, and a strict separation between `IsTorusWeightStable` and
   `IsGroupWeightStable`.

## Main results

* `PaperLib.RingTheory.PrimeSpectrum.groupWeightStable_implies_torusWeightStable`,
  `PaperLib.RingTheory.PrimeSpectrum.isGroupWeightStable_smul_iff`,
  `PaperLib.RingTheory.PrimeSpectrum.isGroupWeightStable_iff_of_mem_orbit`,
  `PaperLib.RingTheory.PrimeSpectrum.isInvariantSet_groupStableLocus`,
  `PaperLib.RingTheory.PrimeSpectrum.isInvariantSet_groupStableLocus_inter`,
  `PaperLib.RingTheory.PrimeSpectrum.orbitSaturation_groupStableLocus_eq`,
  `PaperLib.RingTheory.PrimeSpectrum.orbit_subset_torusStableLocus_of_isGroupWeightStable`,
  `PaperLib.RingTheory.PrimeSpectrum.isClosed_orbitSaturation_of_finite`,
  `PaperLib.RingTheory.PrimeSpectrum.isClosed_orbitSaturation_torusUnstable_of_finite`,
  `PaperLib.RingTheory.PrimeSpectrum.isTopConstructible_orbitSaturation_torusUnstable`,
  `PaperLib.RingTheory.PrimeSpectrum.isOpen_subtype_preimage_sdiff_of_isClosed`,
  `PaperLib.RingTheory.PrimeSpectrum.torusWeightStable_orbitSaturation_closed`:
  orbit invariance, conjugacy complementation, closedness, and Chevalley constructibility of
  weight-stable loci.
* `PaperLib.RingTheory.PrimeSpectrum.isConstructibleImageMap_id`,
  `PaperLib.RingTheory.PrimeSpectrum.isConstructibleImageMap_comp`,
  `PaperLib.RingTheory.PrimeSpectrum.isTopConstructible_image_biUnion_of_isConstructibleImageMap`,
  `PaperLib.RingTheory.PrimeSpectrum.isTopConstructible_image_iUnion_of_isConstructibleImageMap`,
  `PaperLib.RingTheory.PrimeSpectrum.isTopConstructible_preimage_comap_primeSpectrum`,
  `PaperLib.RingTheory.PrimeSpectrum.isTopConstructible_image_biUnion_comap_of_finitePresentation`:
  permanence of constructibility under composition, finite unions, spectral pullbacks, and
  Noetherian finite-presentation Chevalley maps.
* `PaperLib.RingTheory.PrimeSpectrum.primeSpectrum_smul_eq_comap_inv`,
  `PaperLib.RingTheory.PrimeSpectrum.specAction_apply_eq_comap_inv`,
  `PaperLib.RingTheory.PrimeSpectrum.closure_primeSpectrum_orbit_of_finite`,
  `PaperLib.RingTheory.PrimeSpectrum.closure_primeSpectrum_orbit_subset_zeroLocus`,
  `PaperLib.RingTheory.PrimeSpectrum.comap_fixedPoints_le_of_mem_closure_orbit`,
  `PaperLib.RingTheory.PrimeSpectrum.primeSpectrum_comap_invariant_of_closure_orbit`,
  `PaperLib.RingTheory.PrimeSpectrum.image_orbit_eq_of_equivariant`,
  `PaperLib.RingTheory.PrimeSpectrum.image_closure_orbit_subset_of_continuous_equivariant`,
  `PaperLib.RingTheory.PrimeSpectrum.image_orbitSaturation_eq_of_equivariant`,
  `PaperLib.RingTheory.PrimeSpectrum.isTopConstructible_image_orbitSaturation`,
  `PaperLib.RingTheory.PrimeSpectrum.constructibleImageMap_orbitClosure_compat`,
  `PaperLib.RingTheory.PrimeSpectrum.constructibleImageMap_primeSpectrum_orbitClosure_compat`,
  `PaperLib.RingTheory.PrimeSpectrum.primeSpectrum_comap_orbitClosure_eq_of_isClosedMap`:
  Zariski orbit closures on `PrimeSpectrum`, invariant quotient specialization, and constructible
  compatibility.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166,
  Springer-Verlag, ISBN 978-3-540-05113-8.
* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des
  schémas et des morphismes de schémas (Première partie)*][ega-iv-1] (1964), Publ. Math. IHÉS
  **20**, 101–355, doi:10.1007/BF02684747.
* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, Ch. II, ISBN 0-387-90244-9, MR463157.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  §§4–5, doi:10.1017/CBO9781139171762, ISBN 9781139171762.
* D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Ergebnisse der
  Mathematik und ihrer Grenzgebiete 34, Springer-Verlag, Berlin, 1994, ISBN 3-540-56963-4,
  doi:10.1007/978-3-642-57916-5.

## Tags

prime spectrum, constructible set, Chevalley theorem, GIT stability, orbit closure, invariant
quotient
-/

public section

namespace PaperLib.RingTheory.PrimeSpectrum

open AlgebraicGeometry (IsGroupWeightStable IsTorusWeightStable)

/-! ### 1. Group-weight vs. torus-weight stability and orbit invariance -/

section WeightStabilityOrbit

/-- Group-weight stability implies torus-weight stability along any cocharacter inclusion
`ι : ΛT → ΛG`. -/
theorem groupWeightStable_implies_torusWeightStable {H ΛT ΛG k : Type*} [Zero k] [LT k]
    {ι : ΛT → ΛG} {adm : H → Set ΛG} {w : H → ΛG → k} {h : H}
    (hst : IsGroupWeightStable adm w h) : IsTorusWeightStable ι adm w h :=
  fun ψ hψ ↦ hst (ι ψ) hψ

/-- Under `G`-equivariance of `adm` and `w`, group-weight stability is invariant under the
group action. -/
theorem isGroupWeightStable_smul_iff {G H ΛG k : Type*} [Group G] [MulAction G H]
    [MulAction G ΛG] [Zero k] [LT k] {adm : H → Set ΛG} {w : H → ΛG → k}
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ)
    (g : G) (h : H) :
    IsGroupWeightStable adm w (g • h) ↔ IsGroupWeightStable adm w h := by
  refine ⟨fun hst φ hφ ↦ ?_, fun hst φ hφ ↦ ?_⟩
  · have hpos := hst (g • φ) ((hadm g h φ).mpr hφ)
    rwa [hw g h φ] at hpos
  · have hpos := hst (g⁻¹ • φ) ((hadm g h (g⁻¹ • φ)).mp (by simpa using hφ))
    rwa [← hw g h (g⁻¹ • φ), smul_inv_smul] at hpos

/-- Group-weight stability is constant on every `G`-orbit when `adm` and `w` are
`G`-equivariant. -/
theorem isGroupWeightStable_iff_of_mem_orbit {G H ΛG k : Type*} [Group G] [MulAction G H]
    [MulAction G ΛG] [Zero k] [LT k] {adm : H → Set ΛG} {w : H → ΛG → k}
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ)
    {h h' : H} (hh' : h' ∈ MulAction.orbit G h) :
    IsGroupWeightStable adm w h' ↔ IsGroupWeightStable adm w h := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hh'
  exact isGroupWeightStable_smul_iff hadm hw g h

/-- Under `G`-equivariant `adm` and `w`, the full group-weight stable locus is `G`-invariant. -/
theorem isInvariantSet_groupStableLocus {G H ΛG k : Type*} [Group G] [MulAction G H]
    [MulAction G ΛG] [Zero k] [LT k] (adm : H → Set ΛG) (w : H → ΛG → k)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ) :
    MulAction.IsInvariantSet G {h : H | IsGroupWeightStable adm w h} :=
  fun g _ hh ↦ (isGroupWeightStable_smul_iff hadm hw g _).mpr hh

/-- Under `G`-equivariant `adm` and `w`, intersecting the group-weight stable locus with any
`G`-invariant `baseLocus` remains `G`-invariant. -/
theorem isInvariantSet_groupStableLocus_inter {G H ΛG k : Type*} [Group G] [MulAction G H]
    [MulAction G ΛG] [Zero k] [LT k] (adm : H → Set ΛG) (w : H → ΛG → k)
    {baseLocus : Set H} (hinv : MulAction.IsInvariantSet G baseLocus)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ) :
    MulAction.IsInvariantSet G {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} :=
  hinv.inter (isInvariantSet_groupStableLocus adm w hadm hw)

private lemma orbitSaturation_eq_self_of_isInvariantSet {G H : Type*} [Group G] [MulAction G H]
    {S : Set H} (hS : MulAction.IsInvariantSet G S) :
    MulAction.orbitSaturation G S = S := by
  ext h
  simp only [MulAction.mem_orbitSaturation_iff]
  exact ⟨fun ⟨g, z, hz, heq⟩ ↦ heq ▸ hS.smul_mem g hz,
    fun hh ↦ ⟨1, h, hh, one_smul G h⟩⟩

/-- Orbit saturation fixes `{h ∈ baseLocus | IsGroupWeightStable adm w h}` whenever
`baseLocus` is `G`-invariant and `adm`, `w` are `G`-equivariant. -/
theorem orbitSaturation_groupStableLocus_eq {G H ΛG k : Type*} [Group G] [MulAction G H]
    [MulAction G ΛG] [Zero k] [LT k] (adm : H → Set ΛG) (w : H → ΛG → k)
    {baseLocus : Set H} (hinv : MulAction.IsInvariantSet G baseLocus)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ) :
    MulAction.orbitSaturation G {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} =
      {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} :=
  orbitSaturation_eq_self_of_isInvariantSet
    (isInvariantSet_groupStableLocus_inter adm w hinv hadm hw)

/-- If `h` is group-weight stable under `G`-equivariant `adm` and `w`, then every point in its
`G`-orbit is torus-weight stable along `ι`. -/
theorem orbit_subset_torusStableLocus_of_isGroupWeightStable {G H ΛT ΛG k : Type*}
    [Group G] [MulAction G H] [MulAction G ΛG] [Zero k] [LT k]
    (ι : ΛT → ΛG) {adm : H → Set ΛG} {w : H → ΛG → k}
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ)
    {h : H} (hst : IsGroupWeightStable adm w h) :
    MulAction.orbit G h ⊆ {z : H | IsTorusWeightStable ι adm w z} := by
  intro _ hz
  exact groupWeightStable_implies_torusWeightStable
    ((isGroupWeightStable_iff_of_mem_orbit hadm hw hz).mpr hst)

/-- For a continuous finite-group action, the orbit saturation of a closed torus-unstable locus
is closed. -/
theorem isClosed_orbitSaturation_torusUnstable_of_finite {G H ΛT ΛG k : Type*}
    [Group G] [Finite G] [MulAction G H] [TopologicalSpace H] [ContinuousConstSMul G H]
    [Zero k] [LT k] (ι : ΛT → ΛG) (adm : H → Set ΛG) (w : H → ΛG → k)
    (baseLocus : Set H)
    (hZT : IsClosed {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) :
    IsClosed (MulAction.orbitSaturation G
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) := by
  have heq : MulAction.orbitSaturation G
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z} =
      ⋃ g : G, (Homeomorph.smul g) ''
        {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Homeomorph.smul_apply,
      MulAction.mem_orbitSaturation_iff]
  rw [heq]
  exact isClosed_iUnion_of_finite fun g ↦ (Homeomorph.smul g).isClosed_image.mpr hZT

/-- Non-finite Chevalley counterpart: if the action map `G × H → H` sends topologically
constructible subsets to topologically constructible subsets, then the orbit saturation of a
topologically constructible torus-unstable locus is topologically constructible. -/
theorem isTopConstructible_orbitSaturation_torusUnstable {G H ΛT ΛG k : Type*}
    [SMul G H] [TopologicalSpace G] [TopologicalSpace H] [Zero k] [LT k]
    (ι : ΛT → ΛG) (adm : H → Set ΛG) (w : H → ΛG → k) (baseLocus : Set H)
    (hZT : Topology.IsTopConstructible
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z})
    (hact : Topology.IsConstructibleImageMap (fun p : G × H ↦ p.1 • p.2)) :
    Topology.IsTopConstructible (MulAction.orbitSaturation G
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) :=
  Topology.isTopConstructible_orbitSaturation_of_chevalley hact hZT

/-- Joint finite-group closedness and relative openness theorem for maximal-torus conjugacy
reduction inside a `G`-invariant locus `baseLocus`: the orbit-saturated torus-unstable locus is
closed and `G`-invariant (fixed by `orbitSaturation`), while the group-weight stable locus equals
its complement in `baseLocus`, is `G`-invariant and fixed by `orbitSaturation`, and is open in
`baseLocus` (and open in `H` whenever `baseLocus` is open). -/
theorem torusWeightStable_orbitSaturation_closed {G H ΛT ΛG k : Type*}
    [Group G] [Finite G] [MulAction G H] [MulAction G ΛG]
    [TopologicalSpace H] [ContinuousConstSMul G H] [Zero k] [LT k]
    (ι : ΛT → ΛG) (adm : H → Set ΛG) (w : H → ΛG → k)
    {baseLocus : Set H} (hinv : MulAction.IsInvariantSet G baseLocus)
    (hconj : ∀ φ : ΛG, ∃ (g : G) (ψ : ΛT), g • φ = ι ψ)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ)
    (hZT : IsClosed {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) :
    (IsClosed (MulAction.orbitSaturation G
        {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) ∧
      MulAction.IsInvariantSet G (MulAction.orbitSaturation G
        {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) ∧
      MulAction.orbitSaturation G (MulAction.orbitSaturation G
        {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) =
        MulAction.orbitSaturation G
          {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) ∧
    ({h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} =
        baseLocus \ MulAction.orbitSaturation G
          {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z} ∧
      MulAction.IsInvariantSet G {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} ∧
      MulAction.orbitSaturation G {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} =
        {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} ∧
      IsOpen ((Subtype.val : baseLocus → H) ⁻¹'
        {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h}) ∧
      (IsOpen baseLocus → IsOpen {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h})) := by
  have hZsat_closed : IsClosed (MulAction.orbitSaturation G
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) :=
    isClosed_orbitSaturation_torusUnstable_of_finite ι adm w baseLocus hZT
  have hZsat_inv : MulAction.IsInvariantSet G (MulAction.orbitSaturation G
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) :=
    MulAction.isInvariantSet_orbitSaturation _
  have hZsat_idem : MulAction.orbitSaturation G (MulAction.orbitSaturation G
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z}) =
      MulAction.orbitSaturation G
        {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z} :=
    orbitSaturation_eq_self_of_isInvariantSet hZsat_inv
  have hsdiff : {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} =
      baseLocus \ MulAction.orbitSaturation G
        {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z} :=
    AlgebraicGeometry.groupStableLocus_eq_sdiff_orbitSaturation ι adm w hinv hconj hadm hw
  have hS_inv : MulAction.IsInvariantSet G
      {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} :=
    isInvariantSet_groupStableLocus_inter adm w hinv hadm hw
  have hS_idem : MulAction.orbitSaturation G
      {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} =
      {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} :=
    orbitSaturation_groupStableLocus_eq adm w hinv hadm hw
  have hrel : IsOpen ((Subtype.val : baseLocus → H) ⁻¹'
      {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h}) := by
    have hpre : (Subtype.val : baseLocus → H) ⁻¹'
        {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} =
        (Subtype.val : baseLocus → H) ⁻¹' (MulAction.orbitSaturation G
          {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z})ᶜ := by
      ext ⟨x, hx⟩
      rw [Set.mem_preimage, hsdiff, Set.mem_sdiff, Set.mem_preimage, Set.mem_compl_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    rw [hpre]
    exact hZsat_closed.isOpen_compl.preimage continuous_subtype_val
  refine ⟨⟨hZsat_closed, hZsat_inv, hZsat_idem⟩, hsdiff, hS_inv, hS_idem, hrel, fun hbo ↦ ?_⟩
  rw [hsdiff, Set.sdiff_eq]
  exact hbo.inter hZsat_closed.isOpen_compl

end WeightStabilityOrbit

/-! ### 2. Constructibility preservation under pullback, finite unions, and Chevalley maps -/

section ConstructibleImageAndPullback

/-- The identity map on any topological space is a constructible-image map. -/
theorem isConstructibleImageMap_id (X : Type*) [TopologicalSpace X] :
    Topology.IsConstructibleImageMap (id : X → X) :=
  fun _ hE ↦ by rwa [Set.image_id]

/-- Constructible-image maps are closed under composition. -/
theorem isConstructibleImageMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hf : Topology.IsConstructibleImageMap f) (hg : Topology.IsConstructibleImageMap g) :
    Topology.IsConstructibleImageMap (g ∘ f) :=
  fun _ hE ↦ by rw [Set.image_comp]; exact hg _ (hf _ hE)

/-- Under a constructible-image map, images of finite indexed unions of topologically
constructible subsets are topologically constructible. -/
theorem isTopConstructible_image_biUnion_of_isConstructibleImageMap {X Y α : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsConstructibleImageMap f) {s : Set α} (hs : s.Finite) {E : α → Set X}
    (hE : ∀ i ∈ s, Topology.IsTopConstructible (E i)) :
    Topology.IsTopConstructible (f '' (⋃ i ∈ s, E i)) := by
  rw [Set.image_iUnion₂]
  exact Topology.IsTopConstructible.biUnion hs fun i hi ↦ hf _ (hE i hi)

/-- Under a constructible-image map, images of `Finite`-indexed unions of topologically
constructible subsets are topologically constructible. -/
theorem isTopConstructible_image_iUnion_of_isConstructibleImageMap {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Finite ι] {f : X → Y}
    (hf : Topology.IsConstructibleImageMap f) {E : ι → Set X}
    (hE : ∀ i, Topology.IsTopConstructible (E i)) :
    Topology.IsTopConstructible (f '' (⋃ i, E i)) := by
  rw [Set.image_iUnion]
  exact Topology.IsTopConstructible.iUnion fun i ↦ hf _ (hE i)

/-- Pullback along `PrimeSpectrum.comap φ` preserves topological constructibility for every ring
homomorphism `φ : R →+* S`. -/
theorem isTopConstructible_preimage_comap_primeSpectrum {R S : Type*}
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) {E : Set (PrimeSpectrum R)}
    (hE : Topology.IsTopConstructible E) :
    Topology.IsTopConstructible (_root_.PrimeSpectrum.comap φ ⁻¹' E) :=
  hE.preimage (_root_.PrimeSpectrum.continuous_comap φ)

/-- Over Noetherian rings, for a finitely presented ring homomorphism `φ : R →+* S`, any finite
union of images of topologically constructible subsets under `PrimeSpectrum.comap φ` is both
topologically constructible and retrocompact-constructible (`Topology.IsConstructible`). -/
theorem isTopConstructible_image_biUnion_comap_of_finitePresentation {R S α : Type*}
    [CommRing R] [IsNoetherianRing R] [CommRing S] [IsNoetherianRing S]
    {φ : R →+* S} (hφ : φ.FinitePresentation) {s : Set α} (hs : s.Finite)
    {E : α → Set (PrimeSpectrum S)} (hE : ∀ i ∈ s, Topology.IsTopConstructible (E i)) :
    Topology.IsTopConstructible (⋃ i ∈ s, _root_.PrimeSpectrum.comap φ '' E i) ∧
      Topology.IsConstructible (⋃ i ∈ s, _root_.PrimeSpectrum.comap φ '' E i) := by
  have hcons :
      Topology.IsTopConstructible (⋃ i ∈ s, _root_.PrimeSpectrum.comap φ '' E i) := by
    rw [← Set.image_iUnion₂]
    exact isTopConstructible_image_biUnion_of_isConstructibleImageMap
      (Topology.isConstructibleImageMap_primeSpectrum_comap hφ) hs hE
  refine ⟨hcons, (Topology.isTopConstructible_iff_isConstructible.mp hcons)⟩

end ConstructibleImageAndPullback

/-! ### 3. Zariski orbit closures on affine prime spectra and compatibility -/

section PrimeSpectrumOrbitClosures

/-- Scalar action of `g : G` on `PrimeSpectrum R` equals contravariant pullback along the
ring automorphism `MulSemiringAction.toRingHom G R g⁻¹`. -/
theorem primeSpectrum_smul_eq_comap_inv {R G : Type*} [CommSemiring R] [Group G]
    [MulSemiringAction G R] (g : G) (p : PrimeSpectrum R) :
    g • p = _root_.PrimeSpectrum.comap (MulSemiringAction.toRingHom G R g⁻¹) p := by
  apply _root_.PrimeSpectrum.ext
  ext a
  simp only [_root_.PrimeSpectrum.asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    _root_.PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, MulSemiringAction.toRingHom_apply]

/-- Link between `TauCeti.AffineInvariantQuotient.specAction` and `PrimeSpectrum.comap` via
`primeSpectrum_smul_eq_comap_inv`. -/
theorem specAction_apply_eq_comap_inv {R G : Type*} [CommRing R] [Group G]
    [MulSemiringAction G R] (g : G) (p : PrimeSpectrum R) :
    (TauCeti.AffineInvariantQuotient.specAction R G g).asIso.hom p =
      _root_.PrimeSpectrum.comap (MulSemiringAction.toRingHom G R g⁻¹) p := by
  rw [TauCeti.AffineInvariantQuotient.specAction_apply, primeSpectrum_smul_eq_comap_inv]

/-- For a finite group `G` acting on a commutative semiring `R`, the Zariski closure of the
`G`-orbit of `p : PrimeSpectrum R` consists precisely of all prime ideals containing some
`g • p`. -/
theorem closure_primeSpectrum_orbit_of_finite {R G : Type*} [CommSemiring R] [Group G]
    [Finite G] [MulSemiringAction G R] (p : PrimeSpectrum R) :
    closure (MulAction.orbit G p) =
      {q : PrimeSpectrum R | ∃ g : G, (g • p).asIdeal ≤ q.asIdeal} := by
  have hpc : TauCeti.IsProConstructible (MulAction.orbit G p) := by
    have heq : MulAction.orbit G p = ⋃ g : G, {g • p} := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, MulAction.mem_orbit_iff, eq_comm]
    rw [heq]
    exact TauCeti.IsProConstructible.iUnion fun g ↦ TauCeti.isProConstructible_singleton (g • p)
  rw [hpc.closure_eq_setOfPred_specializes]
  ext q
  simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff, ← _root_.PrimeSpectrum.le_iff_specializes,
    ← _root_.PrimeSpectrum.asIdeal_le_asIdeal]
  exact ⟨fun ⟨_, ⟨g, rfl⟩, hle⟩ ↦ ⟨g, hle⟩, fun ⟨g, hle⟩ ↦ ⟨g • p, ⟨g, rfl⟩, hle⟩⟩

section PointwiseIdealOrbit

open scoped Pointwise

/-- If `I : Ideal R` is `G`-invariant and `p ∈ PrimeSpectrum.zeroLocus I`, then the Zariski
closure of the `G`-orbit of `p` is contained in `PrimeSpectrum.zeroLocus I`. -/
theorem closure_primeSpectrum_orbit_subset_zeroLocus {R G : Type*} [CommSemiring R] [Group G]
    [MulSemiringAction G R] {I : Ideal R} (hI : ∀ g : G, g • I = I) {p : PrimeSpectrum R}
    (hp : p ∈ _root_.PrimeSpectrum.zeroLocus (I : Set R)) :
    closure (MulAction.orbit G p) ⊆ _root_.PrimeSpectrum.zeroLocus (I : Set R) := by
  refine closure_minimal ?_ (_root_.PrimeSpectrum.isClosed_zeroLocus (I : Set R))
  intro q hq
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hq
  rw [_root_.PrimeSpectrum.mem_zeroLocus] at hp ⊢
  intro a ha
  rw [_root_.PrimeSpectrum.asIdeal_smul, SetLike.mem_coe,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hga : g⁻¹ • a ∈ (I : Set R) := by
    have hinvI := hI g⁻¹
    rw [← hinvI, SetLike.mem_coe, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv,
      smul_inv_smul]
    exact ha
  exact hp hga

/-- The affine invariant quotient projection `TauCeti.AffineInvariantQuotient.projection R G`
specializes along Zariski orbit closures: for `q ∈ closure (MulAction.orbit G p)`,
`π(p) ≤ π(q)` in `PrimeSpectrum (FixedPoints.subring R G)` (and `π(p).asIdeal ≤ π(q).asIdeal`),
and if `π(p)` is maximal then `π(q) = π(p)`. -/
theorem primeSpectrum_comap_invariant_of_closure_orbit {R G : Type*} [CommRing R] [Group G]
    [MulSemiringAction G R] {p q : PrimeSpectrum R} (hq : q ∈ closure (MulAction.orbit G p)) :
    ((TauCeti.AffineInvariantQuotient.projection R G).base p).asIdeal ≤
        ((TauCeti.AffineInvariantQuotient.projection R G).base q).asIdeal ∧
      _root_.PrimeSpectrum.comap (algebraMap (FixedPoints.subring R G) R) p ≤
        _root_.PrimeSpectrum.comap (algebraMap (FixedPoints.subring R G) R) q ∧
      (((TauCeti.AffineInvariantQuotient.projection R G).base p).asIdeal.IsMaximal →
        (TauCeti.AffineInvariantQuotient.projection R G).base q =
          (TauCeti.AffineInvariantQuotient.projection R G).base p) := by
  let π : PrimeSpectrum R → PrimeSpectrum (FixedPoints.subring R G) :=
    _root_.PrimeSpectrum.comap (algebraMap (FixedPoints.subring R G) R)
  have hπ_inv : ∀ g : G, π (g • p) = π p := by
    intro g
    apply _root_.PrimeSpectrum.ext
    ext a
    simp only [π, _root_.PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
      _root_.PrimeSpectrum.asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    change g⁻¹ • (a : R) ∈ p.asIdeal ↔ (a : R) ∈ p.asIdeal
    rw [a.property g⁻¹]
  have hπ_cont : Continuous π :=
    _root_.PrimeSpectrum.continuous_comap (algebraMap (FixedPoints.subring R G) R)
  have hsub : MulAction.orbit G p ⊆ π ⁻¹' closure {π p} := by
    intro x hx
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hx
    rw [Set.mem_preimage, hπ_inv g]
    exact subset_closure (Set.mem_singleton (π p))
  have hcl : closure (MulAction.orbit G p) ⊆ π ⁻¹' closure {π p} :=
    closure_minimal hsub (isClosed_closure.preimage hπ_cont)
  have hle : π p ≤ π q := (_root_.PrimeSpectrum.le_iff_mem_closure (π p) (π q)).mpr (hcl hq)
  have hbase_p : (TauCeti.AffineInvariantQuotient.projection R G).base p = π p :=
    TauCeti.AffineInvariantQuotient.projection_base_apply R G p
  have hbase_q : (TauCeti.AffineInvariantQuotient.projection R G).base q = π q :=
    TauCeti.AffineInvariantQuotient.projection_base_apply R G q
  refine ⟨?_, hle, fun hmax ↦ ?_⟩
  · rw [hbase_p, hbase_q]
    exact (_root_.PrimeSpectrum.asIdeal_le_asIdeal (π p) (π q)).mpr hle
  · rw [hbase_p] at hmax
    rw [hbase_p, hbase_q]
    have hmax' : IsMax (π p) := _root_.PrimeSpectrum.isMax_iff.mpr hmax
    exact (hmax'.eq_of_le hle).symm

end PointwiseIdealOrbit

/-- Topological `G`-space orbit and constructible-saturation compatibility under a continuous
equivariant constructible-image map `f : X → Y`. -/
theorem constructibleImageMap_orbitClosure_compat {G X Y : Type*} [Group G] [MulAction G X]
    [MulAction G Y] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf_cont : Continuous f) (hf_equiv : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hf_cons : Topology.IsConstructibleImageMap f)
    (hact : Topology.IsConstructibleImageMap (fun p : G × X ↦ p.1 • p.2))
    (x : X) {Z : Set X} (hZ : Topology.IsTopConstructible Z) :
    f '' MulAction.orbit G x = MulAction.orbit G (f x) ∧
      f '' closure (MulAction.orbit G x) ⊆ closure (MulAction.orbit G (f x)) ∧
      Topology.IsTopConstructible (f '' MulAction.orbitSaturation G Z) ∧
      f '' MulAction.orbitSaturation G Z = MulAction.orbitSaturation G (f '' Z) := by
  have horb : f '' MulAction.orbit G x = MulAction.orbit G (f x) := by
    ext y
    simp only [Set.mem_image, MulAction.mem_orbit_iff]
    refine ⟨fun ⟨_, ⟨g, rfl⟩, hy⟩ ↦ ⟨g, by rw [← hy, hf_equiv]⟩,
      fun ⟨g, hy⟩ ↦ ⟨g • x, ⟨g, rfl⟩, by rw [hf_equiv, hy]⟩⟩
  have hcl : f '' closure (MulAction.orbit G x) ⊆ closure (MulAction.orbit G (f x)) := by
    simpa only [horb] using image_closure_subset_closure_image hf_cont (s := MulAction.orbit G x)
  have hcons_sat : Topology.IsTopConstructible (f '' MulAction.orbitSaturation G Z) :=
    hf_cons _ (Topology.isTopConstructible_orbitSaturation_of_chevalley hact hZ)
  have hsat_eq : f '' MulAction.orbitSaturation G Z = MulAction.orbitSaturation G (f '' Z) := by
    ext y
    simp only [Set.mem_image, MulAction.mem_orbitSaturation_iff]
    refine ⟨fun ⟨_, ⟨g, z, hz, rfl⟩, hy⟩ ↦ ⟨g, f z, ⟨z, hz, rfl⟩, by rw [← hy, hf_equiv]⟩,
      fun ⟨g, _, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨g • z, ⟨g, z, hz, rfl⟩, by rw [hf_equiv, hy]⟩⟩
  exact ⟨horb, hcl, hcons_sat, hsat_eq⟩

/-- Affine prime-spectrum compatibility for a constructible-image pullback `PrimeSpectrum.comap φ`
and constructible subset `Z ⊆ PrimeSpectrum S`: preserves topological constructibility,
computes the Zariski closure via specialization, and maps `closure Z` into
`closure (comap φ '' Z)`. -/
theorem constructibleImageMap_primeSpectrum_orbitClosure_compat {R S : Type*}
    [CommSemiring R] [CommSemiring S] {φ : R →+* S}
    (hφ : Topology.IsConstructibleImageMap (_root_.PrimeSpectrum.comap φ))
    {Z : Set (PrimeSpectrum S)} (hZ : Topology.IsConstructible Z) :
    Topology.IsTopConstructible (_root_.PrimeSpectrum.comap φ '' Z) ∧
      closure (_root_.PrimeSpectrum.comap φ '' Z) =
        {p : PrimeSpectrum R | ∃ q ∈ Z, (_root_.PrimeSpectrum.comap φ q).asIdeal ≤ p.asIdeal} ∧
      _root_.PrimeSpectrum.comap φ '' closure Z ⊆
        closure (_root_.PrimeSpectrum.comap φ '' Z) := by
  refine ⟨hφ Z hZ.isTopConstructible,
    _root_.PrimeSpectrum.closure_image_comap_of_isProConstructible φ
      (_root_.PrimeSpectrum.isProConstructible_of_isConstructible hZ),
    image_closure_subset_closure_image (_root_.PrimeSpectrum.continuous_comap φ)⟩

/-- When `PrimeSpectrum.comap φ` is a closed map (e.g. for an integral extension), taking images
along `PrimeSpectrum.comap φ` commutes strictly with Zariski closure. -/
theorem primeSpectrum_comap_orbitClosure_eq_of_isClosedMap {R S : Type*}
    [CommSemiring R] [CommSemiring S] {φ : R →+* S}
    (hcl : IsClosedMap (_root_.PrimeSpectrum.comap φ)) (Z : Set (PrimeSpectrum S)) :
    _root_.PrimeSpectrum.comap φ '' closure Z =
      closure (_root_.PrimeSpectrum.comap φ '' Z) :=
  (hcl.closure_image_eq_of_continuous (_root_.PrimeSpectrum.continuous_comap φ) Z).symm

end PrimeSpectrumOrbitClosures

/-! ### 4. Concrete sign-involution and weight-stability witness on `PrimeSpectrum ℚ[X]` -/

section SignPolyWitness

open scoped Pointwise

private lemma zmodTwo_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 (Multiplicative.toAdd g) with hg | hg
  · exact Or.inl (Multiplicative.toAdd.injective hg)
  · exact Or.inr (Multiplicative.toAdd.injective hg)

private lemma toAdd_ofAdd_one_ne_zero :
    Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by
  decide

private lemma one_add_one_zmodTwo : (1 : ZMod 2) + 1 = 0 := by decide

private noncomputable def zmodTwoSignPolyHom (g : Multiplicative (ZMod 2)) :
    Polynomial ℚ →+* Polynomial ℚ :=
  (Polynomial.aeval (if Multiplicative.toAdd g = 0 then Polynomial.X else -Polynomial.X)).toRingHom

private theorem zmodTwoSignPolyHom_apply (g : Multiplicative (ZMod 2)) (f : Polynomial ℚ) :
    zmodTwoSignPolyHom g f =
      Polynomial.aeval (if Multiplicative.toAdd g = 0 then Polynomial.X else -Polynomial.X) f := by
  rfl

private theorem zmodTwoSignPolyHom_one :
    zmodTwoSignPolyHom 1 = RingHom.id (Polynomial ℚ) := by
  apply Polynomial.ringHom_ext'
  · ext q
    simp [zmodTwoSignPolyHom_apply]
  · simp [zmodTwoSignPolyHom_apply]

private theorem zmodTwoSignPolyHom_mul (g₁ g₂ : Multiplicative (ZMod 2)) :
    zmodTwoSignPolyHom (g₁ * g₂) = (zmodTwoSignPolyHom g₁).comp (zmodTwoSignPolyHom g₂) := by
  apply Polynomial.ringHom_ext'
  · ext q
    simp [zmodTwoSignPolyHom_apply]
  · rw [RingHom.comp_apply, zmodTwoSignPolyHom_apply, zmodTwoSignPolyHom_apply,
      zmodTwoSignPolyHom_apply, toAdd_mul]
    rcases zmodTwo_cases g₁ with rfl | rfl <;> rcases zmodTwo_cases g₂ with rfl | rfl <;>
      simp [one_add_one_zmodTwo]

@[instance_reducible]
private noncomputable def zmodTwoSignPolyMulSemiringAction :
    MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) where
  smul g p := zmodTwoSignPolyHom g p
  one_smul p := by
    change zmodTwoSignPolyHom 1 p = p
    rw [zmodTwoSignPolyHom_one, RingHom.id_apply]
  mul_smul g₁ g₂ p := by
    change zmodTwoSignPolyHom (g₁ * g₂) p = zmodTwoSignPolyHom g₁ (zmodTwoSignPolyHom g₂ p)
    rw [zmodTwoSignPolyHom_mul, RingHom.comp_apply]
  smul_zero g := (zmodTwoSignPolyHom g).map_zero
  smul_add g p q := (zmodTwoSignPolyHom g).map_add p q
  smul_one g := (zmodTwoSignPolyHom g).map_one
  smul_mul g p q := (zmodTwoSignPolyHom g).map_mul p q

private theorem zmodTwoSignPolyMulSemiringAction_smul (g : Multiplicative (ZMod 2))
    (p : Polynomial ℚ) :
    let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
      zmodTwoSignPolyMulSemiringAction
    g • p = zmodTwoSignPolyHom g p := by
  rfl

private noncomputable def signInvariantPolyHom : Polynomial ℚ →+* Polynomial ℚ :=
  (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ)).toRingHom

private theorem signInvariantPolyHom_apply (f : Polynomial ℚ) :
    signInvariantPolyHom f = Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ) f := by
  rfl

private noncomputable def polyRatPrimeSpanXSub (a : ℚ) : PrimeSpectrum (Polynomial ℚ) where
  asIdeal := Ideal.span {Polynomial.X - Polynomial.C a}
  isPrime := (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero a)).mpr
    (Polynomial.irreducible_X_sub_C a).prime

private theorem asIdeal_polyRatPrimeSpanXSub (a : ℚ) :
    (polyRatPrimeSpanXSub a).asIdeal = Ideal.span {Polynomial.X - Polynomial.C a} := by
  rfl

private theorem mem_polyRatPrimeSpanXSub_iff (a : ℚ) (f : Polynomial ℚ) :
    f ∈ (polyRatPrimeSpanXSub a).asIdeal ↔ f.eval a = 0 := by
  rw [asIdeal_polyRatPrimeSpanXSub, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot]

private theorem isMaximal_polyRatPrimeSpanXSub (a : ℚ) :
    (polyRatPrimeSpanXSub a).asIdeal.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C a)

private theorem polyRatPrimeSpanXSub_ne_of_ne {a b : ℚ} (hab : a ≠ b) :
    polyRatPrimeSpanXSub a ≠ polyRatPrimeSpanXSub b := by
  intro heq
  have hmem : Polynomial.X - Polynomial.C a ∈ (polyRatPrimeSpanXSub b).asIdeal := by
    rw [← heq, mem_polyRatPrimeSpanXSub_iff]
    simp
  rw [mem_polyRatPrimeSpanXSub_iff] at hmem
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hmem
  exact hab (sub_eq_zero.mp hmem).symm

private theorem eval_zmodTwoSignPolyHom (g : Multiplicative (ZMod 2)) (f : Polynomial ℚ)
    (a : ℚ) :
    (zmodTwoSignPolyHom g f).eval a =
      f.eval (if Multiplicative.toAdd g = 0 then a else -a) := by
  rw [zmodTwoSignPolyHom_apply, Polynomial.aeval_def, Polynomial.algebraMap_eq]
  have hcomp : Polynomial.eval₂ Polynomial.C
      (if Multiplicative.toAdd g = 0 then Polynomial.X else -Polynomial.X) f =
      f.comp (if Multiplicative.toAdd g = 0 then Polynomial.X else -Polynomial.X) := rfl
  rw [hcomp, Polynomial.eval_comp]
  split_ifs <;> simp

private theorem smul_polyRatPrimeSpanXSub (g : Multiplicative (ZMod 2)) (a : ℚ) :
    let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
      zmodTwoSignPolyMulSemiringAction
    g • polyRatPrimeSpanXSub a =
      if Multiplicative.toAdd g = 0 then polyRatPrimeSpanXSub a
      else polyRatPrimeSpanXSub (-a) := by
  dsimp only
  let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
    zmodTwoSignPolyMulSemiringAction
  apply _root_.PrimeSpectrum.ext
  ext f
  rw [_root_.PrimeSpectrum.asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    zmodTwoSignPolyMulSemiringAction_smul, mem_polyRatPrimeSpanXSub_iff, eval_zmodTwoSignPolyHom]
  rcases zmodTwo_cases g with rfl | rfl
  · simp only [inv_one, toAdd_one, ↓reduceIte, mem_polyRatPrimeSpanXSub_iff]
  · have hinv : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ ≠ 0 := by decide
    simp only [hinv, toAdd_ofAdd_one_ne_zero, ↓reduceIte, mem_polyRatPrimeSpanXSub_iff]

private theorem eval_signInvariantPolyHom (f : Polynomial ℚ) (a : ℚ) :
    (signInvariantPolyHom f).eval a = f.eval (a ^ 2) := by
  rw [signInvariantPolyHom_apply, Polynomial.aeval_def, Polynomial.algebraMap_eq]
  have hcomp : Polynomial.eval₂ Polynomial.C (Polynomial.X ^ 2 : Polynomial ℚ) f =
      f.comp (Polynomial.X ^ 2) := rfl
  rw [hcomp, Polynomial.eval_comp]
  simp

private theorem comap_signInvariantPolyHom_polyRatPrimeSpanXSub (a : ℚ) :
    _root_.PrimeSpectrum.comap signInvariantPolyHom (polyRatPrimeSpanXSub a) =
      polyRatPrimeSpanXSub (a ^ 2) := by
  apply _root_.PrimeSpectrum.ext
  ext f
  rw [_root_.PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, mem_polyRatPrimeSpanXSub_iff,
    mem_polyRatPrimeSpanXSub_iff, eval_signInvariantPolyHom]

private theorem signInvariantPolyHom_invariant (g : Multiplicative (ZMod 2)) (f : Polynomial ℚ) :
    zmodTwoSignPolyHom g (signInvariantPolyHom f) = signInvariantPolyHom f := by
  suffices h : (zmodTwoSignPolyHom g).comp signInvariantPolyHom = signInvariantPolyHom from
    DFunLike.congr_fun h f
  apply Polynomial.ringHom_ext'
  · ext q
    simp [zmodTwoSignPolyHom_apply, signInvariantPolyHom_apply]
  · simp only [RingHom.comp_apply, signInvariantPolyHom_apply, Polynomial.aeval_X,
      zmodTwoSignPolyHom_apply, map_pow]
    split_ifs <;> simp

private theorem signInvariantPolyHom_injective : Function.Injective signInvariantPolyHom := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [signInvariantPolyHom_apply, Polynomial.aeval_def, Polynomial.algebraMap_eq] at hf
  have hcomp : f.comp (Polynomial.X ^ 2 : Polynomial ℚ) = 0 := hf
  rw [Polynomial.comp_eq_zero_iff] at hcomp
  rcases hcomp with rfl | ⟨_, hC⟩
  · rfl
  · exfalso
    have hdeg := congrArg Polynomial.natDegree hC
    simp at hdeg

private theorem signInvariantPolyHom_finitePresentation :
    signInvariantPolyHom.FinitePresentation := by
  have hC_fp : (Polynomial.C : ℚ →+* Polynomial ℚ).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr
      (inferInstance : Algebra.FinitePresentation ℚ (Polynomial ℚ))
  have hcomp_ft : (signInvariantPolyHom.comp (Polynomial.C : ℚ →+* Polynomial ℚ)).FiniteType := by
    have hcomp_eq : signInvariantPolyHom.comp (Polynomial.C : ℚ →+* Polynomial ℚ) =
        Polynomial.C := by
      ext q
      simp [signInvariantPolyHom_apply]
    rw [hcomp_eq]
    exact RingHom.FiniteType.of_finitePresentation hC_fp
  exact RingHom.FinitePresentation.of_finiteType.mp
    (RingHom.FiniteType.of_comp_finiteType hcomp_ft)

private def zmodTwoSignRatAct (g : Multiplicative (ZMod 2)) (q : ℚ) : ℚ :=
  if Multiplicative.toAdd g = 0 then q else -q

private lemma zmodTwoSignRatAct_mul (g₁ g₂ : Multiplicative (ZMod 2)) (q : ℚ) :
    zmodTwoSignRatAct (g₁ * g₂) q = zmodTwoSignRatAct g₁ (zmodTwoSignRatAct g₂ q) := by
  dsimp [zmodTwoSignRatAct]
  rcases zmodTwo_cases g₁ with rfl | rfl <;> rcases zmodTwo_cases g₂ with rfl | rfl <;>
    simp [one_add_one_zmodTwo]

@[instance_reducible]
private def zmodTwoSignRatMulAction : MulAction (Multiplicative (ZMod 2)) ℚ where
  smul := zmodTwoSignRatAct
  one_smul _ := rfl
  mul_smul := zmodTwoSignRatAct_mul

private theorem zmodTwoSignRatMulAction_smul (g : Multiplicative (ZMod 2)) (q : ℚ) :
    let : MulAction (Multiplicative (ZMod 2)) ℚ := zmodTwoSignRatMulAction
    g • q = zmodTwoSignRatAct g q := by
  rfl

private theorem orbit_polyRatPrimeSpanXSub_one :
    let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
      zmodTwoSignPolyMulSemiringAction
    MulAction.orbit (Multiplicative (ZMod 2)) (polyRatPrimeSpanXSub 1) =
      {polyRatPrimeSpanXSub 1, polyRatPrimeSpanXSub (-1)} := by
  dsimp only
  let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
    zmodTwoSignPolyMulSemiringAction
  ext q
  simp only [MulAction.mem_orbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hq ↦ ?_⟩
  · rw [smul_polyRatPrimeSpanXSub] at hg
    split_ifs at hg
    · exact Or.inl hg.symm
    · exact Or.inr hg.symm
  · rcases hq with rfl | rfl
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
      rw [smul_polyRatPrimeSpanXSub,
        ite_eq_right_iff.mpr (fun h ↦ absurd h toAdd_ofAdd_one_ne_zero)]

private theorem closure_orbit_polyRatPrimeSpanXSub_one :
    let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
      zmodTwoSignPolyMulSemiringAction
    closure (MulAction.orbit (Multiplicative (ZMod 2)) (polyRatPrimeSpanXSub 1)) =
      {polyRatPrimeSpanXSub 1, polyRatPrimeSpanXSub (-1)} := by
  dsimp only
  let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
    zmodTwoSignPolyMulSemiringAction
  rw [closure_primeSpectrum_orbit_of_finite]
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨g, hle⟩ ↦ ?_, fun hq ↦ ?_⟩
  · rw [smul_polyRatPrimeSpanXSub] at hle
    split_ifs at hle
    · have hmax : IsMax (polyRatPrimeSpanXSub 1) :=
        _root_.PrimeSpectrum.isMax_iff.mpr (isMaximal_polyRatPrimeSpanXSub 1)
      exact Or.inl (hmax.eq_of_le hle).symm
    · have hmax : IsMax (polyRatPrimeSpanXSub (-1)) :=
        _root_.PrimeSpectrum.isMax_iff.mpr (isMaximal_polyRatPrimeSpanXSub (-1))
      exact Or.inr (hmax.eq_of_le hle).symm
  · rcases hq with rfl | rfl
    · exact ⟨1, by rw [one_smul]⟩
    · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
      rw [smul_polyRatPrimeSpanXSub,
        ite_eq_right_iff.mpr (fun h ↦ absurd h toAdd_ofAdd_one_ne_zero)]

private theorem exists_groupStable_polyRatPrimeSpanXSub_one :
    let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
      zmodTwoSignPolyMulSemiringAction
    let : MulAction (Multiplicative (ZMod 2)) ℚ := zmodTwoSignRatMulAction
    ∃ (adm₁ : PrimeSpectrum (Polynomial ℚ) → Set ℚ)
      (w₁ : PrimeSpectrum (Polynomial ℚ) → ℚ → ℚ),
      (∀ (g : Multiplicative (ZMod 2)) p φ, g • φ ∈ adm₁ (g • p) ↔ φ ∈ adm₁ p) ∧
      (∀ (g : Multiplicative (ZMod 2)) p φ, w₁ (g • p) (g • φ) = w₁ p φ) ∧
      IsGroupWeightStable adm₁ w₁ (polyRatPrimeSpanXSub 1) ∧
      ∀ p' ∈ MulAction.orbit (Multiplicative (ZMod 2)) (polyRatPrimeSpanXSub 1),
        IsGroupWeightStable adm₁ w₁ p' := by
  classical
  dsimp only
  let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
    zmodTwoSignPolyMulSemiringAction
  let : MulAction (Multiplicative (ZMod 2)) ℚ := zmodTwoSignRatMulAction
  let adm₁ : PrimeSpectrum (Polynomial ℚ) → Set ℚ := fun _ ↦ {φ : ℚ | φ ≠ 0}
  let w₁ : PrimeSpectrum (Polynomial ℚ) → ℚ → ℚ :=
    fun p φ ↦ (if Polynomial.X ∈ p.asIdeal then (1 : ℚ) else 2) * |φ|
  have hadm₁ : ∀ (g : Multiplicative (ZMod 2)) p φ, g • φ ∈ adm₁ (g • p) ↔ φ ∈ adm₁ p := by
    intro g _ φ
    rw [zmodTwoSignRatMulAction_smul]
    change zmodTwoSignRatAct g φ ≠ 0 ↔ φ ≠ 0
    dsimp [zmodTwoSignRatAct]
    split_ifs <;> simp
  have hw₁ : ∀ (g : Multiplicative (ZMod 2)) p φ, w₁ (g • p) (g • φ) = w₁ p φ := by
    intro g p φ
    have hX : Polynomial.X ∈ (g • p).asIdeal ↔ Polynomial.X ∈ p.asIdeal := by
      rw [_root_.PrimeSpectrum.asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        zmodTwoSignPolyMulSemiringAction_smul, zmodTwoSignPolyHom_apply]
      split_ifs <;> simp
    have habs : |g • φ| = |φ| := by
      rw [zmodTwoSignRatMulAction_smul]
      dsimp [zmodTwoSignRatAct]
      split_ifs <;> simp
    dsimp [w₁]
    by_cases hp : Polynomial.X ∈ p.asIdeal
    · have hgp : Polynomial.X ∈ g • p.asIdeal := hX.mpr hp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgp h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hp h), habs]
    · have hgp : Polynomial.X ∉ g • p.asIdeal := fun h ↦ hp (hX.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgp),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp), habs]
  have hst1 : IsGroupWeightStable adm₁ w₁ (polyRatPrimeSpanXSub 1) := by
    intro φ hφ
    have hX_not : Polynomial.X ∉ (polyRatPrimeSpanXSub 1).asIdeal := by
      rw [mem_polyRatPrimeSpanXSub_iff]
      norm_num
    dsimp [w₁]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hX_not)]
    exact mul_pos (by norm_num) (abs_pos.mpr hφ)
  refine ⟨adm₁, w₁, hadm₁, hw₁, hst1, fun p' hp' ↦ ?_⟩
  exact (isGroupWeightStable_iff_of_mem_orbit hadm₁ hw₁ hp').mpr hst1

private theorem exists_torusStable_not_groupStable_polyRatPrimeSpanXSub_one :
    let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
      zmodTwoSignPolyMulSemiringAction
    let : MulAction (Multiplicative (ZMod 2)) ℚ := zmodTwoSignRatMulAction
    ∃ (adm₂ : PrimeSpectrum (Polynomial ℚ) → Set ℚ)
      (w₂ : PrimeSpectrum (Polynomial ℚ) → ℚ → ℚ),
      (∀ φ : ℚ, ∃ (g : Multiplicative (ZMod 2)) (ψ : {ψ : ℚ // 0 ≤ ψ}), g • φ = ψ.1) ∧
      (∀ (g : Multiplicative (ZMod 2)) p φ, g • φ ∈ adm₂ (g • p) ↔ φ ∈ adm₂ p) ∧
      (∀ (g : Multiplicative (ZMod 2)) p φ, w₂ (g • p) (g • φ) = w₂ p φ) ∧
      IsTorusWeightStable (Subtype.val : {ψ : ℚ // 0 ≤ ψ} → ℚ) adm₂ w₂
        (polyRatPrimeSpanXSub 1) ∧
      ¬ IsTorusWeightStable (Subtype.val : {ψ : ℚ // 0 ≤ ψ} → ℚ) adm₂ w₂
        (Multiplicative.ofAdd (1 : ZMod 2) • polyRatPrimeSpanXSub 1) ∧
      ¬ IsGroupWeightStable adm₂ w₂ (polyRatPrimeSpanXSub 1) := by
  classical
  dsimp only
  let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
    zmodTwoSignPolyMulSemiringAction
  let : MulAction (Multiplicative (ZMod 2)) ℚ := zmodTwoSignRatMulAction
  have hne : polyRatPrimeSpanXSub 1 ≠ polyRatPrimeSpanXSub (-1) :=
    polyRatPrimeSpanXSub_ne_of_ne (by norm_num)
  let adm₂ : PrimeSpectrum (Polynomial ℚ) → Set ℚ := fun _ ↦ ({1, -1} : Set ℚ)
  let ind : PrimeSpectrum (Polynomial ℚ) → ℚ :=
    fun p ↦ if p = polyRatPrimeSpanXSub 1 then 1
      else if p = polyRatPrimeSpanXSub (-1) then -1 else 0
  let w₂ : PrimeSpectrum (Polynomial ℚ) → ℚ → ℚ := fun p φ ↦ ind p * φ
  -- Step 1: Verify maximal-torus conjugacy onto `ℚ_{\ge 0}` and `G`-equivariance of `adm₂`.
  have hconj : ∀ φ : ℚ,
      ∃ (g : Multiplicative (ZMod 2)) (ψ : {ψ : ℚ // 0 ≤ ψ}), g • φ = ψ.1 := by
    intro φ
    by_cases h0 : 0 ≤ φ
    · exact ⟨1, ⟨φ, h0⟩, one_smul _ _⟩
    · refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ⟨-φ, neg_nonneg.mpr (le_of_not_ge h0)⟩, ?_⟩
      rw [zmodTwoSignRatMulAction_smul]
      simp [zmodTwoSignRatAct]
  have hadm₂ : ∀ (g : Multiplicative (ZMod 2)) p φ, g • φ ∈ adm₂ (g • p) ↔ φ ∈ adm₂ p := by
    intro g _ φ
    rw [zmodTwoSignRatMulAction_smul]
    change zmodTwoSignRatAct g φ ∈ ({1, -1} : Set ℚ) ↔ φ ∈ ({1, -1} : Set ℚ)
    dsimp [zmodTwoSignRatAct]
    split_ifs
    · rfl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h)
        · right; exact neg_eq_iff_eq_neg.mp h
        · left; exact neg_inj.mp h
      · rintro (h | h)
        · right; rw [h]
        · left; rw [h, neg_neg]
  -- Step 2: Establish sign-flip equivariance of the indicator `ind` and weight `w₂`.
  have hind_smul : ∀ (g : Multiplicative (ZMod 2)) (p : PrimeSpectrum (Polynomial ℚ)),
      ind (g • p) = if Multiplicative.toAdd g = 0 then ind p else -ind p := by
    intro g p
    rcases zmodTwo_cases g with rfl | rfl
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h toAdd_ofAdd_one_ne_zero)]
      have hσ1 : Multiplicative.ofAdd (1 : ZMod 2) • polyRatPrimeSpanXSub 1 =
          polyRatPrimeSpanXSub (-1) := by
        rw [smul_polyRatPrimeSpanXSub,
          ite_eq_right_iff.mpr (fun h ↦ absurd h toAdd_ofAdd_one_ne_zero)]
      have hσn1 : Multiplicative.ofAdd (1 : ZMod 2) • polyRatPrimeSpanXSub (-1) =
          polyRatPrimeSpanXSub 1 := by
        rw [smul_polyRatPrimeSpanXSub,
          ite_eq_right_iff.mpr (fun h ↦ absurd h toAdd_ofAdd_one_ne_zero), neg_neg]
      have hinj_σ : Function.Injective
          (fun x : PrimeSpectrum (Polynomial ℚ) ↦ Multiplicative.ofAdd (1 : ZMod 2) • x) :=
        MulAction.injective _
      by_cases hp1 : p = polyRatPrimeSpanXSub 1
      · subst hp1
        simp only [ind, hσ1, ↓reduceIte, ite_eq_right_iff]
        exact fun h ↦ absurd h hne.symm
      · by_cases hpn1 : p = polyRatPrimeSpanXSub (-1)
        · subst hpn1
          simp only [ind, hσn1, ↓reduceIte]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm)]
          simp
        · have hneq1 : Multiplicative.ofAdd (1 : ZMod 2) • p ≠ polyRatPrimeSpanXSub 1 :=
            fun h ↦ hpn1 (hinj_σ (h.trans hσn1.symm))
          have hneqn1 : Multiplicative.ofAdd (1 : ZMod 2) • p ≠
              polyRatPrimeSpanXSub (-1) :=
            fun h ↦ hp1 (hinj_σ (h.trans hσ1.symm))
          simp [ind, hp1, hpn1, hneq1, hneqn1]
  have hw₂ : ∀ (g : Multiplicative (ZMod 2)) p φ, w₂ (g • p) (g • φ) = w₂ p φ := by
    intro g p φ
    dsimp [w₂]
    rw [hind_smul g p, zmodTwoSignRatMulAction_smul]
    dsimp [zmodTwoSignRatAct]
    split_ifs <;> simp
  -- Step 3: Verify torus-stability at `⟨X - 1⟩` and failure at `⟨X + 1⟩` and for `G`.
  have htorus1 : IsTorusWeightStable (Subtype.val : {ψ : ℚ // 0 ≤ ψ} → ℚ) adm₂ w₂
      (polyRatPrimeSpanXSub 1) := by
    intro ψ hψ
    have hval : ψ.1 = 1 := by
      rcases hψ with h1 | hm1
      · exact h1
      · exfalso
        have hle := ψ.2
        rw [hm1] at hle
        norm_num at hle
    dsimp [w₂, ind]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hval]
    norm_num
  have hnot_torus_neg1 : ¬ IsTorusWeightStable (Subtype.val : {ψ : ℚ // 0 ≤ ψ} → ℚ) adm₂ w₂
      (Multiplicative.ofAdd (1 : ZMod 2) • polyRatPrimeSpanXSub 1) := by
    intro hst
    have hσ1 : Multiplicative.ofAdd (1 : ZMod 2) • polyRatPrimeSpanXSub 1 =
        polyRatPrimeSpanXSub (-1) := by
      rw [smul_polyRatPrimeSpanXSub,
        ite_eq_right_iff.mpr (fun h ↦ absurd h toAdd_ofAdd_one_ne_zero)]
    have hpos := hst ⟨1, by norm_num⟩ (by simp [adm₂])
    rw [hσ1] at hpos
    dsimp [w₂, ind] at hpos
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hpos
    norm_num at hpos
  have hnot_group1 : ¬ IsGroupWeightStable adm₂ w₂ (polyRatPrimeSpanXSub 1) := by
    intro hst
    have hpos := hst (-1) (by simp [adm₂])
    dsimp [w₂, ind] at hpos
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hpos
    norm_num at hpos
  exact ⟨adm₂, w₂, hconj, hadm₂, hw₂, htorus1, hnot_torus_neg1, hnot_group1⟩

-- End-to-end concrete non-vacuity and separation witness on `PrimeSpectrum ℚ[X]` under the sign
-- involution `Multiplicative (ZMod 2)` (`X ↦ -X`), also verifying continuity via
-- `TauCeti.RingTheory.Spectrum.Prime.Action`.
example :
    let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
      zmodTwoSignPolyMulSemiringAction
    let : MulAction (Multiplicative (ZMod 2)) ℚ := zmodTwoSignRatMulAction
    ContinuousConstSMul (Multiplicative (ZMod 2)) (PrimeSpectrum (Polynomial ℚ)) ∧
      Function.Injective signInvariantPolyHom ∧
      (∀ (g : Multiplicative (ZMod 2)) (f : Polynomial ℚ),
        g • signInvariantPolyHom f = signInvariantPolyHom f) ∧
      signInvariantPolyHom.FinitePresentation ∧
      Topology.IsConstructibleImageMap (_root_.PrimeSpectrum.comap signInvariantPolyHom) ∧
      (polyRatPrimeSpanXSub 1).asIdeal = Ideal.span {Polynomial.X - 1} ∧
      (polyRatPrimeSpanXSub (-1)).asIdeal = Ideal.span {Polynomial.X + 1} ∧
      (polyRatPrimeSpanXSub 0).asIdeal = Ideal.span {Polynomial.X} ∧
      polyRatPrimeSpanXSub 1 ≠ polyRatPrimeSpanXSub (-1) ∧
      MulAction.orbit (Multiplicative (ZMod 2)) (polyRatPrimeSpanXSub 1) =
        {polyRatPrimeSpanXSub 1, polyRatPrimeSpanXSub (-1)} ∧
      _root_.PrimeSpectrum.comap signInvariantPolyHom (polyRatPrimeSpanXSub 1) =
        polyRatPrimeSpanXSub 1 ∧
      _root_.PrimeSpectrum.comap signInvariantPolyHom (polyRatPrimeSpanXSub (-1)) =
        polyRatPrimeSpanXSub 1 ∧
      (∀ g : Multiplicative (ZMod 2), g • polyRatPrimeSpanXSub 0 = polyRatPrimeSpanXSub 0) ∧
      _root_.PrimeSpectrum.comap signInvariantPolyHom (polyRatPrimeSpanXSub 0) =
        polyRatPrimeSpanXSub 0 ∧
      closure (MulAction.orbit (Multiplicative (ZMod 2)) (polyRatPrimeSpanXSub 1)) =
        {polyRatPrimeSpanXSub 1, polyRatPrimeSpanXSub (-1)} ∧
      closure (MulAction.orbit (Multiplicative (ZMod 2)) (⊥ : PrimeSpectrum (Polynomial ℚ))) =
        Set.univ ∧
      (∃ (adm₁ : PrimeSpectrum (Polynomial ℚ) → Set ℚ)
         (w₁ : PrimeSpectrum (Polynomial ℚ) → ℚ → ℚ),
        (∀ (g : Multiplicative (ZMod 2)) p φ, g • φ ∈ adm₁ (g • p) ↔ φ ∈ adm₁ p) ∧
        (∀ (g : Multiplicative (ZMod 2)) p φ, w₁ (g • p) (g • φ) = w₁ p φ) ∧
        IsGroupWeightStable adm₁ w₁ (polyRatPrimeSpanXSub 1) ∧
        ∀ p' ∈ MulAction.orbit (Multiplicative (ZMod 2)) (polyRatPrimeSpanXSub 1),
          IsGroupWeightStable adm₁ w₁ p') ∧
      (∃ (adm₂ : PrimeSpectrum (Polynomial ℚ) → Set ℚ)
         (w₂ : PrimeSpectrum (Polynomial ℚ) → ℚ → ℚ),
        (∀ φ : ℚ, ∃ (g : Multiplicative (ZMod 2)) (ψ : {ψ : ℚ // 0 ≤ ψ}), g • φ = ψ.1) ∧
        (∀ (g : Multiplicative (ZMod 2)) p φ, g • φ ∈ adm₂ (g • p) ↔ φ ∈ adm₂ p) ∧
        (∀ (g : Multiplicative (ZMod 2)) p φ, w₂ (g • p) (g • φ) = w₂ p φ) ∧
        IsTorusWeightStable (Subtype.val : {ψ : ℚ // 0 ≤ ψ} → ℚ) adm₂ w₂
          (polyRatPrimeSpanXSub 1) ∧
        ¬ IsTorusWeightStable (Subtype.val : {ψ : ℚ // 0 ≤ ψ} → ℚ) adm₂ w₂
          (Multiplicative.ofAdd (1 : ZMod 2) • polyRatPrimeSpanXSub 1) ∧
        ¬ IsGroupWeightStable adm₂ w₂ (polyRatPrimeSpanXSub 1)) := by
  classical
  dsimp only
  let : MulSemiringAction (Multiplicative (ZMod 2)) (Polynomial ℚ) :=
    zmodTwoSignPolyMulSemiringAction
  let : MulAction (Multiplicative (ZMod 2)) ℚ := zmodTwoSignRatMulAction
  -- Step 1: Verify Zariski continuity via TauCeti and finite-presentation invariance.
  have hcont : ContinuousConstSMul (Multiplicative (ZMod 2)) (PrimeSpectrum (Polynomial ℚ)) :=
    inferInstance
  have hcons :
      Topology.IsConstructibleImageMap (_root_.PrimeSpectrum.comap signInvariantPolyHom) :=
    Topology.isConstructibleImageMap_primeSpectrum_comap signInvariantPolyHom_finitePresentation
  -- Step 2: Check concrete maximal/generic primes, comap images, and Zariski orbit closures.
  have hspan1 : (polyRatPrimeSpanXSub 1).asIdeal = Ideal.span {Polynomial.X - 1} := by
    simp [asIdeal_polyRatPrimeSpanXSub]
  have hspanNeg1 : (polyRatPrimeSpanXSub (-1)).asIdeal = Ideal.span {Polynomial.X + 1} := by
    simp [asIdeal_polyRatPrimeSpanXSub, sub_neg_eq_add]
  have hspan0 : (polyRatPrimeSpanXSub 0).asIdeal = Ideal.span {Polynomial.X} := by
    simp [asIdeal_polyRatPrimeSpanXSub]
  have hfix0 : ∀ g : Multiplicative (ZMod 2),
      g • polyRatPrimeSpanXSub 0 = polyRatPrimeSpanXSub 0 := by
    intro g
    rw [smul_polyRatPrimeSpanXSub]
    split_ifs <;> simp
  have hcl_bot : closure (MulAction.orbit (Multiplicative (ZMod 2))
      (⊥ : PrimeSpectrum (Polynomial ℚ))) = Set.univ := by
    rw [closure_primeSpectrum_orbit_of_finite]
    apply Set.eq_univ_of_forall
    intro q
    refine ⟨1, ?_⟩
    rw [one_smul, _root_.PrimeSpectrum.asIdeal_bot]
    exact bot_le
  -- Step 3: Assemble with the group-stable and torus-vs-group separation witnesses.
  exact ⟨hcont, signInvariantPolyHom_injective, signInvariantPolyHom_invariant,
    signInvariantPolyHom_finitePresentation, hcons, hspan1, hspanNeg1, hspan0,
    polyRatPrimeSpanXSub_ne_of_ne (by norm_num), orbit_polyRatPrimeSpanXSub_one,
    by simpa using comap_signInvariantPolyHom_polyRatPrimeSpanXSub 1,
    by simpa using comap_signInvariantPolyHom_polyRatPrimeSpanXSub (-1),
    hfix0, by simpa using comap_signInvariantPolyHom_polyRatPrimeSpanXSub 0,
    closure_orbit_polyRatPrimeSpanXSub_one, hcl_bot,
    exists_groupStable_polyRatPrimeSpanXSub_one,
    exists_torusStable_not_groupStable_polyRatPrimeSpanXSub_one⟩

end SignPolyWitness

end PaperLib.RingTheory.PrimeSpectrum
