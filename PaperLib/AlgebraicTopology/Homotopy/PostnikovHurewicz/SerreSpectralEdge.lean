/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreEdgePersistence
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreFirstDifferential
public import TauCeti.Algebra.Homology.SpectralObject.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase

/-!
# Classical Homological Reindexing and Spectral-Object Edge Telescoping

This module reindexes TauCeti's filtered-space Serre spectral sequence into the classical
first-quadrant homological grading `E^r_{p, q}` with differentials
`d_r : E^r_{p, q} ⟶ E^r_{p - r, q + r - 1}` and establishes the abstract spectral-object edge
telescoping identities linking the zeroth filtration stage `H^{-n}(⊥ ≤ 0)` through `E¹_{0, n}`,
`E²_{0, n}`, and the iterated edge epimorphism `edgeToInfty` to `E^{2+n}_{0, n}` and the limit
object `EInfty (-1) (-n)`.

## Main definitions

* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.homologicalReindex`,
  `homologicalReindexMap`: functorial reindexing from
  cohomological `E₂`-page spectral sequences to classical homological grading.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.homologicalSerreSSPageOne`,
  `homologicalSerreSS`: the classical homological
  Serre spectral sequence over a CW complex starting at page `1` and page `2`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.arbitraryBaseHomologicalSerreSSPageOne`,
  `arbitraryBaseHomologicalSerreSS`: the same over
  an arbitrary base space via CW approximation.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.homologicalSerreSSSecondPageIso`,
  `arbitraryBaseHomologicalSerreSSSecondPageIso`:
  the `E²`-page isomorphism `E²_{p, q} ≅ H_p(B; H_q(p⁻¹(b₀); R))`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.homologicalSerreSSPageXIsoGraded`,
  `arbitraryBaseHomologicalSerreSSPageXIsoGraded`:
  strong convergence `E^r_{p, q} ≅ F_p H_{p+q}(E; R) / F_{p-1} H_{p+q}(E; R)` for large `r`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.homologicalSerreEdgeInftyIso`,
  `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.arbitraryBaseHomologicalSerreEdgeInftyIso`:
  identification of `E^{2+n}_{0, n}` with the zeroth filtration stage `F_0 H_n(E; R)`.

## Main results

* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.isFirstQuadrant_homologicalSerreSS`,
  `isFirstQuadrant_arbitraryBaseHomologicalSerreSS`:
  first-quadrant vanishing of the homological Serre spectral sequence.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.spectralObjectEdgeInftyIso`,
  `spectralObjectEdgeInftyIso_naturality`:
  natural identification of the stabilized cohomological edge page `E^r_{1 - n, -1}` with the
  zeroth abutment filtration stage `F_0 H^{-n}`.
* `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.isIso_cohomEdgeStep_of_isZero`:
  isomorphism criterion for the cohomological edge transition step when the incoming differential
  source vanishes.
* `pOpcycles_opcyclesToE_edgePageIso_two_firstPage`:
  identification of the zeroth-stage map into `E¹_{0, n}` with `H^{-n}(⊥ ≤ 0) ⟶ H^{-n}(-1 ≤ 0)`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 2 and Chapter 5.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex AlgebraicTopology ComposableArrows Set Topology
  Topology.RelCWComplex

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

/-! ### Section 1: Classical homological reindexing of spectral sequences -/

section HomologicalReindexing

section AbstractReindex

variable {C : Type*} [Category* C] [Abelian C]

/-- Classical homological reindexing of a cohomologically indexed spectral sequence starting at
page `2` (`d_r : E_r^{a, b} ⟶ E_r^{a + r, b + 1 - r}`) to homological grading
(`d_r : E^r_{p, q} ⟶ E^r_{p - r, q + r - 1}`) starting at page `r₀' ≥ 1`, via the affine bijection
`(p, q) ↦ (1 - 2p - q, p - 1)` and page shift `r ↦ r + 1`. -/
@[expose] def homologicalReindex (r₀' : ℤ) (hr₀' : 1 ≤ r₀')
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2) :
    HomologicalSpectralSequence C r₀' where
  page r hr :=
    (E.page (r + 1) (by omega)).restriction
      (ComplexShape.Embedding.mk' _ _ CochainComplex.homologicalFiltrationBidegreeEquiv
        CochainComplex.homologicalFiltrationBidegreeEquiv.injective
        (CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff r))
  iso r r' j hrr' hr :=
    let f := CochainComplex.homologicalFiltrationBidegreeEquiv
    let emb := ComplexShape.Embedding.mk' _ _ f f.injective
      (CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff r)
    (E.page (r + 1) (by omega)).restrictionHomologyIso emb _ j _ rfl rfl rfl rfl rfl
      (emb.prev_f_of_surjective f.surjective j)
      (emb.next_f_of_surjective f.surjective j) ≪≫
    E.iso (r + 1) (r' + 1) (f j) (by omega) (by omega)

theorem homologicalReindex_page_X (r₀' : ℤ) (hr₀' : 1 ≤ r₀')
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2)
    (r : ℤ) (hr : r₀' ≤ r) (k q : ℤ) :
    ((homologicalReindex r₀' hr₀' E).page r hr).X (k, q) =
      (E.page (r + 1) (by omega)).X (1 - 2 * k - q, k - 1) :=
  congrArg ((E.page (r + 1) (by omega)).X)
    (CochainComplex.homologicalFiltrationBidegreeEquiv_apply (k, q))

theorem homologicalReindex_page_d (r₀' : ℤ) (hr₀' : 1 ≤ r₀')
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2)
    (r : ℤ) (hr : r₀' ≤ r) (i j : ℤ × ℤ) :
    ((homologicalReindex r₀' hr₀' E).page r hr).d i j =
      (E.page (r + 1) (by omega)).d (CochainComplex.homologicalFiltrationBidegreeEquiv i)
        (CochainComplex.homologicalFiltrationBidegreeEquiv j) :=
  rfl

/-- Functorial action of `homologicalReindex` on morphisms of spectral sequences. -/
@[expose] def homologicalReindexMap (r₀' : ℤ) (hr₀' : 1 ≤ r₀')
    {E E' : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2}
    (φ : E ⟶ E') :
    homologicalReindex r₀' hr₀' E ⟶ homologicalReindex r₀' hr₀' E' where
  hom r hr :=
    HomologicalComplex.restrictionMap (φ.hom (r + 1) (by omega))
      (ComplexShape.Embedding.mk' _ _ CochainComplex.homologicalFiltrationBidegreeEquiv
        CochainComplex.homologicalFiltrationBidegreeEquiv.injective
        (CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff r))
  comm r r' j hrr' hr := by
    let f := CochainComplex.homologicalFiltrationBidegreeEquiv
    let emb := ComplexShape.Embedding.mk' _ _ f f.injective
      (CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff r)
    have hprev := emb.prev_f_of_surjective f.surjective j
    have hnext := emb.next_f_of_surjective f.surjective j
    have hcycles :
        HomologicalComplex.cyclesMap (HomologicalComplex.restrictionMap (φ.hom (r + 1)
            (by omega)) emb) j ≫
          ((E'.page (r + 1) (by omega)).restrictionCyclesIso emb j _ rfl rfl rfl hnext).hom =
        ((E.page (r + 1) (by omega)).restrictionCyclesIso emb j _ rfl rfl rfl hnext).hom ≫
          HomologicalComplex.cyclesMap (φ.hom (r + 1) (by omega)) (emb.f j) := by
      rw [← cancel_mono ((E'.page (r + 1) (by omega)).iCycles (emb.f j))]
      simp [HomologicalComplex.restrictionXIso]
    have hnat :
        HomologicalComplex.homologyMap (HomologicalComplex.restrictionMap (φ.hom (r + 1)
            (by omega)) emb) j ≫
          ((E'.page (r + 1) (by omega)).restrictionHomologyIso emb _ j _ rfl rfl rfl rfl rfl
            hprev hnext).hom =
        ((E.page (r + 1) (by omega)).restrictionHomologyIso emb _ j _ rfl rfl rfl rfl rfl
            hprev hnext).hom ≫
          HomologicalComplex.homologyMap (φ.hom (r + 1) (by omega)) (emb.f j) := by
      rw [← cancel_epi (((E.page (r + 1) (by omega)).restriction emb).homologyπ j)]
      simp only [HomologicalComplex.homologyπ_naturality_assoc,
        HomologicalComplex.homologyπ_restrictionHomologyIso_hom,
        HomologicalComplex.homologyπ_restrictionHomologyIso_hom_assoc,
        HomologicalComplex.homologyπ_naturality]
      rw [reassoc_of% hcycles]
    change HomologicalComplex.homologyMap (HomologicalComplex.restrictionMap (φ.hom (r + 1)
        (by omega)) emb) j ≫
      (((E'.page (r + 1) (by omega)).restrictionHomologyIso emb _ j _ rfl rfl rfl rfl rfl
          hprev hnext).hom ≫
        (E'.iso (r + 1) (r' + 1) (emb.f j) (by omega) (by omega)).hom) =
      (((E.page (r + 1) (by omega)).restrictionHomologyIso emb _ j _ rfl rfl rfl rfl rfl
          hprev hnext).hom ≫
        (E.iso (r + 1) (r' + 1) (emb.f j) (by omega) (by omega)).hom) ≫
      (φ.hom (r' + 1) (by omega)).f (emb.f j)
    rw [← Category.assoc, hnat, Category.assoc, Category.assoc,
      φ.comm (r + 1) (r' + 1) (emb.f j) (by omega) (by omega)]

@[simp]
theorem homologicalReindexMap_hom_f (r₀' : ℤ) (hr₀' : 1 ≤ r₀')
    {E E' : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2}
    (φ : E ⟶ E') (r : ℤ) (hr : r₀' ≤ r) (j : ℤ × ℤ) :
    ((homologicalReindexMap r₀' hr₀' φ).hom r hr).f j =
      (φ.hom (r + 1) (by omega)).f (CochainComplex.homologicalFiltrationBidegreeEquiv j) :=
  rfl

@[simp]
theorem homologicalReindexMap_id (r₀' : ℤ) (hr₀' : 1 ≤ r₀')
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2) :
    homologicalReindexMap r₀' hr₀' (𝟙 E) = 𝟙 (homologicalReindex r₀' hr₀' E) := by
  refine SpectralSequence.hom_ext fun r hr ↦ ?_
  ext j
  rfl

theorem homologicalReindexMap_comp (r₀' : ℤ) (hr₀' : 1 ≤ r₀')
    {E E' E'' : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2}
    (φ : E ⟶ E') (ψ : E' ⟶ E'') :
    homologicalReindexMap r₀' hr₀' (φ ≫ ψ) =
      homologicalReindexMap r₀' hr₀' φ ≫ homologicalReindexMap r₀' hr₀' ψ := by
  refine SpectralSequence.hom_ext fun r hr ↦ ?_
  ext j
  rfl

end AbstractReindex

variable {E B : TopCat.{u}}

/-- **The homological Serre spectral sequence over a CW complex starting at page `1`**, with
differentials `d_r : E^r_{p, q} ⟶ E^r_{p - r, q + r - 1}` and
`E¹_{p, q} ≅ H_{p+q}(E_p, E_{p-1})`. -/
abbrev homologicalSerreSSPageOne [T2Space B] [CWComplex (univ : Set B)] (p : E ⟶ B)
    (R : Type u) [Ring R] : HomologicalSpectralSequence (ModuleCat.{u} R) 1 :=
  homologicalReindex 1 le_rfl (TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R)

/-- **The homological Serre spectral sequence over a CW complex starting at page `2`**, with
differentials `d_r : E^r_{p, q} ⟶ E^r_{p - r, q + r - 1}`. -/
abbrev homologicalSerreSS [T2Space B] [CWComplex (univ : Set B)] (p : E ⟶ B)
    (R : Type u) [Ring R] : HomologicalSpectralSequence (ModuleCat.{u} R) 2 :=
  homologicalReindex 2 (by omega) (TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R)

/-- **The homological Serre spectral sequence over an arbitrary base starting at page `1`**,
defined via the CW approximation `TauCeti.sigmaCWApproximation B`. -/
abbrev arbitraryBaseHomologicalSerreSSPageOne (p : E ⟶ B) (R : Type u) [Ring R] :
    HomologicalSpectralSequence (ModuleCat.{u} R) 1 :=
  homologicalReindex 1 le_rfl (p.arbitraryBaseSerreSpectralSequence R)

/-- **The homological Serre spectral sequence over an arbitrary base starting at page `2`**,
defined via the CW approximation `TauCeti.sigmaCWApproximation B`. -/
abbrev arbitraryBaseHomologicalSerreSS (p : E ⟶ B) (R : Type u) [Ring R] :
    HomologicalSpectralSequence (ModuleCat.{u} R) 2 :=
  homologicalReindex 2 (by omega) (p.arbitraryBaseSerreSpectralSequence R)

theorem homologicalSerreSS_page_X [T2Space B] [CWComplex (univ : Set B)] (p : E ⟶ B)
    (R : Type u) [Ring R] (r : ℤ) (hr : 2 ≤ r) (k q : ℤ) :
    ((homologicalSerreSS p R).page r hr).X (k, q) =
      ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page (r + 1) (by omega)).X
        (1 - 2 * k - q, k - 1) :=
  homologicalReindex_page_X 2 (by omega) _ r hr k q

theorem arbitraryBaseHomologicalSerreSS_page_X (p : E ⟶ B) (R : Type u) [Ring R]
    (r : ℤ) (hr : 2 ≤ r) (k q : ℤ) :
    ((arbitraryBaseHomologicalSerreSS p R).page r hr).X (k, q) =
      ((p.arbitraryBaseSerreSpectralSequence R).page (r + 1) (by omega)).X
        (1 - 2 * k - q, k - 1) :=
  homologicalReindex_page_X 2 (by omega) _ r hr k q

/-- For a Serre fibration over a CW complex, the first-page entry of
`TauCeti.TopCat.serreSpectralSequence` at `(1 - 2*k - q, k - 1)` vanishes whenever `k < 0` or
`q < 0`. -/
theorem isZero_serreSpectralSequence_page_two_of_neg [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R]
    {k q : ℤ} (hkq : k < 0 ∨ q < 0) :
    IsZero (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 2 le_rfl).X
      (1 - 2 * k - q, k - 1)) := by
  rcases hkq with hk | hq
  · rcases lt_or_ge 0 ((1 - 2 * k - q) + (k - 1)) with hpos | hle
    · exact TauCeti.isZero_filteredSpaceSpectralSequence_page_two_X _ _ _ hpos
    · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hle
      have h1 : TauCeti.preimageSkeleton (univ : Set B) p (k - 1) = ∅ :=
        TauCeti.preimageSkeleton_eq_empty p (by omega)
      have h2 : TauCeti.preimageSkeleton (univ : Set B) p ((k - 1) + 1) = ∅ :=
        TauCeti.preimageSkeleton_eq_empty p (by omega)
      have hzPair : IsZero ((TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton
          (C := (univ : Set B)) p (Int.le_add_one le_rfl : k - 1 ≤ (k - 1) + 1))).singularHomology
          (ModuleCat.of R R) n) :=
        (TopPair.isZero_singularHomology_ofInclusion_congr (ModuleCat.of R R) _
          (subset_refl (∅ : Set E)) h2 h1 n).2
          (TopPair.isZero_singularHomology_ofInclusion_self (ModuleCat.of R R) (∅ : Set E) n)
      exact hzPair.of_iso (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
        (1 - 2 * k - q, k - 1) (k - 1) ((k - 1) + 1) rfl rfl _ rfl n hn)
  · exact TauCeti.TopCat.isZero_serreSpectralSequence_page_two_X hp R (univ : Set B)
      (1 - 2 * k - q, k - 1) (by
        dsimp
        omega)

/-- **First-quadrant vanishing of the homological Serre spectral sequence over a CW complex.** -/
theorem isFirstQuadrant_homologicalSerreSS [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R] :
    IsFirstQuadrant (homologicalSerreSS p R) := by
  intro k q hkq
  rw [homologicalSerreSS_page_X]
  have hz2 := isZero_serreSpectralSequence_page_two_of_neg hp R hkq
  exact (ShortComplex.isZero_homology_of_isZero_X₂ _ hz2).of_iso
    ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).iso 2 3
      (1 - 2 * k - q, k - 1) rfl le_rfl).symm

/-- **First-quadrant vanishing of the homological Serre spectral sequence over an arbitrary
base.** -/
theorem isFirstQuadrant_arbitraryBaseHomologicalSerreSS
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R] :
    IsFirstQuadrant (arbitraryBaseHomologicalSerreSS p R) :=
  isFirstQuadrant_homologicalSerreSS
    (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp (TauCeti.sigmaCWApproximationMap B)) R

/-- **The `E²`-page isomorphism of `homologicalSerreSS`**: for a Serre fibration `p : E ⟶ B`
over a simply connected CW complex `B`, `E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); R))`. -/
def homologicalSerreSSSecondPageIso [T2Space B] [CWComplex (univ : Set B)]
    [SimplyConnectedSpace B] {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    (R : Type u) [CommRing R] (b₀ : B) (k q : ℕ) :
    ((homologicalSerreSS p R).page 2 le_rfl).X (k, q) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b₀))).obj B :=
  eqToIso ((homologicalSerreSS_page_X p R 2 le_rfl k q).trans
    (congrArg
      (((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page 3 (by omega)).X)
      (show (1 - 2 * (k : ℤ) - (q : ℤ), (k : ℤ) - 1) =
          (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) from Prod.ext (by omega) rfl))) ≪≫
    serreSecondPageIsoSingularHomology hp R b₀ k q

/-- **The `E²`-page isomorphism of `arbitraryBaseHomologicalSerreSS`**: for any Serre fibration
`p : E ⟶ B` over an arbitrary simply connected space `B`,
`E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); R))`. -/
def arbitraryBaseHomologicalSerreSSSecondPageIso [SimplyConnectedSpace B]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R]
    (b₀ : B) (k q : ℕ) :
    ((arbitraryBaseHomologicalSerreSS p R).page 2 le_rfl).X (k, q) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b₀))).obj B :=
  eqToIso ((arbitraryBaseHomologicalSerreSS_page_X p R 2 le_rfl k q).trans
    (congrArg
      (((p.arbitraryBaseSerreSpectralSequence R).page 3 (by omega)).X)
      (show (1 - 2 * (k : ℤ) - (q : ℤ), (k : ℤ) - 1) =
          (1 - (q : ℤ) - 2 * (k : ℤ), (k : ℤ) - 1) from Prod.ext (by omega) rfl))) ≪≫
    arbitraryBaseSerreSecondPageIsoSingularHomology hp R b₀ k q

/-- **Strong convergence of `homologicalSerreSS`**: for `r ≥ 2` with `k + 1 ≤ r` and `q + 2 ≤ r`,
`E^r_{k, q} ≅ F_k H_{k+q}(E; R) / F_{k-1} H_{k+q}(E; R)`. -/
def homologicalSerreSSPageXIsoGraded [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R]
    (r : ℤ) (hr : 2 ≤ r) (k q : ℤ) (hk : k + 1 ≤ r) (hq : q + 2 ≤ r) :
    ((homologicalSerreSS p R).page r hr).X (k, q) ≅
      cokernel ((TauCeti.TopCat.serreSpectralObject (univ : Set B) p R).abutmentFiltrationMap
        (k - 1) (-(k + q))) :=
  eqToIso (homologicalSerreSS_page_X p R r hr k q) ≪≫
    TauCeti.TopCat.serreSpectralSequencePageXIsoGraded hp R (subset_univ _) (r + 1) (by omega)
      (1 - 2 * k - q, k - 1) (by
        dsimp
        omega) (by
        dsimp
        omega) ≪≫
    eqToIso (by rw [show (1 - 2 * k - q : ℤ) + (k - 1) = -(k + q) by omega])

/-- **Strong convergence of `arbitraryBaseHomologicalSerreSS`**: for `r ≥ 2` with `k + 1 ≤ r`
and `q + 2 ≤ r`, `E^r_{k, q} ≅ F_k H_{k+q}(E; R) / F_{k-1} H_{k+q}(E; R)`. -/
def arbitraryBaseHomologicalSerreSSPageXIsoGraded
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R]
    (r : ℤ) (hr : 2 ≤ r) (k q : ℤ) (hk : k + 1 ≤ r) (hq : q + 2 ≤ r) :
    ((arbitraryBaseHomologicalSerreSS p R).page r hr).X (k, q) ≅
      cokernel ((p.arbitraryBaseSerreSpectralObject R).abutmentFiltrationMap
        (k - 1) (-(k + q))) :=
  homologicalSerreSSPageXIsoGraded
    (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp (TauCeti.sigmaCWApproximationMap B))
    R r hr k q hk hq

/-- Stabilization isomorphism from `(E_r)_{1 - n, -1}` directly to the zeroth abutment filtration
piece `F_0 H^{-n}` for any `EInt`-indexed spectral object vanishing in the required outer ranges
and at `F_{-1} H^{-n}`. -/
def spectralObjectEdgeInftyIso {C : Type*} [Category* C] [Abelian C]
    (X : Abelian.SpectralObject C EInt) (n : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (h₀ : IsZero ((X.H (-(n : ℤ) + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (((-1 : ℤ) - r + 2 : ℤ) : EInt))))))
    (h₃ : IsZero ((X.H (-(n : ℤ) - 1)).obj
      (mk₁ (homOfLE (le_top : (((-1 : ℤ) + r - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hzM1 : IsZero (X.abutmentFiltration (-1) (-(n : ℤ)))) :
    ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).X
      (1 - (n : ℤ), -1) ≅ X.abutmentFiltration 0 (-(n : ℤ)) :=
  X.spectralSequencePageXIsoEInfty r hr (1 - (n : ℤ), -1) (-(n : ℤ)) (by
      dsimp
      omega) h₀ h₃ ≪≫
    X.EInftyIsoCokernel (-1) (-(n : ℤ)) ≪≫
    cokernelIsoOfEq (hzM1.eq_of_src _ _) ≪≫
    cokernelZeroIsoTarget

/-- Naturality of `spectralObjectEdgeInftyIso` composed with `abutmentFiltrationι 0 (-n)` under
any morphism of `EInt`-indexed spectral objects. -/
theorem spectralObjectEdgeInftyIso_naturality {C : Type*} [Category* C] [Abelian C]
    {X Y : Abelian.SpectralObject C EInt} (φ : X ⟶ Y) (n : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hX₀ : IsZero ((X.H (-(n : ℤ) + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (((-1 : ℤ) - r + 2 : ℤ) : EInt))))))
    (hX₃ : IsZero ((X.H (-(n : ℤ) - 1)).obj
      (mk₁ (homOfLE (le_top : (((-1 : ℤ) + r - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hXz : IsZero (X.abutmentFiltration (-1) (-(n : ℤ))))
    (hY₀ : IsZero ((Y.H (-(n : ℤ) + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (((-1 : ℤ) - r + 2 : ℤ) : EInt))))))
    (hY₃ : IsZero ((Y.H (-(n : ℤ) - 1)).obj
      (mk₁ (homOfLE (le_top : (((-1 : ℤ) + r - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hYz : IsZero (Y.abutmentFiltration (-1) (-(n : ℤ)))) :
    Abelian.SpectralObject.spectralSequencePageXMap
        Abelian.SpectralObject.coreE₂Cohomological φ r hr (1 - (n : ℤ), -1) ≫
      (spectralObjectEdgeInftyIso Y n r hr hY₀ hY₃ hYz).hom ≫
      Y.abutmentFiltrationι 0 (-(n : ℤ)) =
    (spectralObjectEdgeInftyIso X n r hr hX₀ hX₃ hXz).hom ≫
      X.abutmentFiltrationι 0 (-(n : ℤ)) ≫
      (φ.hom (-(n : ℤ))).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) := by
  dsimp only [spectralObjectEdgeInftyIso, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    Abelian.SpectralObject.spectralSequencePageXMap_comp_pageXIsoEInfty_hom φ r hr
      (1 - (n : ℤ), -1) (-(n : ℤ)) (by
        dsimp
        omega) hX₀ hX₃ hY₀ hY₃]
  simp only [Category.assoc]
  congr 1
  have hzeroX : X.abutmentFiltrationMap (-1) (-(n : ℤ)) = 0 := hXz.eq_of_src _ _
  have hzeroY : Y.abutmentFiltrationMap (-1) (-(n : ℤ)) = 0 := hYz.eq_of_src _ _
  have hπX : cokernel.π (X.abutmentFiltrationMap (-1) (-(n : ℤ))) ≫
      (cokernelIsoOfEq hzeroX).hom ≫ cokernelZeroIsoTarget.hom = 𝟙 _ := by
    simp [cokernelZeroIsoTarget_hom]
  have hπY : cokernel.π (Y.abutmentFiltrationMap (-1) (-(n : ℤ))) ≫
      (cokernelIsoOfEq hzeroY).hom ≫ cokernelZeroIsoTarget.hom = 𝟙 _ := by
    simp [cokernelZeroIsoTarget_hom]
  have hE : Abelian.SpectralObject.EMap φ (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt)))
      (homOfLE (WithBotTop.coe_le_coe.2 (by omega : (-1 : ℤ) ≤ 0)))
      (homOfLE (le_top : ((0 : ℤ) : EInt) ≤ ⊤))
      (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) (by omega) (by omega) ≫
      (Y.EInftyIsoCokernel (-1) (-(n : ℤ))).hom ≫
      (cokernelIsoOfEq hzeroY).hom ≫ cokernelZeroIsoTarget.hom =
    (X.EInftyIsoCokernel (-1) (-(n : ℤ))).hom ≫
      (cokernelIsoOfEq hzeroX).hom ≫ cokernelZeroIsoTarget.hom ≫
      Abelian.SpectralObject.opcyclesMapOfHom φ
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt)))
        (homOfLE (le_top : ((0 : ℤ) : EInt) ≤ ⊤)) (-(n : ℤ)) := by
    refine (cancel_epi (X.opcyclesToE
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt)))
      (homOfLE (WithBotTop.coe_le_coe.2 (by omega : (-1 : ℤ) ≤ 0)))
      (homOfLE (le_top : ((0 : ℤ) : EInt) ≤ ⊤))
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt))) (Subsingleton.elim _ _)
      (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) (by omega) (by omega))).1 ?_
    rw [← Category.assoc, ← Abelian.SpectralObject.opcyclesMapOfHom_opcyclesToE φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt)))
      (homOfLE (WithBotTop.coe_le_coe.2 (by omega : (-1 : ℤ) ≤ 0)))
      (homOfLE (le_top : ((0 : ℤ) : EInt) ≤ ⊤))
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt))) (Subsingleton.elim _ _)
      (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) (by omega) (by omega),
      Category.assoc,
      Abelian.SpectralObject.opcyclesToE_EInftyIsoCokernel_hom_assoc, hπY, Category.comp_id,
      Abelian.SpectralObject.opcyclesToE_EInftyIsoCokernel_hom_assoc, reassoc_of% hπX]
  rw [← Category.assoc _ _ (Y.abutmentFiltrationι 0 (-(n : ℤ))),
    ← Category.assoc _ _ (Y.abutmentFiltrationι 0 (-(n : ℤ))),
    ← Category.assoc _ _ (Y.abutmentFiltrationι 0 (-(n : ℤ))), hE,
    Category.assoc, Category.assoc, Category.assoc]
  congr 3
  rw [Abelian.SpectralObject.abutmentFiltrationι_eq, Abelian.SpectralObject.abutmentFiltrationι_eq]
  exact Abelian.SpectralObject.opcyclesMapOfHom_fromOpcycles φ
    (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt)))
    (homOfLE (le_top : ((0 : ℤ) : EInt) ≤ ⊤)) (-(n : ℤ))
    (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) (Subsingleton.elim _ _)

/-- Identification of the stabilized edge entry `E^{2+n}_{0, n}` with the zeroth abutment
filtration piece `F_0 H_n(E; R)` over a CW complex. -/
def homologicalSerreEdgeInftyIso [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R] (n : ℕ) :
    ((homologicalSerreSS p R).page (2 + n) (by omega)).X (0, (n : ℤ)) ≅
      (TauCeti.TopCat.serreSpectralObject (univ : Set B) p R).abutmentFiltration 0 (-n) :=
  let Cfun := (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  let hX := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
  let F := TauCeti.chainFiltration Cfun (TauCeti.preimageSkeleton (univ : Set B) p)
  let hF := TauCeti.monotone_chainFiltration Cfun hX
  let X := TauCeti.TopCat.serreSpectralObject (univ : Set B) p R
  have h₀ : IsZero ((X.H (-(n : ℤ) + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (((-1 : ℤ) - (3 + (n : ℤ)) + 2 : ℤ) : EInt))))) :=
    CochainComplex.isZero_spectralObject_H_bot F hF ((-1 : ℤ) - (3 + (n : ℤ)) + 2) (-(n : ℤ) + 1)
      ((F _).isZero_homology_of_eq_bot
        (TauCeti.singularChainFiltration_eq_bot (ModuleCat.of R R)
          (TauCeti.preimageSkeleton_eq_empty p (by omega))) _)
  have h₃ : IsZero ((X.H (-(n : ℤ) - 1)).obj
      (mk₁ (homOfLE (le_top : (((-1 : ℤ) + (3 + (n : ℤ)) - 1 : ℤ) : EInt) ≤ ⊤)))) :=
    CochainComplex.isZero_spectralObject_H_top F hF ((-1 : ℤ) + (3 + (n : ℤ)) - 1) (-(n : ℤ) - 1)
      (CochainComplex.isZero_homology_cokernel_arrow_of_exhaustive F hF
        (TauCeti.exists_mem_range_singularChainFiltration_arrow (ModuleCat.of R R) hX
          (fun _ hS ↦ TauCeti.exists_subset_preimageSkeleton_of_isCompact p.hom.continuous
            (subset_univ _) hS) _)
        (fun i hi ↦ TauCeti.isZero_homology_cokernel_singularChainFiltration (ModuleCat.of R R)
          (hX (Int.le_add_one le_rfl)) _ fun m hm ↦
            TauCeti.TopCat.isZero_singularHomology_preimageSkeleton_succ hp R i m (by omega)))
  have hzM1 : IsZero (X.abutmentFiltration (-1) (-(n : ℤ))) :=
    TauCeti.TopCat.isZero_serreSpectralObject_abutmentFiltration p R (univ : Set B)
      (by omega) (-(n : ℤ))
  have hpage :
      ((homologicalSerreSS p R).page (2 + n) (by omega)).X (0, (n : ℤ)) =
      ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page
        (3 + (n : ℤ)) (by omega)).X (1 - (n : ℤ), -1) := by
    rw [homologicalSerreSS_page_X]
    have hgen : ∀ (r₁ r₂ : ℤ) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (_ : r₁ = r₂)
        (p₁ p₂ : ℤ × ℤ) (_ : p₁ = p₂),
        ((TauCeti.TopCat.serreSpectralSequence (univ : Set B) p R).page r₁ hr₁).X p₁ =
        ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r₂ hr₂).X p₂ := by
      rintro r₁ _ _ _ rfl p₁ _ rfl
      rfl
    exact hgen ((2 + (n : ℤ)) + 1) (3 + (n : ℤ)) (by omega) (by omega) (by omega)
      (1 - 2 * 0 - (n : ℤ), 0 - 1) (1 - (n : ℤ), -1) (Prod.ext (by omega) rfl)
  eqToIso hpage ≪≫ spectralObjectEdgeInftyIso X n (3 + (n : ℤ)) (by omega) h₀ h₃ hzM1

/-- Unfolded formula for `(homologicalSerreEdgeInftyIso hp R n).hom` in terms of
`spectralObjectEdgeInftyIso`. -/
theorem homologicalSerreEdgeInftyIso_hom_eq [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R] (n : ℕ)
    (h₀ : IsZero (((TauCeti.TopCat.serreSpectralObject (univ : Set B) p R).H (-(n : ℤ) + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (((-1 : ℤ) - (3 + (n : ℤ)) + 2 : ℤ) : EInt))))))
    (h₃ : IsZero (((TauCeti.TopCat.serreSpectralObject (univ : Set B) p R).H (-(n : ℤ) - 1)).obj
      (mk₁ (homOfLE (le_top : (((-1 : ℤ) + (3 + (n : ℤ)) - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hzM1 : IsZero ((TauCeti.TopCat.serreSpectralObject (univ : Set B) p R).abutmentFiltration
      (-1) (-(n : ℤ))))
    (hpage : ((homologicalSerreSS p R).page (2 + n) (by omega)).X (0, (n : ℤ)) =
      (((TauCeti.TopCat.serreSpectralObject (univ : Set B) p R).spectralSequence
        Abelian.SpectralObject.coreE₂Cohomological).page (3 + (n : ℤ)) (by omega)).X
        (1 - (n : ℤ), -1)) :
    (homologicalSerreEdgeInftyIso hp R n).hom =
      eqToHom hpage ≫
        (spectralObjectEdgeInftyIso (TauCeti.TopCat.serreSpectralObject (univ : Set B) p R)
          n (3 + (n : ℤ)) (by omega) h₀ h₃ hzM1).hom := by
  rfl

/-- Identification of the stabilized edge entry `E^{2+n}_{0, n}` with the zeroth abutment
filtration piece `F_0 H_n(E; R)` over an arbitrary base. -/
@[expose] def arbitraryBaseHomologicalSerreEdgeInftyIso
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R] (n : ℕ) :
    ((arbitraryBaseHomologicalSerreSS p R).page (2 + n) (by omega)).X (0, (n : ℤ)) ≅
      (p.arbitraryBaseSerreSpectralObject R).abutmentFiltration 0 (-n) :=
  homologicalSerreEdgeInftyIso
    (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp (TauCeti.sigmaCWApproximationMap B)) R n

end HomologicalReindexing

/-! ### Section 2: Spectral-object edge telescoping -/

section SpectralObjectEdge

variable {C : Type*} [Category* C] [Abelian C] (X : Abelian.SpectralObject C EInt)

private theorem eInt_coe_le {a b : ℤ} (h : a ≤ b) : (a : EInt) ≤ (b : EInt) :=
  WithBotTop.coe_le_coe.2 h

/-- Edge identification `E^{-n}(⊥ ≤ -1 ≤ 0 ≤ r - 2) ≅ (E_r)_{1-n, -1}` when `H^m(⊥ ≤ i) = 0`
for all `i ≤ -1`. -/
def edgePageIso
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    X.E (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt)))
      (homOfLE (WithBotTop.coe_le_coe.2 (by omega : (-1 : ℤ) ≤ 0)))
      (homOfLE (WithBotTop.coe_le_coe.2 (by omega : (0 : ℤ) ≤ r - 2)))
      (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) ≅
      ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).X
        (1 - (n : ℤ), -1) :=
  X.isoMapFourδ₁Toδ₀' ⊥ ((1 - r : ℤ) : EInt) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt)
      ((r - 2 : ℤ) : EInt) bot_le (eInt_coe_le (by omega)) (eInt_coe_le (by omega))
      (eInt_coe_le (by omega)) (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1)
      (hBot (1 - r) (by omega) _) ≪≫
    (X.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr
      (1 - (n : ℤ), -1) ((1 - r : ℤ) : EInt) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt)
      ((r - 2 : ℤ) : EInt)
      (by
        change ((1 - r : ℤ) : EInt) = (((-1 : ℤ) - r + 2 : ℤ) : EInt)
        congr 1
        omega)
      rfl
      (by
        change ((0 : ℤ) : EInt) = (((-1 : ℤ) + 1 : ℤ) : EInt)
        congr 1)
      (by
        change ((r - 2 : ℤ) : EInt) = (((-1 : ℤ) + r - 1 : ℤ) : EInt)
        congr 1
        omega)
      (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1)
      (by
        change -(n : ℤ) = (1 - (n : ℤ)) + (-1 : ℤ)
        omega)).symm

/-- Explicit factorization of `(edgePageIso X hBot n r hr).hom`. -/
theorem edgePageIso_hom_eq
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    (edgePageIso X hBot n r hr).hom =
      X.mapFourδ₁Toδ₀' ⊥ ((1 - r : ℤ) : EInt) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt)
          ((r - 2 : ℤ) : EInt) bot_le (WithBotTop.coe_le_coe.2 (by omega))
          (WithBotTop.coe_le_coe.2 (by omega)) (WithBotTop.coe_le_coe.2 (by omega))
          (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) ≫
        (X.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr
          (1 - (n : ℤ), -1) ((1 - r : ℤ) : EInt) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt)
          ((r - 2 : ℤ) : EInt)
          (by
            change ((1 - r : ℤ) : EInt) = (((-1 : ℤ) - r + 2 : ℤ) : EInt)
            congr 1
            omega)
          rfl
          (by
            change ((0 : ℤ) : EInt) = (((-1 : ℤ) + 1 : ℤ) : EInt)
            congr 1)
          (by
            change ((r - 2 : ℤ) : EInt) = (((-1 : ℤ) + r - 1 : ℤ) : EInt)
            congr 1
            omega)
          (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1)
          (by
            change -(n : ℤ) = (1 - (n : ℤ)) + (-1 : ℤ)
            omega)).inv := by
  simp only [edgePageIso, Iso.trans_hom, Iso.symm_hom,
    Abelian.SpectralObject.isoMapFourδ₁Toδ₀'_hom]

private theorem isZero_H_neg_step
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    {i j : ℤ} (hij : i ≤ j) (hj : j ≤ -1) (m : ℤ) :
    IsZero ((X.H m).obj (mk₁ (homOfLE (eInt_coe_le hij)))) := by
  have hex3 := X.exact₃ (homOfLE (bot_le : (⊥ : EInt) ≤ i))
    (homOfLE (eInt_coe_le hij))
    (homOfLE (bot_le : (⊥ : EInt) ≤ j)) (Subsingleton.elim _ _) m (m + 1) rfl
  have hzJ := hBot j hj m
  have hzI := hBot i (hij.trans hj) (m + 1)
  exact hex3.isZero_X₂ (hzJ.eq_of_src _ _) (hzI.eq_of_tgt _ _)

theorem isIso_iCycles_cohomEdge
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    IsIso (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).iCycles
      (1 - (n : ℤ), -1)) := by
  let E := X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological
  have hnext : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next (1 - (n : ℤ), -1) =
      (1 - (n : ℤ) + r, -r) :=
    (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next_eq' (by
      change (1 - (n : ℤ), (-1 : ℤ)) + (r, 1 - r) = (1 - (n : ℤ) + r, -r)
      exact Prod.ext rfl (by
        change (-1 : ℤ) + (1 - r) = -r
        omega))
  have hz : IsZero ((E.page r hr).X ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next
      (1 - (n : ℤ), -1))) := by
    rw [hnext]
    refine X.isZero_spectralSequence_page_X_of_isZero_H
      Abelian.SpectralObject.coreE₂Cohomological r hr (1 - (n : ℤ) + r, -r)
      (1 - (n : ℤ))
      (by
        change 1 - (n : ℤ) = (1 - (n : ℤ) + r) + (-r)
        omega)
      ((-r : ℤ) : EInt) ((-r + 1 : ℤ) : EInt) rfl rfl ?_
    exact isZero_H_neg_step X hBot (by omega) (by omega) _
  exact ((E.page r hr).sc (1 - (n : ℤ), -1)).isIso_iCycles (hz.eq_of_tgt _ _)

/-- One-page edge projection on `X.spectralSequence coreE₂Cohomological` at `(1 - n, -1)`. -/
def cohomEdgeStep
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).X
        (1 - (n : ℤ), -1) ⟶
      ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page (r + 1)
        (by omega)).X (1 - (n : ℤ), -1) :=
  have : IsIso (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).iCycles
      (1 - (n : ℤ), -1)) := isIso_iCycles_cohomEdge X hBot n r hr
  inv (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).iCycles
      (1 - (n : ℤ), -1)) ≫
    ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).homologyπ
      (1 - (n : ℤ), -1) ≫
    ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).iso r (r + 1)
      (1 - (n : ℤ), -1) rfl hr).hom

/-- Explicit formula for `cohomEdgeStep X hBot n r hr` given an `IsIso` instance on `iCycles`. -/
theorem cohomEdgeStep_eq
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r)
    [IsIso (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).iCycles
      (1 - (n : ℤ), -1))] :
    cohomEdgeStep X hBot n r hr =
      inv (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).iCycles
          (1 - (n : ℤ), -1)) ≫
        ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).homologyπ
          (1 - (n : ℤ), -1) ≫
        ((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).iso r (r + 1)
          (1 - (n : ℤ), -1) rfl hr).hom := by
  dsimp only [cohomEdgeStep]

instance epi_cohomEdgeStep
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    Epi (cohomEdgeStep X hBot n r hr) := by
  have : IsIso (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).iCycles
      (1 - (n : ℤ), -1)) := isIso_iCycles_cohomEdge X hBot n r hr
  rw [cohomEdgeStep_eq]
  infer_instance

/-- Naturality of `cohomEdgeStep` under a morphism of spectral sequences. -/
theorem cohomEdgeStep_naturality {Y : Abelian.SpectralObject C EInt}
    (hBotX : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (hBotY : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((Y.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (φ : X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological ⟶
      Y.spectralSequence Abelian.SpectralObject.coreE₂Cohomological)
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    ((φ.hom r hr).f (1 - (n : ℤ), -1)) ≫ cohomEdgeStep Y hBotY n r hr =
      cohomEdgeStep X hBotX n r hr ≫ ((φ.hom (r + 1) (by omega)).f (1 - (n : ℤ), -1)) := by
  have := isIso_iCycles_cohomEdge X hBotX n r hr
  have := isIso_iCycles_cohomEdge Y hBotY n r hr
  dsimp only [cohomEdgeStep]
  have hcyc :
      ((φ.hom r hr).f (1 - (n : ℤ), -1)) ≫
        inv (((Y.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).iCycles
          (1 - (n : ℤ), -1)) =
      inv (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).iCycles
        (1 - (n : ℤ), -1)) ≫ HomologicalComplex.cyclesMap (φ.hom r hr) (1 - (n : ℤ), -1) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (HomologicalComplex.cyclesMap_i (φ.hom r hr) (1 - (n : ℤ), -1)).symm
  rw [← Category.assoc, hcyc, Category.assoc,
    ← HomologicalComplex.homologyπ_naturality_assoc (φ.hom r hr) (1 - (n : ℤ), -1),
    φ.comm r (r + 1) (1 - (n : ℤ), -1) rfl hr]
  simp only [Category.assoc]

/-- When the incoming differential into `(1 - n, -1)` on page `r` has zero source,
`cohomEdgeStep X hBot n r hr` is an isomorphism. -/
theorem isIso_cohomEdgeStep_of_isZero
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hIn : IsZero (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).X
      (1 - (n : ℤ) - r, r - 2))) :
    IsIso (cohomEdgeStep X hBot n r hr) := by
  let E := X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological
  have hprev : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (1 - (n : ℤ), -1) =
      (1 - (n : ℤ) - r, r - 2) :=
    (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev_eq' (by
      simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]
      omega)
  have hf0 : ((E.page r hr).sc (1 - (n : ℤ), -1)).f = 0 := by
    change (E.page r hr).d ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (1 - (n : ℤ), -1))
      (1 - (n : ℤ), -1) = 0
    have hzero : IsZero ((E.page r hr).X
        ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (1 - (n : ℤ), -1))) := by
      rw [hprev]
      exact hIn
    exact hzero.eq_of_src _ _
  have : IsIso (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).iCycles
      (1 - (n : ℤ), -1)) :=
    isIso_iCycles_cohomEdge X hBot n r hr
  have : IsIso
      (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page r hr).homologyπ
        (1 - (n : ℤ), -1)) :=
    ShortComplex.isIso_homologyπ _ hf0
  dsimp only [cohomEdgeStep]
  infer_instance

/-- Reindexing via `homologicalReindex` turns `edgeStep` on page `r ≥ 2` into `cohomEdgeStep`
on page `r + 1`. -/
theorem reindex_edgeStep_eq_cohomEdgeStep
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (hE : IsFirstQuadrant
      (homologicalReindex 2 (by omega)
        (X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological)))
    (n : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    edgeStep
      (homologicalReindex 2 (by omega)
        (X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological))
      hE n r hr =
    eqToHom (by
        rw [homologicalReindex_page_X]
        exact congrArg
          (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page
            (r + 1) (by omega)).X)
          (Prod.ext (by omega) rfl)) ≫
      cohomEdgeStep X hBot n (r + 1) (by omega) ≫
      eqToHom (by
        rw [homologicalReindex_page_X]
        exact congrArg
          (((X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological).page
            (r + 1 + 1) (by omega)).X)
          (Prod.ext (by omega) rfl)) := by
  let f := CochainComplex.homologicalFiltrationBidegreeEquiv
  let E := X.spectralSequence Abelian.SpectralObject.coreE₂Cohomological
  let E' : HomologicalSpectralSequence C 2 := homologicalReindex 2 (by omega) E
  let emb := ComplexShape.Embedding.mk' _ _ f f.injective
    (CochainComplex.homologicalFiltrationBidegreeEquiv_rel_iff r)
  have hf0 : emb.f (0, (n : ℤ)) = (1 - (n : ℤ), -1) := by
    change f (0, (n : ℤ)) = (1 - (n : ℤ), -1)
    rw [CochainComplex.homologicalFiltrationBidegreeEquiv_apply]
    exact Prod.ext (by omega) rfl
  have : IsIso ((E'.page r hr).iCycles (0, (n : ℤ))) := isIso_iCycles_edge hE n r hr
  have : IsIso ((E.page (r + 1) (by omega)).iCycles (1 - (n : ℤ), -1)) :=
    isIso_iCycles_cohomEdge X hBot n (r + 1) (by omega)
  have : IsIso ((E.page (r + 1) (by omega)).iCycles (emb.f (0, (n : ℤ)))) := by
    rw [hf0]
    infer_instance
  let K := E.page (r + 1) (by omega)
  have hnext := emb.next_f_of_surjective f.surjective (0, (n : ℤ))
  have hprev := emb.prev_f_of_surjective f.surjective (0, (n : ℤ))
  let cycIso := K.restrictionCyclesIso emb (0, (n : ℤ)) _ rfl rfl rfl hnext
  have hcyc : (K.restriction emb).iCycles (0, (n : ℤ)) =
      cycIso.hom ≫ K.iCycles (emb.f (0, (n : ℤ))) := by
    have h1 := K.restrictionCyclesIso_hom_iCycles emb (0, (n : ℤ)) _ rfl rfl rfl hnext
    have hxi : (K.restrictionXIso emb (rfl : emb.f (0, (n : ℤ)) = emb.f (0, (n : ℤ)))).hom =
        𝟙 _ := by
      simp [HomologicalComplex.restrictionXIso]
    rw [hxi, Category.comp_id] at h1
    exact h1.symm
  have hπ : (K.restriction emb).homologyπ (0, (n : ℤ)) ≫
      (K.restrictionHomologyIso emb _ (0, (n : ℤ)) _ rfl rfl rfl rfl rfl hprev hnext).hom =
      cycIso.hom ≫ K.homologyπ (emb.f (0, (n : ℤ))) :=
    K.homologyπ_restrictionHomologyIso_hom emb _ (0, (n : ℤ)) _ rfl rfl rfl rfl rfl hprev hnext
  have hEqMain :
      inv (K.iCycles (emb.f (0, (n : ℤ)))) ≫ K.homologyπ (emb.f (0, (n : ℤ))) ≫
        (E.iso (r + 1) (r + 1 + 1) (emb.f (0, (n : ℤ))) rfl (by omega)).hom =
      eqToHom (congrArg K.X hf0) ≫
        cohomEdgeStep X hBot n (r + 1) (by omega) ≫
        eqToHom (congrArg ((E.page (r + 1 + 1) (by omega)).X) hf0.symm) := by
    dsimp only [cohomEdgeStep]
    have hgen : ∀ (P : ℤ × ℤ) (hP : P = (1 - (n : ℤ), -1)) [IsIso (K.iCycles P)],
        inv (K.iCycles P) ≫ K.homologyπ P ≫
          (E.iso (r + 1) (r + 1 + 1) P rfl (by omega)).hom =
        eqToHom (congrArg K.X hP) ≫
          (inv (K.iCycles (1 - (n : ℤ), -1)) ≫
            K.homologyπ (1 - (n : ℤ), -1) ≫
            (E.iso (r + 1) (r + 1 + 1) (1 - (n : ℤ), -1) rfl (by omega)).hom) ≫
          eqToHom (congrArg ((E.page (r + 1 + 1) (by omega)).X) hP.symm) := by
      rintro _ rfl _
      simp
    exact hgen (emb.f (0, (n : ℤ))) hf0
  change edgeStep E' hE n r hr = _
  rw [← cancel_epi ((E'.page r hr).iCycles (0, (n : ℤ)))]
  rw [edgeStep_eq]
  rw [IsIso.hom_inv_id_assoc]
  change (K.restriction emb).homologyπ (0, (n : ℤ)) ≫
      (K.restrictionHomologyIso emb _ (0, (n : ℤ)) _ rfl rfl rfl rfl rfl hprev hnext).hom ≫
      (E.iso (r + 1) (r + 1 + 1) (emb.f (0, (n : ℤ))) rfl (by omega)).hom =
    (K.restriction emb).iCycles (0, (n : ℤ)) ≫
      (eqToHom (congrArg K.X hf0) ≫
        cohomEdgeStep X hBot n (r + 1) (by omega) ≫
        eqToHom (congrArg ((E.page (r + 1 + 1) (by omega)).X) hf0.symm))
  rw [← Category.assoc, hπ, hcyc, Category.assoc, Category.assoc, ← hEqMain,
    IsIso.hom_inv_id_assoc]

/-- On the zeroth filtration stage, the composite
`H^{-n}(⊥ ≤ 0) ⟶ E^{-n}(⊥ ≤ -1 ≤ 0 ≤ 0) ⟶ E¹_{0, n} ⟶ H^{-n}(-1 ≤ 0)` is the natural map
`(X.H (-n)).map (twoδ₁Toδ₀ (⊥ ≤ -1) (-1 ≤ 0) (⊥ ≤ 0))`. -/
theorem pOpcycles_opcyclesToE_edgePageIso_two_firstPage
    (hBot : ∀ (i : ℤ), i ≤ -1 → ∀ m : ℤ,
      IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))))
    (n : ℕ) :
    X.pOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt)))
        (homOfLE (le_refl ((0 : ℤ) : EInt))) (-(n : ℤ)) ≫
      X.opcyclesToE (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt)))
        (homOfLE (WithBotTop.coe_le_coe.2 (by omega : (-1 : ℤ) ≤ 0)))
        (homOfLE (le_refl ((0 : ℤ) : EInt)))
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt))) (Subsingleton.elim _ _)
        (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) ≫
      (edgePageIso X hBot n 2 le_rfl).hom ≫
      (X.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
        (1 - (n : ℤ), -1) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt) rfl
        (by
          change ((0 : ℤ) : EInt) = (((-1 : ℤ) + 1 : ℤ) : EInt)
          congr 1)
        (-(n : ℤ)) (by
          change -(n : ℤ) = (1 - (n : ℤ)) + (-1 : ℤ)
          omega)).hom =
    (X.H (-(n : ℤ))).map (twoδ₁Toδ₀
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt)))
      (homOfLE (WithBotTop.coe_le_coe.2 (by omega : (-1 : ℤ) ≤ 0)))
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt))) (Subsingleton.elim _ _)) := by
  have hfp := X.spectralSequenceFirstPageXIso_hom Abelian.SpectralObject.coreE₂Cohomological
    (1 - (n : ℤ), -1) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt) rfl
    (by
      change ((0 : ℤ) : EInt) = (((-1 : ℤ) + 1 : ℤ) : EInt)
      congr 1)
    (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1)
    (by
      change -(n : ℤ) = (1 - (n : ℤ)) + (-1 : ℤ)
      omega)
  have hEdgeFP :
      (edgePageIso X hBot n 2 le_rfl).hom ≫
        (X.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
          (1 - (n : ℤ), -1) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt) rfl
          (by
            change ((0 : ℤ) : EInt) = (((-1 : ℤ) + 1 : ℤ) : EInt)
            congr 1)
          (-(n : ℤ)) (by
            change -(n : ℤ) = (1 - (n : ℤ)) + (-1 : ℤ)
            omega)).hom =
      X.mapFourδ₁Toδ₀' ⊥ ((-1 : ℤ) : EInt) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt) ((0 : ℤ) : EInt)
        bot_le (eInt_coe_le (by omega)) (eInt_coe_le (by omega)) (eInt_coe_le (by omega))
        (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) ≫
        (X.EIsoH (homOfLE (eInt_coe_le (by omega : (-1 : ℤ) ≤ 0)))
          (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1)).hom := by
    rw [hfp]
    dsimp only [edgePageIso, Iso.trans_hom, Iso.symm_hom,
      Abelian.SpectralObject.isoMapFourδ₁Toδ₀'_hom]
    have hcancel :
        (X.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological 2 le_rfl
          (1 - (n : ℤ), -1) ((1 - 2 : ℤ) : EInt) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt)
          ((2 - 2 : ℤ) : EInt)
          (by
            change ((1 - 2 : ℤ) : EInt) = (((-1 : ℤ) - 2 + 2 : ℤ) : EInt)
            congr 1)
          rfl
          (by
            change ((0 : ℤ) : EInt) = (((-1 : ℤ) + 1 : ℤ) : EInt)
            congr 1)
          (by
            change ((2 - 2 : ℤ) : EInt) = (((-1 : ℤ) + 2 - 1 : ℤ) : EInt)
            congr 1)
          (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1)
          (by
            change -(n : ℤ) = (1 - (n : ℤ)) + (-1 : ℤ)
            omega)).inv ≫
        (X.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological 2 le_rfl
          (1 - (n : ℤ), -1) ((-1 : ℤ) : EInt) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt)
          ((0 : ℤ) : EInt)
          (by
            change ((-1 : ℤ) : EInt) = (((-1 : ℤ) - 2 + 2 : ℤ) : EInt)
            congr 1)
          rfl
          (by
            change ((0 : ℤ) : EInt) = (((-1 : ℤ) + 1 : ℤ) : EInt)
            congr 1)
          (by
            change ((0 : ℤ) : EInt) = (((-1 : ℤ) + 2 - 1 : ℤ) : EInt)
            congr 1)
          (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1)
          (by
            change -(n : ℤ) = (1 - (n : ℤ)) + (-1 : ℤ)
            omega)).hom = 𝟙 _ :=
      Iso.inv_hom_id _
    have hstep := congrArg (· ≫ (X.EIsoH (homOfLE (eInt_coe_le (by omega : (-1 : ℤ) ≤ 0)))
      (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1)).hom) hcancel
    rw [Category.id_comp, Category.assoc] at hstep
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hstep)
  rw [hEdgeFP]
  rw [← cancel_mono (X.opcyclesIsoH (homOfLE (eInt_coe_le (by omega : (-1 : ℤ) ≤ 0)))
    (-(n : ℤ) - 1) (-(n : ℤ)) (by omega)).inv]
  simp only [Category.assoc, Abelian.SpectralObject.EIsoH_hom_opcyclesIsoH_inv]
  dsimp only [Abelian.SpectralObject.mapFourδ₁Toδ₀']
  rw [show (𝟙 ((-1 : ℤ) : EInt)) = homOfLE (eInt_coe_le (by omega : (-1 : ℤ) ≤ -1)) from
        Subsingleton.elim _ _,
      show (𝟙 ((0 : ℤ) : EInt)) = homOfLE (eInt_coe_le (by omega : (0 : ℤ) ≤ 0)) from
        Subsingleton.elim _ _]
  rw [X.map_ιE _ _ _ _ _ _ _ (𝟙 _) (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) (by cat_disch)
      (by omega) (by omega),
    X.opcyclesMap_id, Category.comp_id,
    X.opcyclesToE_ιE _ _ _ _ _ (-(n : ℤ) - 1) (-(n : ℤ)) (-(n : ℤ) + 1) (by omega) (by omega),
    X.p_opcyclesMap _ _ _ _ _
      (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt)))
        (homOfLE (eInt_coe_le (by omega : (-1 : ℤ) ≤ 0)))
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt))) (Subsingleton.elim _ _))]
  rw [← cancel_mono (X.opcyclesIsoH (homOfLE (eInt_coe_le (by omega : (-1 : ℤ) ≤ 0)))
    (-(n : ℤ) - 1) (-(n : ℤ)) (by omega)).hom]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Abelian.SpectralObject.opcyclesIsoH_hom _ _ _ _ (by omega),
    show (𝟙 ((0 : ℤ) : EInt)) = homOfLE (eInt_coe_le (by omega : (0 : ℤ) ≤ 0)) from
      Subsingleton.elim _ _,
    Abelian.SpectralObject.p_fromOpcycles]
  have h1 : (X.H (-(n : ℤ))).map (twoδ₂Toδ₁
      (homOfLE (eInt_coe_le (by omega : (-1 : ℤ) ≤ 0)))
      (homOfLE (eInt_coe_le (by omega : (0 : ℤ) ≤ 0)))
      (homOfLE (eInt_coe_le (by omega : (-1 : ℤ) ≤ 0))) (by simp)) = 𝟙 _ := by
    convert (X.H (-(n : ℤ))).map_id _
    cat_disch
  rw [h1, Category.comp_id]

end SpectralObjectEdge

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
