/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreEdgeHomomorphism
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology
public import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cubical.Serre
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.CWComplex.Classical.CellularApproximation
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
public import TauCeti.Topology.Homotopy.MappingPath.PathFibration
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreEdgePersistence

/-!
# First-Quadrant Homology Serre Spectral Sequence, Naturality, and Edge Persistence

This module assembles the complete first-quadrant homology Serre spectral sequence interface for
Serre and Hurewicz fibrations `p : E ⟶ B` over simply connected bases `B`, together with:

1. **Simplicial and cubical Serre spectral sequences, `E²`-page, strong convergence, and standard
   specializations**:
   * `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.cubicalHomologicalSerreSS` and
     `simplicialCubicalSerreSSIso`: cubical skeletal
     filtration and natural isomorphism between the simplicial and cubical Serre spectral sequences
     (for CW and arbitrary bases).
   * `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.hurewiczSerreSSSecondPageIso`,
     `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.serreSecondPageIsoInt`,
     `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.serreSecondPageIsoLocalized`, and
     `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.serreSecondPageIsoRat`: `E²`-page
     identifications `E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); R))` for Hurewicz/Serre fibrations over
     `R = ℤ`, localizations `ℤ_{(p)}`, and `ℚ`.
   * `serreSS_strongConvergence`: strong first-quadrant
     convergence to `H_{k+q}(E; R)` via the exhaustive abutment filtration.
   * `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.nConnectedCoverSerrePageTwo`,
     `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.pathLoopEMSerrePageTwo`, and
     `isZero_singularHomology_pathLoopTotal_of_ne_zero`:
     specializations to the `(m + 2)`-connected cover `nConnectedCoverProj (m + 2) X x` with fibre
     `K(π_{m+2}(X), m + 1)` and to the path-loop fibration
     `K(G, m + 1) → P K(G, m + 2) → K(G, m + 2)`.
2. **Naturality of `E^r`-pages and differentials `d_r`**:
   * `homologicalSerreSSMap`: strict functorial
     naturality for cellular morphisms of fibrations over CW complexes (`homologicalSerreSSMap_id`,
     `homologicalSerreSSMap_comp`, `homologicalSerreSSMap_d_naturality`).
   * `PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.arbitraryBaseHomologicalSerreSSMap` and
     `arbitraryBaseHomologicalSerreSSMap_d_naturality`:
     naturality of all `E^r`-pages and differentials `d_r : E^r_{k, q} ⟶ E^r_{k - r, q + r - 1}`
     under arbitrary continuous morphisms of fibrations `(f_E, f_B)` (including endomorphisms such
     as power maps `[k]` on H-spaces and Eilenberg–Mac Lane spaces).
3. **Serre-class edge persistence and eigenvalue differential annihilation**:
   * `isoModSerre_fiberIota_of_secondPage_homology`:
     if `H_k(B; H_q(p⁻¹(b₀); R))` belongs to a Serre class `P` for all `k + q ∈ {n, n + 1}` with
     `(k, q) ≠ (0, n)`, then `H_n(p⁻¹(b₀); R) ⟶ H_n(E; R)` is a `P`-isomorphism (instantiated for
     finitely generated modules, torsion groups, `d`-power torsion, and Soulé Serre classes).
   * `weightDifferentialFactor_smul_serreD_eq_zero` and
     `weightDifferentialFactor_pow_smul_kernel_serreEdge_eq_zero`: annihilation of differentials
     hitting `E^r_{0, n}` by `∏_{w=2}^{n+1} (k - k^w)` under weight polynomial endomorphisms.
4. **Concrete ground witnesses and sharpness counterexamples**:
   * Ground witnesses over `ℤ`, `ℚ`, `ZMod 3`, `PUnit`, and `S²`, plus the explicit `n = 2, k = 2`
     annihilation witness `(12 : ℤ) • d_r = 0`.
   * Topological sharpness counterexample
     `not_isTorsionModInt_isoModSerre_fiberIota_sphereTwo_prod_punit` on `S² × PUnit ⟶ S²` showing
     the
     off-edge hypothesis in Serre-class edge persistence is sharp, together with the matching-weight
     sharpness witness for differential annihilation.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapters II–III.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapters I–II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex AlgebraicTopology
  Set Topology Topology.RelCWComplex unitInterval

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

/-! ### Section 1: Cubical Comparison, `E²`-Page, Strong Convergence, and Standard Fibrations -/

section CubicalAndConvergence

variable {E B : TopCat.{u}} {p : E ⟶ B}

/-- The classical first-quadrant homological cubical Serre spectral sequence starting at page `2`
for a continuous map `p : E ⟶ B` over a CW complex `B`. -/
abbrev cubicalHomologicalSerreSS [T2Space B] [CWComplex (univ : Set B)] (p : E ⟶ B)
    (R : Type u) [Ring R] : HomologicalSpectralSequence (ModuleCat.{u} R) 2 :=
  homologicalReindex 2 (by omega) (TauCeti.TopCat.cubicalSerreSpectralSequence (univ : Set B) p R)

/-- **Simplicial–cubical comparison isomorphism (CW base).** The Eilenberg–Zilber/cubical
comparison map induces an isomorphism of homological Serre spectral sequences
`homologicalSerreSS p R ≅ cubicalHomologicalSerreSS p R` starting at page `2`. -/
def simplicialCubicalSerreSSIso [T2Space B] [CWComplex (univ : Set B)] (p : E ⟶ B)
    (R : Type u) [Ring R] :
    homologicalSerreSS p R ≅ cubicalHomologicalSerreSS p R :=
  spectralSequenceIsoOfPagewiseIsIso
    (homologicalReindexMap 2 (by omega)
      (TauCeti.singularToCubicalSpectralSequenceMap R
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)))
    fun r hr pq ↦ by
      rw [homologicalReindexMap_hom_f]
      exact TauCeti.isIso_singularToCubicalSpectralSequenceMap_hom_f R
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p) (r + 1) (by omega) _

/-- The classical first-quadrant homological cubical Serre spectral sequence over an arbitrary base
space `B`, defined via `sigmaCWApproximation B`. -/
abbrev arbitraryBaseCubicalHomologicalSerreSS (p : E ⟶ B) (R : Type u) [Ring R] :
    HomologicalSpectralSequence (ModuleCat.{u} R) 2 :=
  cubicalHomologicalSerreSS (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p) R

/-- **Simplicial–cubical comparison isomorphism (arbitrary base).** -/
def arbitraryBaseSimplicialCubicalSerreSSIso (p : E ⟶ B) (R : Type u) [Ring R] :
    arbitraryBaseHomologicalSerreSS p R ≅ arbitraryBaseCubicalHomologicalSerreSS p R :=
  simplicialCubicalSerreSSIso (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p) R

/-- **`E²`-page isomorphism for the cubical Serre spectral sequence.** -/
def arbitraryBaseCubicalSerreSSSecondPageIso [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R] (b₀ : B) (k q : ℕ) :
    ((arbitraryBaseCubicalHomologicalSerreSS p R).page 2 le_rfl).X (k, q) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b₀))).obj B :=
  let e := arbitraryBaseSimplicialCubicalSerreSSIso p R
  ({ hom := (e.inv.hom 2 le_rfl).f (k, q)
     inv := (e.hom.hom 2 le_rfl).f (k, q)
     hom_inv_id := congrArg (fun φ ↦ (φ.hom 2 le_rfl).f (k, q)) e.inv_hom_id
     inv_hom_id := congrArg (fun φ ↦ (φ.hom 2 le_rfl).f (k, q)) e.hom_inv_id } :
      ((arbitraryBaseCubicalHomologicalSerreSS p R).page 2 le_rfl).X (k, q) ≅
        ((arbitraryBaseHomologicalSerreSS p R).page 2 le_rfl).X (k, q)) ≪≫
    arbitraryBaseHomologicalSerreSSSecondPageIso hp R b₀ k q

/-- **`E²`-page isomorphism for a Hurewicz fibration** over a simply connected base. -/
def hurewiczSerreSSSecondPageIso [SimplyConnectedSpace B]
    (hp : TauCeti.IsHurewiczFibration.{u} p) (R : Type u) [CommRing R] (b₀ : B) (k q : ℕ) :
    ((arbitraryBaseHomologicalSerreSS p R).page 2 le_rfl).X (k, q) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b₀))).obj B :=
  arbitraryBaseHomologicalSerreSSSecondPageIso hp.mem_serreFibrations R b₀ k q

/-- Integral `E²`-page isomorphism `E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); ℤ))`. -/
def serreSecondPageIsoInt {E B : TopCat.{0}} {p : E ⟶ B} [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (b₀ : B) (k q : ℕ) :
    ((arbitraryBaseHomologicalSerreSS p ℤ).page 2 le_rfl).X (k, q) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
          (p.fiber b₀))).obj B :=
  arbitraryBaseHomologicalSerreSSSecondPageIso hp ℤ b₀ k q

/-- Localized integral `E²`-page isomorphism over `ℤ_{(P)}` for any prime ideal `P` of `ℤ`. -/
def serreSecondPageIsoLocalized {E B : TopCat.{0}} {p : E ⟶ B} [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (P : Ideal ℤ) [P.IsPrime] (b₀ : B) (k q : ℕ) :
    ((arbitraryBaseHomologicalSerreSS p (Localization.AtPrime P)).page 2 le_rfl).X (k, q) ≅
      ((singularHomologyFunctor (ModuleCat.{0} (Localization.AtPrime P)) k).obj
        (((singularHomologyFunctor (ModuleCat.{0} (Localization.AtPrime P)) q).obj
          (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P))).obj
          (p.fiber b₀))).obj B :=
  arbitraryBaseHomologicalSerreSSSecondPageIso hp (Localization.AtPrime P) b₀ k q

/-- Rational `E²`-page isomorphism `E²_{k, q} ≅ H_k(B; H_q(p⁻¹(b₀); ℚ))`. -/
def serreSecondPageIsoRat {E B : TopCat.{0}} {p : E ⟶ B} [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (b₀ : B) (k q : ℕ) :
    ((arbitraryBaseHomologicalSerreSS p ℚ).page 2 le_rfl).X (k, q) ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj
          (p.fiber b₀))).obj B :=
  arbitraryBaseHomologicalSerreSSSecondPageIso hp ℚ b₀ k q

/-- **Strong convergence of the first-quadrant homology Serre spectral sequence.**
For any Serre fibration `p : E ⟶ B`, ring `R`, and total degree `n : ℕ`:
1. the spectral sequence is first-quadrant (`E²_{k, q} = 0` outside `k, q ≥ 0`);
2. the abutment filtration on `(p.arbitraryBaseSerreSpectralObject R).abutment (-n) ≅ H_n(E; R)`
   satisfies `F_b = 0` for `b < 0` and `F_b ≅ H_n(E; R)` for `n ≤ b`;
3. for every `k, q : ℤ` with `k + q = n` and every `r ≥ max (k + 2) (q + 2)`,
   `E^r_{k, q} ≅ F_k H_n / F_{k - 1} H_n`. -/
theorem serreSS_strongConvergence (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R]
    (n : ℕ) :
    IsFirstQuadrant (arbitraryBaseHomologicalSerreSS p R) ∧
      Nonempty ((p.arbitraryBaseSerreSpectralObject R).abutment (-(n : ℤ)) ≅
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj E) ∧
      (∀ b : ℤ, b < 0 → IsZero ((p.arbitraryBaseSerreSpectralObject R).abutmentFiltration b
        (-(n : ℤ)))) ∧
      (∀ b : ℤ, (n : ℤ) ≤ b → IsIso ((p.arbitraryBaseSerreSpectralObject R).abutmentFiltrationι b
        (-(n : ℤ)))) ∧
      (∀ (r k q : ℤ) (hr : 2 ≤ r), k + 2 ≤ r → q + 2 ≤ r →
        Nonempty (((arbitraryBaseHomologicalSerreSS p R).page r hr).X (k, q) ≅
          cokernel ((p.arbitraryBaseSerreSpectralObject R).abutmentFiltrationMap (k - 1)
            (-(k + q))))) :=
  ⟨isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp R,
    ⟨TauCeti.TopCat.arbitraryBaseSerreAbutmentIso hp R n⟩,
    fun _ hb ↦ TopCat.Hom.isZero_arbitraryBaseSerreSpectralObject_abutmentFiltration p R hb _,
    fun _ hb ↦ TauCeti.TopCat.isIso_arbitraryBaseSerreSpectralObject_abutmentFiltrationι hp R n hb,
    fun r k q hr hk hq ↦
      ⟨arbitraryBaseHomologicalSerreSSPageXIsoGraded hp R r hr k q (by omega) hq⟩⟩

/-- Any Eilenberg–Mac Lane space `K(G, m + 2)` (degree `≥ 2`) is simply connected. -/
theorem simplyConnectedSpace_of_isEilenbergMacLaneSpace {G : Type u} [Group G] {m : ℕ}
    {K : Type u} [TopologicalSpace K] {k₀ : K}
    (hK : TauCeti.IsEilenbergMacLaneSpace G (m + 2) K k₀) :
    SimplyConnectedSpace K := by
  have hpc : PathConnectedSpace K := (TauCeti.isEilenbergMacLaneSpace_iff.1 hK).1
  have hpi1 : Subsingleton (π_ 1 K k₀) :=
    (TauCeti.isEilenbergMacLaneSpace_iff.1 hK).2.1 1 one_ne_zero (by omega)
  have hfg : Subsingleton (FundamentalGroup K k₀) :=
    HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 hpi1
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup k₀

/-- **`E²`-page for the `(m + 2)`-connected cover fibration `nConnectedCoverProj (m + 2) X x`.** -/
def nConnectedCoverSerreSecondPageIso (X : TopCat.{u}) [SimplyConnectedSpace X] (x : X) (m : ℕ)
    (R : Type u) [CommRing R] (k q : ℕ) :
    ((arbitraryBaseHomologicalSerreSS (TauCeti.nConnectedCoverProj (m + 2) X x) R).page 2
        le_rfl).X (k, q) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          ((TauCeti.nConnectedCoverProj (m + 2) X x).fiber x))).obj X :=
  arbitraryBaseHomologicalSerreSSSecondPageIso
    (TauCeti.serreFibrations_nConnectedCoverProj (m + 2) X x) R x k q

/-- **Serre spectral sequence summary for the `(m + 2)`-connected cover fibration.**
For an `(m + 1)`-connected (in particular simply connected) space `X` with basepoint `x`:
1. `nConnectedCoverProj (m + 2) X x` is a Hurewicz and Serre fibration;
2. its fibre over `x` is a `K(π_{m+2}(X, x), m + 1)`;
3. its first-quadrant homology Serre spectral sequence has `E²_{k, q} ≅ H_k(X; H_q(F; R))` and
   converges strongly to `H_{k+q}(X⟨m + 2⟩; R)`. -/
theorem nConnectedCoverSerrePageTwo (X : TopCat.{u}) [T2Space X] [SimplyConnectedSpace X] (x : X)
    (m : ℕ) (hX : ∀ k, k ≠ 0 → k < m + 2 → Subsingleton (π_ k X x)) (R : Type u) [CommRing R] :
    TauCeti.IsHurewiczFibration.{u} (TauCeti.nConnectedCoverProj (m + 2) X x) ∧
      TauCeti.TopCat.serreFibrations (TauCeti.nConnectedCoverProj (m + 2) X x) ∧
      (∃ y, TauCeti.IsEilenbergMacLaneSpace (π_ (m + 2) X x) (m + 1)
        ((TauCeti.nConnectedCoverProj (m + 2) X x).fiber x) y) ∧
      (∀ k q : ℕ, Nonempty
        (((arbitraryBaseHomologicalSerreSS (TauCeti.nConnectedCoverProj (m + 2) X x) R).page 2
            le_rfl).X (k, q) ≅
          ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
            (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
              ((TauCeti.nConnectedCoverProj (m + 2) X x).fiber x))).obj X)) :=
  ⟨TauCeti.isHurewiczFibration_nConnectedCoverProj (m + 2) X x,
    TauCeti.serreFibrations_nConnectedCoverProj (m + 2) X x,
    TauCeti.isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x m hX x,
    fun k q ↦ ⟨nConnectedCoverSerreSecondPageIso X x m R k q⟩⟩

/-- The canonical path-loop fibration `P_{k₀} K ⟶ K` over a pointed space `(K, k₀)`. -/
def pathLoopProj (K : TopCat.{u}) (k₀ : K) :
    TopCat.of (TauCeti.MappingPathFiber (ContinuousMap.id K) k₀) ⟶ K :=
  TopCat.ofHom (TauCeti.MappingPathFiber.proj (ContinuousMap.id K) k₀)

/-- The path-loop projection `P_{k₀} K ⟶ K` is a Hurewicz fibration. -/
theorem isHurewiczFibration_pathLoopProj (K : TopCat.{u}) (k₀ : K) :
    TauCeti.IsHurewiczFibration.{u} (pathLoopProj K k₀) :=
  TauCeti.MappingPathFiber.isHurewiczFibration_proj (ContinuousMap.id K) k₀

/-- The path-loop projection `P_{k₀} K ⟶ K` is a Serre fibration. -/
theorem serreFibrations_pathLoopProj (K : TopCat.{u}) (k₀ : K) :
    TauCeti.TopCat.serreFibrations (pathLoopProj K k₀) :=
  (isHurewiczFibration_pathLoopProj K k₀).mem_serreFibrations

/-- The path-loop total space `P_{k₀} K` is contractible, so its positive-degree singular homology
vanishes. -/
theorem isZero_singularHomology_pathLoopTotal_of_ne_zero (K : TopCat.{u}) (k₀ : K) (R : Type u)
    [Ring R] {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (TauCeti.MappingPathFiber (ContinuousMap.id K) k₀))) :=
  TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R)
    (TopCat.of (TauCeti.MappingPathFiber (ContinuousMap.id K) k₀)) hn

/-- **`E²`-page for the path-loop fibration `K(G, m + 1) → P K(G, m + 2) → K(G, m + 2)`.** -/
def pathLoopEMSerreSecondPageIso {G : Type u} [Group G] {m : ℕ} {K : TopCat.{u}} {k₀ : K}
    (hK : TauCeti.IsEilenbergMacLaneSpace G (m + 2) K k₀) (R : Type u) [CommRing R] (k q : ℕ) :
    ((arbitraryBaseHomologicalSerreSS (pathLoopProj K k₀) R).page 2 le_rfl).X (k, q) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          ((pathLoopProj K k₀).fiber k₀))).obj K :=
  have : SimplyConnectedSpace K := simplyConnectedSpace_of_isEilenbergMacLaneSpace hK
  arbitraryBaseHomologicalSerreSSSecondPageIso (serreFibrations_pathLoopProj K k₀) R k₀ k q

/-- **Path-loop Serre spectral sequence for Eilenberg–Mac Lane spaces.**
For `K = K(G, m + 2)` with basepoint `k₀`:
1. `pathLoopProj K k₀` is a Hurewicz and Serre fibration with contractible total space (vanishing
   homology in degrees `n ≠ 0`);
2. its fibre over `k₀` is a `K(G, m + 1)`;
3. its `E²`-page satisfies `E²_{k, q} ≅ H_k(K; H_q(F; R))`;
4. when `m = 0`, the fibre `F = K(G, 1)` has `H_q(F; R) ≅ H_q(G; R)` (group homology). -/
theorem pathLoopEMSerrePageTwo {G : Type u} [Group G] {m : ℕ} {K : TopCat.{u}} {k₀ : K}
    (hK : TauCeti.IsEilenbergMacLaneSpace G (m + 2) K k₀) (R : Type u) [CommRing R] :
    TauCeti.IsHurewiczFibration.{u} (pathLoopProj K k₀) ∧
      (∀ n : ℕ, n ≠ 0 →
        IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
          (TopCat.of (TauCeti.MappingPathFiber (ContinuousMap.id K) k₀)))) ∧
      (∃ y, TauCeti.IsEilenbergMacLaneSpace G (m + 1) ((pathLoopProj K k₀).fiber k₀) y) ∧
      (∀ k q : ℕ, Nonempty
        (((arbitraryBaseHomologicalSerreSS (pathLoopProj K k₀) R).page 2 le_rfl).X (k, q) ≅
          ((singularHomologyFunctor (ModuleCat.{u} R) k).obj
            (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
              ((pathLoopProj K k₀).fiber k₀))).obj K)) := by
  refine ⟨isHurewiczFibration_pathLoopProj K k₀,
    fun n hn ↦ isZero_singularHomology_pathLoopTotal_of_ne_zero K k₀ R hn, ?_,
    fun k q ↦ ⟨pathLoopEMSerreSecondPageIso hK R k q⟩⟩
  obtain ⟨y, hy⟩ := hK.exists_fiber_mappingPathFiberProj (ContinuousMap.id K) k₀ k₀
  exact ⟨y, hy⟩

/-- In the `m = 0` path-loop fibration `K(G, 1) → P K(G, 2) → K(G, 2)`, the fibre singular
homology identifies with group homology `H_q(G; R)`. -/
theorem pathLoopEMTwo_fiber_homology_iso_groupHomology {G : Type u} [Group G] {K : TopCat.{u}}
    {k₀ : K} (hK : TauCeti.IsEilenbergMacLaneSpace G 2 K k₀) (R : Type u) [CommRing R] (q : ℕ) :
    Nonempty ((((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        ((pathLoopProj K k₀).fiber k₀)).homology q ≅
      groupHomology (Rep.trivial R G R) q) := by
  obtain ⟨y, hy⟩ := hK.exists_fiber_mappingPathFiberProj (ContinuousMap.id K) k₀ k₀
  have h1 : TauCeti.IsEilenbergMacLaneSpaceOne G ((pathLoopProj K k₀).fiber k₀) y :=
    TauCeti.isEilenbergMacLaneSpace_one_iff.1 hy
  exact h1.nonempty_singularHomologyIsoGroupHomology R q

end CubicalAndConvergence

/-! ### Section 2: Naturality of the `E^r`-Pages and Differentials `d_r` -/

section Naturality

variable {E B E' B' E'' B'' : TopCat.{u}}

/-- A cellular map `f_B : B ⟶ B'` of CW complexes lifts along any commutative square
`f_E ≫ p' = p ≫ f_B` to a filtration-preserving map on preimage skeleta. -/
theorem mapsTo_preimageSkeleton_of_isCellular [T2Space B] [CWComplex (univ : Set B)]
    [T2Space B'] [CWComplex (univ : Set B')] {p : E ⟶ B} {p' : E' ⟶ B'}
    {f_E : E ⟶ E'} {f_B : B ⟶ B'} (sq : CommSq f_E p p' f_B)
    (hfB : TauCeti.IsCellular (univ : Set B) (univ : Set B')
      (TopCat.ofHom (f_B.hom.restrictPreimage univ))) (q : ℤ) :
    Set.MapsTo f_E (TauCeti.preimageSkeleton (univ : Set B) p q)
      (TauCeti.preimageSkeleton (univ : Set B') p' q) := by
  intro e he
  rw [TauCeti.preimageSkeleton_def] at he ⊢
  rw [Set.mem_preimage] at he ⊢
  have hcomm : p' (f_E e) = f_B (p e) := ConcreteCategory.congr_hom sq.w e
  rw [hcomm]
  exact (TauCeti.isCellular_univ_iff.1 hfB) (q + 1).toNat he

/-- **Naturality morphism of homological Serre spectral sequences (CW base, starting at page `1`).**
Any morphism of fibrations `(f_E, f_B)` over a cellular CW base map `f_B` induces a morphism of
spectral sequences starting at page `1`. -/
def homologicalSerreSSPageOneMap [T2Space B] [CWComplex (univ : Set B)]
    [T2Space B'] [CWComplex (univ : Set B')] {p : E ⟶ B} {p' : E' ⟶ B'}
    {f_E : E ⟶ E'} {f_B : B ⟶ B'} (sq : CommSq f_E p p' f_B)
    (hfB : TauCeti.IsCellular (univ : Set B) (univ : Set B')
      (TopCat.ofHom (f_B.hom.restrictPreimage univ))) (R : Type u) [Ring R] :
    homologicalSerreSSPageOne p R ⟶ homologicalSerreSSPageOne p' R :=
  homologicalReindexMap 1 le_rfl
    (TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of R R)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B')) p')
      f_E (mapsTo_preimageSkeleton_of_isCellular sq hfB))

/-- **Naturality morphism of homological Serre spectral sequences (CW base, page `2`).** -/
def homologicalSerreSSMap [T2Space B] [CWComplex (univ : Set B)]
    [T2Space B'] [CWComplex (univ : Set B')] {p : E ⟶ B} {p' : E' ⟶ B'}
    {f_E : E ⟶ E'} {f_B : B ⟶ B'} (sq : CommSq f_E p p' f_B)
    (hfB : TauCeti.IsCellular (univ : Set B) (univ : Set B')
      (TopCat.ofHom (f_B.hom.restrictPreimage univ))) (R : Type u) [Ring R] :
    homologicalSerreSS p R ⟶ homologicalSerreSS p' R :=
  homologicalReindexMap 2 (by omega)
    (TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of R R)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B')) p')
      f_E (mapsTo_preimageSkeleton_of_isCellular sq hfB))

/-- Strict identity functoriality of `homologicalSerreSSMap`. -/
@[simp]
theorem homologicalSerreSSMap_id [T2Space B] [CWComplex (univ : Set B)] (p : E ⟶ B)
    (R : Type u) [Ring R] :
    homologicalSerreSSMap (CommSq.mk (by simp : 𝟙 E ≫ p = p ≫ 𝟙 B))
      (TauCeti.isCellular_univ_iff.2 fun _ _ h ↦ h) R = 𝟙 (homologicalSerreSS p R) := by
  dsimp only [homologicalSerreSSMap]
  rw [TauCeti.filteredSpaceSpectralSequenceMap_id, homologicalReindexMap_id]

/-- Strict composition functoriality of `homologicalSerreSSMap`. -/
theorem homologicalSerreSSMap_comp [T2Space B] [CWComplex (univ : Set B)]
    [T2Space B'] [CWComplex (univ : Set B')] [T2Space B''] [CWComplex (univ : Set B'')]
    {p : E ⟶ B} {p' : E' ⟶ B'} {p'' : E'' ⟶ B''}
    {f_E : E ⟶ E'} {f_B : B ⟶ B'} {g_E : E' ⟶ E''} {g_B : B' ⟶ B''}
    (sq₁ : CommSq f_E p p' f_B) (sq₂ : CommSq g_E p' p'' g_B)
    (hfB : TauCeti.IsCellular (univ : Set B) (univ : Set B')
      (TopCat.ofHom (f_B.hom.restrictPreimage univ)))
    (hgB : TauCeti.IsCellular (univ : Set B') (univ : Set B'')
      (TopCat.ofHom (g_B.hom.restrictPreimage univ))) (R : Type u) [Ring R] :
    homologicalSerreSSMap (sq₁.horiz_comp sq₂)
      (TauCeti.isCellular_univ_iff.2 fun n _ h ↦
        TauCeti.isCellular_univ_iff.1 hgB n (TauCeti.isCellular_univ_iff.1 hfB n h)) R =
      homologicalSerreSSMap sq₁ hfB R ≫ homologicalSerreSSMap sq₂ hgB R := by
  dsimp only [homologicalSerreSSMap]
  rw [TauCeti.filteredSpaceSpectralSequenceMap_comp (g := f_E) (g' := g_E)
      (hg := mapsTo_preimageSkeleton_of_isCellular sq₁ hfB)
      (hg' := mapsTo_preimageSkeleton_of_isCellular sq₂ hgB),
    homologicalReindexMap_comp]

/-- **Naturality of differentials `d_r : E^r_{k, q} ⟶ E^r_{k - r, q + r - 1}` (CW base).** -/
theorem homologicalSerreSSMap_d_naturality [T2Space B] [CWComplex (univ : Set B)]
    [T2Space B'] [CWComplex (univ : Set B')] {p : E ⟶ B} {p' : E' ⟶ B'}
    {f_E : E ⟶ E'} {f_B : B ⟶ B'} (sq : CommSq f_E p p' f_B)
    (hfB : TauCeti.IsCellular (univ : Set B) (univ : Set B')
      (TopCat.ofHom (f_B.hom.restrictPreimage univ))) (R : Type u) [Ring R]
    (r : ℤ) (hr : 2 ≤ r) (k q : ℤ) :
    (((homologicalSerreSSMap sq hfB R).hom r hr).f (k, q)) ≫
        ((homologicalSerreSS p' R).page r hr).d (k, q) (k - r, q + r - 1) =
      ((homologicalSerreSS p R).page r hr).d (k, q) (k - r, q + r - 1) ≫
        (((homologicalSerreSSMap sq hfB R).hom r hr).f (k - r, q + r - 1)) :=
  ((homologicalSerreSSMap sq hfB R).hom r hr).comm (k, q) (k - r, q + r - 1)

/-- A morphism `f : E ⟶ E'` over `𝟙 B` between Serre fibrations over a CW complex `B` that induces
isomorphisms on every fibre homology `H_t(p⁻¹(b); R) ⟶ H_t(p'⁻¹(b); R)` induces an isomorphism on
every object of every page `r ≥ 2` of the Serre spectral sequence. -/
private theorem isIso_serreSpectralSequenceMap_of_fiberIsIso [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} {p' : E' ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    (hp' : TauCeti.TopCat.serreFibrations p') {f : E ⟶ E'} (hf : f ≫ p' = p)
    (R : Type u) [Ring R]
    (hfib : ∀ (b : B) (t : ℕ), IsIso
      (((singularHomologyFunctor (ModuleCat.{u} R) t).obj (ModuleCat.of R R)).map
        ((CommSq.mk (hf.trans (Category.comp_id p).symm)).fiberMap b)))
    (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    let hmaps : ∀ q : ℤ, Set.MapsTo f (TauCeti.preimageSkeleton (univ : Set B) p q)
        (TauCeti.preimageSkeleton (univ : Set B) p' q) := fun q e he ↦ by
      rw [TauCeti.preimageSkeleton_def] at he ⊢
      rw [Set.mem_preimage] at he ⊢
      have hcomm : p' (f e) = p e := ConcreteCategory.congr_hom hf e
      rwa [hcomm]
    IsIso (((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of R R)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
      (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p') f hmaps).hom r hr).f pq) := by
  intro hmaps
  refine TauCeti.isIso_filteredSpaceSpectralSequenceMap_hom_f (ModuleCat.of R R)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
    (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p') f hmaps (fun q n ↦ ?_) r hr pq
  rcases lt_or_ge q (-1 : ℤ) with hlt | hge
  · have hz : ∀ {F₀ : TopCat.{u}} (q₀ : F₀ ⟶ B),
        IsZero ((TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) q₀
          (Int.le_add_one le_rfl : q ≤ q + 1))).singularHomology (ModuleCat.of R R) n) := by
      intro F₀ q₀
      have hq : TauCeti.preimageSkeleton (univ : Set B) q₀ q = q₀ ⁻¹' (∅ : Set B) :=
        TauCeti.preimageSkeleton_of_neg (C := (univ : Set B)) q₀ (by omega : q < 0)
      have hq1 : TauCeti.preimageSkeleton (univ : Set B) q₀ (q + 1) = q₀ ⁻¹' (∅ : Set B) :=
        TauCeti.preimageSkeleton_of_neg (C := (univ : Set B)) q₀ (by omega : q + 1 < 0)
      exact (TopPair.isZero_singularHomology_ofInclusion_congr (ModuleCat.of R R) _
        (subset_refl (q₀ ⁻¹' (∅ : Set B) : Set F₀)) hq1 hq n).2
        (TopPair.isZero_singularHomology_ofInclusion_self (ModuleCat.of R R) _ n)
    exact (hz p).isIso (hz p') _
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, q = (k : ℤ) - 1 := ⟨(q + 1).toNat, by omega⟩
    rcases lt_or_ge n k with hnk | hkn
    · have hz : ∀ {F₀ : TopCat.{u}} {q₀ : F₀ ⟶ B}, TauCeti.TopCat.serreFibrations q₀ →
          IsZero ((TopPair.ofInclusion (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) q₀
            (Int.le_add_one le_rfl : q ≤ q + 1))).singularHomology (ModuleCat.of R R) n) := by
        intro F₀ q₀ hq₀
        rw [TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair
          (C := (univ : Set B)) (p := q₀) k q hk]
        exact (TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair (univ : Set B)
          hq₀ R k n).isZero_pt (Functor.isZero _ fun ⟨j⟩ ↦
            TauCeti.TopCat.isZero_singularHomology_preimage_sphere (ModuleCat.of R R)
              (TauCeti.TopCat.mem_serreFibrations_pullbackFst hq₀
                (TauCeti.TopCat.cellULiftMap (univ : Set B) k j)) (by simpa using hnk))
      exact (hz hp).isIso (hz hp') _
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hkn
      let sq : CommSq f p p' (𝟙 B) := CommSq.mk (hf.trans (Category.comp_id p).symm)
      have hnat := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality
        (C := (univ : Set B)) hp R hp' hf k t
        (fun j ↦ sq.fiberMap (map k j 0)) (fun j x ↦ sq.fiberMap_apply_coe (map k j 0) x)
      have : ∀ j : cell (univ : Set B) k, IsIso
          (((singularHomologyFunctor (ModuleCat.{u} R) t).obj (ModuleCat.of R R)).map
            (sq.fiberMap (map k j 0))) := fun j ↦ hfib (map k j 0) t
      have hSig : IsIso (Limits.Sigma.map fun j : cell (univ : Set B) k ↦
          ((singularHomologyFunctor (ModuleCat.{u} R) t).obj (ModuleCat.of R R)).map
            (sq.fiberMap (map k j 0))) := inferInstance
      have hisoPair : IsIso (TopPair.singularHomologyMap
          (TopCat.Hom.preimagePairMap f hf
            (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) k))
          (ModuleCat.of R R) (t + k)) := by
        rw [← Iso.eq_comp_inv] at hnat
        rw [hnat]
        exact IsIso.comp_isIso' (IsIso.comp_isIso' inferInstance hSig) inferInstance
      have heq1 := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair
        (C := (univ : Set B)) (p := p) k q hk
      have heq2 := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair
        (C := (univ : Set B)) (p := p') k q hk
      have htoNat0 : (q + 1).toNat = k := by omega
      have htoNat1 : (q + 1 + 1).toNat = k + 1 := by omega
      let stepMap := TauCeti.filteredSpaceStepMap
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p')
        f hmaps (Int.le_add_one le_rfl : q ≤ q + 1)
      have hstep :
          eqToHom heq1.symm ≫ stepMap ≫ eqToHom heq2 =
          TopCat.Hom.preimagePairMap f hf
            (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) k) := by
        have hcoe : ∀ {X : TopCat.{u}} {A₁ B₁ A₂ B₂ : Set X} {h₁ : B₁ ⊆ A₁} {h₂ : B₂ ⊆ A₂}
            (_ : A₁ = A₂) (_ : B₁ = B₂) (heq : TopPair.ofInclusion h₁ = TopPair.ofInclusion h₂)
            (x : (TopPair.ofInclusion h₁).fst), (TopPair.Hom.fst (eqToHom heq) x).1 = x.1 := by
          rintro X A₁ B₁ A₂ B₂ h₁ h₂ rfl rfl heq x
          rfl
        refine TopPair.hom_ext_of_fst _ ?_
        ext x
        apply Subtype.ext
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
        change (TopPair.Hom.fst (eqToHom heq2)
          (TopPair.Hom.fst stepMap (TopPair.Hom.fst (eqToHom heq1.symm) x))).1 = _
        rw [hcoe (by rw [TauCeti.preimageSkeleton_def, htoNat1])
            (by rw [TauCeti.preimageSkeleton_def, htoNat0]) heq2,
          TauCeti.filteredSpaceStepMap_fst_apply,
          hcoe (by rw [TauCeti.preimageSkeleton_def, htoNat1])
            (by rw [TauCeti.preimageSkeleton_def, htoNat0]) heq1.symm,
          TopCat.Hom.preimagePairMap_fst]
        exact (TopCat.Hom.coe_preimageMap_apply f hf
          (skeletonLT (univ : Set B) ((k + 1 : ℕ) : ℕ∞)) x).symm
      have hstepH := congrArg (fun φ ↦ TopPair.singularHomologyMap φ (ModuleCat.of R R) (t + k))
        hstep
      rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hstepH
      have : IsIso (TopPair.singularHomologyMap (eqToHom heq1.symm) (ModuleCat.of R R) (t + k) ≫
          TopPair.singularHomologyMap stepMap (ModuleCat.of R R) (t + k) ≫
          TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of R R) (t + k)) := by
        rw [hstepH]
        exact hisoPair
      have : IsIso (TopPair.singularHomologyMap (eqToHom heq1.symm)
          (ModuleCat.of R R) (t + k)) := by
        have h1 : ∀ {P Q : TopPair.{u}} (h : P = Q),
            IsIso (TopPair.singularHomologyMap (eqToHom h) (ModuleCat.of R R) (t + k)) := by
          rintro P _ rfl
          rw [eqToHom_refl, TopPair.singularHomologyMap_id]
          infer_instance
        exact h1 heq1.symm
      have : IsIso (TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of R R) (t + k)) := by
        have h1 : ∀ {P Q : TopPair.{u}} (h : P = Q),
            IsIso (TopPair.singularHomologyMap (eqToHom h) (ModuleCat.of R R) (t + k)) := by
          rintro P _ rfl
          rw [eqToHom_refl, TopPair.singularHomologyMap_id]
          infer_instance
        exact h1 heq2
      have : IsIso (TopPair.singularHomologyMap stepMap (ModuleCat.of R R) (t + k) ≫
          TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of R R) (t + k)) :=
        IsIso.of_isIso_comp_left
          (TopPair.singularHomologyMap (eqToHom heq1.symm) (ModuleCat.of R R) (t + k)) _
      exact IsIso.of_isIso_comp_right
        (TopPair.singularHomologyMap stepMap (ModuleCat.of R R) (t + k))
        (TopPair.singularHomologyMap (eqToHom heq2) (ModuleCat.of R R) (t + k))

/-- Given any continuous morphism of fibrations `sq : CommSq f_E p p' f_B`, there exist a cellular
approximation `fB'` between the CW approximations of `B` and `B'` and a lifted total-space
morphism `fE'` into the pulled-back mapping-path replacement of `p'`, forming a commutative
square. -/
private theorem exists_cellular_mappingPath_lift {p : E ⟶ B} {p' : E' ⟶ B'}
    {f_E : E ⟶ E'} {f_B : B ⟶ B'} (sq : CommSq f_E p p' f_B) :
    ∃ (fB' : TauCeti.sigmaCWApproximation B ⟶ TauCeti.sigmaCWApproximation B')
      (fE' : TopCat.of {x : TauCeti.sigmaCWApproximation B × E //
          TauCeti.sigmaCWApproximationMap B x.1 = p x.2} ⟶
        TopCat.of {y : TauCeti.sigmaCWApproximation B' × TauCeti.MappingPathSpace p'.hom //
          TauCeti.sigmaCWApproximationMap B' y.1 = (mappingPathProj p') y.2}),
      TauCeti.IsCellular (univ : Set (TauCeti.sigmaCWApproximation B))
        (univ : Set (TauCeti.sigmaCWApproximation B'))
        (TopCat.ofHom (fB'.hom.restrictPreimage univ)) ∧
      CommSq fE'
        (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p)
        (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B') (mappingPathProj p'))
        fB' := by
  let g := TauCeti.sigmaCWApproximationMap B
  let g' := TauCeti.sigmaCWApproximationMap B'
  let f₀ : C(TauCeti.sigmaCWApproximation B, TauCeti.sigmaCWApproximation B') :=
    TauCeti.sigmaCWApproximationLift f_B.hom
  obtain ⟨fCellSub, hfCellSub, hhtpySub⟩ := TauCeti.exists_isCellular_homotopic
    (C := (univ : Set (TauCeti.sigmaCWApproximation B)))
    (C' := (univ : Set (TauCeti.sigmaCWApproximation B')))
    (TopCat.ofHom (f₀.restrictPreimage univ))
  let fB' : TauCeti.sigmaCWApproximation B ⟶ TauCeti.sigmaCWApproximation B' :=
    TopCat.ofHom
      ⟨fun x ↦ (fCellSub ⟨x, trivial⟩).1,
        (Homeomorph.Set.univ (TauCeti.sigmaCWApproximation B')).continuous.comp
          (fCellSub.hom.continuous.comp
            (Homeomorph.Set.univ (TauCeti.sigmaCWApproximation B)).symm.continuous)⟩
  have hfCell : TauCeti.IsCellular (univ : Set (TauCeti.sigmaCWApproximation B))
      (univ : Set (TauCeti.sigmaCWApproximation B'))
      (TopCat.ofHom (fB'.hom.restrictPreimage univ)) := by
    rw [TauCeti.isCellular_univ_iff]
    intro n x hx
    exact hfCellSub n (x := ⟨x, trivial⟩) hx
  have hhtpy_f : f₀.Homotopic fB'.hom := by
    obtain ⟨H⟩ := hhtpySub
    exact ⟨{
      toFun := fun q ↦ (H (q.1, ⟨q.2, trivial⟩)).1
      continuous_toFun := continuous_subtype_val.comp
        (H.continuous.comp (continuous_fst.prodMk (continuous_snd.subtype_mk fun _ ↦ trivial)))
      map_zero_left := fun x ↦ congrArg Subtype.val (H.map_zero_left ⟨x, trivial⟩)
      map_one_left := fun x ↦ congrArg Subtype.val (H.map_one_left ⟨x, trivial⟩) }⟩
  have hhtpy_comp : (g'.hom.comp f₀).Homotopic (g'.hom.comp fB'.hom) := by
    obtain ⟨Hf⟩ := hhtpy_f
    exact ⟨{
      toFun := fun q ↦ g' (Hf q)
      continuous_toFun := g'.hom.continuous.comp Hf.continuous
      map_zero_left := fun x ↦ congrArg g' (Hf.map_zero_left x)
      map_one_left := fun x ↦ congrArg g' (Hf.map_one_left x) }⟩
  have hhtpy_base : (f_B.hom.comp g.hom).Homotopic (g'.hom.comp fB'.hom) :=
    (TauCeti.comp_sigmaCWApproximationLift_homotopic f_B.hom).symm.trans hhtpy_comp
  let H : ContinuousMap.Homotopy (f_B.hom.comp g.hom) (g'.hom.comp fB'.hom) :=
    Classical.choice hhtpy_base
  let PB := TopCat.of {x : TauCeti.sigmaCWApproximation B × E // g x.1 = p x.2}
  let Λ := TauCeti.MappingPathSpace.endpointLiftingFunction p'.hom
  let e₀ : C(PB, TauCeti.MappingPathSpace p'.hom) :=
    (mappingPathIncl p').hom.comp (f_E.hom.comp (TopCat.pullbackSnd g p).hom)
  let γ : C(PB × I, B') :=
    { toFun := fun q ↦ H (q.2, q.1.1.1)
      continuous_toFun := H.continuous.comp
        (continuous_snd.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))) }
  have h0 : ∀ x : PB, γ (x, 0) = (mappingPathProj p') (e₀ x) := fun x ↦ by
    change H (0, x.1.1) = (mappingPathProj p') ((mappingPathIncl p') (f_E x.1.2))
    have hH0 : H (0, x.1.1) = f_B (g x.1.1) := H.map_zero_left x.1.1
    have hpe : (mappingPathProj p') ((mappingPathIncl p') (f_E x.1.2)) = p' (f_E x.1.2) :=
      ContinuousMap.congr_fun (TauCeti.MappingPathSpace.endpoint_comp_incl p'.hom) (f_E x.1.2)
    rw [hH0, hpe, x.2]
    exact (ConcreteCategory.congr_hom sq.w x.1.2).symm
  let L := Λ.liftFamily e₀ γ h0
  have hmem : ∀ x : PB, g' (fB' x.1.1) = (mappingPathProj p') (L (x, 1)) := fun x ↦ by
    have hL := Λ.apply_liftFamily e₀ γ h0 x 1
    change (mappingPathProj p') (L (x, 1)) = H (1, x.1.1) at hL
    have hH1 : H (1, x.1.1) = g' (fB' x.1.1) := H.map_one_left x.1.1
    rw [hL, hH1]
  let fE' : PB ⟶ TopCat.of
      {y : TauCeti.sigmaCWApproximation B' × TauCeti.MappingPathSpace p'.hom //
        g' y.1 = (mappingPathProj p') y.2} :=
    TopCat.ofHom
      ⟨fun x ↦ ⟨(fB' x.1.1, L (x, 1)), hmem x⟩,
        ((fB'.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (L.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk hmem⟩
  refine ⟨fB', fE', hfCell, CommSq.mk ?_⟩
  exact TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl

/-- The mapping-path replacement induces an isomorphism between
`arbitraryBaseHomologicalSerreSS p' R` and
`homologicalSerreSS (TopCat.pullbackFst (sigmaCWApproximationMap B') (mappingPathProj p')) R`. -/
private def arbitraryBaseMappingPathIso {p' : E' ⟶ B'} (hp' : TauCeti.TopCat.serreFibrations p')
    (R : Type u) [Ring R] :
    arbitraryBaseHomologicalSerreSS p' R ≅
      homologicalSerreSS
        (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B') (mappingPathProj p')) R :=
  let g' := TauCeti.sigmaCWApproximationMap B'
  let hf : mappingPathIncl p' ≫ mappingPathProj p' = p' :=
    (mappingPathIncl_commSq p').w.trans (Category.comp_id p')
  let ιPB := TopCat.pullbackMapOfCompEq g' hf
  have hPB : ιPB ≫ TopCat.pullbackFst g' (mappingPathProj p') = TopCat.pullbackFst g' p' :=
    TopCat.pullbackMapOfCompEq_comp_pullbackFst g' hf
  have hfib : ∀ (b' : TauCeti.sigmaCWApproximation B') (t : ℕ), IsIso
      (((singularHomologyFunctor (ModuleCat.{u} R) t).obj (ModuleCat.of R R)).map
        ((CommSq.mk (hPB.trans (Category.comp_id _).symm)).fiberMap b')) := fun b' t ↦ by
    let Ht := (singularHomologyFunctor (ModuleCat.{u} R) t).obj (ModuleCat.of R R)
    have hnat := TopCat.Hom.fiberPullbackFstIso_hom_naturality g'
      (mappingPathIncl_commSq p') (CommSq.mk (hPB.trans (Category.comp_id _).symm)) b'
    have hmap : Ht.map ((CommSq.mk (hPB.trans (Category.comp_id _).symm)).fiberMap b') ≫
        Ht.map ((mappingPathProj p').fiberPullbackFstIso g' b').hom =
        Ht.map (p'.fiberPullbackFstIso g' b').hom ≫
          Ht.map ((mappingPathIncl_commSq p').fiberMap (g' b')) :=
      (Ht.map_comp _ _).symm.trans ((congrArg Ht.map hnat).trans (Ht.map_comp _ _))
    have hisoF : IsIso (Ht.map ((mappingPathIncl_commSq p').fiberMap (g' b'))) :=
      (isWeakHomotopyEquivalence_mappingPathIncl_fiberMap hp' (g' b')).isIso_singularHomologyMap
        (ModuleCat.of R R) t
    let e1 := Ht.mapIso (p'.fiberPullbackFstIso g' b')
    let e2 := Ht.mapIso ((mappingPathProj p').fiberPullbackFstIso g' b')
    have h1 : Ht.map ((CommSq.mk (hPB.trans (Category.comp_id _).symm)).fiberMap b') ≫ e2.hom =
        e1.hom ≫ Ht.map ((mappingPathIncl_commSq p').fiberMap (g' b')) := hmap
    have hf_eq : Ht.map ((CommSq.mk (hPB.trans (Category.comp_id _).symm)).fiberMap b') =
        e1.hom ≫ Ht.map ((mappingPathIncl_commSq p').fiberMap (g' b')) ≫ e2.inv :=
      (Category.comp_id _).symm.trans <|
        (congrArg (_ ≫ ·) e2.hom_inv_id.symm).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ e2.inv) h1).trans (Category.assoc _ _ _)
    change IsIso (Ht.map ((CommSq.mk (hPB.trans (Category.comp_id _).symm)).fiberMap b'))
    rw [hf_eq]
    exact IsIso.comp_isIso' e1.isIso_hom (IsIso.comp_isIso' hisoF e2.isIso_inv)
  spectralSequenceIsoOfPagewiseIsIso
    (homologicalSerreSSMap (CommSq.mk (hPB.trans (Category.comp_id _).symm))
      (TauCeti.isCellular_univ_iff.2 fun _ _ h ↦ h) R)
    fun r hr pq ↦ by
      rw [homologicalSerreSSMap, homologicalReindexMap_hom_f]
      exact isIso_serreSpectralSequenceMap_of_fiberIsIso
        (TauCeti.TopCat.mem_serreFibrations_pullbackFst hp' g')
        (TauCeti.TopCat.mem_serreFibrations_pullbackFst (mem_serreFibrations_mappingPathProj p') g')
        hPB R hfib (r + 1) (by omega) _

/-- **Naturality morphism of homological Serre spectral sequences (arbitrary continuous base).**
Any morphism of Serre fibrations `sq : CommSq f_E p p' f_B` over arbitrary topological spaces
induces a morphism `arbitraryBaseHomologicalSerreSS p R ⟶ arbitraryBaseHomologicalSerreSS p' R`
of first-quadrant homological spectral sequences, commuting with all pages and differentials. -/
def arbitraryBaseHomologicalSerreSSMap {p : E ⟶ B} {p' : E' ⟶ B'}
    (hp' : TauCeti.TopCat.serreFibrations p') {f_E : E ⟶ E'} {f_B : B ⟶ B'}
    (sq : CommSq f_E p p' f_B) (R : Type u) [Ring R] :
    arbitraryBaseHomologicalSerreSS p R ⟶ arbitraryBaseHomologicalSerreSS p' R :=
  let lift := exists_cellular_mappingPath_lift sq
  homologicalSerreSSMap lift.choose_spec.choose_spec.2 lift.choose_spec.choose_spec.1 R ≫
    (arbitraryBaseMappingPathIso hp' R).inv

/-- **Naturality of differentials `d_r : E^r_{k, q} ⟶ E^r_{k - r, q + r - 1}` (arbitrary base).** -/
theorem arbitraryBaseHomologicalSerreSSMap_d_naturality {p : E ⟶ B} {p' : E' ⟶ B'}
    (hp' : TauCeti.TopCat.serreFibrations p') {f_E : E ⟶ E'} {f_B : B ⟶ B'}
    (sq : CommSq f_E p p' f_B) (R : Type u) [Ring R] (r : ℤ) (hr : 2 ≤ r) (k q : ℤ) :
    (((arbitraryBaseHomologicalSerreSSMap hp' sq R).hom r hr).f (k, q)) ≫
        ((arbitraryBaseHomologicalSerreSS p' R).page r hr).d (k, q) (k - r, q + r - 1) =
      ((arbitraryBaseHomologicalSerreSS p R).page r hr).d (k, q) (k - r, q + r - 1) ≫
        (((arbitraryBaseHomologicalSerreSSMap hp' sq R).hom r hr).f (k - r, q + r - 1)) :=
  ((arbitraryBaseHomologicalSerreSSMap hp' sq R).hom r hr).comm (k, q) (k - r, q + r - 1)

/-- **Endomorphism of the Serre spectral sequence** induced by an endomorphism `(f_E, f_B)` of a
Serre fibration `p : E ⟶ B` (such as a power map `[k]` on an H-space `nConnectedCover` or
`K(A, m)`). -/
abbrev arbitraryBaseHomologicalSerreSSEndo {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    {f_E : E ⟶ E} {f_B : B ⟶ B} (sq : CommSq f_E p p f_B) (R : Type u) [Ring R] :
    arbitraryBaseHomologicalSerreSS p R ⟶ arbitraryBaseHomologicalSerreSS p R :=
  arbitraryBaseHomologicalSerreSSMap hp sq R

end Naturality

/-! ### Section 3: Serre-Class Edge Persistence and Eigenvalue Differential Annihilation -/

section EdgePersistenceAndEigenvalues

variable {E B : TopCat.{u}} {p : E ⟶ B}

/-- **Serre-class edge persistence via `E²`-page homology (Theorem 3a).**
Let `p : E ⟶ B` be a Serre fibration over a simply connected space `B`, `b₀ : B`, `R` a
commutative ring, and `P` a Serre class of `R`-modules. If `H_k(B; H_q(p⁻¹(b₀); R))` lies in `P`
for all `k, q : ℕ` with `k + q ∈ {n, n + 1}` and `(k, q) ≠ (0, n)`, then the fibre inclusion
`H_n(p⁻¹(b₀); R) ⟶ H_n(E; R)` is a `P`-isomorphism. -/
theorem isoModSerre_fiberIota_of_secondPage_homology [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R]
    (P : ObjectProperty (ModuleCat.{u} R)) [P.IsSerreClass] (b₀ : B) (n : ℕ)
    (hP : ∀ k q : ℕ, (k + q = n ∨ k + q = n + 1) → (k, q) ≠ (0, n) →
      P (((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b₀))).obj B)) :
    P.isoModSerre (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (p.fiberι b₀)) := by
  refine isoModSerre_singularHomologyMap_fiberIota_of_pageTwo hp R P b₀ n
    fun k q hk hq hsum hne ↦ ?_
  lift k to ℕ using hk
  lift q to ℕ using hq
  have hsum' : k + q = n ∨ k + q = n + 1 := by omega
  have hne' : (k, q) ≠ (0, n) := fun h ↦ hne (by
    cases h
    exact Prod.ext rfl rfl)
  exact P.prop_of_iso (arbitraryBaseHomologicalSerreSSSecondPageIso hp R b₀ k q).symm
    (hP k q hsum' hne')

/-- Serre-class edge persistence for finitely generated `R`-modules (`AddGroup.FG` over `ℤ`). -/
theorem isoModSerre_fiberIota_moduleFinite [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [CommRing R] [IsNoetherianRing R]
    (b₀ : B) (n : ℕ)
    (hP : ∀ k q : ℕ, (k + q = n ∨ k + q = n + 1) → (k, q) ≠ (0, n) →
      Module.Finite R (((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (p.fiber b₀))).obj B)) :
    (moduleFiniteSerreClass.{u} R).isoModSerre
      (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map (p.fiberι b₀)) :=
  isoModSerre_fiberIota_of_secondPage_homology hp R (moduleFiniteSerreClass.{u} R) b₀ n
    fun k q hsum hne ↦ (prop_moduleFiniteSerreClass_iff R _).2 (hP k q hsum hne)

/-- Serre-class edge persistence for torsion abelian groups (`R = ℤ`). -/
theorem isoModSerre_fiberIota_isTorsion {E B : TopCat.{0}} {p : E ⟶ B} [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (b₀ : B) (n : ℕ)
    (hP : ∀ k q : ℕ, (k + q = n ∨ k + q = n + 1) → (k, q) ≠ (0, n) →
      isTorsionModInt (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
          (p.fiber b₀))).obj B)) :
    isTorsionModInt.isoModSerre
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (p.fiberι b₀)) :=
  isoModSerre_fiberIota_of_secondPage_homology hp ℤ isTorsionModInt b₀ n hP

/-- Serre-class edge persistence for `d`-power torsion abelian groups (`R = ℤ`). -/
theorem isoModSerre_fiberIota_isKilledBySomePower {E B : TopCat.{0}} {p : E ⟶ B}
    [SimplyConnectedSpace B] (hp : TauCeti.TopCat.serreFibrations p) (d : ℕ) (b₀ : B) (n : ℕ)
    (hP : ∀ k q : ℕ, (k + q = n ∨ k + q = n + 1) → (k, q) ≠ (0, n) →
      isKilledBySomePowerModInt d (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
          (p.fiber b₀))).obj B)) :
    (isKilledBySomePowerModInt d).isoModSerre
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (p.fiberι b₀)) :=
  isoModSerre_fiberIota_of_secondPage_homology hp ℤ (isKilledBySomePowerModInt d) b₀ n hP

/-- Serre-class edge persistence for the Soulé Serre class of torsion groups supported on primes
`≤ m` (`R = ℤ`). -/
theorem isoModSerre_fiberIota_souleSerreClass {E B : TopCat.{0}} {p : E ⟶ B}
    [SimplyConnectedSpace B] (hp : TauCeti.TopCat.serreFibrations p) (m : ℕ) (b₀ : B) (n : ℕ)
    (hP : ∀ k q : ℕ, (k + q = n ∨ k + q = n + 1) → (k, q) ≠ (0, n) →
      souleSerreClassModInt m (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
          (p.fiber b₀))).obj B)) :
    (souleSerreClassModInt m).isoModSerre
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map (p.fiberι b₀)) :=
  isoModSerre_fiberIota_of_secondPage_homology hp ℤ (souleSerreClassModInt m) b₀ n hP

/-- **Eigenvalue differential annihilation on the Serre spectral sequence (Theorem 3b).**
If an endomorphism `ψ` of `arbitraryBaseHomologicalSerreSS p R` acts as multiplication by `k` on
`E²_{0, n}` and is annihilated by `∏_{w=2}^{n+1} (X - k^w)` on every other `E²_{a, b}` with
`a + b ∈ {n, n + 1}`, then every differential `d_r : E^r_{r, n - r + 1} ⟶ E^r_{0, n}` (`r ≥ 2`)
is annihilated by `∏_{w=2}^{n+1} (k - k^w)`. -/
theorem weightDifferentialFactor_smul_serreD_eq_zero (hp : TauCeti.TopCat.serreFibrations p)
    (R : Type u) [Ring R]
    (ψ : arbitraryBaseHomologicalSerreSS p R ⟶ arbitraryBaseHomologicalSerreSS p R)
    (n : ℕ) (k : ℤ)
    (h0 : ((ψ.hom 2 le_rfl).f (0, (n : ℤ))) = k • 𝟙 _)
    (hoff : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → (a + b = n ∨ a + b = (n : ℤ) + 1) →
      (a, b) ≠ (0, (n : ℤ)) →
      evalIntPoly (weightAnnihilatorPoly n k) ((ψ.hom 2 le_rfl).f (a, b)) = 0)
    (r : ℤ) (hr : 2 ≤ r) :
    weightDifferentialFactor n k •
      ((arbitraryBaseHomologicalSerreSS p R).page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) = 0 :=
  weightDifferentialFactor_smul_d_eq_zero (isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp R)
    ψ n k h0 hoff r hr

/-- **Eigenvalue differential annihilation for a fibration endomorphism `(f_E, f_B)`.** -/
theorem weightDifferentialFactor_smul_serreD_eq_zero_of_endo (hp : TauCeti.TopCat.serreFibrations p)
    {f_E : E ⟶ E} {f_B : B ⟶ B} (sq : CommSq f_E p p f_B) (R : Type u) [Ring R]
    (n : ℕ) (k : ℤ)
    (h0 : (((arbitraryBaseHomologicalSerreSSEndo hp sq R).hom 2 le_rfl).f (0, (n : ℤ))) = k • 𝟙 _)
    (hoff : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → (a + b = n ∨ a + b = (n : ℤ) + 1) →
      (a, b) ≠ (0, (n : ℤ)) →
      evalIntPoly (weightAnnihilatorPoly n k)
        (((arbitraryBaseHomologicalSerreSSEndo hp sq R).hom 2 le_rfl).f (a, b)) = 0)
    (r : ℤ) (hr : 2 ≤ r) :
    weightDifferentialFactor n k •
      ((arbitraryBaseHomologicalSerreSS p R).page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) = 0 :=
  weightDifferentialFactor_smul_serreD_eq_zero hp R (arbitraryBaseHomologicalSerreSSEndo hp sq R)
    n k h0 hoff r hr

/-- **Kernel annihilation of the Serre edge homomorphism.**
Under the hypotheses of `weightDifferentialFactor_smul_serreD_eq_zero`, the kernel of
`edgeToInfty : E²_{0, n} ↠ E^{2+n}_{0, n}` is annihilated by `(∏_{w=2}^{n+1} (k - k^w))^n`. -/
theorem weightDifferentialFactor_pow_smul_kernel_serreEdge_eq_zero
    (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R]
    (ψ : arbitraryBaseHomologicalSerreSS p R ⟶ arbitraryBaseHomologicalSerreSS p R)
    (n : ℕ) (k : ℤ)
    (h0 : ((ψ.hom 2 le_rfl).f (0, (n : ℤ))) = k • 𝟙 _)
    (hoff : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → (a + b = n ∨ a + b = (n : ℤ) + 1) →
      (a, b) ≠ (0, (n : ℤ)) →
      evalIntPoly (weightAnnihilatorPoly n k) ((ψ.hom 2 le_rfl).f (a, b)) = 0) :
    (weightDifferentialFactor n k) ^ n •
      kernel.ι (edgeToInfty (arbitraryBaseHomologicalSerreSS p R)
        (isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp R) n) = 0 :=
  weightDifferentialFactor_pow_smul_kernel_edgeToInfty_eq_zero
    (isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp R) ψ n k h0 hoff

end EdgePersistenceAndEigenvalues

/-! ### Section 4: Concrete Ground Witnesses and Sharpness Counterexamples -/

section GroundAndSharpness

/-- The standard `2`-sphere `S² ⊆ ℝ³` as an object of `TopCat.{0}`. -/
abbrev sphereTwo : TopCat.{0} :=
  TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

instance : SimplyConnectedSpace sphereTwo :=
  TauCeti.simplyConnectedSpace_sphere_euclideanSpace_add_three 0

/-- The trivial product fibration `S² × PUnit ⟶ S²`. -/
abbrev sphereTwoProdPUnitProj : sphereTwo ⊗ TopCat.of PUnit.{1} ⟶ sphereTwo :=
  CartesianMonoidalCategory.fst sphereTwo (TopCat.of PUnit.{1})

/-- **Concrete ground witness over `PUnit` with `ℤ`, `ℚ`, and `ZMod 3` coefficients.**
The identity fibration `PUnit ⟶ PUnit` satisfies the simply-connectedness, Serre-fibration,
`E²`-page identification, and torsion Serre-class edge-persistence hypotheses non-vacuously. -/
theorem serrePageTwo_ground_punit :
    SimplyConnectedSpace (TopCat.of PUnit.{1}) ∧
      TauCeti.TopCat.serreFibrations (𝟙 (TopCat.of PUnit.{1})) ∧
      Nonempty (((arbitraryBaseHomologicalSerreSS (𝟙 (TopCat.of PUnit.{1})) ℤ).page 2
          le_rfl).X (0, 0) ≅
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
            (TopCat.Hom.fiber (𝟙 (TopCat.of PUnit.{1})) PUnit.unit))).obj
              (TopCat.of PUnit.{1})) ∧
      Nonempty (((arbitraryBaseHomologicalSerreSS (𝟙 (TopCat.of PUnit.{1})) ℚ).page 2
          le_rfl).X (0, 0) ≅
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj
            (TopCat.Hom.fiber (𝟙 (TopCat.of PUnit.{1})) PUnit.unit))).obj
              (TopCat.of PUnit.{1})) ∧
      Nonempty (((arbitraryBaseHomologicalSerreSS (𝟙 (TopCat.of PUnit.{1})) (ZMod 3)).page 2
          le_rfl).X (0, 0) ≅
        ((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 0).obj
          (((singularHomologyFunctor (ModuleCat.{0} (ZMod 3)) 0).obj
            (ModuleCat.of (ZMod 3) (ZMod 3))).obj
            (TopCat.Hom.fiber (𝟙 (TopCat.of PUnit.{1})) PUnit.unit))).obj
              (TopCat.of PUnit.{1})) := by
  have hp : TauCeti.TopCat.serreFibrations (𝟙 (TopCat.of PUnit.{1})) :=
    (TauCeti.isHurewiczFibration_of_subsingleton.{0}
      (p := (𝟙 (TopCat.of PUnit.{1}) :
        TopCat.of PUnit.{1} ⟶ TopCat.of PUnit.{1}))).mem_serreFibrations
  exact ⟨inferInstance, hp,
    ⟨serreSecondPageIsoInt hp PUnit.unit 0 0⟩,
    ⟨serreSecondPageIsoRat hp PUnit.unit 0 0⟩,
    ⟨arbitraryBaseHomologicalSerreSSSecondPageIso hp (ZMod 3) PUnit.unit 0 0⟩⟩

/-- **Concrete `n = 2, k = 2` eigenvalue differential annihilation witness (`12 • d_r = 0`).**
For any Serre fibration `p : E ⟶ B` and spectral-sequence endomorphism `ψ` acting by `2` on
`E²_{0, 2}` and annihilated by `(X - 4)(X - 8)` on off-edge `E²_{a, b}` with `a + b ∈ {2, 3}`,
every differential hitting `E^r_{0, 2}` is killed by `12 = (2 - 4)(2 - 8)`. -/
theorem twelve_smul_serreD_eq_zero {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : TauCeti.TopCat.serreFibrations p) (R : Type u) [Ring R]
    (ψ : arbitraryBaseHomologicalSerreSS p R ⟶ arbitraryBaseHomologicalSerreSS p R)
    (h0 : ((ψ.hom 2 le_rfl).f (0, 2)) = (2 : ℤ) • 𝟙 _)
    (hoff : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → (a + b = 2 ∨ a + b = 3) → (a, b) ≠ (0, 2) →
      evalIntPoly (weightAnnihilatorPoly 2 2) ((ψ.hom 2 le_rfl).f (a, b)) = 0)
    (r : ℤ) (hr : 2 ≤ r) :
    (12 : ℤ) • ((arbitraryBaseHomologicalSerreSS p R).page r hr).d (r, 2 - r + 1) (0, 2) = 0 := by
  rw [← weightDifferentialFactor_two_two]
  exact weightDifferentialFactor_smul_serreD_eq_zero hp R ψ 2 2 h0 hoff r hr

private theorem not_isAddTorsion_of_finrank_pos {M : Type*} [AddCommGroup M] [Module ℤ M]
    (hpos : 0 < Module.finrank ℤ M) : ¬ IsAddTorsion M := by
  intro htors
  have hrank : Module.rank ℤ M = 0 := by
    rw [Module.rank_def]
    refine le_antisymm (ciSup_le fun s ↦ ?_) (by simp)
    rcases Set.eq_empty_or_nonempty (s.1 : Set M) with hempty | ⟨x, hx⟩
    · simp [hempty]
    · obtain ⟨m, hmpos, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (htors x)
      have hli := s.2
      have hcoef := (Nat.cast_smul_eq_nsmul ℤ m x).trans hmx
      have hlin := Fintype.linearIndependent_iff.1
        (hli.comp (fun _ : Unit ↦ (⟨x, hx⟩ : s.1)) fun _ _ _ ↦ rfl)
        (fun _ ↦ (m : ℤ)) (by
          simp only [Fintype.sum_unique]
          exact hcoef) ()
      omega
  have hfin0 : Module.finrank ℤ M = 0 := by
    rw [Module.finrank, hrank]
    simp
  omega

/-- **Topological sharpness counterexample for Serre-class edge persistence (3a).**
Consider the trivial Hurewicz/Serre fibration `S² × PUnit ⟶ S²` over the simply connected sphere
`S²`, with basepoint `b₀ ∈ S²`, `n = 2`, `R = ℤ`, and Serre class `isTorsionModInt`.
Every off-edge entry `E²_{k, q}` with `k + q ∈ {2, 3}` and `(k, q) ≠ (0, 2)` vanishes EXCEPT
`E²_{2, 0} ≅ H_2(S²; ℤ) ≅ ℤ`, which is torsion-free of rank `1`; accordingly the fibre inclusion
`H_2(PUnit; ℤ) ⟶ H_2(S² × PUnit; ℤ)` is NOT an `isTorsionModInt`-isomorphism. -/
theorem not_isTorsionModInt_isoModSerre_fiberIota_sphereTwo_prod_punit (b₀ : sphereTwo) :
    SimplyConnectedSpace sphereTwo ∧
      TauCeti.TopCat.serreFibrations sphereTwoProdPUnitProj ∧
      ¬ isTorsionModInt.isoModSerre
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (sphereTwoProdPUnitProj.fiberι b₀)) := by
  refine ⟨inferInstance, TauCeti.TopCat.mem_serreFibrations_fst, fun hiso ↦ ?_⟩
  let H2 := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  have hfib_sub : Subsingleton (sphereTwoProdPUnitProj.fiber b₀) :=
    ⟨fun x y ↦ Subtype.ext <| Prod.ext
      ((Set.mem_singleton_iff.1 x.2).trans (Set.mem_singleton_iff.1 y.2).symm)
      (Subsingleton.elim _ _)⟩
  have hfib_ne : Nonempty (sphereTwoProdPUnitProj.fiber b₀) :=
    ⟨⟨(b₀, PUnit.unit), Set.mem_singleton_iff.2 rfl⟩⟩
  have hfib_contr : ContractibleSpace (sphereTwoProdPUnitProj.fiber b₀) := inferInstance
  have hzFib : IsZero (H2.obj (sphereTwoProdPUnitProj.fiber b₀)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      (sphereTwoProdPUnitProj.fiber b₀) (by omega)
  have hf0 : H2.map (sphereTwoProdPUnitProj.fiberι b₀) = 0 := hzFib.eq_of_src _ _
  have hcok_iso : cokernel (H2.map (sphereTwoProdPUnitProj.fiberι b₀)) ≅
      H2.obj (sphereTwo ⊗ TopCat.of PUnit.{1}) :=
    cokernelIsoOfEq hf0 ≪≫ cokernelZeroIsoTarget
  have hprod_homeo : (sphereTwo ⊗ TopCat.of PUnit.{1} : TopCat.{0}) ≅ sphereTwo :=
    TopCat.isoOfHomeo
      { toFun := Prod.fst
        invFun := fun x ↦ (x, PUnit.unit)
        left_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_fst
        continuous_invFun := continuous_id.prodMk continuous_const }
  have htors_S2 : isTorsionModInt (H2.obj sphereTwo) :=
    isTorsionModInt.prop_of_iso (hcok_iso ≪≫ H2.mapIso hprod_homeo) hiso.2
  have hfin : Module.finrank ℤ (H2.obj sphereTwo) = 1 := by
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := by
      rw [finrank_euclideanSpace_fin]
    have h := ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
      (k := ℤ) (M := ModuleCat.of ℤ ℤ) (E := EuclideanSpace ℝ (Fin 3)) hE 2
    simpa [H2, sphereTwo] using h
  exact not_isAddTorsion_of_finrank_pos (by omega : 0 < Module.finrank ℤ (H2.obj sphereTwo))
    ((prop_isTorsionModInt_iff _).1 htors_S2)

/-- **Sharpness counterexample for eigenvalue differential annihilation (3b).**
When the off-edge weight matches the edge weight `k` (violating the `w ≥ 2` separation in
`weightAnnihilatorPoly`), `weightDifferentialFactor 2 2 • d_2` can be nonzero. -/
theorem not_weightDifferentialFactor_smul_serreD_of_matching_weight :
    weightDifferentialFactor 2 2 •
      (matchingWeightCounterexampleSS.page 2 le_rfl).d (2, 1) (0, 2) ≠ 0 :=
  not_weightDifferentialFactor_smul_d_eq_zero_of_matching_weight.2

end GroundAndSharpness

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
