/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.IsAlgClosed.Complex
public import PaperLib.Geometry.Building.Euclidean
public import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.CATZero

import PaperLib.Meta.Megatheorem
import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.IwasawaCocycle
import PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.Unimodular
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Iwasawa Decomposition, Quasi-Regular Boundary, and Harish-Chandra Asymptotics

This module develops the quasi-regular boundary representation, geometric symmetric-space and
Euclidean-building models, and Harish-Chandra / Kazhdan--Yom Din polynomial asymptotics for
connected semisimple algebraic groups over local fields under standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.SemisimpleLocal.quasiRegularRadonNikodymCocycle`: square-root
  Radon--Nikodym cocycle $c_\nu(g, x) = \sqrt{(d(g^{-1}_*\nu)/d\nu)(x)}$ for a group action on a
  measure space $(X, \nu)$.
* `PaperLib.RepresentationTheory.SemisimpleLocal.harishChandraSpherical`: Harish-Chandra spherical
  function $\Xi_\nu(g) = \int_X c_\nu(g^{-1}, x) \, d\nu(x)$.
* `PaperLib.RepresentationTheory.SemisimpleLocal.orbitDistance`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.closedMetricBall`: basepoint orbit distance
  $L_{x_0}(g) = d(x_0, g \cdot x_0)$ and closed metric balls $B_r(x_0) \subseteq G$.
* `PaperLib.RepresentationTheory.SemisimpleLocal.IsQuasiRegularStronglyContinuous`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsQuasiRegularIrreducible`: strong continuity and
  irreducibility of the untwisted quasi-regular unitary action of $G$ on $L^2(X, \nu)$.
* `PaperLib.RepresentationTheory.SemisimpleLocal.IsRiemannianSymmetricModel`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsEuclideanBuildingModel`,
  `PaperLib.RepresentationTheory.SemisimpleLocal.IsCanonicalSemisimpleSpace`: canonical
  Riemannian symmetric and Kleiner--Leeb Euclidean building model spaces for $(G, K)$.

## Main results

* **Unmarked results under standard Lean axioms**:
  * `PaperLib.RepresentationTheory.SemisimpleLocal.compactSpace_quotient_of_iwasawa`,
    `PaperLib.RepresentationTheory.SemisimpleLocal.compactSpace_sl2Real_boundary`: compactness of
    the quotient boundary $G / P$ from an Iwasawa decomposition $G = K P$, and specialization to
    $\mathrm{SL}_2(\mathbb{R}) / B(\mathbb{R})$.
  * `PaperLib.RepresentationTheory.SemisimpleLocal.not_tendsto_div_pow_pos_of_finiteMeasure`:
    obstruction showing polynomial growth of degree $d \ge 1$ fails for any finite-measure group.
  * `PaperLib.RepresentationTheory.SemisimpleLocal.tendsto_corona_ratio_zero_of_asymptotic`:
    spherical corona decay deduced unconditionally from continuous strict cocycle agreement and
    polynomial ball asymptotics.
  * `exists_unique_kInvariant_boundaryMeasure_of_iwasawa` (in
    `PaperLib.RepresentationTheory.SemisimpleLocal`): existence, uniqueness, and
    $G$-quasi-invariance of the $K$-invariant regular Borel probability measure $\nu$ on $G / P$
    for any Iwasawa factorization $G = K P$ of a second-countable locally compact group $G$.
  * `exists_continuous_strictCocycle_of_boundaryMeasure` (in
    `PaperLib.RepresentationTheory.SemisimpleLocal`): continuous strictly positive $K$-invariant
    strict cocycle $c_0$ agreeing $\nu$-a.e. with $c_\nu$, proved directly via modular-character
    quotients and Tonelli's theorem in
    `PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.IwasawaCocycle`.
  * `PaperLib.RepresentationTheory.SemisimpleLocal.unimodular_of_semisimple_local`: unimodularity
    of Haar measure on $G(F)$ for connected semisimple $G$ over any local field $F$, proved
    unconditionally in `PaperLib.RepresentationTheory.Reductive.SemisimpleLocal.Unimodular`.
  * `PaperLib.RepresentationTheory.SemisimpleLocal.sl2_real_and_padic_local_semisimple_properties`:
    joint satisfiability and hypothesis sharpness across $\mathrm{SL}_2(\mathbb{R})$,
    $\mathrm{SL}_2(\mathbb{Q}_p)$, $\mathbb{Q}$, and $\mathbb{G}_m$.
* **Published `megatheorem` pillars** (in `PaperLib.RepresentationTheory.SemisimpleLocal`):
  * `exists_iwasawa_canonicalSpace_of_semisimple_local`: Iwasawa decomposition
    $G(F) = K P(F)$, canonical model space $(X, x_0)$, and finite-measure balls $B_n(x_0)$.
  * `isQuasiRegularStronglyContinuous_and_irreducible`: strong continuity and irreducibility of
    the quasi-regular representation on $L^2(G(F)/P(F), \nu)$.
  * `nonarchimedean_harishChandra_asymptotic`: Macdonald / Bruhat--Tits (and, in characteristic
    zero, Kazhdan--Yom Din) polynomial asymptotic for $\Xi_\nu^2$ over any nonarchimedean local
    field $F$.
  * `archimedean_harishChandra_asymptotic`: Harish-Chandra / Kazhdan--Yom Din polynomial
    asymptotic in the archimedean case.
* **`@[megatheorem_corollary]` consequences**
  (in `PaperLib.RepresentationTheory.SemisimpleLocal`):
  * `nonarchimedean_charZero_harishChandra_asymptotic`,
    `nonarchimedean_charPos_harishChandra_asymptotic`,
    `sl2Real_harishChandra_asymptotic`,
    `semisimple_local_harishChandra_asymptotic`,
    `tendsto_corona_ratio_zero_of_semisimple_nonarchimedean`,
    `tendsto_corona_ratio_zero_of_semisimple`,
    `semisimple_local_sl2_nonarchimedean_asymptotic`,
    `semisimple_local_sl2_real_asymptotic`,
    `semisimple_local_sl2_asymptotic`.

## References

* B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs, vol. 11, Cambridge University Press, 2008, §A.6, §B.1, and Example E.1.8(ii),
  doi:10.1017/cbo9780511542749, ISBN 978-0-521-88720-5.
* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics, vol. 126,
  Springer-Verlag, New York, 1991, Chapter IV, §14, ISBN 978-0-387-97370-8.
* A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS **27** (1965), 55--150.
* N. Bourbaki, *Integration II*, Chapters 7--9, Springer-Verlag, 2004, Chapter 7, §§2--3,
  doi:10.1007/978-3-642-59312-3.
* F. Bruhat, *Sur les représentations induites des groupes de Lie*, Bull. Soc. Math. France
  **84** (1956), 97--205.
* F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes $p$-adiques*, Bull. Soc. Math. France **89** (1961), 43--75.
* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS **41**
  (1972), 5--251, doi:10.1007/bf02715544; and *II*, Publ. Math. IHÉS **60** (1984), 5--184.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015, §2.6,
  Theorem 2.56, doi:10.1201/b19172, ISBN 978-1-4987-2713-6.
* R. Gangolli and V. S. Varadarajan, *Harmonic Analysis of Spherical Functions on Real Reductive
  Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3), vol. 101, Springer-Verlag,
  1988, Chapter 4, ISBN 978-3-642-72958-4.
* Harish-Chandra, *Spherical functions on a semisimple Lie group. I* and *II*, Amer. J. Math.
  **80** (1958), 241--310 and 553--613, doi:10.2307/2372786, doi:10.2307/2372772.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press,
  1978, Chapters IV and VI.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke
  rings of $p$-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), 5--48.
* D. Kazhdan and A. Yom Din, *On tempered representations*, J. Reine Angew. Math. **788**
  (2022), 239--280, doi:10.1515/crelle-2022-0019.
* C. D. Keys, *On the decomposition of reducible principal series representations of $p$-adic
  Chevalley groups*, Pacific J. Math. **101** (1982), no. 2, 351--388.
* C. D. Keys, *$L$-indistinguishability and $R$-groups for quasi-split groups: unitary groups
  in even dimension*, Ann. Sci. École Norm. Sup. (4) **20** (1987), no. 1, 31--64.
* A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton Univ. Press, 1986,
  Chapters V and VII, doi:10.1515/9781400883974.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, vol. 140,
  Birkhäuser, Boston, 2002, Chapters VI--VII, ISBN 978-0-8176-4259-4.
* B. Kostant, *On the existence and irreducibility of certain series of representations*, Bull.
  Amer. Math. Soc. **75** (1969), 627--642, Theorem 10.
* I. G. Macdonald, *Spherical functions on a group of $p$-adic type*, Publ. Ramanujan Inst.
  **2**, 1971, Chapters III--IV.
* G. A. Margulis, *Discrete Subgroups of Semisimple Lie Groups*, Springer-Verlag, 1991,
  Chapter I, §2.3.
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press, 1994,
  Chapter 3, §3.5.
* A. J. Silberger, *Introduction to Harmonic Analysis on Reductive $p$-adic Groups*, Math. Notes
  **23**, Princeton Univ. Press, 1979, Chapter 5, §5.4.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. **33** (1979),
  part 1, 29--69, §§3.2--3.3.

## Tags

semisimple groups, local fields, Iwasawa decomposition, Bruhat-Tits building,
Riemannian symmetric space, Harish-Chandra spherical function, quasi-regular representation
-/

public section

open Filter Manifold MeasureTheory Set TauCeti Topology
open scoped Bundle ContDiff ENNReal Manifold
  PaperLib.RepresentationTheory.SemisimpleLocal

namespace PaperLib.RepresentationTheory.SemisimpleLocal

universe u

/-! ## Section 1: Canonical Definitions and API -/

section CanonicalDefs

variable {G X : Type*}

/-- The square-root Radon--Nikodym cocycle $c_\nu(g, x) = \sqrt{(d(g^{-1}_*\nu)/d\nu)(x)}$
for a group action on a measure space $(X, \nu)$. -/
@[expose] noncomputable def quasiRegularRadonNikodymCocycle [Group G] [MeasurableSpace X]
    [MulAction G X] (ν : Measure X) (p : G × X) : ℝ :=
  Real.sqrt (((ν.map (p.1⁻¹ • ·)).rnDeriv ν p.2).toReal)

/-- The Harish-Chandra spherical function $\Xi_\nu(g) = \int_X c_\nu(g^{-1}, x) \, d\nu(x)$
associated to the quasi-regular Radon--Nikodym cocycle on $(X, \nu)$. -/
@[expose] noncomputable def harishChandraSpherical [Group G] [MeasurableSpace X] [MulAction G X]
    (ν : Measure X) (g : G) : ℝ :=
  ∫ x, quasiRegularRadonNikodymCocycle ν (g⁻¹, x) ∂ν

/-- Orbit distance $L_{x_0}(g) = d(x_0, g \cdot x_0)$ attached to a basepoint $x_0 \in X$. -/
@[expose] noncomputable def orbitDistance [PseudoMetricSpace X] [SMul G X] (x₀ : X)
    (g : G) : ℝ :=
  dist x₀ (g • x₀)

/-- Closed metric ball $B_r(x_0) = \{g \in G \mid d(x_0, g \cdot x_0) \le r\}$ in `G` with
respect to `orbitDistance x₀`. -/
@[expose] def closedMetricBall [PseudoMetricSpace X] [SMul G X] (x₀ : X) (r : ℝ) : Set G :=
  {g : G | orbitDistance x₀ g ≤ r}

/-- Membership characterization for `closedMetricBall`. -/
@[simp, grind =]
theorem mem_closedMetricBall_iff [PseudoMetricSpace X] [SMul G X] {x₀ : X} {r : ℝ} {g : G} :
    g ∈ closedMetricBall x₀ r ↔ orbitDistance x₀ g ≤ r := Iff.rfl

/-- Strong continuity of the untwisted quasi-regular unitary action of `G` on `Lp ℂ 2 ν`: for
every `φ : Lp ℂ 2 ν`, any map `U : G → Lp ℂ 2 ν` realizing the a.e. quasi-regular formula
`U g x = c_ν(g⁻¹, x) * φ (g⁻¹ • x)` is continuous. -/
@[expose] def IsQuasiRegularStronglyContinuous [Group G] [TopologicalSpace G]
    [MeasurableSpace X] [MulAction G X] (ν : Measure X) : Prop :=
  ∀ (φ : Lp ℂ 2 ν) (U : G → Lp ℂ 2 ν),
    (∀ g : G, ∀ᵐ x ∂ν,
      U g x = ((quasiRegularRadonNikodymCocycle ν (g⁻¹, x) : ℝ) : ℂ) * φ (g⁻¹ • x)) →
    Continuous U

/-- Characterization of `IsQuasiRegularStronglyContinuous`. -/
theorem isQuasiRegularStronglyContinuous_iff [Group G] [TopologicalSpace G] [MeasurableSpace X]
    [MulAction G X] (ν : Measure X) :
    IsQuasiRegularStronglyContinuous (G := G) ν ↔
      ∀ (φ : Lp ℂ 2 ν) (U : G → Lp ℂ 2 ν),
        (∀ g : G, ∀ᵐ x ∂ν,
          U g x = ((quasiRegularRadonNikodymCocycle ν (g⁻¹, x) : ℝ) : ℂ) * φ (g⁻¹ • x)) →
        Continuous U := Iff.rfl

/-- Irreducibility of the untwisted quasi-regular unitary action of `G` on `Lp ℂ 2 ν`: the
Hilbert space `Lp ℂ 2 ν` is nontrivial, and every closed `ℂ`-linear subspace invariant under the
a.e. quasi-regular action is `⊥` or `⊤`. -/
@[expose] def IsQuasiRegularIrreducible [Group G] [MeasurableSpace X] [MulAction G X]
    (ν : Measure X) : Prop :=
  Nontrivial (Lp ℂ 2 ν) ∧
    ∀ V : Submodule ℂ (Lp ℂ 2 ν), IsClosed (V : Set (Lp ℂ 2 ν)) →
      (∀ (g : G) (φ : Lp ℂ 2 ν), φ ∈ V →
        ∃ ψ ∈ V, ∀ᵐ x ∂ν,
          ψ x = ((quasiRegularRadonNikodymCocycle ν (g⁻¹, x) : ℝ) : ℂ) * φ (g⁻¹ • x)) →
      V = ⊥ ∨ V = ⊤

/-- Characterization of `IsQuasiRegularIrreducible`. -/
theorem isQuasiRegularIrreducible_iff [Group G] [MeasurableSpace X] [MulAction G X]
    (ν : Measure X) :
    IsQuasiRegularIrreducible (G := G) ν ↔
      Nontrivial (Lp ℂ 2 ν) ∧
        ∀ V : Submodule ℂ (Lp ℂ 2 ν), IsClosed (V : Set (Lp ℂ 2 ν)) →
          (∀ (g : G) (φ : Lp ℂ 2 ν), φ ∈ V →
            ∃ ψ ∈ V, ∀ᵐ x ∂ν,
              ψ x = ((quasiRegularRadonNikodymCocycle ν (g⁻¹, x) : ℝ) : ℂ) * φ (g⁻¹ • x)) →
          V = ⊥ ∨ V = ⊤ := Iff.rfl

/-- Predicate certifying that `(X, x₀)` is a Riemannian symmetric model for `(G, K)`: `X` is a
complete, preconnected, $\mathrm{CAT}(0)$ finite-dimensional smooth Riemannian manifold whose
Riemannian distance agrees with its metric (`IsRiemannianManifold`), equipped with an isometric
transitive `G`-action with continuous orbit map at `x₀` and exact point stabilizer `K`. -/
@[expose] def IsRiemannianSymmetricModel [Group G] [TopologicalSpace G] (K : Subgroup G)
    (X : Type*) [MetricSpace X] [MulAction G X] (x₀ : X) : Prop :=
  IsIsometricSMul G X ∧ CompleteSpace X ∧ PreconnectedSpace X ∧
    TauCeti.IsCATZeroSpace X ∧
    Continuous (fun g : G ↦ g • x₀) ∧
    MulAction.IsPretransitive G X ∧
    (∀ g : G, g • x₀ = x₀ ↔ g ∈ K) ∧
    ∃ (m : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) X)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ X)
      (_ : Bundle.RiemannianBundle
        (fun x : X ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)),
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (EuclideanSpace ℝ (Fin m))
        (fun x : X ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) ∧
      IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) X

/-- Characterization of `IsRiemannianSymmetricModel`. -/
theorem isRiemannianSymmetricModel_iff [Group G] [TopologicalSpace G] (K : Subgroup G)
    (X : Type*) [MetricSpace X] [MulAction G X] (x₀ : X) :
    IsRiemannianSymmetricModel K X x₀ ↔
      IsIsometricSMul G X ∧ CompleteSpace X ∧ PreconnectedSpace X ∧
        TauCeti.IsCATZeroSpace X ∧ Continuous (fun g : G ↦ g • x₀) ∧
        MulAction.IsPretransitive G X ∧ (∀ g : G, g • x₀ = x₀ ↔ g ∈ K) ∧
        ∃ (m : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) X)
          (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ X)
          (_ : Bundle.RiemannianBundle
            (fun x : X ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)),
          IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
            (EuclideanSpace ℝ (Fin m))
            (fun x : X ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x) ∧
          IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) X := Iff.rfl

/-- Predicate certifying that `(X, x₀)` is a Kleiner--Leeb / Bruhat--Tits Euclidean building
model for `(G, K)`: `X` is a complete metric space carrying a positive-rank
`IsEuclideanBuilding` structure together with an isometric `G`-action whose orbit map at `x₀`
is continuous and fixes `x₀` under `K`. -/
@[expose] def IsEuclideanBuildingModel [Group G] [TopologicalSpace G] (K : Subgroup G)
    (X : Type*) [MetricSpace X] [MulAction G X] (x₀ : X) : Prop :=
  IsIsometricSMul G X ∧ CompleteSpace X ∧ Continuous (fun g : G ↦ g • x₀) ∧
    (∀ k ∈ K, k • x₀ = x₀) ∧
    ∃ (r : ℕ)
      (W : Subgroup (EuclideanSpace ℝ (Fin (r + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + 1))))
      (Waff : Subgroup (EuclideanSpace ℝ (Fin (r + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (r + 1))))
      (atlas : Set (EuclideanSpace ℝ (Fin (r + 1)) → X)),
      EuclideanGeometry.IsEuclideanBuilding W Waff atlas

/-- Characterization of `IsEuclideanBuildingModel`. -/
theorem isEuclideanBuildingModel_iff [Group G] [TopologicalSpace G] (K : Subgroup G)
    (X : Type*) [MetricSpace X] [MulAction G X] (x₀ : X) :
    IsEuclideanBuildingModel K X x₀ ↔
      IsIsometricSMul G X ∧ CompleteSpace X ∧ Continuous (fun g : G ↦ g • x₀) ∧
        (∀ k ∈ K, k • x₀ = x₀) ∧
        ∃ (r : ℕ)
          (W : Subgroup (EuclideanSpace ℝ (Fin (r + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + 1))))
          (Waff : Subgroup (EuclideanSpace ℝ (Fin (r + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (r + 1))))
          (atlas : Set (EuclideanSpace ℝ (Fin (r + 1)) → X)),
          EuclideanGeometry.IsEuclideanBuilding W Waff atlas := Iff.rfl

/-- Unified geometric model predicate for a non-compact semisimple algebraic group `G` over a
nontrivially normed field `F`: `(X, x₀)` is a Riemannian symmetric model when `F` is archimedean
and a positive-rank Euclidean building model when `F` is nonarchimedean. -/
@[expose] def IsCanonicalSemisimpleSpace (F : Type u) [NontriviallyNormedField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) (K : Subgroup (RationalPoints F G))
    (X : Type u) [MetricSpace X] [MulAction (RationalPoints F G) X] (x₀ : X) : Prop :=
  (NormedField.IsArchimedean F → IsRiemannianSymmetricModel K X x₀) ∧
    (¬ NormedField.IsArchimedean F → IsEuclideanBuildingModel K X x₀)

/-- Characterization of `IsCanonicalSemisimpleSpace`. -/
theorem isCanonicalSemisimpleSpace_iff (F : Type u) [NontriviallyNormedField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F) (K : Subgroup (RationalPoints F G))
    (X : Type u) [MetricSpace X] [MulAction (RationalPoints F G) X] (x₀ : X) :
    IsCanonicalSemisimpleSpace F G K X x₀ ↔
      (NormedField.IsArchimedean F → IsRiemannianSymmetricModel K X x₀) ∧
        (¬ NormedField.IsArchimedean F → IsEuclideanBuildingModel K X x₀) := Iff.rfl

/-- The canonical geometric model space of a semisimple group over any nontrivially normed field
carries an isometric `G(F)`-action with continuous orbit map at `x₀`. -/
theorem IsCanonicalSemisimpleSpace.isIsometricSMul_and_continuous_orbit
    {F : Type u} [NontriviallyNormedField F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} {K : Subgroup (RationalPoints F G)}
    {X : Type u} [MetricSpace X] [MulAction (RationalPoints F G) X] {x₀ : X}
    (hX : IsCanonicalSemisimpleSpace F G K X x₀) :
    IsIsometricSMul (RationalPoints F G) X ∧
      Continuous (fun g : RationalPoints F G ↦ g • x₀) := by
  by_cases hA : NormedField.IsArchimedean F
  · exact ⟨(hX.1 hA).1, (hX.1 hA).2.2.2.2.1⟩
  · exact ⟨(hX.2 hA).1, (hX.2 hA).2.2.1⟩

/-- Every element of the maximal compact subgroup `K` fixes the basepoint `x₀` in the canonical
geometric model space. -/
theorem IsCanonicalSemisimpleSpace.smul_eq_self_of_mem
    {F : Type u} [NontriviallyNormedField F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} {K : Subgroup (RationalPoints F G)}
    {X : Type u} [MetricSpace X] [MulAction (RationalPoints F G) X] {x₀ : X}
    (hX : IsCanonicalSemisimpleSpace F G K X x₀) {k : RationalPoints F G} (hk : k ∈ K) :
    k • x₀ = x₀ := by
  by_cases hA : NormedField.IsArchimedean F
  · exact ((hX.1 hA).2.2.2.2.2.2.1 k).mpr hk
  · exact (hX.2 hA).2.2.2.1 k hk

end CanonicalDefs

/-! ## Section 2: Unmarked Results Under Standard Lean Axioms -/

section StandardLeanAxioms

private lemma harishChandraSpherical_nonneg {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (ν : Measure X) (g : G) :
    0 ≤ harishChandraSpherical ν g :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

private lemma harishChandraSpherical_le_one {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] (ν : Measure X) [IsProbabilityMeasure ν] (g : G) :
    harishChandraSpherical ν g ≤ 1 := by
  let f : X → ℝ := fun x ↦ quasiRegularRadonNikodymCocycle ν (g⁻¹, x)
  have hf_meas : Measurable f :=
    ((Measure.measurable_rnDeriv (ν.map ((g⁻¹)⁻¹ • ·)) ν).ennreal_toReal).sqrt
  have hsq_eq : ∀ x, f x ^ 2 = ((ν.map (g • ·)).rnDeriv ν x).toReal := fun x ↦ by
    simp only [f, quasiRegularRadonNikodymCocycle, inv_inv]
    exact Real.sq_sqrt ENNReal.toReal_nonneg
  have hlint : ∫⁻ x, (ν.map (g • ·)).rnDeriv ν x ∂ν ≤ 1 := by
    refine Measure.lintegral_rnDeriv_le.trans ?_
    by_cases hgm : AEMeasurable (fun x : X ↦ g • x) ν
    · rw [Measure.map_apply_of_aemeasurable hgm MeasurableSet.univ, Set.preimage_univ, measure_univ]
    · have hneν : ν ≠ 0 := IsProbabilityMeasure.ne_zero ν
      have : Nonempty X := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hneν (Measure.eq_zero_of_isEmpty ν)
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hgm hneν,
        Measure.dirac_apply_of_mem (Set.mem_univ _)]
  have hne : ∫⁻ x, (ν.map (g • ·)).rnDeriv ν x ∂ν ≠ ⊤ := (hlint.trans_lt ENNReal.one_lt_top).ne
  have hsq_int : Integrable (fun x ↦ f x ^ 2) ν := by
    simp_rw [hsq_eq]
    exact integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable hne
  have hsq_le : ∫ x, f x ^ 2 ∂ν ≤ 1 := by
    simp_rw [hsq_eq]
    rw [integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable
      (ae_lt_top (Measure.measurable_rnDeriv _ _) hne)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlint)
  have hle_amgm : ∀ x, f x ≤ (f x ^ 2 + 1) / 2 := fun x ↦ by nlinarith [sq_nonneg (f x - 1)]
  have hf_int : Integrable f ν :=
    Integrable.mono' ((hsq_int.add (integrable_const (1 : ℝ))).div_const 2)
      hf_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        have hfx_nn : 0 ≤ f x := Real.sqrt_nonneg _
        rw [Real.norm_of_nonneg hfx_nn]; exact hle_amgm x)
  calc
    harishChandraSpherical ν g = ∫ x, f x ∂ν := rfl
    _ ≤ ∫ x, (f x ^ 2 + 1) / 2 ∂ν :=
      integral_mono hf_int ((hsq_int.add (integrable_const (1 : ℝ))).div_const 2) hle_amgm
    _ = ((∫ x, f x ^ 2 ∂ν) + 1) / 2 := by
      rw [integral_div, integral_add hsq_int (integrable_const (1 : ℝ)), integral_const,
        probReal_univ, one_smul]
    _ ≤ 1 := by linarith

private lemma tendsto_div_pow_shift_one (d : ℕ) (n₀ : ℤ) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + n₀) / (n : ℝ)) ^ d) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n₀ : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (n₀ : ℝ)
  have h1 : Tendsto (fun n : ℕ ↦ 1 + (n₀ : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) + n₀) / (n : ℝ)) atTop (𝓝 1) :=
    h1.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [add_div, div_self (Nat.cast_ne_zero.mpr hn.ne')])
  simpa using hbase.pow d

private lemma tendsto_shift_ratio_one {Ival : ℕ → ℝ} {d : ℕ} {f : ℝ} (hf : 0 < f)
    (hlim : Tendsto (fun k : ℕ ↦ Ival k / (f⁻¹ * (k : ℝ) ^ d)) atTop (𝓝 1))
    (φ : ℕ → ℕ) (n₀ : ℤ) (hφ_top : Tendsto φ atTop atTop)
    (hφ_cast : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + n₀) = (φ n : ℝ) ∧ 0 < φ n ∧ 0 < n) :
    Tendsto (fun n : ℕ ↦ Ival (φ n) / Ival n) atTop (𝓝 1) := by
  have hprod : Tendsto (fun n : ℕ ↦
      (Ival (φ n) / (f⁻¹ * (φ n : ℝ) ^ d)) * ((((n : ℝ) + n₀) / (n : ℝ)) ^ d) /
        (Ival n / (f⁻¹ * (n : ℝ) ^ d))) atTop (𝓝 (1 * 1 / 1)) :=
    ((hlim.comp hφ_top).mul (tendsto_div_pow_shift_one d n₀)).div hlim one_ne_zero
  rw [mul_one, div_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hφ_cast, hlim.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with
    n ⟨hcast, hφp, hnp⟩ hpos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnp.ne'
  have hφ0 : (φ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hφp.ne'
  have hIpos : Ival n ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  rw [hcast, div_pow]
  field_simp [hf.ne', hn0, hφ0, hIpos]

/-- **Compactness of the Iwasawa boundary (under standard Lean axioms)**: whenever a topological
group `G` factors as `G = K · P` for a compact subgroup `K` and a subgroup `P`, the quotient
space `G ⧸ P` is compact. -/
theorem compactSpace_quotient_of_iwasawa {G : Type*} [Group G] [TopologicalSpace G]
    (K P : Subgroup G) (hK : IsCompact (K : Set G))
    (hiw : ∀ g : G, ∃ k ∈ K, ∃ p ∈ P, g = k * p) :
    CompactSpace (G ⧸ P) := by
  rw [← isCompact_univ_iff]
  have hsurj : (QuotientGroup.mk : G → G ⧸ P) '' (K : Set G) = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine QuotientGroup.induction_on q fun g ↦ ?_
    obtain ⟨k, hk, p, hp, rfl⟩ := hiw g
    exact ⟨k, hk, QuotientGroup.eq.mpr (by simpa [mul_inv_rev] using P.inv_mem hp)⟩
  rw [← hsurj]
  exact hK.image continuous_quot_mk

/-- **Compactness of the real flag boundary (under standard Lean axioms)**: `SL₂(ℝ) ⧸ B(ℝ)` is
compact, proved directly from `exists_isCompact_iwasawa_sl2Real`. -/
theorem compactSpace_sl2Real_boundary :
    CompactSpace
      (RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2)) ⧸
        subgroupPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
          (SpecialLinear.UpperTriangular.definingHopfIdeal ℝ 2)) := by
  obtain ⟨K, hK, hiw⟩ := exists_isCompact_iwasawa_sl2Real
  exact compactSpace_quotient_of_iwasawa K _ hK hiw

/-- **Sharpness of non-compactness (under standard Lean axioms)**: on any finite-measure group
`(G, μ)`, the squared Harish-Chandra integrals on `closedMetricBall x₀ n` are uniformly bounded
by `μ.real Set.univ`, so for every exponent `d ≥ 1` and every `f > 0`,
`n⁻ᵈ ∫_{B_n(x₀)} Ξ_ν(g)² dμ(g)` tends to `0` and therefore cannot converge to `f⁻¹`. -/
theorem not_tendsto_div_pow_pos_of_finiteMeasure {G X Y : Type*} [Group G]
    [MeasurableSpace G] [MeasurableSpace X] [MulAction G X] [PseudoMetricSpace Y] [SMul G Y]
    (μ : Measure G) [IsFiniteMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν] (x₀ : Y)
    {d : ℕ} (hd : 1 ≤ d) {f : ℝ} (hf : 0 < f) :
    ¬ Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall x₀ (n : ℝ), (harishChandraSpherical ν g) ^ 2 ∂μ) /
          ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹) := by
  intro htend
  have hbound : ∀ n : ℕ, 0 ≤ ∫ g in closedMetricBall x₀ (n : ℝ),
        (harishChandraSpherical ν g) ^ 2 ∂μ ∧
      ∫ g in closedMetricBall x₀ (n : ℝ), (harishChandraSpherical ν g) ^ 2 ∂μ ≤
        μ.real Set.univ := fun n ↦ by
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
    by_cases hInt : IntegrableOn (fun g ↦ (harishChandraSpherical ν g) ^ 2)
        (closedMetricBall x₀ (n : ℝ)) μ
    · calc
        ∫ g in closedMetricBall x₀ (n : ℝ), (harishChandraSpherical ν g) ^ 2 ∂μ
            ≤ ∫ _g in closedMetricBall x₀ (n : ℝ), (1 : ℝ) ∂μ :=
              setIntegral_mono hInt (integrableOn_const (by simp)) fun g ↦
                (pow_le_pow_left₀ (harishChandraSpherical_nonneg ν g)
                  (harishChandraSpherical_le_one ν g) 2).trans_eq (one_pow 2)
        _ = μ.real (closedMetricBall x₀ (n : ℝ)) := by simp
        _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    · rw [integral_undef hInt]
      exact measureReal_nonneg
  have hzero : Tendsto (fun n : ℕ ↦
      (∫ g in closedMetricBall x₀ (n : ℝ), (harishChandraSpherical ν g) ^ 2 ∂μ) / ((n : ℝ) ^ d))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun n : ℕ ↦ μ.real Set.univ / (n : ℝ) ^ d) atTop (𝓝 0) by
        have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ d)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv] using hpow.const_mul (μ.real Set.univ))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnn : 0 ≤ (∫ g in closedMetricBall x₀ (n : ℝ),
        (harishChandraSpherical ν g) ^ 2 ∂μ) / ((n : ℝ) ^ d) :=
      div_nonneg (hbound n).1 (by positivity)
    rw [Real.norm_of_nonneg hnn]
    exact div_le_div_of_nonneg_right (hbound n).2 (by positivity)
  exact (inv_pos.mpr hf).ne' (tendsto_nhds_unique htend hzero)

/-- **Spherical corona decay from polynomial ball asymptotics (under standard Lean axioms)**:
given a locally compact topological group `G` acting continuously on a metric space `Y` at `x₀`,
a compact `G`-measurable space `(X, ν)` with continuous cocycle `c₀` agreeing `ν`-a.e. with
`quasiRegularRadonNikodymCocycle ν`, finite ball measures, and polynomial asymptotics
`n⁻ᵈ ∫_{B_n(x₀)} Ξ_ν(g)² dμ(g) → f⁻¹` (`f > 0`), the corona ratio over
`B_{n + n₀}(x₀) \ B_{n - n₀}(x₀)` tends to `0` for every `n₀ : ℕ`. -/
theorem tendsto_corona_ratio_zero_of_asymptotic
    {G X Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [PseudoMetricSpace Y] [SMul G Y]
    {μ : Measure G} {ν : Measure X} {c₀ : G × X → ℝ} (hc₀_cont : Continuous c₀)
    (hc₀_ae : ∀ g : G, ∀ᵐ x ∂ν, quasiRegularRadonNikodymCocycle ν (g, x) = c₀ (g, x))
    {x₀ : Y} (hX_cont_orb : Continuous (fun g : G ↦ g • x₀))
    (hProb : IsProbabilityMeasure ν)
    (hfin : ∀ n : ℕ, μ (closedMetricBall (G := G) x₀ (n : ℝ)) < ⊤)
    {d : ℕ} {f : ℝ} (hf_pos : 0 < f)
    (hlim : Tendsto (fun n : ℕ ↦
      (∫ g in closedMetricBall (G := G) x₀ (n : ℝ),
        (harishChandraSpherical ν g) ^ 2 ∂μ) / ((n : ℝ) ^ d))
      atTop (𝓝 f⁻¹)) :
    ∀ n₀ : ℕ,
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall (G := G) x₀ ((n : ℝ) + n₀) \
            closedMetricBall (G := G) x₀ ((n : ℝ) - n₀),
          (harishChandraSpherical ν g) ^ 2 ∂μ) /
        (∫ g in closedMetricBall (G := G) x₀ (n : ℝ),
          (harishChandraSpherical ν g) ^ 2 ∂μ))
        atTop (𝓝 0) := by
  intro n₀
  have : IsProbabilityMeasure ν := hProb
  have hmeas_ball : ∀ r : ℝ, MeasurableSet (closedMetricBall (G := G) x₀ r) :=
    fun r ↦ measurableSet_le
      (continuous_const.dist hX_cont_orb).measurable measurable_const
  have hXi_cont : Continuous (harishChandraSpherical (G := G) ν) := by
    rw [show harishChandraSpherical (G := G) ν =
        fun g ↦ ∫ x, c₀ (g⁻¹, x) ∂ν from funext fun g ↦ integral_congr_ae (hc₀_ae g⁻¹),
      continuous_iff_continuousAt]
    intro g₀
    obtain ⟨U, hU_comp, hU_nhds⟩ := exists_compact_mem_nhds g₀
    have hKprod : IsCompact ((Inv.inv '' U) ×ˢ (Set.univ : Set X)) :=
      (hU_comp.image continuous_inv).prod isCompact_univ
    obtain ⟨C, hC⟩ := (hKprod.image hc₀_cont.norm).bddAbove
    refine continuousAt_of_dominated (bound := fun _ ↦ C)
      (Eventually.of_forall fun _ ↦
        (hc₀_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by filter_upwards [hU_nhds] with g hg
          exact Eventually.of_forall fun x ↦
            hC ⟨(g⁻¹, x), ⟨⟨g, hg, rfl⟩, Set.mem_univ x⟩, rfl⟩)
      (integrable_const C)
      (Eventually.of_forall fun _ ↦
        (hc₀_cont.comp (continuous_inv.prodMk continuous_const)).continuousAt)
  have hInt_ball : ∀ r : ℝ, μ (closedMetricBall (G := G) x₀ r) < ⊤ →
      IntegrableOn (fun g ↦ (harishChandraSpherical ν g) ^ 2)
        (closedMetricBall (G := G) x₀ r) μ := fun r hr ↦ by
    have : Fact (μ (closedMetricBall (G := G) x₀ r) < ⊤) := ⟨hr⟩
    refine Integrable.of_bound (hXi_cont.pow 2).aestronglyMeasurable 1
      (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (harishChandraSpherical_nonneg ν g)
      (harishChandraSpherical_le_one ν g) 2).trans_eq (one_pow 2)
  let Ival : ℕ → ℝ := fun k ↦
    ∫ g in closedMetricBall (G := G) x₀ (k : ℝ),
      (harishChandraSpherical ν g) ^ 2 ∂μ
  have hlim_norm : Tendsto (fun k : ℕ ↦ Ival k / (f⁻¹ * (k : ℝ) ^ d)) atTop (𝓝 1) :=
    (by simpa only [inv_mul_cancel₀ hf_pos.ne'] using hlim.mul_const f :
      Tendsto (fun k : ℕ ↦ (Ival k / ((k : ℝ) ^ d)) * f) atTop (𝓝 1)).congr fun k ↦ by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_comm f]
  have hplus := tendsto_shift_ratio_one hf_pos hlim_norm (· + n₀) (n₀ : ℤ)
    (tendsto_add_atTop_nat n₀) (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact ⟨by push_cast; ring, by omega, hn⟩)
  have hminus := tendsto_shift_ratio_one hf_pos hlim_norm (· - n₀) (-(n₀ : ℤ))
    (tendsto_sub_atTop_nat n₀) (by
      filter_upwards [eventually_gt_atTop n₀] with n hn
      exact ⟨by rw [Nat.cast_sub hn.le]; push_cast; ring, by omega, by omega⟩)
  refine (by simpa using hplus.sub hminus :
      Tendsto (fun n : ℕ ↦ Ival (n + n₀) / Ival n - Ival (n - n₀) / Ival n) atTop (𝓝 0)).congr'
    ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hcast_add : (n : ℝ) + (n₀ : ℝ) = ((n + n₀ : ℕ) : ℝ) := by push_cast; ring
  have hcast_sub : (n : ℝ) - (n₀ : ℝ) = ((n - n₀ : ℕ) : ℝ) := by rw [Nat.cast_sub hn]
  rw [hcast_add, hcast_sub, ← sub_div]
  congr 1
  have hsub : closedMetricBall (G := G) x₀ ((n - n₀ : ℕ) : ℝ) ⊆
      closedMetricBall (G := G) x₀ ((n + n₀ : ℕ) : ℝ) := fun g hg ↦
    (mem_closedMetricBall_iff.mp hg).trans
      (Nat.cast_le.mpr (Nat.le_trans (Nat.sub_le n n₀) (Nat.le_add_right n n₀)))
  rw [setIntegral_sdiff (hmeas_ball _) (hInt_ball _ (hfin (n + n₀))) hsub]

/-- **Intended-domain joint satisfiability and hypothesis sharpness (under standard Lean
axioms)**: both `SL₂(ℝ)` and `SL₂(ℚ_[p])` jointly satisfy all structural hypotheses of the
local semisimple asymptotic theorems, while `ℚ` fails `IsLocalField` and `𝔾ₘ` fails
`semisimpleCommHopfAlgProperty`. -/
theorem sl2_real_and_padic_local_semisimple_properties (p : ℕ) [Fact p.Prime] :
    (IsLocalField ℝ ∧ NormedField.IsArchimedean ℝ ∧
      semisimpleCommHopfAlgProperty ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2)) ∧
      ¬ CompactSpace
          (RationalPoints ℝ
            (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))) ∧
      IsMinimalParabolic ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
        (SpecialLinear.UpperTriangular.definingHopfIdeal ℝ 2)) ∧
    (IsLocalField ℚ_[p] ∧ ¬ NormedField.IsArchimedean ℚ_[p] ∧
      semisimpleCommHopfAlgProperty ℚ_[p]
        (FiniteTypeCommHopfAlgCat.of ℚ_[p] (SpecialLinear.coordinateHopfAlgebra ℚ_[p] 2)) ∧
      ¬ CompactSpace
          (RationalPoints ℚ_[p]
            (FiniteTypeCommHopfAlgCat.of ℚ_[p] (SpecialLinear.coordinateHopfAlgebra ℚ_[p] 2))) ∧
      IsMinimalParabolic ℚ_[p]
        (FiniteTypeCommHopfAlgCat.of ℚ_[p] (SpecialLinear.coordinateHopfAlgebra ℚ_[p] 2))
        (SpecialLinear.UpperTriangular.definingHopfIdeal ℚ_[p] 2)) ∧
    ¬ IsLocalField ℚ ∧
    ¬ semisimpleCommHopfAlgProperty ℝ
        (DiagonalizableGroup.coordinateRing ℝ (SplitTorus.characterGroup (ULift.{0} (Fin 1)))) :=
  ⟨⟨inferInstance, inferInstance, semisimpleCommHopfAlgProperty_sl2 ℝ,
      not_compactSpace_rationalPoints_sl2 ℝ, isMinimalParabolic_sl2_borel ℝ⟩,
    ⟨inferInstance, NormedField.not_isArchimedean_padic p, semisimpleCommHopfAlgProperty_sl2 ℚ_[p],
      not_compactSpace_rationalPoints_sl2 ℚ_[p], isMinimalParabolic_sl2_borel ℚ_[p]⟩,
    not_isLocalField_rat, not_semisimple_gm ℝ⟩

/-- **Unique $K$-invariant regular Borel probability measure on a compact Iwasawa quotient**
(N. Bourbaki, *Integration II*, Springer, 2004, Ch. 7, §2, no. 5, Theorem 3; G. B. Folland,
*A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015, §2.6, Theorem 2.56;
B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*, Cambridge Univ. Press, 2008,
§B.1, Theorem B.1.4):

For any locally compact, second-countable topological group `G`, compact subgroup `K`,
and closed subgroup `P` satisfying the Iwasawa factorization `G = K · P`, the compact homogeneous
space `G ⧸ P` carries a unique `K`-invariant Borel probability measure `ν`, which is regular and
quasi-invariant under the full action of `G`. Proved directly under standard Lean axioms by
delegating to `exists_unique_kInvariant_measure_of_iwasawa`. -/
theorem exists_unique_kInvariant_boundaryMeasure_of_iwasawa
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    (K P : Subgroup G) (hK : IsCompact (K : Set G)) (hP : IsClosed (P : Set G))
    (hiw : ∀ g : G, ∃ k ∈ K, ∃ p ∈ P, g = k * p)
    [mQ : MeasurableSpace (G ⧸ P)] [hBQ : BorelSpace (G ⧸ P)] :
    ∃ ν : Measure (G ⧸ P),
      IsProbabilityMeasure ν ∧ ν.Regular ∧
      (∀ k : K, MeasurePreserving (k • ·) ν ν) ∧
      (∀ ν' : Measure (G ⧸ P),
        IsProbabilityMeasure ν' →
        (∀ k : K, MeasurePreserving (k • ·) ν' ν') → ν' = ν) ∧
      (∀ g : G, QuasiMeasurePreserving (g • ·) ν ν) :=
  exists_unique_kInvariant_measure_of_iwasawa K P hK hP hiw

/-- **Continuous strictly positive cocycle representative for the boundary Radon--Nikodym
derivative**
(N. Bourbaki, *Integration II*, Springer, 2004, Ch. 7, §2, no. 5, Theorem 3;
G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015, §2.6,
Theorem 2.56; B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*,
Cambridge Univ. Press, 2008, §A.6 and §B.1, Proposition B.1.6;
A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton Univ. Press, 1986, Ch. V
and VII, §5.6):

Given the `K`-invariant regular Borel probability measure `ν` on `G(F) ⧸ P(F)`, there exists a
continuous strictly positive strict cocycle `c₀ : G(F) × (G(F) ⧸ P(F)) → ℝ` equal to `1` on
`K × (G(F) ⧸ P(F))` that agrees `ν`-a.e. with `quasiRegularRadonNikodymCocycle ν`. Proved
directly under standard Lean axioms from `exists_continuous_strictCocycle_withDensity_of_iwasawa`
via the modular character quotient on `P(F)` and Tonelli's theorem. -/
theorem exists_continuous_strictCocycle_of_boundaryMeasure
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    (K : Subgroup (RationalPoints F G)) (hK : IsMaximalCompactSubgroup K)
    (hiw : ∀ g : RationalPoints F G, ∃ k ∈ K, ∃ p ∈ subgroupPoints F G I, g = k * p)
    [MeasurableSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    [BorelSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    (ν : Measure (RationalPoints F G ⧸ subgroupPoints F G I))
    [IsProbabilityMeasure ν] (hReg : ν.Regular)
    (hKinv : ∀ k : K, MeasurePreserving (k • ·) ν ν) :
    ∃ c₀ : RationalPoints F G × (RationalPoints F G ⧸ subgroupPoints F G I) → ℝ,
      Continuous c₀ ∧ (∀ p, 0 < c₀ p) ∧ (∀ x, c₀ (1, x) = 1) ∧
      (∀ g h x, c₀ (g * h, x) = c₀ (g, h • x) * c₀ (h, x)) ∧
      (∀ k ∈ K, ∀ x, c₀ (k, x) = 1) ∧
      (∀ g : RationalPoints F G,
        ∀ᵐ x ∂ν, quasiRegularRadonNikodymCocycle ν (g, x) = c₀ (g, x)) := by
  let _ := hG
  let _ := hP
  let _ := hReg
  have : LocallyCompactSpace (RationalPoints F G) := instLocallyCompactSpaceRationalPoints F G
  have : SecondCountableTopology (RationalPoints F G) :=
    instSecondCountableTopologyRationalPoints F G
  obtain ⟨c₀, hcont, hpos, hone, hcoc, hK1, hdens⟩ :=
    exists_continuous_strictCocycle_withDensity_of_iwasawa K (subgroupPoints F G I)
      hK.isCompact (isClosed_subgroupPoints F G I) hiw ν hKinv
  refine ⟨c₀, hcont, hpos, hone, hcoc, hK1, fun g ↦ ?_⟩
  have hmeas : Measurable (fun x : RationalPoints F G ⧸ subgroupPoints F G I ↦
      ENNReal.ofReal (c₀ (g, x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hcont.comp (continuous_const.prodMk continuous_id)).measurable.pow_const 2)
  have hae : (ν.map (g⁻¹ • ·)).rnDeriv ν =ᵐ[ν]
      fun x ↦ ENNReal.ofReal (c₀ (g, x) ^ 2) := by
    rw [hdens g]
    exact Measure.rnDeriv_withDensity ν hmeas
  filter_upwards [hae] with x hx
  simp only [quasiRegularRadonNikodymCocycle, hx,
    ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (hpos (g, x)).le]

/-- **Unimodularity of connected semisimple groups over local fields**
(N. Bourbaki, *Integration II*, Springer, 2004, Ch. 7, §3; A. Borel, *Linear Algebraic Groups*,
2nd ed., GTM 126, Springer, 1991, Ch. IV, §14; V. Platonov and A. Rapinchuk, *Algebraic Groups
and Number Theory*, Academic Press, 1994, Ch. 3, §3.5; G. A. Margulis, *Discrete Subgroups of
Semisimple Lie Groups*, Springer, 1991, Ch. I, §2.3):

Every Borel Haar measure `μ` on the group `G(F)` of `F`-rational points of a connected
semisimple algebraic group `G` over a local field `F` is right-invariant and inversion-invariant
(unimodular). Proved unconditionally under standard Lean axioms by delegating to
`unimodular_of_semisimple_local_proved`. -/
theorem unimodular_of_semisimple_local
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant ∧ μ.IsInvInvariant :=
  unimodular_of_semisimple_local_proved F G hG μ

/-- Hypothesis-sharpness witnesses (under standard Lean axioms) for
`nonarchimedean_harishChandra_asymptotic`: `ℝ` fails the nonarchimedean hypothesis
`¬ NormedField.IsArchimedean ℝ`, while `ℚ_[p]` satisfies it together with `CharZero ℚ_[p]`. -/
private example (p : ℕ) [Fact p.Prime] :
    ¬ (¬ NormedField.IsArchimedean ℝ) ∧
    (¬ NormedField.IsArchimedean ℚ_[p] ∧ CharZero ℚ_[p]) :=
  ⟨not_not.mpr inferInstance, NormedField.not_isArchimedean_padic p, inferInstance⟩

end StandardLeanAxioms

/-! ## Section 3: Canonical Published Megatheorems -/

section Megatheorems

/-- **Iwasawa decomposition and canonical geometric model space for semisimple groups over local
fields**
(A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Ch. VI--VII;
S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press, 1978,
Ch. IV & VI; A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS **27** (1965), 55--150;
F. Bruhat and J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS **41** (1972),
§§2.5, 3.3, 4.4.3, and *II*, Publ. Math. IHÉS **60** (1984), §5; J. Tits, *Reductive groups over
local fields*, Proc. Sympos. Pure Math. **33** (1979), part 1, §§3.2--3.3):

For any connected semisimple algebraic group `G` over a local field `F` with non-compact rational
points `G(F)`, minimal parabolic `I`, and Borel Haar measure `μ`, there exist a maximal compact
subgroup `K ≤ G(F)` satisfying the Iwasawa decomposition `G(F) = K · P(F)` and a canonical
geometric model `(X, x₀)` (Riemannian symmetric space in the archimedean case; positive-rank
Euclidean building in the nonarchimedean case) whose closed metric balls `B_n(x₀)` have finite
Haar measure. -/
megatheorem exists_iwasawa_canonicalSpace_of_semisimple_local
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (hnc : ¬ CompactSpace (RationalPoints F G))
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure] :
    ∃ (K : Subgroup (RationalPoints F G))
      (X : Type u) (_ : MetricSpace X) (_ : MulAction (RationalPoints F G) X) (x₀ : X),
      IsMaximalCompactSubgroup K ∧
      (∀ g : RationalPoints F G, ∃ k ∈ K, ∃ p ∈ subgroupPoints F G I, g = k * p) ∧
      IsCanonicalSemisimpleSpace F G K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ)) < ⊤)

/-- **Strong continuity and irreducibility of the quasi-regular boundary representation**
(F. Bruhat, *Bull. Soc. Math. France* **84** (1956), 97--205; B. Kostant, *Bull. Amer. Math.
Soc.* **75** (1969), 627--642, Theorem 10; A. W. Knapp, *Representation Theory of Semisimple
Groups*, Princeton Univ. Press, 1986, Ch. VII; F. Bruhat, *Bull. Soc. Math. France* **89** (1961),
43--75; A. J. Silberger, *Introduction to Harmonic Analysis on Reductive $p$-adic Groups*, Math.
Notes **23**, Princeton Univ. Press, 1979, Ch. 5, §5.4, Theorem 5.4.5.1; C. D. Keys, *Pacific J.
Math.* **101** (1982), no. 2, 351--388; C. D. Keys, *Ann. Sci. École Norm. Sup.* (4) **20**
(1987), no. 1, 31--64; B. Bekka, P. de la Harpe, and A. Valette, *Kazhdan's Property (T)*,
Cambridge Univ. Press, 2008, Example E.1.8(ii), §A.6, Definition B.1.9):

For any connected non-compact semisimple algebraic group `G` over a local field `F`, minimal
parabolic `I`, and Iwasawa pair `(K, ν)`, the untwisted quasi-regular action of `G(F)` on
`Lp ℂ 2 ν` is strongly continuous and irreducible. -/
megatheorem isQuasiRegularStronglyContinuous_and_irreducible
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (hnc : ¬ CompactSpace (RationalPoints F G))
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    (K : Subgroup (RationalPoints F G)) (hK : IsMaximalCompactSubgroup K)
    (hiw : ∀ g : RationalPoints F G, ∃ k ∈ K, ∃ p ∈ subgroupPoints F G I, g = k * p)
    [MeasurableSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    [BorelSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    (ν : Measure (RationalPoints F G ⧸ subgroupPoints F G I))
    [IsProbabilityMeasure ν] (hReg : ν.Regular)
    (hKinv : ∀ k : K, MeasurePreserving (k • ·) ν ν) :
    IsQuasiRegularStronglyContinuous (G := RationalPoints F G) ν ∧
      IsQuasiRegularIrreducible (G := RationalPoints F G) ν

/-- **Harish-Chandra and Macdonald spherical polynomial asymptotic over nonarchimedean local
fields (arbitrary characteristic)**
(I. G. Macdonald, *Spherical functions on a group of $p$-adic type*, Publ. Ramanujan Inst. **2**,
1971, Ch. III--IV, Theorems 3.2.15, 4.1.2, and 4.2.1; F. Bruhat and J. Tits, *Groupes réductifs
sur un corps local*, Publ. Math. IHÉS **41** (1972), 5--251, `doi:10.1007/bf02715544`, and *II*,
Publ. Math. IHÉS **60** (1984), 5--184; N. Iwahori and H. Matsumoto, *On some Bruhat
decomposition and the structure of the Hecke rings of $p$-adic Chevalley groups*, Publ. Math.
IHÉS **25** (1965), 5--48; and in characteristic zero also D. Kazhdan and A. Yom Din, *On
tempered representations*, J. Reine Angew. Math. **788** (2022), 239--280, Theorem 1.7(1),
Theorem 1.11, and Lemma 6.1, `doi:10.1515/crelle-2022-0019`):

For any nonarchimedean local field `F` (of characteristic zero or positive characteristic),
non-compact connected semisimple group `G`, minimal parabolic `I`, maximal compact Iwasawa
subgroup `K`, Haar measure `μ`, and `K`-invariant regular boundary probability measure `ν`,
there exist a Euclidean building model `(X, x₀)`, `d : ℕ`, and `f > 0` with finite ball measures
`μ(B_n(x₀)) < ∞` and `n⁻ᵈ ∫_{B_n(x₀)} Ξ_ν(g)² dμ(g) → f⁻¹`. -/
megatheorem nonarchimedean_harishChandra_asymptotic
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (hNA : ¬ NormedField.IsArchimedean F)
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (hnc : ¬ CompactSpace (RationalPoints F G))
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    (K : Subgroup (RationalPoints F G)) (hK : IsMaximalCompactSubgroup K)
    (hiw : ∀ g : RationalPoints F G, ∃ k ∈ K, ∃ p ∈ subgroupPoints F G I, g = k * p)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    [MeasurableSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    [BorelSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure]
    (ν : Measure (RationalPoints F G ⧸ subgroupPoints F G I))
    [IsProbabilityMeasure ν] (hReg : ν.Regular)
    (hKinv : ∀ k : K, MeasurePreserving (k • ·) ν ν) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : MulAction (RationalPoints F G) X)
      (x₀ : X) (d : ℕ) (f : ℝ),
      IsEuclideanBuildingModel K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ)) < ⊤) ∧
      0 < f ∧
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ),
          (harishChandraSpherical ν g) ^ 2 ∂μ) / ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹)

/-- **Harish-Chandra and Kazhdan--Yom Din polynomial asymptotic in the archimedean case**
(Harish-Chandra, *Amer. J. Math.* **80** (1958), 241--310 and 553--613,
`doi:10.2307/2372786`, `doi:10.2307/2372772`; R. Gangolli and V. S. Varadarajan, *Harmonic
Analysis of Spherical Functions on Real Reductive Groups*, Springer, 1988, Ch. 4, ISBN
978-3-642-72958-4; A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton Univ.
Press, 1986, Ch. VII, `doi:10.1515/9781400883974`; D. Kazhdan and A. Yom Din, *J. Reine
Angew. Math.* **788** (2022), 239--280, Theorems 1.7 and 1.12,
`doi:10.1515/crelle-2022-0019`):

For an archimedean local field `F`, non-compact connected semisimple group `G`, minimal
parabolic `I`, maximal compact Iwasawa subgroup `K`, Haar measure `μ`, and `K`-invariant
regular boundary probability measure `ν`, there exist a Riemannian symmetric model `(X, x₀)`,
`d : ℕ`, and `f > 0` with finite ball measures `μ(B_n(x₀)) < ∞` and
`n⁻ᵈ ∫_{B_n(x₀)} Ξ_ν(g)² dμ(g) → f⁻¹`. -/
megatheorem archimedean_harishChandra_asymptotic
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (hA : NormedField.IsArchimedean F)
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (hnc : ¬ CompactSpace (RationalPoints F G))
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    (K : Subgroup (RationalPoints F G)) (hK : IsMaximalCompactSubgroup K)
    (hiw : ∀ g : RationalPoints F G, ∃ k ∈ K, ∃ p ∈ subgroupPoints F G I, g = k * p)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    [MeasurableSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    [BorelSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure]
    (ν : Measure (RationalPoints F G ⧸ subgroupPoints F G I))
    [IsProbabilityMeasure ν] (hReg : ν.Regular)
    (hKinv : ∀ k : K, MeasurePreserving (k • ·) ν ν) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : MulAction (RationalPoints F G) X)
      (x₀ : X) (d : ℕ) (f : ℝ),
      IsRiemannianSymmetricModel K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ)) < ⊤) ∧
      0 < f ∧
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ),
          (harishChandraSpherical ν g) ^ 2 ∂μ) / ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹)

end Megatheorems

/-! ## Section 4: `@[megatheorem_corollary]` Consequences -/

section Corollaries

/-- **Kazhdan--Yom Din polynomial asymptotic in characteristic zero (nonarchimedean)**:
specialized directly from `nonarchimedean_harishChandra_asymptotic`. -/
@[megatheorem_corollary]
theorem nonarchimedean_charZero_harishChandra_asymptotic
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (hNA : ¬ NormedField.IsArchimedean F) [CharZero F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (hnc : ¬ CompactSpace (RationalPoints F G))
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    (K : Subgroup (RationalPoints F G)) (hK : IsMaximalCompactSubgroup K)
    (hiw : ∀ g : RationalPoints F G, ∃ k ∈ K, ∃ p ∈ subgroupPoints F G I, g = k * p)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    [MeasurableSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    [BorelSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure]
    (ν : Measure (RationalPoints F G ⧸ subgroupPoints F G I))
    [IsProbabilityMeasure ν] (hReg : ν.Regular)
    (hKinv : ∀ k : K, MeasurePreserving (k • ·) ν ν) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : MulAction (RationalPoints F G) X)
      (x₀ : X) (d : ℕ) (f : ℝ),
      IsEuclideanBuildingModel K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ)) < ⊤) ∧
      0 < f ∧
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ),
          (harishChandraSpherical ν g) ^ 2 ∂μ) / ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹) :=
  let _ := (inferInstance : CharZero F)
  nonarchimedean_harishChandra_asymptotic F hNA G hG hnc I hP K hK hiw μ ν hReg hKinv

/-- **Harish-Chandra spherical polynomial asymptotic in positive characteristic (nonarchimedean)**:
specialized directly from `nonarchimedean_harishChandra_asymptotic`. -/
@[megatheorem_corollary]
theorem nonarchimedean_charPos_harishChandra_asymptotic
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (hNA : ¬ NormedField.IsArchimedean F) (hpos : 0 < ringChar F)
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (hnc : ¬ CompactSpace (RationalPoints F G))
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    (K : Subgroup (RationalPoints F G)) (hK : IsMaximalCompactSubgroup K)
    (hiw : ∀ g : RationalPoints F G, ∃ k ∈ K, ∃ p ∈ subgroupPoints F G I, g = k * p)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    [MeasurableSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    [BorelSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure]
    (ν : Measure (RationalPoints F G ⧸ subgroupPoints F G I))
    [IsProbabilityMeasure ν] (hReg : ν.Regular)
    (hKinv : ∀ k : K, MeasurePreserving (k • ·) ν ν) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : MulAction (RationalPoints F G) X)
      (x₀ : X) (d : ℕ) (f : ℝ),
      IsEuclideanBuildingModel K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ)) < ⊤) ∧
      0 < f ∧
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ),
          (harishChandraSpherical ν g) ^ 2 ∂μ) / ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹) :=
  let _ := hpos
  nonarchimedean_harishChandra_asymptotic F hNA G hG hnc I hP K hK hiw μ ν hReg hKinv

/-- **Kazhdan--Yom Din polynomial asymptotic for $\mathrm{SL}_2(\mathbb{R})$**:
specialized directly from `archimedean_harishChandra_asymptotic`. -/
@[megatheorem_corollary]
theorem sl2Real_harishChandra_asymptotic
    (K : Subgroup
      (RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))))
    (hK : IsMaximalCompactSubgroup K)
    (hiw : ∀ g : RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2)),
      ∃ k ∈ K,
        ∃ p ∈ subgroupPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
          (SpecialLinear.UpperTriangular.definingHopfIdeal ℝ 2),
        g = k * p)
    (mG : MeasurableSpace
      (RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))))
    (hBG : @BorelSpace _ _ mG)
    (mQ : MeasurableSpace
      (RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2)) ⧸
        subgroupPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
          (SpecialLinear.UpperTriangular.definingHopfIdeal ℝ 2)))
    (hBQ : @BorelSpace _ _ mQ)
    (μ : @Measure _ mG)
    [@Measure.IsHaarMeasure _ _ _ mG μ]
    (ν : @Measure _ mQ)
    [@IsProbabilityMeasure _ mQ ν] (hReg : @Measure.Regular _ mQ _ ν)
    (hKinv : ∀ k : K, @MeasurePreserving _ _ mQ mQ (k • ·) ν ν) :
    ∃ (X : Type) (_ : MetricSpace X)
      (_ : MulAction
        (RationalPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))) X)
      (x₀ : X) (d : ℕ) (f : ℝ),
      IsRiemannianSymmetricModel K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall x₀ (n : ℝ)) < ⊤) ∧
      0 < f ∧
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall x₀ (n : ℝ), (@harishChandraSpherical _ _ _ mQ _ ν g) ^ 2 ∂μ) /
          ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹) := by
  let _mG := mG
  have _hBG := hBG
  let _mQ := mQ
  have _hBQ := hBQ
  exact archimedean_harishChandra_asymptotic ℝ inferInstance
    (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
    (semisimpleCommHopfAlgProperty_sl2 ℝ) (not_compactSpace_rationalPoints_sl2 ℝ)
    (SpecialLinear.UpperTriangular.definingHopfIdeal ℝ 2) (isMinimalParabolic_sl2_borel ℝ)
    K hK hiw μ ν hReg hKinv

/-- **Unified Harish-Chandra polynomial asymptotic over any local field**: combines the
archimedean theorem and the nonarchimedean theorem by dichotomy on
`NormedField.IsArchimedean F`. -/
@[megatheorem_corollary]
theorem semisimple_local_harishChandra_asymptotic
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (hnc : ¬ CompactSpace (RationalPoints F G))
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    (K : Subgroup (RationalPoints F G)) (hK : IsMaximalCompactSubgroup K)
    (hiw : ∀ g : RationalPoints F G, ∃ k ∈ K, ∃ p ∈ subgroupPoints F G I, g = k * p)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    [MeasurableSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    [BorelSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure]
    (ν : Measure (RationalPoints F G ⧸ subgroupPoints F G I))
    [IsProbabilityMeasure ν] (hReg : ν.Regular)
    (hKinv : ∀ k : K, MeasurePreserving (k • ·) ν ν) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : MulAction (RationalPoints F G) X)
      (x₀ : X) (d : ℕ) (f : ℝ),
      IsCanonicalSemisimpleSpace F G K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ)) < ⊤) ∧
      0 < f ∧
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ),
          (harishChandraSpherical ν g) ^ 2 ∂μ) / ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹) := by
  by_cases hA : NormedField.IsArchimedean F
  · obtain ⟨X, hM, hAct, x₀, d, f, hRiem, hfin, hf, hlim⟩ :=
      archimedean_harishChandra_asymptotic F hA G hG hnc I hP K hK hiw μ ν hReg hKinv
    exact ⟨X, hM, hAct, x₀, d, f,
      ⟨fun _ ↦ hRiem, fun hNA ↦ absurd hA hNA⟩, hfin, hf, hlim⟩
  · obtain ⟨X, hM, hAct, x₀, d, f, hBuild, hfin, hf, hlim⟩ :=
      nonarchimedean_harishChandra_asymptotic F hA G hG hnc I hP K hK hiw μ ν hReg hKinv
    exact ⟨X, hM, hAct, x₀, d, f,
      ⟨fun hArch ↦ absurd hArch hA, fun _ ↦ hBuild⟩, hfin, hf, hlim⟩

/-- **Spherical corona decay for nonarchimedean semisimple groups over local fields**: for every
connected non-compact semisimple group `G` over a nonarchimedean local field `F`, minimal
parabolic `I`, and Borel Haar measure `μ`, the canonical boundary measure `ν` and Euclidean building
model `(X, x₀)` satisfy spherical corona decay for every width `n₀ : ℕ`. -/
@[megatheorem_corollary]
theorem tendsto_corona_ratio_zero_of_semisimple_nonarchimedean
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (hNA : ¬ NormedField.IsArchimedean F)
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (hnc : ¬ CompactSpace (RationalPoints F G))
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    [MeasurableSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    [BorelSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure] :
    ∃ (ν : Measure (RationalPoints F G ⧸ subgroupPoints F G I))
      (X : Type u) (_ : MetricSpace X) (_ : MulAction (RationalPoints F G) X) (x₀ : X),
      IsProbabilityMeasure ν ∧
      ∀ n₀ : ℕ,
        Tendsto (fun n : ℕ ↦
          (∫ g in closedMetricBall (G := RationalPoints F G) x₀ ((n : ℝ) + n₀) \
              closedMetricBall (G := RationalPoints F G) x₀ ((n : ℝ) - n₀),
            (harishChandraSpherical ν g) ^ 2 ∂μ) /
          (∫ g in closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ),
            (harishChandraSpherical ν g) ^ 2 ∂μ))
          atTop (𝓝 0) := by
  obtain ⟨K, _, _, _, _, hK, hiw, _, _⟩ :=
    exists_iwasawa_canonicalSpace_of_semisimple_local F G hG hnc I hP μ
  obtain ⟨ν, hProb, hReg, hKinv, _, _⟩ :=
    exists_unique_kInvariant_boundaryMeasure_of_iwasawa K _ hK.isCompact
      (isClosed_subgroupPoints F G I) hiw
  have : IsProbabilityMeasure ν := hProb
  obtain ⟨c₀, hc₀_cont, _, _, _, _, hc₀_ae⟩ :=
    exists_continuous_strictCocycle_of_boundaryMeasure F G hG I hP K hK hiw ν hReg hKinv
  obtain ⟨X, hM, hAct, x₀, d, f, hBuild, hfin, hf_pos, hlim⟩ :=
    nonarchimedean_harishChandra_asymptotic F hNA G hG hnc I hP K hK hiw μ ν hReg hKinv
  have : CompactSpace (RationalPoints F G ⧸ subgroupPoints F G I) :=
    compactSpace_quotient_of_iwasawa K _ hK.isCompact hiw
  refine ⟨ν, X, hM, hAct, x₀, hProb, ?_⟩
  exact tendsto_corona_ratio_zero_of_asymptotic hc₀_cont hc₀_ae hBuild.2.2.1 hProb hfin hf_pos hlim

/-- **Spherical corona decay for semisimple groups over arbitrary local fields**: for every
connected non-compact semisimple group `G` over a local field `F`, minimal parabolic `I`, and
Borel Haar measure `μ`, the canonical boundary measure `ν` and canonical geometric model `(X, x₀)`
satisfy spherical corona decay for every width `n₀ : ℕ`. -/
@[megatheorem_corollary]
theorem tendsto_corona_ratio_zero_of_semisimple
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (G : FiniteTypeCommHopfAlgCat.{u, u} F)
    (hG : semisimpleCommHopfAlgProperty F G)
    (hnc : ¬ CompactSpace (RationalPoints F G))
    (I : HopfIdeal F G.obj) (hP : IsMinimalParabolic F G I)
    [MeasurableSpace (RationalPoints F G)] [BorelSpace (RationalPoints F G)]
    [MeasurableSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    [BorelSpace (RationalPoints F G ⧸ subgroupPoints F G I)]
    (μ : Measure (RationalPoints F G)) [μ.IsHaarMeasure] :
    ∃ (ν : Measure (RationalPoints F G ⧸ subgroupPoints F G I))
      (X : Type u) (_ : MetricSpace X) (_ : MulAction (RationalPoints F G) X) (x₀ : X),
      IsProbabilityMeasure ν ∧
      ∀ n₀ : ℕ,
        Tendsto (fun n : ℕ ↦
          (∫ g in closedMetricBall (G := RationalPoints F G) x₀ ((n : ℝ) + n₀) \
              closedMetricBall (G := RationalPoints F G) x₀ ((n : ℝ) - n₀),
            (harishChandraSpherical ν g) ^ 2 ∂μ) /
          (∫ g in closedMetricBall (G := RationalPoints F G) x₀ (n : ℝ),
            (harishChandraSpherical ν g) ^ 2 ∂μ))
          atTop (𝓝 0) := by
  obtain ⟨K, _, _, _, _, hK, hiw, _, _⟩ :=
    exists_iwasawa_canonicalSpace_of_semisimple_local F G hG hnc I hP μ
  obtain ⟨ν, hProb, hReg, hKinv, _, _⟩ :=
    exists_unique_kInvariant_boundaryMeasure_of_iwasawa K _ hK.isCompact
      (isClosed_subgroupPoints F G I) hiw
  have : IsProbabilityMeasure ν := hProb
  obtain ⟨c₀, hc₀_cont, _, _, _, _, hc₀_ae⟩ :=
    exists_continuous_strictCocycle_of_boundaryMeasure F G hG I hP K hK hiw ν hReg hKinv
  obtain ⟨X, hM, hAct, x₀, d, f, hCan, hfin, hf_pos, hlim⟩ :=
    semisimple_local_harishChandra_asymptotic F G hG hnc I hP K hK hiw μ ν hReg hKinv
  have : CompactSpace (RationalPoints F G ⧸ subgroupPoints F G I) :=
    compactSpace_quotient_of_iwasawa K _ hK.isCompact hiw
  refine ⟨ν, X, hM, hAct, x₀, hProb, ?_⟩
  exact tendsto_corona_ratio_zero_of_asymptotic hc₀_cont hc₀_ae
    hCan.isIsometricSMul_and_continuous_orbit.2 hProb hfin hf_pos hlim

/-- **Concrete specialization to $\mathrm{SL}_2(F)$ over any nonarchimedean local field $F$**:
unimodularity, Iwasawa maximal compact subgroup `K`, unique boundary measure `ν`, irreducibility of
the quasi-regular representation, Euclidean building model, and Harish-Chandra polynomial growth
asymptotic all hold unconditionally for $\mathrm{SL}_2(F)$. -/
@[megatheorem_corollary]
theorem semisimple_local_sl2_nonarchimedean_asymptotic
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    (hNA : ¬ NormedField.IsArchimedean F)
    [MeasurableSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)))]
    [BorelSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)))]
    [MeasurableSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) ⧸
        subgroupPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
          (SpecialLinear.UpperTriangular.definingHopfIdeal F 2))]
    [BorelSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) ⧸
        subgroupPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
          (SpecialLinear.UpperTriangular.definingHopfIdeal F 2))]
    (μ : Measure
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))))
    [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant ∧ μ.IsInvInvariant ∧
    ∃ (K : Subgroup
        (RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))))
      (ν : Measure
        (RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) ⧸
          subgroupPoints F
            (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
            (SpecialLinear.UpperTriangular.definingHopfIdeal F 2)))
      (X : Type u) (_ : MetricSpace X)
      (_ : MulAction
        (RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) X)
      (x₀ : X) (d : ℕ) (f : ℝ),
      IsMaximalCompactSubgroup K ∧ IsProbabilityMeasure ν ∧
      IsQuasiRegularIrreducible
        (G := RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) ν ∧
      IsEuclideanBuildingModel K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall x₀ (n : ℝ)) < ⊤) ∧
      0 < f ∧
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall x₀ (n : ℝ), (harishChandraSpherical ν g) ^ 2 ∂μ) /
          ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹) := by
  obtain ⟨hR, hI⟩ :=
    unimodular_of_semisimple_local F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
      (semisimpleCommHopfAlgProperty_sl2 F) μ
  obtain ⟨K, _, _, _, _, hK, hiw, _, _⟩ :=
    exists_iwasawa_canonicalSpace_of_semisimple_local F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
      (semisimpleCommHopfAlgProperty_sl2 F) (not_compactSpace_rationalPoints_sl2 F)
      (SpecialLinear.UpperTriangular.definingHopfIdeal F 2) (isMinimalParabolic_sl2_borel F) μ
  have : LocallyCompactSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) :=
    instLocallyCompactSpaceRationalPoints F _
  have : SecondCountableTopology
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) :=
    instSecondCountableTopologyRationalPoints F _
  obtain ⟨ν, hProb, hReg, hKinv, _, _⟩ :=
    exists_unique_kInvariant_boundaryMeasure_of_iwasawa K _ hK.isCompact
      (isClosed_subgroupPoints F _ _) hiw
  have : IsProbabilityMeasure ν := hProb
  obtain ⟨_, hIrr⟩ :=
    isQuasiRegularStronglyContinuous_and_irreducible F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
      (semisimpleCommHopfAlgProperty_sl2 F) (not_compactSpace_rationalPoints_sl2 F)
      (SpecialLinear.UpperTriangular.definingHopfIdeal F 2) (isMinimalParabolic_sl2_borel F)
      K hK hiw ν hReg hKinv
  obtain ⟨X, hM, hAct, x₀, d, f, hBuild, hfin, hf, hlim⟩ :=
    nonarchimedean_harishChandra_asymptotic F hNA
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
      (semisimpleCommHopfAlgProperty_sl2 F) (not_compactSpace_rationalPoints_sl2 F)
      (SpecialLinear.UpperTriangular.definingHopfIdeal F 2) (isMinimalParabolic_sl2_borel F)
      K hK hiw μ ν hReg hKinv
  exact ⟨hR, hI, K, ν, X, hM, hAct, x₀, d, f, hK, hProb, hIrr, hBuild, hfin, hf, hlim⟩

/-- **Concrete specialization to $\mathrm{SL}_2(\mathbb{R})$**: unimodularity, Iwasawa maximal
compact subgroup `K`, unique boundary measure `ν`, irreducibility of the quasi-regular
representation, Riemannian symmetric model, and Kazhdan--Yom Din polynomial growth asymptotic all
hold unconditionally for $\mathrm{SL}_2(\mathbb{R})$. -/
@[megatheorem_corollary]
theorem semisimple_local_sl2_real_asymptotic
    (mG : MeasurableSpace
      (RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))))
    (hBG : @BorelSpace _ _ mG)
    (mQ : MeasurableSpace
      (RationalPoints ℝ
        (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2)) ⧸
        subgroupPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
          (SpecialLinear.UpperTriangular.definingHopfIdeal ℝ 2)))
    (hBQ : @BorelSpace _ _ mQ)
    (μ : @Measure _ mG)
    [@Measure.IsHaarMeasure _ _ _ mG μ] :
    @Measure.IsMulRightInvariant _ mG _ μ ∧ @Measure.IsInvInvariant _ mG _ μ ∧
    ∃ (K : Subgroup
        (RationalPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))))
      (ν : @Measure _ mQ)
      (X : Type) (_ : MetricSpace X)
      (_ : MulAction
        (RationalPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))) X)
      (x₀ : X) (d : ℕ) (f : ℝ),
      IsMaximalCompactSubgroup K ∧ @IsProbabilityMeasure _ mQ ν ∧
      @IsQuasiRegularIrreducible
        (RationalPoints ℝ
          (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2)))
        _ _ mQ _ ν ∧
      IsRiemannianSymmetricModel K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall x₀ (n : ℝ)) < ⊤) ∧
      0 < f ∧
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall x₀ (n : ℝ), (@harishChandraSpherical _ _ _ mQ _ ν g) ^ 2 ∂μ) /
          ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹) := by
  let _mG := mG
  have _hBG := hBG
  let _mQ := mQ
  have _hBQ := hBQ
  obtain ⟨hR, hI⟩ :=
    unimodular_of_semisimple_local ℝ
      (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
      (semisimpleCommHopfAlgProperty_sl2 ℝ) μ
  obtain ⟨K, _, _, _, _, hK, hiw, _, _⟩ :=
    exists_iwasawa_canonicalSpace_of_semisimple_local ℝ
      (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
      (semisimpleCommHopfAlgProperty_sl2 ℝ) (not_compactSpace_rationalPoints_sl2 ℝ)
      (SpecialLinear.UpperTriangular.definingHopfIdeal ℝ 2) (isMinimalParabolic_sl2_borel ℝ) μ
  obtain ⟨ν, hProb, hReg, hKinv, _, _⟩ :=
    exists_unique_kInvariant_boundaryMeasure_of_iwasawa K _ hK.isCompact
      (isClosed_subgroupPoints ℝ _ _) hiw
  have : IsProbabilityMeasure ν := hProb
  obtain ⟨_, hIrr⟩ :=
    isQuasiRegularStronglyContinuous_and_irreducible ℝ
      (FiniteTypeCommHopfAlgCat.of ℝ (SpecialLinear.coordinateHopfAlgebra ℝ 2))
      (semisimpleCommHopfAlgProperty_sl2 ℝ) (not_compactSpace_rationalPoints_sl2 ℝ)
      (SpecialLinear.UpperTriangular.definingHopfIdeal ℝ 2) (isMinimalParabolic_sl2_borel ℝ)
      K hK hiw ν hReg hKinv
  obtain ⟨X, hM, hAct, x₀, d, f, hRiem, hfin, hf, hlim⟩ :=
    sl2Real_harishChandra_asymptotic K hK hiw mG hBG mQ hBQ μ ν hReg hKinv
  exact ⟨hR, hI, K, ν, X, hM, hAct, x₀, d, f, hK, hProb, hIrr, hRiem, hfin, hf, hlim⟩

/-- **Concrete specialization to $\mathrm{SL}_2(F)$ over any local field $F$**: unimodularity,
Iwasawa maximal compact subgroup `K`, unique boundary measure `ν`, irreducibility of the
quasi-regular representation, canonical semisimple space model, and Harish-Chandra polynomial
growth asymptotic all hold unconditionally for $\mathrm{SL}_2(F)$. -/
@[megatheorem_corollary]
theorem semisimple_local_sl2_asymptotic
    (F : Type u) [NontriviallyNormedField F] [IsLocalField F]
    [MeasurableSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)))]
    [BorelSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)))]
    [MeasurableSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) ⧸
        subgroupPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
          (SpecialLinear.UpperTriangular.definingHopfIdeal F 2))]
    [BorelSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) ⧸
        subgroupPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
          (SpecialLinear.UpperTriangular.definingHopfIdeal F 2))]
    (μ : Measure
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))))
    [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant ∧ μ.IsInvInvariant ∧
    ∃ (K : Subgroup
        (RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))))
      (ν : Measure
        (RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) ⧸
          subgroupPoints F
            (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
            (SpecialLinear.UpperTriangular.definingHopfIdeal F 2)))
      (X : Type u) (_ : MetricSpace X)
      (_ : MulAction
        (RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) X)
      (x₀ : X) (d : ℕ) (f : ℝ),
      IsMaximalCompactSubgroup K ∧ IsProbabilityMeasure ν ∧
      IsQuasiRegularIrreducible
        (G := RationalPoints F
          (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) ν ∧
      IsCanonicalSemisimpleSpace F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2)) K X x₀ ∧
      (∀ n : ℕ, μ (closedMetricBall x₀ (n : ℝ)) < ⊤) ∧
      0 < f ∧
      Tendsto (fun n : ℕ ↦
        (∫ g in closedMetricBall x₀ (n : ℝ), (harishChandraSpherical ν g) ^ 2 ∂μ) /
          ((n : ℝ) ^ d))
        atTop (𝓝 f⁻¹) := by
  obtain ⟨hR, hI⟩ :=
    unimodular_of_semisimple_local F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
      (semisimpleCommHopfAlgProperty_sl2 F) μ
  obtain ⟨K, _, _, _, _, hK, hiw, _, _⟩ :=
    exists_iwasawa_canonicalSpace_of_semisimple_local F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
      (semisimpleCommHopfAlgProperty_sl2 F) (not_compactSpace_rationalPoints_sl2 F)
      (SpecialLinear.UpperTriangular.definingHopfIdeal F 2) (isMinimalParabolic_sl2_borel F) μ
  have : LocallyCompactSpace
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) :=
    instLocallyCompactSpaceRationalPoints F _
  have : SecondCountableTopology
      (RationalPoints F
        (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))) :=
    instSecondCountableTopologyRationalPoints F _
  obtain ⟨ν, hProb, hReg, hKinv, _, _⟩ :=
    exists_unique_kInvariant_boundaryMeasure_of_iwasawa K _ hK.isCompact
      (isClosed_subgroupPoints F _ _) hiw
  have : IsProbabilityMeasure ν := hProb
  obtain ⟨_, hIrr⟩ :=
    isQuasiRegularStronglyContinuous_and_irreducible F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
      (semisimpleCommHopfAlgProperty_sl2 F) (not_compactSpace_rationalPoints_sl2 F)
      (SpecialLinear.UpperTriangular.definingHopfIdeal F 2) (isMinimalParabolic_sl2_borel F)
      K hK hiw ν hReg hKinv
  obtain ⟨X, hM, hAct, x₀, d, f, hCan, hfin, hf, hlim⟩ :=
    semisimple_local_harishChandra_asymptotic F
      (FiniteTypeCommHopfAlgCat.of F (SpecialLinear.coordinateHopfAlgebra F 2))
      (semisimpleCommHopfAlgProperty_sl2 F) (not_compactSpace_rationalPoints_sl2 F)
      (SpecialLinear.UpperTriangular.definingHopfIdeal F 2) (isMinimalParabolic_sl2_borel F)
      K hK hiw μ ν hReg hKinv
  exact ⟨hR, hI, K, ν, X, hM, hAct, x₀, d, f, hK, hProb, hIrr, hCan, hfin, hf, hlim⟩

end Corollaries

end PaperLib.RepresentationTheory.SemisimpleLocal
