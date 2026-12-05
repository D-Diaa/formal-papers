module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import PaperLib.AlgebraicGeometry.Singularity.Surface.StarShaped
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.GoodResolution
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.RationalPoincare
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.TopologicalSpectrum
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicGeometry.Singularity.Surface.DeltaInvariant

/-!
# Surface Singularity Resolution Cohomology, Delta Invariants, and Poincaré Series

Canonical pillar leaf module for resolution-graph and Seifert-star invariants, scheme-theoretic
normal crossings and splice-quotient predicates, curve $\delta$-invariants, weighted-homogeneous
Pinkham–Dolgachev–Demazure filtrations, and splice quotient multivariable Poincaré series on good
resolutions of normal complex surface singularities. Combinatorial graph Poincaré coefficients and
tree-branch inversion live in `RationalPoincare` and `RationalPoincareInversion` (publicly
re-exporting `negOnePowChoose`, `valency`, `topologicalPoincareCoeff`, and
`integralPoincareCoeff` via `RationalPoincare`).

## Main declarations

* Under standard Lean axioms, resolution-graph and Seifert-star invariants:
  `PaperLib.SurfaceSingularity.ResolutionGraph.interR`,
  `PaperLib.SurfaceSingularity.ResolutionGraph.IsNumericallyGorenstein`,
  `PaperLib.SurfaceSingularity.ResolutionGraph.IsNumericallyLogTerminal`,
  `PaperLib.SurfaceSingularity.ResolutionGraph.IsNumericallyLogCanonical`,
  `PaperLib.SurfaceSingularity.ResolutionGraph.IsMinimalGood`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.dpdPoincareCoeff`,
  `PaperLib.SurfaceSingularity.SeifertStarGraph.dpdPoincareSeries`.
* Under standard Lean axioms, scheme-theoretic and commutative-algebraic definitions on
  `GoodSurfaceResolution`:
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.singularityIdeal`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.exceptionalCloseds`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.exceptionalIdealSheaf`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.exceptionalComponentIdealSheaf`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.IsSimpleNormalCrossingsExceptional`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.totalTransformIdealSheaf`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.IsEmbeddedGoodResolution`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.localBaseRing`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.localCurveRing`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.curveNormalization`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.curveDeltaInvariant`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.analyticPoincareCoeff`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.HasOkumaEndCurves`,
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution.IsSpliceQuotient`.
* Proved directly under standard Lean axioms:
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution`
    (`surfaceResolution_deltaInvariant_eq_cycleEuler_neg`).
* Canonical universally sound `megatheorem` pillars:
  `PaperLib.SurfaceSingularity.GoodSurfaceResolution`
    (`surfaceResolution_pinkham_weightedHomogeneous_filtration`,
    `surfaceResolution_spliceQuotient_poincare_eq_topological`).
* Unmarked base cases under standard Lean axioms and hypothesis-sharpness counterexamples:
  `PaperLib.SurfaceSingularity.valency_a2ResolutionGraph`,
  `PaperLib.SurfaceSingularity.topologicalPoincareCoeff_a2ResolutionGraph_of_mem`,
  `PaperLib.SurfaceSingularity.d4ResolutionGraph`,
  `PaperLib.SurfaceSingularity.integralPoincareCoeff_d4_fundamental`,
  `PaperLib.SurfaceSingularity.triangleWithLeavesGraph`,
  `PaperLib.SurfaceSingularity.triangleWithLeavesGraph_isConnected`,
  `PaperLib.SurfaceSingularity.canonicalCycle_triangleWithLeavesGraph`,
  `PaperLib.SurfaceSingularity.triangleWithLeavesGraph_isNumericallyGorenstein`,
  `PaperLib.SurfaceSingularity.not_isAcyclic_triangleWithLeavesGraph`,
  `PaperLib.SurfaceSingularity.cycleEuler_neg_two_blowupOriginGraph`,
  `PaperLib.SurfaceSingularity.dpdPoincareCoeff_brieskornE8SeifertStarGraph`.

## References

* H. Hironaka, *On the arithmetic genera and the effective genera of algebraic curves*, Mem. Coll.
  Sci. Univ. Kyoto Ser. A Math. 30 (1957), 177–195, doi:10.1215/kjm/1250777055.
* H. Pinkham, *Normal surface singularities with $\mathbb{C}^*$ action*, Math. Ann. 227 (1977),
  183–193, doi:10.1007/bf01350195.
* I. Dolgachev, *On the link space of a Gorenstein quasihomogeneous surface singularity*, Math.
  Ann. 265 (1983), 529–540, doi:10.1007/bf01455952.
* W. D. Neumann and J. Wahl, *Complete intersection singularities of splice type as universal
  abelian covers*, Geom. Topol. 9 (2005), 699–755, doi:10.2140/gt.2005.9.699.
* T. Okuma, *The geometric genus of splice-quotient singularities*, Trans. Amer. Math. Soc. 360
  (2008), 6643–6659, doi:10.1090/s0002-9947-08-04559-5.
* A. Némethi and T. Okuma, *The Seiberg-Witten invariant conjecture for splice-quotients*, J.
  London Math. Soc. 78 (2008), 143–154, doi:10.1112/jlms/jdn020.
* W. D. Neumann and J. Wahl, *The end curve theorem for normal complex surface singularities*, J.
  Eur. Math. Soc. 12 (2010), 471–503, doi:10.4171/jems/206.
* T. Okuma, *Another proof of the end curve theorem for normal surface singularities*, J. Math.
  Soc. Japan 62 (2010), 1–11, doi:10.2969/jmsj/06210001.
* A. Némethi, *Normal Surface Singularities*, Springer, Cham, 2022,
  doi:10.1007/978-3-031-06753-2.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Matrix
open TauCeti.AlgebraicGeometry

namespace PaperLib.SurfaceSingularity

/-! ### 1. Resolution Graph Invariants & Seifert-Star Poincaré Series (standard Lean axioms) -/


namespace ResolutionGraph

section GraphInvariants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real **intersection pairing** `(x, y) = ∑ i, ∑ j, x i * G.interMatrix i j * y j` on `ι → ℝ`. -/
def interR (G : AlgebraicGeometry.ResolutionGraph ι) (x y : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, x i * (G.interMatrix i j : ℝ) * y j

theorem interR_def (G : AlgebraicGeometry.ResolutionGraph ι) (x y : ι → ℝ) :
    interR G x y = ∑ i : ι, ∑ j : ι, x i * (G.interMatrix i j : ℝ) * y j := by rfl

theorem interR_basisCycle_right (G : AlgebraicGeometry.ResolutionGraph ι) (x : ι → ℝ) (j : ι) :
    interR G x (fun k ↦ (basisCycle j k : ℝ)) =
      ∑ i : ι, x i * (G.interMatrix i j : ℝ) := by
  simp [interR_def, basisCycle_apply]

theorem interR_ratCast (G : AlgebraicGeometry.ResolutionGraph ι) (x y : ι → ℚ) :
    interR G (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ)) = (G.interQ x y : ℝ) := by
  simp [interR_def, AlgebraicGeometry.ResolutionGraph.interQ_def]

/-- A resolution graph is **numerically Gorenstein** if its canonical cycle `Z_K` is integral. -/
def IsNumericallyGorenstein (G : AlgebraicGeometry.ResolutionGraph ι) : Prop :=
  IsIntegralCycle G.canonicalCycle

theorem isNumericallyGorenstein_def (G : AlgebraicGeometry.ResolutionGraph ι) :
    IsNumericallyGorenstein G = IsIntegralCycle G.canonicalCycle := by rfl

@[simp, grind =] theorem isNumericallyGorenstein_iff (G : AlgebraicGeometry.ResolutionGraph ι) :
    IsNumericallyGorenstein G ↔ IsIntegralCycle G.canonicalCycle := Iff.rfl

/-- Equivalence between `IsNumericallyGorenstein` and `HasIntegralCanonicalCycle`. -/
theorem isNumericallyGorenstein_iff_hasIntegralCanonicalCycle
    (G : AlgebraicGeometry.ResolutionGraph ι) :
    IsNumericallyGorenstein G ↔ G.HasIntegralCanonicalCycle :=
  G.hasIntegralCanonicalCycle_iff_isIntegralCycle.symm

/-- A resolution graph is **numerically log terminal** (`nlt`) if `Z_K i < 1` for all `i`. -/
def IsNumericallyLogTerminal (G : AlgebraicGeometry.ResolutionGraph ι) : Prop :=
  ∀ i : ι, G.canonicalCycle i < 1

theorem isNumericallyLogTerminal_def (G : AlgebraicGeometry.ResolutionGraph ι) :
    IsNumericallyLogTerminal G = ∀ i : ι, G.canonicalCycle i < 1 := by rfl

@[grind =] theorem isNumericallyLogTerminal_iff (G : AlgebraicGeometry.ResolutionGraph ι) :
    IsNumericallyLogTerminal G ↔ ∀ i : ι, G.canonicalCycle i < 1 := Iff.rfl

/-- A resolution graph is **numerically log canonical** (`nlc`) if `Z_K i ≤ 1` for all `i`. -/
def IsNumericallyLogCanonical (G : AlgebraicGeometry.ResolutionGraph ι) : Prop :=
  ∀ i : ι, G.canonicalCycle i ≤ 1

theorem isNumericallyLogCanonical_def (G : AlgebraicGeometry.ResolutionGraph ι) :
    IsNumericallyLogCanonical G = ∀ i : ι, G.canonicalCycle i ≤ 1 := by rfl

@[grind =] theorem isNumericallyLogCanonical_iff (G : AlgebraicGeometry.ResolutionGraph ι) :
    IsNumericallyLogCanonical G ↔ ∀ i : ι, G.canonicalCycle i ≤ 1 := Iff.rfl

/-- Every numerically log terminal graph is numerically log canonical. -/
theorem IsNumericallyLogTerminal.isNumericallyLogCanonical
    {G : AlgebraicGeometry.ResolutionGraph ι}
    (h : IsNumericallyLogTerminal G) : IsNumericallyLogCanonical G :=
  fun i ↦ (h i).le

/-- A weighted resolution graph is **minimal good** if it is a single curve or contains no
rational `(-1)`-curve of valency `≤ 2`. -/
def IsMinimalGood (G : AlgebraicGeometry.ResolutionGraph ι) : Prop :=
  Fintype.card ι = 1 ∨ ∀ i : ι, G.genus i = 0 → G.interMatrix i i = -1 → 3 ≤ G.valency i

theorem isMinimalGood_def (G : AlgebraicGeometry.ResolutionGraph ι) :
    IsMinimalGood G =
      (Fintype.card ι = 1 ∨
        ∀ i : ι, G.genus i = 0 → G.interMatrix i i = -1 → 3 ≤ G.valency i) := by rfl

@[grind =] theorem isMinimalGood_iff (G : AlgebraicGeometry.ResolutionGraph ι) :
    IsMinimalGood G ↔
      Fintype.card ι = 1 ∨
        ∀ i : ι, G.genus i = 0 → G.interMatrix i i = -1 → 3 ≤ G.valency i := Iff.rfl

end GraphInvariants

end ResolutionGraph

namespace SeifertStarGraph

/-- Dolgachev–Pinkham–Demazure Poincaré coefficient
`max(0, 1 + ℓ b₀ - ∑_j ⌈ℓ ω_j / α_j⌉)` for a star-shaped resolution graph `S` at degree `ℓ`. -/
def dpdPoincareCoeff {ν : ℕ} (S : PaperLib.SurfaceSingularity.SeifertStarGraph ν)
    (ℓ : ℕ) : ℕ :=
  (1 + (ℓ : ℤ) * (S.b₀ : ℤ) - ∑ j : Fin ν, ⌈((ℓ : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉).toNat

theorem dpdPoincareCoeff_def {ν : ℕ} (S : PaperLib.SurfaceSingularity.SeifertStarGraph ν)
    (ℓ : ℕ) :
    dpdPoincareCoeff S ℓ =
      (1 + (ℓ : ℤ) * (S.b₀ : ℤ) -
        ∑ j : Fin ν, ⌈((ℓ : ℚ) * (S.ω j : ℚ)) / (S.α j : ℚ)⌉).toNat := by rfl

/-- Dolgachev–Pinkham–Demazure Poincaré series `∑_{ℓ ≥ 0} dim(𝒜_ℓ) t^ℓ ∈ ℤ⟦X⟧` of `S`. -/
@[expose] noncomputable def dpdPoincareSeries {ν : ℕ}
    (S : PaperLib.SurfaceSingularity.SeifertStarGraph ν) : PowerSeries ℤ :=
  PowerSeries.mk fun ℓ ↦ (dpdPoincareCoeff S ℓ : ℤ)

@[simp] theorem coeff_dpdPoincareSeries {ν : ℕ}
    (S : PaperLib.SurfaceSingularity.SeifertStarGraph ν) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (dpdPoincareSeries S) = (dpdPoincareCoeff S ℓ : ℤ) :=
  PowerSeries.coeff_mk ℓ _

end SeifertStarGraph

/-! ### 2. Scheme-Theoretic & Commutative-Algebraic Definitions (standard Lean axioms) -/

namespace GoodSurfaceResolution

noncomputable section

section PureDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : AlgebraicGeometry.GoodSurfaceResolution ι)

/-- The maximal ideal `\mathfrak{m}_{X, o} \subset \Gamma(X, \mathcal{O}_X)` corresponding to
the closed singular point `R.singularity : R.base`. -/
def singularityIdeal : Ideal Γ(R.base, ⊤) :=
  (R.base.isoSpec.hom R.singularity).asIdeal

theorem singularityIdeal_def :
    singularityIdeal R = (R.base.isoSpec.hom R.singularity).asIdeal := by rfl

/-- `singularityIdeal R` is a prime ideal of `Γ(R.base, ⊤)`. -/
instance singularityIdeal_isPrime : (singularityIdeal R).IsPrime :=
  (R.base.isoSpec.hom R.singularity).isPrime

/-- `singularityIdeal R` is a maximal ideal of `Γ(R.base, ⊤)`. -/
instance singularityIdeal_isMaximal : (singularityIdeal R).IsMaximal := by
  let p : PrimeSpectrum Γ(R.base, ⊤) := R.base.isoSpec.hom R.singularity
  change p.asIdeal.IsMaximal
  rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  have himg : ({p} : Set (PrimeSpectrum Γ(R.base, ⊤))) =
      R.base.isoSpec.hom.homeomorph '' {R.singularity} := by
    simp only [Set.image_singleton, Scheme.Hom.homeomorph_apply]; rfl
  rw [himg]; exact R.base.isoSpec.hom.homeomorph.isClosedMap _ R.singularity_isClosed

/-- The closed exceptional fiber `\phi^{-1}(o) \subset \widetilde{X}`. -/
@[expose] def exceptionalCloseds : Closeds R.resolution :=
  ⟨R.morphism ⁻¹' {R.singularity}, R.singularity_isClosed.preimage R.morphism.continuous⟩

/-- Reduced exceptional divisor ideal sheaf `\mathcal{I}_{E_{\mathrm{red}}}` on `R.resolution`. -/
@[expose] def exceptionalIdealSheaf : R.resolution.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (exceptionalCloseds R)

/-- The reduced ideal sheaf of the irreducible exceptional component `E_i \subset \widetilde{X}`. -/
@[expose] def exceptionalComponentIdealSheaf (i : ι) : R.resolution.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {(R.exceptionalPoint i).1}, isClosed_closure⟩

/-- `R` has a **simple normal crossings exceptional divisor** over `ℂ` if the reduced exceptional
divisor is algebraic normal crossings over `ℂ` and every irreducible exceptional component `E_i`
is regular (smooth over `ℂ`). -/
def IsSimpleNormalCrossingsExceptional : Prop :=
  (exceptionalIdealSheaf R).IsNormalCrossings ℂ ∧
    ∀ i : ι, IsRegular (exceptionalComponentIdealSheaf R i).subscheme

theorem isSimpleNormalCrossingsExceptional_def :
    IsSimpleNormalCrossingsExceptional R =
      ((exceptionalIdealSheaf R).IsNormalCrossings ℂ ∧
        ∀ i : ι, IsRegular (exceptionalComponentIdealSheaf R i).subscheme) := by rfl

@[grind =] theorem isSimpleNormalCrossingsExceptional_iff :
    IsSimpleNormalCrossingsExceptional R ↔
      (exceptionalIdealSheaf R).IsNormalCrossings ℂ ∧
        ∀ i : ι, IsRegular (exceptionalComponentIdealSheaf R i).subscheme := Iff.rfl

/-- The reduced total transform ideal sheaf `\sqrt{\mathcal{I}_E \cdot \phi^{-1}(f)}` of `f`. -/
@[expose] def totalTransformIdealSheaf (f : Γ(R.base, ⊤)) : R.resolution.IdealSheafData :=
  (exceptionalIdealSheaf R *
    ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).comap R.morphism)).radical

/-- `R` is an **embedded good resolution** of `{f = 0} \subset X` if its exceptional divisor is
simple normal crossings and the reduced total transform of `f` is algebraic normal crossings over
`ℂ` (forcing the strict transform to be smooth and meet `E` transversely at smooth points). -/
def IsEmbeddedGoodResolution (f : Γ(R.base, ⊤)) : Prop :=
  IsSimpleNormalCrossingsExceptional R ∧ (totalTransformIdealSheaf R f).IsNormalCrossings ℂ

theorem isEmbeddedGoodResolution_def (f : Γ(R.base, ⊤)) :
    IsEmbeddedGoodResolution R f =
      (IsSimpleNormalCrossingsExceptional R ∧
        (totalTransformIdealSheaf R f).IsNormalCrossings ℂ) :=
  by rfl

@[grind =] theorem isEmbeddedGoodResolution_iff (f : Γ(R.base, ⊤)) :
    IsEmbeddedGoodResolution R f ↔
      IsSimpleNormalCrossingsExceptional R ∧
        (totalTransformIdealSheaf R f).IsNormalCrossings ℂ :=
  Iff.rfl

/-- The local ring `\mathcal{O}_{X, o}` of `R.base` at `R.singularity`. -/
abbrev localBaseRing : Type := Localization.AtPrime (singularityIdeal R)

/-- The local coordinate ring `\mathcal{O}_{C, o} = \mathcal{O}_{X, o} / (f)` of `C = \{f = 0\}`. -/
abbrev localCurveRing (f : Γ(R.base, ⊤)) : Type :=
  localBaseRing R ⧸ Ideal.span {algebraMap Γ(R.base, ⊤) (localBaseRing R) f}

/-- Canonical `ℂ`-algebra structure on the local ring `\mathcal{O}_{X, o}`. -/
@[expose, instance_reducible]
def localBaseAlgebra : Algebra ℂ (localBaseRing R) :=
  let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; inferInstance

/-- Canonical `ℂ`-algebra structure on the local curve ring `\mathcal{O}_{C, o}`. -/
@[expose, instance_reducible]
def localCurveAlgebra (f : Γ(R.base, ⊤)) : Algebra ℂ (localCurveRing R f) :=
  let : Algebra ℂ (localBaseRing R) := localBaseAlgebra R; Ideal.Quotient.algebra ℂ

/-- Normalization `\widetilde{\mathcal{O}_{C, o}}` of `\mathcal{O}_{C, o}` in its total ring of
fractions `\mathrm{Frac}(\mathcal{O}_{C, o})`. -/
abbrev curveNormalization (f : Γ(R.base, ⊤)) : Type :=
  integralClosure (localCurveRing R f) (Localization (nonZeroDivisors (localCurveRing R f)))

/-- The **delta invariant**
`\delta(C, o) = \dim_{\mathbb{C}}(\widetilde{\mathcal{O}_{C, o}} / \mathcal{O}_{C, o})` of a
local Cartier curve germ `C = \{f = 0\} \subset (X, o)`. -/
@[expose] def curveDeltaInvariant (f : Γ(R.base, ⊤)) : ℕ :=
  let : Algebra ℂ (localCurveRing R f) := localCurveAlgebra R f
  let : Algebra ℂ (curveNormalization R f) :=
    Algebra.compHom (curveNormalization R f) (algebraMap ℂ (localCurveRing R f))
  let : IsScalarTower ℂ (localCurveRing R f) (curveNormalization R f) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let img : Submodule ℂ (curveNormalization R f) :=
    (LinearMap.range
      (Algebra.linearMap (localCurveRing R f) (curveNormalization R f))).restrictScalars ℂ
  Module.finrank ℂ (curveNormalization R f ⧸ img)

/-- Analytic multivariable Poincaré coefficient
`\mathfrak{p}_{\mathrm{an}}(l) = -\sum_{I \subseteq \iota} (-1)^{|I|} \mathfrak{h}(l + E_I)`. -/
def analyticPoincareCoeff (l : ExceptionalCycle ι) : ℤ :=
  AlgebraicGeometry.ResolutionGraph.mobiusCoeff (fun x ↦ (R.hilbertFun x : ℤ)) l

theorem analyticPoincareCoeff_def (l : ExceptionalCycle ι) :
    analyticPoincareCoeff R l =
      -∑ I : Finset ι, (-1 : ℤ) ^ I.card * (R.hilbertFun (l + reducedCycle I) : ℤ) :=
  AlgebraicGeometry.ResolutionGraph.mobiusCoeff_def (fun x ↦ (R.hilbertFun x : ℤ)) l

/-- `R` admits **Okuma end curves** on its universal abelian covering `cov : Y ⟶ R.base` if
there exists a finite normal integral affine `ℂ`-scheme `Y` with surjective `ℂ`-morphism `cov`
étale over `R.puncturedOpen`, unique singular preimage `y₀`, faithful Galois action of the
discriminant group `H = L' / L` with invariant subring `Γ(R.base, ⊤)`, and for each end curve
`e` (`valency e ≤ 1`) of order `d_e`, a radical function `z ∈ Γ(Y, ⊤)` with `z^{d_e} = cov^* g_e`,
`\mathrm{div}_{\phi, E}(g_e) = d_e E_e^*`, and equivariant character `exp(2πi (l', E_e^*))`. -/
def HasOkumaEndCurves : Prop :=
  ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℂ))) (_ : IsAffine Y) (_ : IsIntegral Y)
    (_ : IsNormalScheme Y) (_ : IsNoetherian Y) (cov : Y ⟶ R.base),
    cov.IsOver (Spec (.of ℂ)) ∧ cov.appTop.hom.Finite ∧
    AlgebraicGeometry.Surjective cov ∧ AlgebraicGeometry.Etale (cov ∣_ R.puncturedOpen) ∧
    ∃ y₀ : Y, cov y₀ = R.singularity ∧ (∀ y : Y, cov y = R.singularity → y = y₀) ∧
    let : Algebra ℂ Γ(Y, ⊤) := (Scheme.Modules.baseRingToGlobalSections ℂ Y).toAlgebra
    ∃ act : Multiplicative R.graph.discriminantGroup →* (Γ(Y, ⊤) ≃ₐ[ℂ] Γ(Y, ⊤)),
      Function.Injective act ∧
      (∀ x : Γ(Y, ⊤),
        (∀ h : Multiplicative R.graph.discriminantGroup, act h x = x) ↔
          x ∈ Set.range cov.appTop.hom) ∧
      ∀ e : ι, R.graph.valency e ≤ 1 →
        let d_e : ℕ := addOrderOf
          (QuotientAddGroup.mk ⟨R.graph.dualBasis e, R.graph.dualBasis_mem_dualLattice e⟩ :
            R.graph.discriminantGroup)
        ∃ (z : Γ(Y, ⊤)) (g_e : Γ(R.base, ⊤)) (hg_e : g_e ≠ 0),
          z ^ d_e = cov.appTop g_e ∧
          ofCycle (R.exceptionalPart g_e hg_e) = (d_e : ℚ) • R.graph.dualBasis e ∧
          (let _ : (Y.isoSpec.hom y₀).asIdeal.IsPrime := (Y.isoSpec.hom y₀).isPrime;
            Ideal.IsRadical
              (Ideal.span
                {algebraMap Γ(Y, ⊤) (Localization.AtPrime (Y.isoSpec.hom y₀).asIdeal) z})) ∧
          ∀ l' : R.graph.dualLattice,
            act (Multiplicative.ofAdd (QuotientAddGroup.mk l')) z =
              Complex.exp (2 * Real.pi * Complex.I *
                (R.graph.interQ l'.1 (R.graph.dualBasis e) : ℂ)) • z

theorem hasOkumaEndCurves_def :
    HasOkumaEndCurves R =
      (∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℂ))) (_ : IsAffine Y) (_ : IsIntegral Y)
        (_ : IsNormalScheme Y) (_ : IsNoetherian Y) (cov : Y ⟶ R.base),
        cov.IsOver (Spec (.of ℂ)) ∧ cov.appTop.hom.Finite ∧
        AlgebraicGeometry.Surjective cov ∧ AlgebraicGeometry.Etale (cov ∣_ R.puncturedOpen) ∧
        ∃ y₀ : Y, cov y₀ = R.singularity ∧ (∀ y : Y, cov y = R.singularity → y = y₀) ∧
        let : Algebra ℂ Γ(Y, ⊤) := (Scheme.Modules.baseRingToGlobalSections ℂ Y).toAlgebra
        ∃ act : Multiplicative R.graph.discriminantGroup →* (Γ(Y, ⊤) ≃ₐ[ℂ] Γ(Y, ⊤)),
          Function.Injective act ∧
          (∀ x : Γ(Y, ⊤),
            (∀ h : Multiplicative R.graph.discriminantGroup, act h x = x) ↔
              x ∈ Set.range cov.appTop.hom) ∧
          ∀ e : ι, R.graph.valency e ≤ 1 →
            let d_e : ℕ := addOrderOf
              (QuotientAddGroup.mk ⟨R.graph.dualBasis e, R.graph.dualBasis_mem_dualLattice e⟩ :
                R.graph.discriminantGroup)
            ∃ (z : Γ(Y, ⊤)) (g_e : Γ(R.base, ⊤)) (hg_e : g_e ≠ 0),
              z ^ d_e = cov.appTop g_e ∧
              ofCycle (R.exceptionalPart g_e hg_e) = (d_e : ℚ) • R.graph.dualBasis e ∧
              (let _ : (Y.isoSpec.hom y₀).asIdeal.IsPrime := (Y.isoSpec.hom y₀).isPrime;
                Ideal.IsRadical
                  (Ideal.span
                    {algebraMap Γ(Y, ⊤) (Localization.AtPrime (Y.isoSpec.hom y₀).asIdeal) z})) ∧
              ∀ l' : R.graph.dualLattice,
                act (Multiplicative.ofAdd (QuotientAddGroup.mk l')) z =
                  Complex.exp (2 * Real.pi * Complex.I *
                    (R.graph.interQ l'.1 (R.graph.dualBasis e) : ℂ)) • z) := by rfl

@[grind =] theorem hasOkumaEndCurves_iff :
    HasOkumaEndCurves R ↔
      (∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℂ))) (_ : IsAffine Y) (_ : IsIntegral Y)
        (_ : IsNormalScheme Y) (_ : IsNoetherian Y) (cov : Y ⟶ R.base),
        cov.IsOver (Spec (.of ℂ)) ∧ cov.appTop.hom.Finite ∧
        AlgebraicGeometry.Surjective cov ∧ AlgebraicGeometry.Etale (cov ∣_ R.puncturedOpen) ∧
        ∃ y₀ : Y, cov y₀ = R.singularity ∧ (∀ y : Y, cov y = R.singularity → y = y₀) ∧
        let : Algebra ℂ Γ(Y, ⊤) := (Scheme.Modules.baseRingToGlobalSections ℂ Y).toAlgebra
        ∃ act : Multiplicative R.graph.discriminantGroup →* (Γ(Y, ⊤) ≃ₐ[ℂ] Γ(Y, ⊤)),
          Function.Injective act ∧
          (∀ x : Γ(Y, ⊤),
            (∀ h : Multiplicative R.graph.discriminantGroup, act h x = x) ↔
              x ∈ Set.range cov.appTop.hom) ∧
          ∀ e : ι, R.graph.valency e ≤ 1 →
            let d_e : ℕ := addOrderOf
              (QuotientAddGroup.mk ⟨R.graph.dualBasis e, R.graph.dualBasis_mem_dualLattice e⟩ :
                R.graph.discriminantGroup)
            ∃ (z : Γ(Y, ⊤)) (g_e : Γ(R.base, ⊤)) (hg_e : g_e ≠ 0),
              z ^ d_e = cov.appTop g_e ∧
              ofCycle (R.exceptionalPart g_e hg_e) = (d_e : ℚ) • R.graph.dualBasis e ∧
              (let _ : (Y.isoSpec.hom y₀).asIdeal.IsPrime := (Y.isoSpec.hom y₀).isPrime;
                Ideal.IsRadical
                  (Ideal.span
                    {algebraMap Γ(Y, ⊤) (Localization.AtPrime (Y.isoSpec.hom y₀).asIdeal) z})) ∧
              ∀ l' : R.graph.dualLattice,
                act (Multiplicative.ofAdd (QuotientAddGroup.mk l')) z =
                  Complex.exp (2 * Real.pi * Complex.I *
                    (R.graph.interQ l'.1 (R.graph.dualBasis e) : ℂ)) • z) := Iff.rfl

/-- `R` resolves a **splice-quotient singularity** if `R.base` is isomorphic over `ℂ` to the base
of a minimal good `ℚHS³` SNC resolution `R_min` dominated by `R` and admitting Okuma end curves.
Note that resolution-dependent identities such as `P_0(\mathbf{t}) = Z_0(\mathbf{t})` require
`HasOkumaEndCurves R` on `R` itself rather than merely on a dominated `R_min`. -/
def IsSpliceQuotient : Prop :=
  ∃ (ι' : Type) (_ : Fintype ι') (_ : DecidableEq ι')
    (R_min : AlgebraicGeometry.GoodSurfaceResolution ι') (iso : R_min.base ≅ R.base),
    iso.hom.IsOver (Spec (.of ℂ)) ∧ iso.hom R_min.singularity = R.singularity ∧
    (∃ φ : R.resolution ⟶ R_min.resolution,
      TauCeti.AlgebraicGeometry.IsModification φ ∧ R.morphism = φ ≫ R_min.morphism ≫ iso.hom) ∧
    IsSimpleNormalCrossingsExceptional R_min ∧ R_min.graph.IsRationalHomologySphere ∧
    ResolutionGraph.IsMinimalGood R_min.graph ∧ HasOkumaEndCurves R_min

theorem isSpliceQuotient_def :
    IsSpliceQuotient R =
      (∃ (ι' : Type) (_ : Fintype ι') (_ : DecidableEq ι')
        (R_min : AlgebraicGeometry.GoodSurfaceResolution ι') (iso : R_min.base ≅ R.base),
        iso.hom.IsOver (Spec (.of ℂ)) ∧ iso.hom R_min.singularity = R.singularity ∧
        (∃ φ : R.resolution ⟶ R_min.resolution,
          TauCeti.AlgebraicGeometry.IsModification φ ∧
          R.morphism = φ ≫ R_min.morphism ≫ iso.hom) ∧
        IsSimpleNormalCrossingsExceptional R_min ∧ R_min.graph.IsRationalHomologySphere ∧
        ResolutionGraph.IsMinimalGood R_min.graph ∧ HasOkumaEndCurves R_min) := by rfl

@[grind =] theorem isSpliceQuotient_iff :
    IsSpliceQuotient R ↔
      (∃ (ι' : Type) (_ : Fintype ι') (_ : DecidableEq ι')
        (R_min : AlgebraicGeometry.GoodSurfaceResolution ι') (iso : R_min.base ≅ R.base),
        iso.hom.IsOver (Spec (.of ℂ)) ∧ iso.hom R_min.singularity = R.singularity ∧
        (∃ φ : R.resolution ⟶ R_min.resolution,
          TauCeti.AlgebraicGeometry.IsModification φ ∧
          R.morphism = φ ≫ R_min.morphism ≫ iso.hom) ∧
        IsSimpleNormalCrossingsExceptional R_min ∧ R_min.graph.IsRationalHomologySphere ∧
        ResolutionGraph.IsMinimalGood R_min.graph ∧ HasOkumaEndCurves R_min) := Iff.rfl

end PureDefinitions

/-! ### 3. Canonical Universally Sound `megatheorem` Pillars -/

section Megatheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Curve Delta-Invariant Formula via Embedded Good Resolution** (Hironaka 1957; Némethi 2022,
Example 6.3.8): for any reduced Cartier curve germ `(C, o) = (\{f = 0\}, o) \subset (X, o)`
admitting an embedded good resolution `R`, `\delta(C, o) = \chi(-\mathrm{div}_{\phi, E}(f))`.

Published source: H. Hironaka, *"On the arithmetic genera and the effective genera of algebraic
curves"*, *Mem. Coll. Sci. Univ. Kyoto Ser. A Math.* **30** (1957), 177–195
(DOI: `10.1215/kjm/1250777055`); A. Némethi, *Normal Surface Singularities*, Springer, Cham,
2022, Example 6.3.8 (DOI: `10.1007/978-3-031-06753-2`). -/
theorem surfaceResolution_deltaInvariant_eq_cycleEuler_neg
    (R : AlgebraicGeometry.GoodSurfaceResolution ι) {f : Γ(R.base, ⊤)} (hf : f ≠ 0)
    (hf_mem : f ∈ singularityIdeal R) (hred : _root_.IsReduced (localCurveRing R f))
    (hemb : IsEmbeddedGoodResolution R f) :
    (curveDeltaInvariant R f : ℤ) = R.graph.cycleEuler (-R.exceptionalPart f hf) :=
  PaperLib.AlgebraicGeometry.deltaInvariant_eq_cycleEuler_neg R hf hf_mem hred hemb.1.1 hemb.2

/-- **Pinkham Weighted-Homogeneous Divisorial Filtration Theorem** (Pinkham 1977, *Math. Ann.*
227, 183–193; Dolgachev 1983, *Math. Ann.* 265, 529–540; Némethi 2022, Example 8.6.13): on a
weighted-homogeneous normal complex surface singularity whose minimal good resolution `R` has
Seifert star-shaped graph `S` with `S.centralGenus > 0 ∨ 3 ≤ ν` and good effective `ℕ`-grading
`𝒜` centered at `singularityIdeal R`, `R.excIdeal (ℓ • E_{v₀}) = ⨁_{k ≥ ℓ} 𝒜 k` for every
`ℓ : ℕ`.

Published source: H. Pinkham, *"Normal surface singularities with $\mathbb{C}^*$ action"*,
*Math. Ann.* **227** (1977), 183–193 (DOI: `10.1007/bf01350195`); I. Dolgachev, *"On the link
space of a Gorenstein quasihomogeneous surface singularity"*, *Math. Ann.* **265** (1983),
529–540 (DOI: `10.1007/bf01455952`); A. Némethi, *Normal Surface Singularities*, Springer, Cham,
2022, Example 8.6.13 (DOI: `10.1007/978-3-031-06753-2`).
Justification: Proving this identification requires > 5,000 LOC of absent machinery: the
Pinkham–Demazure equivariant graded-ring theorem describing `𝒜_k` via global sections of orbifold
`\mathbb{Q}`-divisors on the central curve `E_{v₀}`, weighted blowup and Orlik–Wagreich
equivariant Seifert resolution construction, and Grauert–Riemenschneider vanishing for equivariant
line bundles on the minimal good resolution. -/
megatheorem surfaceResolution_pinkham_weightedHomogeneous_filtration
    {ν : ℕ} (S : PaperLib.SurfaceSingularity.SeifertStarGraph ν)
    (hstar : 0 < S.centralGenus ∨ 3 ≤ ν)
    (R : AlgebraicGeometry.GoodSurfaceResolution (SeifertStarVertex S.legLen))
    (hsnc : IsSimpleNormalCrossingsExceptional R)
    (hgraph : R.graph = S.resolutionGraph)
    (𝒜 : ℕ → @Submodule ℂ Γ(R.base, ⊤) _ _
      (let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; inferInstance))
    [let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; GradedAlgebra 𝒜]
    (hzero : let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      𝒜 0 = Submodule.span ℂ {(1 : Γ(R.base, ⊤))})
    (hfin : ∀ ℓ : ℕ, let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra; Module.Finite ℂ (𝒜 ℓ))
    (hgood : let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra;
      (⨆ (ℓ : ℕ) (_ : 0 < ℓ), 𝒜 ℓ) = (singularityIdeal R).restrictScalars ℂ)
    (heff : ∀ d : ℕ, 1 < d → ∃ ℓ : ℕ, 0 < ℓ ∧ 𝒜 ℓ ≠ ⊥ ∧ ¬ d ∣ ℓ)
    (ℓ : ℕ) :
    let : Algebra ℂ Γ(R.base, ⊤) := R.baseAlgebra
    (R.excIdeal ((ℓ : ℤ) • basisCycle S.centralVertex)).restrictScalars ℂ =
      ⨆ (k : ℕ) (_ : ℓ ≤ k), 𝒜 k

section SplicePoincareIdentityAbelianTopologicalSeries

/-- **Némethi–Okuma Multivariable Poincaré Series Theorem for Splice Quotients**
(Neumann–Wahl 2005, *Geom. Topol.* 9; Okuma 2008, *Trans. Amer. Math. Soc.* 360; Némethi–Okuma
2008, *J. London Math. Soc.* 78; Neumann–Wahl 2010, *J. Eur. Math. Soc.* 12, Theorem 1.1;
Okuma 2010, *J. Math. Soc. Japan* 62, Theorem 1.1; Némethi 2022, *Normal Surface Singularities*,
Theorem 8.3.9 & Corollary 8.5.35): on any simple normal crossings good resolution `R` of a normal
complex surface singularity with rational homology sphere link satisfying Okuma's end-curve
condition `HasOkumaEndCurves R` on `R` itself (so `(R.base, R.singularity)` is a splice-quotient
singularity with respect to `R`), `P_0(\mathbf{t}) = Z_0(\mathbf{t})`.

Published source: W. D. Neumann and J. Wahl, *"Complete intersection singularities of splice type
as universal abelian covers"*, *Geom. Topol.* **9** (2005), 699–755
(DOI: `10.2140/gt.2005.9.699`) and *"The end curve theorem for normal complex surface
singularities"*, *J. Eur. Math. Soc.* **12** (2010), 471–503, Theorem 1.1
(DOI: `10.4171/jems/206`); T. Okuma, *"The geometric genus of splice-quotient singularities"*,
*Trans. Amer. Math. Soc.* **360** (2008), 6643–6659 (DOI: `10.1090/s0002-9947-08-04559-5`) and
*"Another proof of the end curve theorem for normal surface singularities"*, *J. Math. Soc.
Japan* **62** (2010), 1–11, Theorem 1.1 (DOI: `10.2969/jmsj/06210001`); A. Némethi and T. Okuma,
*"The Seiberg-Witten invariant conjecture for splice-quotients"*, *J. London Math. Soc.* **78**
(2008), 143–154 (DOI: `10.1112/jlms/jdn020`); A. Némethi, *Normal Surface Singularities*,
Springer, Cham, 2022, Theorem 8.3.9 and Corollary 8.5.35 (DOI: `10.1007/978-3-031-06753-2`).
Justification: Proving this identity requires > 5,000 LOC of absent machinery: the Neumann–Wahl /
Okuma / Némethi splice-quotient multivariable surgery, equivariant universal abelian cover and
end-curve Koszul complete-intersection theory, Laufer–Artin cohomology vanishing with
multivariable Campillo–Delgado–Gusein-Zade Poincaré decompositions, and lattice cohomology /
Seiberg–Witten invariant theory for rational homology sphere links. -/
megatheorem surfaceResolution_spliceQuotient_poincare_eq_topological
    (R : AlgebraicGeometry.GoodSurfaceResolution ι) (hsnc : IsSimpleNormalCrossingsExceptional R)
    (hqhs : R.graph.IsRationalHomologySphere) (hend : HasOkumaEndCurves R)
    (l : ExceptionalCycle ι) :
    analyticPoincareCoeff R l = R.graph.integralPoincareCoeff l

end SplicePoincareIdentityAbelianTopologicalSeries

end Megatheorems

end
end GoodSurfaceResolution

/-! ### 4. Unmarked Base Cases (under standard Lean axioms) & Hypothesis-Sharpness
Counterexamples -/

section PureBaseCasesAndSharpness

/-- On the `A_2` resolution graph, every vertex has valency `1`. -/
theorem valency_a2ResolutionGraph (i : Fin 2) :
    AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph.valency i = 1 := by
  fin_cases i
  · change AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph.valency 0 = 1
    rw [AlgebraicGeometry.ResolutionGraph.valency_def,
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
    simp [AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph_interMatrix]
  · change AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph.valency 1 = 1
    rw [AlgebraicGeometry.ResolutionGraph.valency_def,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
    simp [AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph_interMatrix]

/-- On the `A_2` resolution graph, `topologicalPoincareCoeff l' = 1` for every `l' ∈ 𝒮'`. -/
theorem topologicalPoincareCoeff_a2ResolutionGraph_of_mem {l' : Fin 2 → ℚ}
    (hl' : l' ∈ AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph.dualLipmanCone) :
    AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph.topologicalPoincareCoeff l' = 1 := by
  rw [AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph
    |>.topologicalPoincareCoeff_of_mem_dualLipmanCone hl']
  exact Finset.prod_eq_one fun i _ ↦ by rw [valency_a2ResolutionGraph i]; norm_num

/-- The `D_4` resolution graph on `Fin 4` with central `(-2)`-curve `0` adjacent to three
`(-2)`-leaves `1, 2, 3`, all of genus `0`. -/
@[expose] def d4ResolutionGraph : AlgebraicGeometry.ResolutionGraph (Fin 4) where
  interMatrix := Matrix.of fun i j ↦
    if i = j then -2 else if i = 0 ∨ j = 0 then 1 else 0
  genus _ := 0
  interMatrix_isSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j; · subst h; simp
    · simp [h, Ne.symm h, or_comm]
  interMatrix_diag_neg i := by simp
  interMatrix_offDiag_nonneg i j hij := by
    simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> omega
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.of_apply]
      by_cases h : i = j; · subst h; simp
      · simp [h, Ne.symm h, or_comm]
    · have hform : star x ⬝ᵥ (-(Matrix.of fun i j : Fin 4 ↦
          if i = j then (-2 : ℤ) else if i = 0 ∨ j = 0 then 1 else 0).map
          (Int.cast : ℤ → ℚ)) *ᵥ x =
          (1 / 2 : ℚ) * (x 0) ^ 2 + (1 / 2) * (x 0 - 2 * x 1) ^ 2 +
            (1 / 2) * (x 0 - 2 * x 2) ^ 2 + (1 / 2) * (x 0 - 2 * x 3) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.map_apply,
          Matrix.of_apply, Fin.sum_univ_four]; norm_num; ring
      rw [hform]
      have hs0 := sq_nonneg (x 0); have hs1 := sq_nonneg (x 0 - 2 * x 1)
      have hs2 := sq_nonneg (x 0 - 2 * x 2); have hs3 := sq_nonneg (x 0 - 2 * x 3)
      refine lt_of_le_of_ne (by linarith) fun h0 ↦ hx (funext fun i ↦ ?_)
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx1 : x 1 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (x 0 - 2 * x 1) ^ 2 = 0)]
      have hx2 : x 2 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (x 0 - 2 * x 2) ^ 2 = 0)]
      have hx3 : x 3 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (x 0 - 2 * x 3) ^ 2 = 0)]
      fin_cases i <;> first | exact hx0 | exact hx1 | exact hx2 | exact hx3

/-- On `D_4`, `Z_{\min} = (2, 1, 1, 1)` has topological Poincaré coefficient `-1`. -/
theorem integralPoincareCoeff_d4_fundamental :
    d4ResolutionGraph.integralPoincareCoeff ![2, 1, 1, 1] = -1 := by
  have hval : ∀ i : Fin 4, d4ResolutionGraph.valency i = if i = 0 then 3 else 1 := by decide
  have hint : ∀ i : Fin 4,
      d4ResolutionGraph.inter ![2, 1, 1, 1] (basisCycle i) = if i = 0 then -1 else 0 := fun i ↦ by
    fin_cases i <;>
      simp [AlgebraicGeometry.ResolutionGraph.inter_basisCycle_right, d4ResolutionGraph,
        Fin.sum_univ_four]
  have hmem : (![2, 1, 1, 1] : ExceptionalCycle (Fin 4)) ∈ d4ResolutionGraph.lipmanCone := by
    intro j; rw [hint j]; split_ifs <;> omega
  rw [d4ResolutionGraph.integralPoincareCoeff_of_mem_lipmanCone hmem, Fin.prod_univ_four]
  simp [hval, hint]

/-- **Hypothesis-sharpness counterexample graph** on `Fin 6`: a triangle `0 - 1 - 2 - 0` of
`(-3)`-curves with `(-2)`-leaves `3, 4, 5` attached respectively to `0, 1, 2`, all of genus `0`.
Connected, `g_i = 0`, numerically Gorenstein (`Z_K = (2, 2, 2, 1, 1, 1)`), yet non-acyclic. -/
@[expose] def triangleWithLeavesGraph : AlgebraicGeometry.ResolutionGraph (Fin 6) where
  interMatrix := Matrix.of fun i j ↦
    if i = j then (if i.1 < 3 then -3 else -2)
    else if (i.1 < 3 ∧ j.1 < 3) ∨ (i.1 + 3 = j.1) ∨ (j.1 + 3 = i.1) then 1 else 0
  genus _ := 0
  interMatrix_isSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j; · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte]
      have hiff : ((i.1 < 3 ∧ j.1 < 3) ∨ i.1 + 3 = j.1 ∨ j.1 + 3 = i.1) ↔
          ((j.1 < 3 ∧ i.1 < 3) ∨ j.1 + 3 = i.1 ∨ i.1 + 3 = j.1) := by tauto
      simp [hiff]
  interMatrix_diag_neg i := by simp only [Matrix.of_apply, ↓reduceIte]; split_ifs <;> omega
  interMatrix_offDiag_nonneg i j hij := by
    simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> omega
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.of_apply]
      by_cases h : i = j; · subst h; simp
      · simp only [h, Ne.symm h, ↓reduceIte]
        have hiff : ((i.1 < 3 ∧ j.1 < 3) ∨ i.1 + 3 = j.1 ∨ j.1 + 3 = i.1) ↔
            ((j.1 < 3 ∧ i.1 < 3) ∨ j.1 + 3 = i.1 ∨ i.1 + 3 = j.1) := by tauto
        simp [hiff]
    · have hform : star x ⬝ᵥ (-(Matrix.of fun i j : Fin 6 ↦
          if i = j then (if i.1 < 3 then (-3 : ℤ) else -2)
          else if (i.1 < 3 ∧ j.1 < 3) ∨ (i.1 + 3 = j.1) ∨ (j.1 + 3 = i.1) then 1 else 0).map
          (Int.cast : ℤ → ℚ)) *ᵥ x =
          (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2 +
            (1 / 2 : ℚ) * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) +
            (1 / 2) * ((x 0 - 2 * x 3) ^ 2 + (x 1 - 2 * x 4) ^ 2 + (x 2 - 2 * x 5) ^ 2) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.map_apply,
          Matrix.of_apply, Fin.sum_univ_six]; norm_num; ring
      rw [hform]
      have hs01 := sq_nonneg (x 0 - x 1); have hs12 := sq_nonneg (x 1 - x 2)
      have hs20 := sq_nonneg (x 2 - x 0); have hs0 := sq_nonneg (x 0)
      have hs1 := sq_nonneg (x 1); have hs2 := sq_nonneg (x 2)
      have hs3 := sq_nonneg (x 0 - 2 * x 3); have hs4 := sq_nonneg (x 1 - 2 * x 4)
      have hs5 := sq_nonneg (x 2 - 2 * x 5)
      refine lt_of_le_of_ne (by linarith) fun h0 ↦ hx (funext fun i ↦ ?_)
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hx3 : x 3 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (x 0 - 2 * x 3) ^ 2 = 0)]
      have hx4 : x 4 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (x 1 - 2 * x 4) ^ 2 = 0)]
      have hx5 : x 5 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (x 2 - 2 * x 5) ^ 2 = 0)]
      fin_cases i <;>
        first | exact hx0 | exact hx1 | exact hx2 | exact hx3 | exact hx4 | exact hx5

theorem triangleWithLeavesGraph_isConnected : triangleWithLeavesGraph.IsConnected := by
  rw [AlgebraicGeometry.ResolutionGraph.isConnected_iff]; refine ⟨fun u v ↦ ?_⟩
  have h01 : triangleWithLeavesGraph.dualGraph.Adj 0 1 := by
    simp [AlgebraicGeometry.ResolutionGraph.dualGraph_adj, triangleWithLeavesGraph]
  have h02 : triangleWithLeavesGraph.dualGraph.Adj 0 2 := by
    simp [AlgebraicGeometry.ResolutionGraph.dualGraph_adj, triangleWithLeavesGraph]
  have h03 : triangleWithLeavesGraph.dualGraph.Adj 0 3 := by
    simp [AlgebraicGeometry.ResolutionGraph.dualGraph_adj, triangleWithLeavesGraph]
  have h14 : triangleWithLeavesGraph.dualGraph.Adj 1 4 := by
    simp [AlgebraicGeometry.ResolutionGraph.dualGraph_adj, triangleWithLeavesGraph]
  have h25 : triangleWithLeavesGraph.dualGraph.Adj 2 5 := by
    simp [AlgebraicGeometry.ResolutionGraph.dualGraph_adj, triangleWithLeavesGraph]
  have hreach0 : ∀ w : Fin 6, triangleWithLeavesGraph.dualGraph.Reachable 0 w := fun w ↦ by
    fin_cases w <;> [exact .refl _; exact h01.reachable; exact h02.reachable; exact h03.reachable;
      exact h01.reachable.trans h14.reachable; exact h02.reachable.trans h25.reachable]
  exact (hreach0 u).symm.trans (hreach0 v)

theorem canonicalCycle_triangleWithLeavesGraph :
    triangleWithLeavesGraph.canonicalCycle = ![2, 2, 2, 1, 1, 1] := by
  refine (triangleWithLeavesGraph.canonicalCycle_eq_iff _).mpr fun i ↦ ?_
  rw [triangleWithLeavesGraph.interQ_basisCycle_right]
  fin_cases i <;> simp [triangleWithLeavesGraph, Fin.sum_univ_six] <;> norm_num

theorem triangleWithLeavesGraph_isNumericallyGorenstein :
    ResolutionGraph.IsNumericallyGorenstein triangleWithLeavesGraph := by
  rw [ResolutionGraph.isNumericallyGorenstein_iff, canonicalCycle_triangleWithLeavesGraph]
  intro i; fin_cases i <;> [exact ⟨2, rfl⟩; exact ⟨2, rfl⟩; exact ⟨2, rfl⟩;
    exact ⟨1, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩]

theorem not_isAcyclic_triangleWithLeavesGraph : ¬ triangleWithLeavesGraph.dualGraph.IsAcyclic := by
  intro hacyc
  have h01 : triangleWithLeavesGraph.dualGraph.Adj 0 1 := by
    simp [AlgebraicGeometry.ResolutionGraph.dualGraph_adj, triangleWithLeavesGraph]
  have h12 : triangleWithLeavesGraph.dualGraph.Adj 1 2 := by
    simp [AlgebraicGeometry.ResolutionGraph.dualGraph_adj, triangleWithLeavesGraph]
  have h20 : triangleWithLeavesGraph.dualGraph.Adj 2 0 := by
    simp [AlgebraicGeometry.ResolutionGraph.dualGraph_adj, triangleWithLeavesGraph]
  let c : triangleWithLeavesGraph.dualGraph.Walk 0 0 :=
    SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 .nil))
  exact hacyc c ⟨⟨⟨by simp [c, SimpleGraph.Walk.edges]⟩, by simp [c]⟩,
    by simp [c, SimpleGraph.Walk.support]⟩

/-- On `\mathrm{Bl}_0(\mathbb{A}^2_\mathbb{C})`, `F = 2 E_0` has `\chi(-2 E_0) = 1 \neq 2`,
showing that embedded good resolution (smooth strict transform) is strictly necessary for
`\delta(C, o) = \chi(-F)` (cf. `y^2 - x^5 = 0` with `\delta = 2`). -/
theorem cycleEuler_neg_two_blowupOriginGraph :
    AlgebraicGeometry.ResolutionGraph.blowupOriginGraph.cycleEuler
      (-(![2] : ExceptionalCycle (Fin 1))) = 1 := by
  rw [AlgebraicGeometry.ResolutionGraph.cycleEuler_def,
    AlgebraicGeometry.ResolutionGraph.inter_def,
    AlgebraicGeometry.ResolutionGraph.canonicalInter_def]
  simp [AlgebraicGeometry.ResolutionGraph.blowupOriginGraph_interMatrix,
    AlgebraicGeometry.ResolutionGraph.blowupOriginGraph_genus]

/-- On the Brieskorn `E₈` star-shaped graph, the Dolgachev–Pinkham–Demazure Poincaré
coefficients satisfy `dpdPoincareCoeff 0 = 1`, vanish for `1 ≤ ℓ ≤ 5`, and equal `1` at `ℓ = 6`
(matching `(1 - t^30) / ((1 - t^6)(1 - t^10)(1 - t^15))`). -/
theorem dpdPoincareCoeff_brieskornE8SeifertStarGraph :
    SeifertStarGraph.dpdPoincareCoeff brieskornE8SeifertStarGraph 0 = 1 ∧
    SeifertStarGraph.dpdPoincareCoeff brieskornE8SeifertStarGraph 1 = 0 ∧
    SeifertStarGraph.dpdPoincareCoeff brieskornE8SeifertStarGraph 2 = 0 ∧
    SeifertStarGraph.dpdPoincareCoeff brieskornE8SeifertStarGraph 3 = 0 ∧
    SeifertStarGraph.dpdPoincareCoeff brieskornE8SeifertStarGraph 4 = 0 ∧
    SeifertStarGraph.dpdPoincareCoeff brieskornE8SeifertStarGraph 5 = 0 ∧
    SeifertStarGraph.dpdPoincareCoeff brieskornE8SeifertStarGraph 6 = 1 := by
  have hb₀ : brieskornE8SeifertStarGraph.b₀ = 2 := rfl
  have hα0 : brieskornE8SeifertStarGraph.α 0 = 2 := rfl
  have hα1 : brieskornE8SeifertStarGraph.α 1 = 3 := rfl
  have hα2 : brieskornE8SeifertStarGraph.α 2 = 5 := rfl
  have hω0 : brieskornE8SeifertStarGraph.ω 0 = 1 := rfl
  have hω1 : brieskornE8SeifertStarGraph.ω 1 = 2 := rfl
  have hω2 : brieskornE8SeifertStarGraph.ω 2 = 4 := rfl
  have hceil : ∀ {q : ℚ} {k : ℤ}, (k : ℚ) - 1 < q → q ≤ k → ⌈q⌉ = k := fun h1 h2 ↦
    Int.ceil_eq_iff.mpr ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [SeifertStarGraph.dpdPoincareCoeff_def, Fin.sum_univ_three, hb₀,
      hω0, hω1, hω2, hα0, hα1, hα2]
  · norm_num
  · rw [hceil (k := 1) (by norm_num) (by norm_num),
      hceil (k := 1) (by norm_num) (by norm_num),
      hceil (k := 1) (by norm_num) (by norm_num)]
    decide
  · rw [hceil (k := 1) (by norm_num) (by norm_num),
      hceil (k := 2) (by norm_num) (by norm_num),
      hceil (k := 2) (by norm_num) (by norm_num)]
    decide
  · rw [hceil (k := 2) (by norm_num) (by norm_num),
      hceil (k := 2) (by norm_num) (by norm_num),
      hceil (k := 3) (by norm_num) (by norm_num)]
    decide
  · rw [hceil (k := 2) (by norm_num) (by norm_num),
      hceil (k := 3) (by norm_num) (by norm_num),
      hceil (k := 4) (by norm_num) (by norm_num)]
    decide
  · rw [hceil (k := 3) (by norm_num) (by norm_num),
      hceil (k := 4) (by norm_num) (by norm_num),
      hceil (k := 4) (by norm_num) (by norm_num)]
    decide
  · rw [hceil (k := 3) (by norm_num) (by norm_num),
      hceil (k := 4) (by norm_num) (by norm_num),
      hceil (k := 5) (by norm_num) (by norm_num)]
    decide

example :
    (∀ l' ∈ AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph.dualLipmanCone,
      AlgebraicGeometry.ResolutionGraph.a2ResolutionGraph.topologicalPoincareCoeff l' = 1) ∧
    d4ResolutionGraph.integralPoincareCoeff ![2, 1, 1, 1] = -1 ∧
    (triangleWithLeavesGraph.IsConnected ∧
      (∀ i : Fin 6, triangleWithLeavesGraph.genus i = 0) ∧
      ResolutionGraph.IsNumericallyGorenstein triangleWithLeavesGraph ∧
      ¬ triangleWithLeavesGraph.IsRationalHomologySphere) ∧
    (AlgebraicGeometry.ResolutionGraph.blowupOriginGraph.canonicalCycle = ![-1] ∧
      AlgebraicGeometry.ResolutionGraph.blowupOriginGraph.cycleEuler
        (-(![2] : ExceptionalCycle (Fin 1))) = 1) ∧
    (SeifertStarGraph.dpdPoincareCoeff brieskornE8SeifertStarGraph 0 = 1 ∧
      SeifertStarGraph.dpdPoincareCoeff brieskornE8SeifertStarGraph 6 = 1) :=
  ⟨fun _ hl' ↦ topologicalPoincareCoeff_a2ResolutionGraph_of_mem hl',
    integralPoincareCoeff_d4_fundamental,
    ⟨triangleWithLeavesGraph_isConnected, fun _ ↦ rfl,
      triangleWithLeavesGraph_isNumericallyGorenstein,
      fun h ↦ not_isAcyclic_triangleWithLeavesGraph h.2.2⟩,
    ⟨AlgebraicGeometry.ResolutionGraph.canonicalCycle_blowupOriginGraph,
      cycleEuler_neg_two_blowupOriginGraph⟩,
    ⟨dpdPoincareCoeff_brieskornE8SeifertStarGraph.1,
      dpdPoincareCoeff_brieskornE8SeifertStarGraph.2.2.2.2.2.2⟩⟩

end PureBaseCasesAndSharpness

end PaperLib.SurfaceSingularity
