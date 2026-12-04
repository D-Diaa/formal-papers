/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.MadsenTillmannSpectrum
public import PaperLib.AlgebraicTopology.ClassifyingSpace.TangentialStructure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Madsen–Tillmann Infinite Loop Spaces and Weighted Rational $\kappa$-Class Algebras

Develops the based infinite loop space $\Omega^\infty \mathrm{MT}\Theta =
\Omega(\Omega^{\infty - 1} \mathrm{MT}\Theta)$ and its basepoint path component
$\Omega^\infty_0 \mathrm{MT}\Theta$, generalized Miller–Morita–Mumford $\kappa$-classes
with unit and Alexander–Whitney cup-product naturality, and the weighted rational polynomial
cohomology algebras modeling $H^*(\Omega^\infty_0 \mathrm{MT}\Theta; \mathbb{Q})$ for oriented
surfaces ($\Theta = \mathrm{BSO}(2)$, $d = 2$) and $6$-dimensional $3$-connected tangential
structures ($\Theta_6 = \mathrm{BO}(6)\langle 3\rangle = \mathrm{BSpin}(6)$).

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AlgebraicTopology.ClassifyingSpace.RationalSingularCohomology`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.rationalSingularCohomologyMap`: degree-$k$
  rational singular cohomology and contravariant pullback maps on `TopCat.{0}`.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyMt`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyMtBasepoint`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyZeroMt`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyZeroMtBasepoint`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyZeroMtIncl`: based loop space
  $\Omega^\infty \mathrm{MT}\Theta$, its basepoint path component
  $\Omega^\infty_0 \mathrm{MT}\Theta$, and subspace inclusion.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.millerMoritaMumfordKappa`: generalized
  Miller–Morita–Mumford pullback map $\kappa_\alpha = \alpha^*$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.KappaPolynomialRing`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaWeight`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaGen`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaHomogeneousSubmodule`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.eulerPowerShiftEquiv`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaDegZeroLinearEquiv`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaDegTwoLinearEquiv`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaExpOneSq`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaExpTwo`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaDegFourLinearEquiv`: weighted polynomial
  algebra $\mathbb{Q}[\kappa_1, \kappa_2, \dots]$ ($|\kappa_i| = 2i$), Euler-power shift
  equivalence, and low-degree coordinate isomorphisms.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.BoSixThreeIndex`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.boSixThreeWeight`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.BoSixThreeKappaRing`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.boSixThreeKappaSubmodule`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaPontryaginOneSqIndex`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaPontryaginTwoIndex`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaPontryaginOneEulerIndex`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaPontryaginOneSqGen`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaPontryaginTwoGen`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaPontryaginOneEulerGen`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.boSixThreeDegZeroLinearEquiv`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.boSixThreeDegTwoLinearEquiv`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.boSixThreeDegFourLinearEquiv`: weighted
  $\mathrm{BSpin}(6)$ polynomial algebra
  $\Lambda_{\mathbb{Q}}(H^{*>6}(\mathrm{BSpin}(6); \mathbb{Q})[-6])$ and low-degree
  coordinate isomorphisms.

## Main results

- `PaperLib.AlgebraicTopology.ClassifyingSpace.millerMoritaMumfordKappa_id`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.millerMoritaMumfordKappa_comp`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.millerMoritaMumfordKappa_add`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.millerMoritaMumfordKappa_smul`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.millerMoritaMumfordKappa_eq_of_homotopic`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.millerMoritaMumfordKappa_one`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.millerMoritaMumfordKappa_cup`: functoriality,
  $\mathbb{Q}$-linearity, homotopy invariance, unit preservation, and cup-product naturality
  for $\kappa$-classes.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaHomogeneousSubmodule_odd_eq_bot`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.finrank_kappaHomogeneousSubmodule_zero`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.finrank_kappaHomogeneousSubmodule_two`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.finrank_kappaHomogeneousSubmodule_four`:
  odd-degree vanishing and low-degree dimensions $1, 1, 2$ for $\mathbb{Q}[\kappa_1, \dots]$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.boSixThreeKappaSubmodule_odd_eq_bot`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.finrank_boSixThreeKappaSubmodule_zero`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.finrank_boSixThreeKappaSubmodule_two`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.finrank_boSixThreeKappaSubmodule_four`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.rational_cohom_mttheta_polynomial`: odd-degree
  vanishing, low-degree dimensions $1, 2, 4$ for $\mathrm{BSpin}(6)$, and combined rational
  cohomology summary.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaGen_one_sq_ne_kappaGen_two`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.kappaPontryaginOneSqGen_ne_kappaPontryaginTwoGen`:
  linear independence separation of low-degree $\kappa$-generators in $\mathrm{MTSO}(2)$ and
  $\mathrm{BSpin}(6)$.

## References

- I. Madsen and M. Weiss, *The stable moduli space of Riemann surfaces: Mumford's conjecture*,
  *Ann. of Math.* (2) **165** (2007), no. 3, 843–941.
- S. Galatius, I. Madsen, U. Tillmann, and M. Weiss,
  *The homotopy type of the cobordism category*, *Acta Math.* **202** (2009), no. 2, 195–239.
- S. Galatius and O. Randal-Williams, *Stable moduli spaces of high-dimensional manifolds*,
  *Acta Math.* **212** (2014), no. 2, 257–377.
- S. Galatius and O. Randal-Williams,
  *Homological stability for moduli spaces of high dimensional manifolds. I*,
  *Acta Math.* **220** (2018), no. 2, 197–265.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Set Topology
open scoped ContinuousMap

namespace PaperLib.AlgebraicTopology.ClassifyingSpace

/-! ### 1. Based Loop Space $\Omega^\infty \mathrm{MT}\Theta$, Basepoint Component, and
$\kappa$-Classes -/

/-- Rational singular cohomology in degree $k$ of a space `X : TopCat.{0}` as an object of
`ModuleCat.{0} ℚ`. -/
abbrev RationalSingularCohomology (X : TopCat.{0}) (k : ℕ) : ModuleCat.{0} ℚ :=
  X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k

/-- Contravariant rational singular cohomology pullback `f^* : H^k(Y; ℚ) ⟶ H^k(X; ℚ)`. -/
abbrev rationalSingularCohomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) :
    RationalSingularCohomology Y k ⟶ RationalSingularCohomology X k :=
  TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) f k

/-- Infinite loop space $\Omega^\infty \mathrm{MT}\Theta = \Omega(\Omega^{\infty - 1}
\mathrm{MT}\Theta)$ realized as the based loop space of `omegaInftyMinusOneMt d Θ` with the
compact-open topology. -/
@[expose] def omegaInftyMt.{u} (d : ℕ) (Θ : TangentialStructure.{u} d) : TopCat.{u} :=
  TopCat.of (Path (omegaInftyMinusOneMtBasepoint d Θ) (omegaInftyMinusOneMtBasepoint d Θ))

/-- Trivial constant loop basepoint of `omegaInftyMt d Θ`. -/
@[expose] def omegaInftyMtBasepoint.{u} (d : ℕ) (Θ : TangentialStructure.{u} d) :
    omegaInftyMt d Θ :=
  Path.refl (omegaInftyMinusOneMtBasepoint d Θ)

instance instNonemptyOmegaInftyMt.{u} (d : ℕ) (Θ : TangentialStructure.{u} d) :
    Nonempty (omegaInftyMt d Θ) :=
  ⟨omegaInftyMtBasepoint d Θ⟩

/-- Basepoint path component $\Omega^\infty_0 \mathrm{MT}\Theta \subseteq
\Omega^\infty \mathrm{MT}\Theta = \Omega(\Omega^{\infty - 1} \mathrm{MT}\Theta)$ in
`TopCat.{u}`. -/
@[expose] def omegaInftyZeroMt.{u} (d : ℕ) (Θ : TangentialStructure.{u} d) : TopCat.{u} :=
  TopCat.of { γ : omegaInftyMt d Θ // Joined (omegaInftyMtBasepoint d Θ) γ }

/-- Distinguished basepoint (constant loop) of `omegaInftyZeroMt d Θ`. -/
@[expose] def omegaInftyZeroMtBasepoint.{u} (d : ℕ) (Θ : TangentialStructure.{u} d) :
    omegaInftyZeroMt d Θ :=
  ⟨omegaInftyMtBasepoint d Θ, Joined.refl _⟩

instance instNonemptyOmegaInftyZeroMt.{u} (d : ℕ) (Θ : TangentialStructure.{u} d) :
    Nonempty (omegaInftyZeroMt d Θ) :=
  ⟨omegaInftyZeroMtBasepoint d Θ⟩

/-- Subspace inclusion $\Omega^\infty_0 \mathrm{MT}\Theta \hookrightarrow
\Omega^\infty \mathrm{MT}\Theta$. -/
@[expose] def omegaInftyZeroMtIncl.{u} (d : ℕ) (Θ : TangentialStructure.{u} d) :
    omegaInftyZeroMt d Θ ⟶ omegaInftyMt d Θ :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Generalized Miller–Morita–Mumford class $\kappa_u = \Phi^*(u) \in H^k(M; \mathbb{Q})$
pulled back along a moduli Pontryagin–Thom scanning map $\Phi \colon M \to
\Omega^\infty_0 \mathrm{MT}\Theta$. -/
@[expose] def millerMoritaMumfordKappa {M : TopCat.{0}} {d k : ℕ}
    {Θ : TangentialStructure.{0} d} (scan : M ⟶ omegaInftyZeroMt d Θ)
    (u : RationalSingularCohomology (omegaInftyZeroMt d Θ) k) :
    RationalSingularCohomology M k :=
  (rationalSingularCohomologyMap scan k).hom u

@[simp, grind =] theorem millerMoritaMumfordKappa_id {d k : ℕ} {Θ : TangentialStructure.{0} d}
    (u : RationalSingularCohomology (omegaInftyZeroMt d Θ) k) :
    millerMoritaMumfordKappa (𝟙 (omegaInftyZeroMt d Θ)) u = u := by
  simp [millerMoritaMumfordKappa, rationalSingularCohomologyMap]

@[simp, grind =] theorem millerMoritaMumfordKappa_comp {M₁ M₂ : TopCat.{0}} {d k : ℕ}
    {Θ : TangentialStructure.{0} d} (f : M₁ ⟶ M₂) (scan : M₂ ⟶ omegaInftyZeroMt d Θ)
    (u : RationalSingularCohomology (omegaInftyZeroMt d Θ) k) :
    millerMoritaMumfordKappa (f ≫ scan) u =
      (rationalSingularCohomologyMap f k).hom (millerMoritaMumfordKappa scan u) := by
  simp [millerMoritaMumfordKappa, rationalSingularCohomologyMap, TopCat.singularCohomologyMap_comp]

@[simp, grind =] theorem millerMoritaMumfordKappa_add {M : TopCat.{0}} {d k : ℕ}
    {Θ : TangentialStructure.{0} d} (scan : M ⟶ omegaInftyZeroMt d Θ)
    (u v : RationalSingularCohomology (omegaInftyZeroMt d Θ) k) :
    millerMoritaMumfordKappa scan (u + v) =
      millerMoritaMumfordKappa scan u + millerMoritaMumfordKappa scan v :=
  map_add (rationalSingularCohomologyMap scan k).hom u v

@[simp, grind =] theorem millerMoritaMumfordKappa_smul {M : TopCat.{0}} {d k : ℕ}
    {Θ : TangentialStructure.{0} d} (scan : M ⟶ omegaInftyZeroMt d Θ) (q : ℚ)
    (u : RationalSingularCohomology (omegaInftyZeroMt d Θ) k) :
    millerMoritaMumfordKappa scan (q • u) = q • millerMoritaMumfordKappa scan u :=
  map_smul (rationalSingularCohomologyMap scan k).hom q u

/-- Homotopy invariance of Miller–Morita–Mumford $\kappa$-classes under homotopic scanning maps. -/
theorem millerMoritaMumfordKappa_eq_of_homotopic {M : TopCat.{0}} {d k : ℕ}
    {Θ : TangentialStructure.{0} d} {scan₁ scan₂ : M ⟶ omegaInftyZeroMt d Θ}
    (h : scan₁.hom.Homotopic scan₂.hom)
    (u : RationalSingularCohomology (omegaInftyZeroMt d Θ) k) :
    millerMoritaMumfordKappa scan₁ u = millerMoritaMumfordKappa scan₂ u := by
  obtain ⟨htpy⟩ := h
  have hmap := TopCat.Homotopy.congr_singularCohomologyMap htpy
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
  exact congr($hmap u)

/-- Pullback along a scanning map preserves the degree-$0$ cup-product unit class in
$H^0(-; \mathbb{Q})$. -/
@[simp, grind =] theorem millerMoritaMumfordKappa_one {M : TopCat.{0}} {d : ℕ}
    {Θ : TangentialStructure.{0} d} (scan : M ⟶ omegaInftyZeroMt d Θ) :
    millerMoritaMumfordKappa scan
        (((omegaInftyZeroMt d Θ).singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ)).homologyπ 0
          ((omegaInftyZeroMt d Θ).constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ)))) =
      ((M.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ 0
        (M.constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ)))) :=
  TopCat.singularCohomologyMap_homologyπ_constSingularCocycle scan ℚ (𝟙 (ModuleCat.of ℚ ℚ))

/-- Multiplicativity of Miller–Morita–Mumford $\kappa$-classes with respect to the Alexander–Whitney
rational cup product `TopCat.singularCup`. -/
theorem millerMoritaMumfordKappa_cup {M : TopCat.{0}} {d p q n : ℕ} (h : p + q = n)
    {Θ : TangentialStructure.{0} d} (scan : M ⟶ omegaInftyZeroMt d Θ)
    (u : RationalSingularCohomology (omegaInftyZeroMt d Θ) p)
    (v : RationalSingularCohomology (omegaInftyZeroMt d Θ) q) :
    millerMoritaMumfordKappa scan
        ((omegaInftyZeroMt d Θ).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n h u v) =
      M.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
        p q n h (millerMoritaMumfordKappa scan u) (millerMoritaMumfordKappa scan v) :=
  (TopCat.singularCup_naturality scan ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n h u v).symm

/-! ### 2. Weighted Rational Mumford Polynomial Algebra $\mathbb{Q}[\kappa_1, \kappa_2, \dots]$ -/

/-- Weighted polynomial ring $\mathbb{Q}[\kappa_1, \kappa_2, \dots]$ modeling
$H^*(\Omega^\infty_0 \mathrm{MTSO}(2); \mathbb{Q})$. -/
abbrev KappaPolynomialRing : Type := MvPolynomial PNat ℚ

/-- Cohomological weight $\deg(\kappa_i) = 2i$ of the $i$-th Mumford generator ($i \ge 1$). -/
@[expose] def kappaWeight (i : PNat) : ℕ := 2 * (i : ℕ)

/-- $i$-th Mumford polynomial generator $\kappa_i \in \mathbb{Q}[\kappa_1, \kappa_2, \dots]$. -/
@[expose] def kappaGen (i : PNat) : KappaPolynomialRing := MvPolynomial.X i

/-- Weighted homogeneous degree-$k$ $\mathbb{Q}$-submodule of `KappaPolynomialRing`. -/
@[expose] def kappaHomogeneousSubmodule (k : ℕ) : Submodule ℚ KappaPolynomialRing :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ kappaWeight k

theorem kappaGen_mem_homogeneousSubmodule (i : PNat) :
    kappaGen i ∈ kappaHomogeneousSubmodule (2 * (i : ℕ)) :=
  MvPolynomial.isWeightedHomogeneous_X ℚ kappaWeight i

/-- Euler-power index shift bijection $\{r \in \mathbb{N} \mid 2 < 2r\} \xrightarrow{\sim}
\mathbb{N}_+$ sending $e^{i+1} \in H^{2i+2}(\mathrm{BSO}(2); \mathbb{Q})$ ($r = i + 1 \ge 2$) to
$\kappa_i$ of shifted degree $2r - 2 = 2i$. -/
@[expose] def eulerPowerShiftEquiv : { r : ℕ // 2 < 2 * r } ≃ PNat where
  toFun r := ⟨r.1 - 1, by have hr := r.2; omega⟩
  invFun i := ⟨i.1 + 1, by have hi := i.2; omega⟩
  left_inv r := Subtype.ext (by have hr := r.2; dsimp; omega)
  right_inv _ := PNat.eq rfl

@[simp, grind =] theorem eulerPowerShiftEquiv_degree (r : { r : ℕ // 2 < 2 * r }) :
    kappaWeight (eulerPowerShiftEquiv r) = 2 * r.1 - 2 := by
  have hr := r.2
  have hval : (eulerPowerShiftEquiv r : ℕ) = r.1 - 1 := rfl
  rw [kappaWeight, hval]
  omega

/-- Every monomial exponent `d : PNat →₀ ℕ` has even `kappaWeight`. -/
theorem even_weight_kappaWeight (d : PNat →₀ ℕ) : 2 ∣ Finsupp.weight kappaWeight d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.dvd_sum fun i _ ↦ ⟨d i * (i : ℕ), ?_⟩
  simp [kappaWeight]; ring

/-- Odd-degree vanishing of $\mathbb{Q}[\kappa_1, \kappa_2, \dots]$: every odd weighted homogeneous
piece vanishes identically. -/
theorem kappaHomogeneousSubmodule_odd_eq_bot (m : ℕ) :
    kappaHomogeneousSubmodule (2 * m + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  ext d
  simp only [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hw : Finsupp.weight kappaWeight d = 2 * m + 1 := hp hne
  obtain ⟨q, hq⟩ := even_weight_kappaWeight d
  omega

private lemma le_weight_kappaWeight_of_ne_zero {d : PNat →₀ ℕ} {i : PNat} (hi : d i ≠ 0) :
    d i * (2 * (i : ℕ)) ≤ Finsupp.weight kappaWeight d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
  exact Finset.single_le_sum (f := fun j ↦ d j • kappaWeight j)
    (fun _ _ ↦ Nat.zero_le _) hmem

/-- Linear isomorphism $\mathbb{Q}[\kappa_1, \kappa_2, \dots]_0 \simeq_{\mathbb{Q}} \mathbb{Q}$. -/
def kappaDegZeroLinearEquiv : ↥(kappaHomogeneousSubmodule 0) ≃ₗ[ℚ] ℚ where
  toFun p := p.1.coeff 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun q := ⟨MvPolynomial.C q, MvPolynomial.isWeightedHomogeneous_C kappaWeight q⟩
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun d ↦ by
    by_cases hd : d = 0
    · subst hd; simp
    · rw [MvPolynomial.coeff_C_of_ne_zero hd]
      by_contra hne
      have hw : Finsupp.weight kappaWeight d = 0 := p.2 (Ne.symm hne)
      have hex : ∃ i : PNat, d i ≠ 0 := by
        by_contra hall
        exact hd (Finsupp.ext fun i ↦ Classical.not_not.mp fun hni ↦ hall ⟨i, hni⟩)
      obtain ⟨i, hi⟩ := hex
      have hle := le_weight_kappaWeight_of_ne_zero hi
      have hipos : 1 ≤ (i : ℕ) := i.2
      have hdipos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hi
      have h2i : 2 ≤ 2 * (i : ℕ) := by omega
      have hge2 : 1 * 2 ≤ d i * (2 * (i : ℕ)) := Nat.mul_le_mul hdipos h2i
      omega
  right_inv q := by simp

theorem kappaDegZeroLinearEquiv_apply (p : ↥(kappaHomogeneousSubmodule 0)) :
    kappaDegZeroLinearEquiv p = p.1.coeff 0 := by
  rfl

theorem finrank_kappaHomogeneousSubmodule_zero :
    Module.finrank ℚ ↥(kappaHomogeneousSubmodule 0) = 1 :=
  kappaDegZeroLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℚ)

/-- Linear isomorphism $\mathbb{Q}[\kappa_1, \kappa_2, \dots]_2 \simeq_{\mathbb{Q}} \mathbb{Q}$
evaluating the coefficient of $\kappa_1$. -/
def kappaDegTwoLinearEquiv : ↥(kappaHomogeneousSubmodule 2) ≃ₗ[ℚ] ℚ where
  toFun p := p.1.coeff (Finsupp.single 1 1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun q := ⟨q • kappaGen 1,
    Submodule.smul_mem _ q (kappaGen_mem_homogeneousSubmodule 1)⟩
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun d ↦ by
    by_cases hd : d = Finsupp.single 1 1
    · subst hd; simp [kappaGen, MvPolynomial.coeff_X]
    · have h0 : (p.1.coeff (Finsupp.single 1 1) • kappaGen 1).coeff d = 0 := by
        simp [kappaGen, MvPolynomial.coeff_X, Ne.symm hd]
      rw [h0]
      by_contra hne
      have hw : Finsupp.weight kappaWeight d = 2 := p.2 (Ne.symm hne)
      have hd_eq : d = Finsupp.single 1 1 := by
        have hi_eq : ∀ i : PNat, d i ≠ 0 → i = 1 ∧ d i = 1 := fun i hi ↦ by
          have hle := le_weight_kappaWeight_of_ne_zero hi
          have hipos : 1 ≤ (i : ℕ) := i.2
          have hdipos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hi
          have hi_le : 2 * (i : ℕ) ≤ 2 :=
            le_trans (Nat.le_mul_of_pos_left _ hdipos) (hle.trans hw.le)
          have hd_le : d i * 2 ≤ 2 :=
            le_trans (Nat.mul_le_mul_left (d i) (by omega : 2 ≤ 2 * (i : ℕ))) (hle.trans hw.le)
          have hi1 : (i : ℕ) = 1 := by omega
          exact ⟨PNat.eq hi1, by omega⟩
        have hd1_ne : d 1 ≠ 0 := by
          intro h10
          have hall : ∀ i : PNat, d i = 0 := fun i ↦ by
            by_contra hdi
            obtain ⟨rfl, _⟩ := hi_eq i hdi
            exact hdi h10
          have hd0 : d = 0 := Finsupp.ext hall
          rw [hd0, map_zero] at hw
          omega
        ext j
        by_cases hj : j = 1
        · subst hj; simp [(hi_eq 1 hd1_ne).2]
        · have hj' : (1 : PNat) ≠ j := Ne.symm hj
          simp only [Finsupp.single_apply, hj', ↓reduceIte]
          by_contra hdj
          exact hj (hi_eq j hdj).1
      exact hd hd_eq
  right_inv q := by simp [kappaGen, MvPolynomial.coeff_X]

theorem kappaDegTwoLinearEquiv_apply (p : ↥(kappaHomogeneousSubmodule 2)) :
    kappaDegTwoLinearEquiv p = p.1.coeff (Finsupp.single 1 1) := by
  rfl

theorem finrank_kappaHomogeneousSubmodule_two :
    Module.finrank ℚ ↥(kappaHomogeneousSubmodule 2) = 1 :=
  kappaDegTwoLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℚ)

/-- Monomial exponent `2 · [1]` of $\kappa_1^2$ in `KappaPolynomialRing`. -/
@[expose] def kappaExpOneSq : PNat →₀ ℕ := Finsupp.single 1 2
/-- Monomial exponent `1 · [2]` of $\kappa_2$ in `KappaPolynomialRing`. -/
@[expose] def kappaExpTwo : PNat →₀ ℕ := Finsupp.single 2 1

private lemma kappaExpOneSq_ne_two : kappaExpOneSq ≠ kappaExpTwo := by
  intro h
  have h1 := congr($h 1)
  simp [kappaExpOneSq, kappaExpTwo] at h1

private lemma weight_eq_four_iff (d : PNat →₀ ℕ) :
    Finsupp.weight kappaWeight d = 4 ↔ d = kappaExpOneSq ∨ d = kappaExpTwo := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hhigh : ∀ i : PNat, 3 ≤ (i : ℕ) → d i = 0 := fun i hi3 ↦ by
      by_contra hdi
      have hle := le_weight_kappaWeight_of_ne_zero hdi
      have hdipos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hdi
      have h6i : 6 ≤ 2 * (i : ℕ) := by omega
      have hge6 : 1 * 6 ≤ d i * (2 * (i : ℕ)) := Nat.mul_le_mul hdipos h6i
      omega
    have hsupp : d.support ⊆ ({1, 2} : Finset PNat) := fun i hi ↦ by
      have hdi := Finsupp.mem_support_iff.mp hi
      have hlt : (i : ℕ) < 3 := by by_contra hge; exact hdi (hhigh i (not_lt.mp hge))
      have hipos : 1 ≤ (i : ℕ) := i.2
      have h12 : (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
      rcases h12 with h1 | h2
      · have hi1 : i = 1 := PNat.eq h1; subst hi1; simp
      · have hi2 : i = 2 := PNat.eq h2; subst hi2; simp
    have hsum : Finsupp.weight kappaWeight d = d 1 * 2 + d 2 * 4 := by
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_subset hsupp]
      · have hne12 : (1 : PNat) ≠ (2 : PNat) := by decide
        rw [Finset.sum_pair hne12]
        simp [kappaWeight]
      · intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    rw [hsum] at hw
    have hcases : (d 1 = 2 ∧ d 2 = 0) ∨ (d 1 = 0 ∧ d 2 = 1) := by omega
    have htri : ∀ i : PNat, i = 1 ∨ i = 2 ∨ 3 ≤ (i : ℕ) := fun i ↦ by
      have hipos : 1 ≤ (i : ℕ) := i.2
      by_cases ha : (i : ℕ) = 1
      · exact Or.inl (PNat.eq ha)
      · by_cases hb : (i : ℕ) = 2
        · exact Or.inr (Or.inl (PNat.eq hb))
        · exact Or.inr (Or.inr (by omega))
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; ext i
      rcases htri i with rfl | rfl | hi3
      · simp [kappaExpOneSq, h1]
      · simp [kappaExpOneSq, h2]
      · have hne : (1 : PNat) ≠ i := fun h ↦ by subst h; norm_num at hi3
        simp [kappaExpOneSq, hhigh i hi3, hne]
    · right; ext i
      rcases htri i with rfl | rfl | hi3
      · simp [kappaExpTwo, h1]
      · simp [kappaExpTwo, h2]
      · have hne : (2 : PNat) ≠ i := fun h ↦ by subst h; norm_num at hi3
        simp [kappaExpTwo, hhigh i hi3, hne]
  · rintro (rfl | rfl)
    · simp [kappaExpOneSq, Finsupp.weight_single, kappaWeight]
    · simp [kappaExpTwo, Finsupp.weight_single, kappaWeight]

theorem kappaGen_one_sq_mem_four : kappaGen 1 ^ 2 ∈ kappaHomogeneousSubmodule 4 := by
  rw [kappaGen, MvPolynomial.X_pow_eq_monomial]
  exact MvPolynomial.isWeightedHomogeneous_monomial kappaWeight _ 1
    (by simp [Finsupp.weight_single, kappaWeight])

private lemma coeff_kappaGen_one_sq (d : PNat →₀ ℕ) :
    (kappaGen 1 ^ 2).coeff d = if kappaExpOneSq = d then 1 else 0 := by
  rw [kappaGen, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; rfl

private lemma coeff_kappaGen_two (d : PNat →₀ ℕ) :
    (kappaGen 2).coeff d = if kappaExpTwo = d then 1 else 0 := by
  rw [kappaGen, MvPolynomial.coeff_X]; rfl

private lemma coeff_kappaDegFour_linComb (a b : ℚ) (d : PNat →₀ ℕ) :
    (a • kappaGen 1 ^ 2 + b • kappaGen 2).coeff d =
      (if kappaExpOneSq = d then a else 0) + (if kappaExpTwo = d then b else 0) := by
  change (a • kappaGen 1 ^ 2).coeff d + (b • kappaGen 2).coeff d = _
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, coeff_kappaGen_one_sq, coeff_kappaGen_two]
  split_ifs <;> simp

/-- Linear isomorphism $\mathbb{Q}[\kappa_1, \kappa_2, \dots]_4 \simeq_{\mathbb{Q}}
(\mathrm{Fin}\;2 \to \mathbb{Q})$ extracting coefficients in the basis $\{\kappa_1^2, \kappa_2\}$.
-/
def kappaDegFourLinearEquiv :
    ↥(kappaHomogeneousSubmodule 4) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun p j := if j = 0 then p.1.coeff kappaExpOneSq else p.1.coeff kappaExpTwo
  map_add' _ _ := funext fun j ↦ by fin_cases j <;> simp
  map_smul' _ _ := funext fun j ↦ by fin_cases j <;> simp
  invFun v :=
    ⟨v 0 • kappaGen 1 ^ 2 + v 1 • kappaGen 2,
      Submodule.add_mem _ (Submodule.smul_mem _ (v 0) kappaGen_one_sq_mem_four)
        (Submodule.smul_mem _ (v 1) (kappaGen_mem_homogeneousSubmodule 2))⟩
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun d ↦ by
    change (p.1.coeff kappaExpOneSq • kappaGen 1 ^ 2 +
        p.1.coeff kappaExpTwo • kappaGen 2).coeff d = p.1.coeff d
    rw [coeff_kappaDegFour_linComb]
    by_cases hd1 : d = kappaExpOneSq
    · subst hd1
      have hne : kappaExpTwo ≠ kappaExpOneSq := kappaExpOneSq_ne_two.symm
      simp [hne]
    · by_cases hd2 : d = kappaExpTwo
      · subst hd2
        have hne : kappaExpOneSq ≠ kappaExpTwo := kappaExpOneSq_ne_two
        simp [hne]
      · have hne1 : kappaExpOneSq ≠ d := Ne.symm hd1
        have hne2 : kappaExpTwo ≠ d := Ne.symm hd2
        simp only [hne1, hne2, ↓reduceIte, add_zero]
        by_contra hne
        rcases (weight_eq_four_iff d).mp (p.2 (Ne.symm hne)) with h | h
        · exact hd1 h
        · exact hd2 h
  right_inv v := funext fun j ↦ by
    have hne12 : kappaExpOneSq ≠ kappaExpTwo := kappaExpOneSq_ne_two
    have hne21 : kappaExpTwo ≠ kappaExpOneSq := kappaExpOneSq_ne_two.symm
    fin_cases j
    · change (v 0 • kappaGen 1 ^ 2 + v 1 • kappaGen 2).coeff kappaExpOneSq = v 0
      rw [coeff_kappaDegFour_linComb]; simp [hne21]
    · change (v 0 • kappaGen 1 ^ 2 + v 1 • kappaGen 2).coeff kappaExpTwo = v 1
      rw [coeff_kappaDegFour_linComb]; simp [hne12]

theorem kappaDegFourLinearEquiv_apply (p : ↥(kappaHomogeneousSubmodule 4)) (j : Fin 2) :
    kappaDegFourLinearEquiv p j =
      if j = 0 then p.1.coeff kappaExpOneSq else p.1.coeff kappaExpTwo := by
  rfl

theorem finrank_kappaHomogeneousSubmodule_four :
    Module.finrank ℚ ↥(kappaHomogeneousSubmodule 4) = 2 :=
  kappaDegFourLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun (R := ℚ) (n := 2))

/-! ### 3. Weighted Rational $\mathrm{BO}(6)\langle 3\rangle = \mathrm{BSpin}(6)$
$\kappa$-Class Algebra -/

/-- Positive-shifted characteristic monomial index $(a, b, c)$ representing
$p_1^a p_2^b e_6^c \in H^{4a + 8b + 6c}(\mathrm{BSpin}(6); \mathbb{Q})$ with
$4a + 8b + 6c > 6$, where $\mathrm{BO}(6)\langle 3\rangle = \mathrm{BSpin}(6)$ has
$H^*(\mathrm{BSpin}(6); \mathbb{Q}) = \mathbb{Q}[p_1, p_2, e_6]$ ($|p_1| = 4$, $|p_2| = 8$,
$|e_6| = 6$). -/
@[ext]
structure BoSixThreeIndex : Type where
  /-- Exponent $a \in \mathbb{N}$ of the first Pontryagin class $p_1 \in H^4$. -/
  p1Exp : ℕ
  /-- Exponent $b \in \mathbb{N}$ of the second Pontryagin class $p_2 \in H^8$. -/
  p2Exp : ℕ
  /-- Exponent $c \in \mathbb{N}$ of the Euler class $e_6 \in H^6$. -/
  e6Exp : ℕ
  /-- Condition that the characteristic degree $4a + 8b + 6c$ strictly exceeds $6$. -/
  deg_gt_six : 6 < 4 * p1Exp + 8 * p2Exp + 6 * e6Exp

instance instDecidableEqBoSixThreeIndex : DecidableEq BoSixThreeIndex := fun a b ↦
  decidable_of_iff (a.p1Exp = b.p1Exp ∧ a.p2Exp = b.p2Exp ∧ a.e6Exp = b.e6Exp)
    BoSixThreeIndex.ext_iff.symm

/-- Shifted cohomological weight $4a + 8b + 6c - 6 > 0$ of a $\mathrm{BO}(6)\langle 3\rangle =
\mathrm{BSpin}(6)$ $\kappa$-generator. -/
@[expose] def boSixThreeWeight (idx : BoSixThreeIndex) : ℕ :=
  4 * idx.p1Exp + 8 * idx.p2Exp + 6 * idx.e6Exp - 6

/-- Every $\mathrm{BSpin}(6)$ $\kappa$-generator has even shifted weight. -/
theorem even_boSixThreeWeight (idx : BoSixThreeIndex) : 2 ∣ boSixThreeWeight idx := by
  have hgt := idx.deg_gt_six
  refine ⟨2 * idx.p1Exp + 4 * idx.p2Exp + 3 * idx.e6Exp - 3, ?_⟩
  dsimp [boSixThreeWeight]
  omega

/-- Every $\mathrm{BSpin}(6)$ $\kappa$-generator has shifted weight at least $2$. -/
theorem two_le_boSixThreeWeight (idx : BoSixThreeIndex) : 2 ≤ boSixThreeWeight idx := by
  have hgt := idx.deg_gt_six
  dsimp [boSixThreeWeight]
  omega

/-- Weighted polynomial ring modeling $H^*(\Omega^\infty_0 \mathrm{MT}\Theta_6; \mathbb{Q})$ for
$\Theta_6 = \mathrm{BO}(6)\langle 3\rangle = \mathrm{BSpin}(6)$ ($n = 3$, where
$H^*(\mathrm{BSpin}(6); \mathbb{Q}) = \mathbb{Q}[p_1, p_2, e_6]$). -/
abbrev BoSixThreeKappaRing : Type := MvPolynomial BoSixThreeIndex ℚ

/-- Weighted homogeneous degree-$k$ $\mathbb{Q}$-submodule of `BoSixThreeKappaRing`. -/
@[expose] def boSixThreeKappaSubmodule (k : ℕ) : Submodule ℚ BoSixThreeKappaRing :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ boSixThreeWeight k

/-- Every monomial exponent `d : BoSixThreeIndex →₀ ℕ` has even `boSixThreeWeight`. -/
theorem even_weight_boSixThreeWeight (d : BoSixThreeIndex →₀ ℕ) :
    2 ∣ Finsupp.weight boSixThreeWeight d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.dvd_sum fun idx _ ↦ ?_
  obtain ⟨q, hq⟩ := even_boSixThreeWeight idx
  exact ⟨d idx * q, by simp [hq]; ring⟩

/-- Odd-degree vanishing of `BoSixThreeKappaRing`: every odd weighted homogeneous piece vanishes
identically. -/
theorem boSixThreeKappaSubmodule_odd_eq_bot (m : ℕ) :
    boSixThreeKappaSubmodule (2 * m + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  ext d
  simp only [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hw : Finsupp.weight boSixThreeWeight d = 2 * m + 1 := hp hne
  obtain ⟨q, hq⟩ := even_weight_boSixThreeWeight d
  omega

/-- Distinguished degree-$2$ generator index $(2, 0, 0)$ corresponding to $p_1^2 \in H^8$
($8 - 6 = 2$). -/
@[expose] def kappaPontryaginOneSqIndex : BoSixThreeIndex := ⟨2, 0, 0, by decide⟩

/-- Distinguished degree-$2$ generator index $(0, 1, 0)$ corresponding to $p_2 \in H^8$
($8 - 6 = 2$). -/
@[expose] def kappaPontryaginTwoIndex : BoSixThreeIndex := ⟨0, 1, 0, by decide⟩

/-- Distinguished degree-$4$ generator index $(1, 0, 1)$ corresponding to $p_1 e_6 \in H^{10}$
($10 - 6 = 4$). -/
@[expose] def kappaPontryaginOneEulerIndex : BoSixThreeIndex := ⟨1, 0, 1, by decide⟩

/-- Distinguished degree-$2$ class $\kappa_{p_1^2} \in \mathrm{BoSixThreeKappaRing}$. -/
@[expose] def kappaPontryaginOneSqGen : BoSixThreeKappaRing :=
  MvPolynomial.X kappaPontryaginOneSqIndex

/-- Distinguished degree-$2$ class $\kappa_{p_2} \in \mathrm{BoSixThreeKappaRing}$. -/
@[expose] def kappaPontryaginTwoGen : BoSixThreeKappaRing :=
  MvPolynomial.X kappaPontryaginTwoIndex

/-- Distinguished degree-$4$ class $\kappa_{p_1 e_6} \in \mathrm{BoSixThreeKappaRing}$. -/
@[expose] def kappaPontryaginOneEulerGen : BoSixThreeKappaRing :=
  MvPolynomial.X kappaPontryaginOneEulerIndex

theorem kappaPontryaginOneSqGen_mem_two :
    kappaPontryaginOneSqGen ∈ boSixThreeKappaSubmodule 2 :=
  MvPolynomial.isWeightedHomogeneous_X ℚ boSixThreeWeight kappaPontryaginOneSqIndex

theorem kappaPontryaginTwoGen_mem_two :
    kappaPontryaginTwoGen ∈ boSixThreeKappaSubmodule 2 :=
  MvPolynomial.isWeightedHomogeneous_X ℚ boSixThreeWeight kappaPontryaginTwoIndex

theorem kappaPontryaginOneEulerGen_mem_four :
    kappaPontryaginOneEulerGen ∈ boSixThreeKappaSubmodule 4 :=
  MvPolynomial.isWeightedHomogeneous_X ℚ boSixThreeWeight kappaPontryaginOneEulerIndex

private lemma le_weight_boSixThree_of_ne_zero {d : BoSixThreeIndex →₀ ℕ}
    {idx : BoSixThreeIndex} (h : d idx ≠ 0) :
    d idx * boSixThreeWeight idx ≤ Finsupp.weight boSixThreeWeight d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.single_le_sum (f := fun j ↦ d j • boSixThreeWeight j)
    (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h)

private lemma boSixThreeWeight_eq_two_iff (idx : BoSixThreeIndex) :
    boSixThreeWeight idx = 2 ↔
      idx = kappaPontryaginOneSqIndex ∨ idx = kappaPontryaginTwoIndex := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hgt := idx.deg_gt_six
    dsimp [boSixThreeWeight] at hw
    have hcases : (idx.p1Exp = 2 ∧ idx.p2Exp = 0 ∧ idx.e6Exp = 0) ∨
        (idx.p1Exp = 0 ∧ idx.p2Exp = 1 ∧ idx.e6Exp = 0) := by omega
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact Or.inl (BoSixThreeIndex.ext ha hb hc)
    · exact Or.inr (BoSixThreeIndex.ext ha hb hc)
  · rintro (rfl | rfl) <;> rfl

private lemma boSixThreeWeight_eq_four_iff (idx : BoSixThreeIndex) :
    boSixThreeWeight idx = 4 ↔ idx = kappaPontryaginOneEulerIndex := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hgt := idx.deg_gt_six
    dsimp [boSixThreeWeight] at hw
    have habc : idx.p1Exp = 1 ∧ idx.p2Exp = 0 ∧ idx.e6Exp = 1 := by omega
    exact BoSixThreeIndex.ext habc.1 habc.2.1 habc.2.2
  · rintro rfl; rfl

private lemma idx_p1sq_ne_p2 : kappaPontryaginOneSqIndex ≠ kappaPontryaginTwoIndex := by
  intro h
  have h1 := congrArg BoSixThreeIndex.p1Exp h
  norm_num [kappaPontryaginOneSqIndex, kappaPontryaginTwoIndex] at h1

private lemma idx_p1sq_ne_p1e6 : kappaPontryaginOneSqIndex ≠ kappaPontryaginOneEulerIndex := by
  intro h
  have h1 := congrArg BoSixThreeIndex.p1Exp h
  norm_num [kappaPontryaginOneSqIndex, kappaPontryaginOneEulerIndex] at h1

private lemma idx_p2_ne_p1e6 : kappaPontryaginTwoIndex ≠ kappaPontryaginOneEulerIndex := by
  intro h
  have h1 := congrArg BoSixThreeIndex.p1Exp h
  norm_num [kappaPontryaginTwoIndex, kappaPontryaginOneEulerIndex] at h1

/-- Linear isomorphism $(\mathrm{BoSixThreeKappaRing})_0 \simeq_{\mathbb{Q}} \mathbb{Q}$. -/
def boSixThreeDegZeroLinearEquiv : ↥(boSixThreeKappaSubmodule 0) ≃ₗ[ℚ] ℚ where
  toFun p := p.1.coeff 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun q := ⟨MvPolynomial.C q, MvPolynomial.isWeightedHomogeneous_C boSixThreeWeight q⟩
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun d ↦ by
    by_cases hd : d = 0
    · subst hd; simp
    · rw [MvPolynomial.coeff_C_of_ne_zero hd]
      by_contra hne
      have hw : Finsupp.weight boSixThreeWeight d = 0 := p.2 (Ne.symm hne)
      have hex : ∃ idx : BoSixThreeIndex, d idx ≠ 0 := by
        by_contra hall
        exact hd (Finsupp.ext fun i ↦ Classical.not_not.mp fun hni ↦ hall ⟨i, hni⟩)
      obtain ⟨idx, hdi⟩ := hex
      have hle := le_weight_boSixThree_of_ne_zero hdi
      have hw2 := two_le_boSixThreeWeight idx
      have hdipos : 1 ≤ d idx := Nat.one_le_iff_ne_zero.mpr hdi
      have hge2 : 1 * 2 ≤ d idx * boSixThreeWeight idx := Nat.mul_le_mul hdipos hw2
      omega
  right_inv q := by simp

theorem boSixThreeDegZeroLinearEquiv_apply (p : ↥(boSixThreeKappaSubmodule 0)) :
    boSixThreeDegZeroLinearEquiv p = p.1.coeff 0 := by
  rfl

theorem finrank_boSixThreeKappaSubmodule_zero :
    Module.finrank ℚ ↥(boSixThreeKappaSubmodule 0) = 1 :=
  boSixThreeDegZeroLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self ℚ)

private def boSixThreeExpP1Sq : BoSixThreeIndex →₀ ℕ :=
  Finsupp.single kappaPontryaginOneSqIndex 1

private def boSixThreeExpP2 : BoSixThreeIndex →₀ ℕ :=
  Finsupp.single kappaPontryaginTwoIndex 1

private lemma boSixThreeExpP1Sq_ne_P2 : boSixThreeExpP1Sq ≠ boSixThreeExpP2 := by
  intro h
  have h1 := congr($h kappaPontryaginOneSqIndex)
  simp [boSixThreeExpP1Sq, boSixThreeExpP2, idx_p1sq_ne_p2.symm] at h1

private lemma boSixThree_weight_eq_two_iff (d : BoSixThreeIndex →₀ ℕ) :
    Finsupp.weight boSixThreeWeight d = 2 ↔ d = boSixThreeExpP1Sq ∨ d = boSixThreeExpP2 := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hsupp : d.support ⊆ ({kappaPontryaginOneSqIndex, kappaPontryaginTwoIndex} :
        Finset BoSixThreeIndex) := fun idx hmem ↦ by
      have hdi := Finsupp.mem_support_iff.mp hmem
      have hle := le_weight_boSixThree_of_ne_zero hdi
      have hdipos : 1 ≤ d idx := Nat.one_le_iff_ne_zero.mpr hdi
      have hw_le : boSixThreeWeight idx ≤ 2 :=
        le_trans (Nat.le_mul_of_pos_left _ hdipos) (hle.trans hw.le)
      have hw_ge := two_le_boSixThreeWeight idx
      have hw2 : boSixThreeWeight idx = 2 := by omega
      rcases (boSixThreeWeight_eq_two_iff idx).mp hw2 with rfl | rfl <;> simp
    have hsum : Finsupp.weight boSixThreeWeight d =
        d kappaPontryaginOneSqIndex * 2 + d kappaPontryaginTwoIndex * 2 := by
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_subset hsupp]
      · rw [Finset.sum_pair idx_p1sq_ne_p2]
        rfl
      · intro idx _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
    rw [hsum] at hw
    have hcases : (d kappaPontryaginOneSqIndex = 1 ∧ d kappaPontryaginTwoIndex = 0) ∨
        (d kappaPontryaginOneSqIndex = 0 ∧ d kappaPontryaginTwoIndex = 1) := by omega
    have hzero : ∀ idx : BoSixThreeIndex,
        idx ≠ kappaPontryaginOneSqIndex → idx ≠ kappaPontryaginTwoIndex → d idx = 0 := by
      intro idx h1 h2
      by_contra hdi
      have hmem := hsupp (Finsupp.mem_support_iff.mpr hdi)
      simp [h1, h2] at hmem
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; ext idx
      by_cases ha : idx = kappaPontryaginOneSqIndex
      · subst ha; simp [boSixThreeExpP1Sq, h1]
      · by_cases hb : idx = kappaPontryaginTwoIndex
        · subst hb; simp [boSixThreeExpP1Sq, h2, idx_p1sq_ne_p2]
        · simp [boSixThreeExpP1Sq, hzero idx ha hb, Ne.symm ha]
    · right; ext idx
      by_cases ha : idx = kappaPontryaginOneSqIndex
      · subst ha; simp [boSixThreeExpP2, h1, idx_p1sq_ne_p2.symm]
      · by_cases hb : idx = kappaPontryaginTwoIndex
        · subst hb; simp [boSixThreeExpP2, h2]
        · simp [boSixThreeExpP2, hzero idx ha hb, Ne.symm hb]
  · rintro (rfl | rfl)
    · simp [boSixThreeExpP1Sq, Finsupp.weight_single, boSixThreeWeight, kappaPontryaginOneSqIndex]
    · simp [boSixThreeExpP2, Finsupp.weight_single, boSixThreeWeight, kappaPontryaginTwoIndex]

private lemma coeff_boSixThreeDegTwo_linComb (a b : ℚ) (d : BoSixThreeIndex →₀ ℕ) :
    (a • kappaPontryaginOneSqGen + b • kappaPontryaginTwoGen).coeff d =
      (if boSixThreeExpP1Sq = d then a else 0) + (if boSixThreeExpP2 = d then b else 0) := by
  change (a • kappaPontryaginOneSqGen).coeff d + (b • kappaPontryaginTwoGen).coeff d = _
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
    kappaPontryaginOneSqGen, kappaPontryaginTwoGen, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  change (a * if boSixThreeExpP1Sq = d then 1 else 0) +
    (b * if boSixThreeExpP2 = d then 1 else 0) = _
  split_ifs <;> simp

/-- Linear isomorphism $(\mathrm{BoSixThreeKappaRing})_2 \simeq_{\mathbb{Q}} (\mathrm{Fin}\;2 \to
\mathbb{Q})$ extracting coefficients in the basis $\{\kappa_{p_1^2}, \kappa_{p_2}\}$. -/
def boSixThreeDegTwoLinearEquiv : ↥(boSixThreeKappaSubmodule 2) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun p j := if j = 0 then p.1.coeff boSixThreeExpP1Sq else p.1.coeff boSixThreeExpP2
  map_add' _ _ := funext fun j ↦ by fin_cases j <;> simp
  map_smul' _ _ := funext fun j ↦ by fin_cases j <;> simp
  invFun v :=
    ⟨v 0 • kappaPontryaginOneSqGen + v 1 • kappaPontryaginTwoGen,
      Submodule.add_mem _ (Submodule.smul_mem _ (v 0) kappaPontryaginOneSqGen_mem_two)
        (Submodule.smul_mem _ (v 1) kappaPontryaginTwoGen_mem_two)⟩
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun d ↦ by
    change (p.1.coeff boSixThreeExpP1Sq • kappaPontryaginOneSqGen +
        p.1.coeff boSixThreeExpP2 • kappaPontryaginTwoGen).coeff d = p.1.coeff d
    rw [coeff_boSixThreeDegTwo_linComb]
    by_cases hd1 : d = boSixThreeExpP1Sq
    · subst hd1; simp [boSixThreeExpP1Sq_ne_P2.symm]
    · by_cases hd2 : d = boSixThreeExpP2
      · subst hd2; simp [boSixThreeExpP1Sq_ne_P2]
      · simp only [Ne.symm hd1, Ne.symm hd2, ↓reduceIte, add_zero]
        by_contra hne
        rcases (boSixThree_weight_eq_two_iff d).mp (p.2 (Ne.symm hne)) with h | h
        · exact hd1 h
        · exact hd2 h
  right_inv v := funext fun j ↦ by
    fin_cases j
    · change (v 0 • kappaPontryaginOneSqGen + v 1 • kappaPontryaginTwoGen).coeff
          boSixThreeExpP1Sq = v 0
      rw [coeff_boSixThreeDegTwo_linComb]; simp [boSixThreeExpP1Sq_ne_P2.symm]
    · change (v 0 • kappaPontryaginOneSqGen + v 1 • kappaPontryaginTwoGen).coeff
          boSixThreeExpP2 = v 1
      rw [coeff_boSixThreeDegTwo_linComb]; simp [boSixThreeExpP1Sq_ne_P2]

theorem boSixThreeDegTwoLinearEquiv_apply (p : ↥(boSixThreeKappaSubmodule 2)) (j : Fin 2) :
    boSixThreeDegTwoLinearEquiv p j =
      if j = 0 then p.1.coeff (Finsupp.single kappaPontryaginOneSqIndex 1)
      else p.1.coeff (Finsupp.single kappaPontryaginTwoIndex 1) := by
  rfl

theorem finrank_boSixThreeKappaSubmodule_two :
    Module.finrank ℚ ↥(boSixThreeKappaSubmodule 2) = 2 :=
  boSixThreeDegTwoLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun (R := ℚ) (n := 2))

private def boSixThreeExp4 (j : Fin 4) : BoSixThreeIndex →₀ ℕ :=
  match j with
  | 0 => Finsupp.single kappaPontryaginOneEulerIndex 1
  | 1 => Finsupp.single kappaPontryaginOneSqIndex 2
  | 2 => Finsupp.single kappaPontryaginOneSqIndex 1 + Finsupp.single kappaPontryaginTwoIndex 1
  | 3 => Finsupp.single kappaPontryaginTwoIndex 2

private lemma boSixThreeExp4_injective : Function.Injective boSixThreeExp4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso
  all_goals
    have hA := congr($hij kappaPontryaginOneSqIndex)
    have hB := congr($hij kappaPontryaginTwoIndex)
    simp [boSixThreeExp4, idx_p1sq_ne_p2, idx_p1sq_ne_p1e6, idx_p2_ne_p1e6] at hA hB

private lemma boSixThreeExp4_weight (j : Fin 4) :
    Finsupp.weight boSixThreeWeight (boSixThreeExp4 j) = 4 := by
  fin_cases j <;>
    simp [boSixThreeExp4, Finsupp.weight_single, boSixThreeWeight,
      kappaPontryaginOneSqIndex, kappaPontryaginTwoIndex, kappaPontryaginOneEulerIndex]

private lemma boSixThree_weight_eq_four_iff (d : BoSixThreeIndex →₀ ℕ) :
    Finsupp.weight boSixThreeWeight d = 4 ↔ ∃ j : Fin 4, d = boSixThreeExp4 j := by
  refine ⟨fun hw ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ boSixThreeExp4_weight j⟩
  have hsupp : d.support ⊆ ({kappaPontryaginOneSqIndex, kappaPontryaginTwoIndex,
      kappaPontryaginOneEulerIndex} : Finset BoSixThreeIndex) := fun idx hmem ↦ by
    have hdi := Finsupp.mem_support_iff.mp hmem
    have hle := le_weight_boSixThree_of_ne_zero hdi
    have hdipos : 1 ≤ d idx := Nat.one_le_iff_ne_zero.mpr hdi
    have hw_le : boSixThreeWeight idx ≤ 4 :=
      le_trans (Nat.le_mul_of_pos_left _ hdipos) (hle.trans hw.le)
    have hw_ge := two_le_boSixThreeWeight idx
    obtain ⟨q, hq⟩ := even_boSixThreeWeight idx
    have h24 : boSixThreeWeight idx = 2 ∨ boSixThreeWeight idx = 4 := by omega
    rcases h24 with h2 | h4
    · rcases (boSixThreeWeight_eq_two_iff idx).mp h2 with rfl | rfl <;> simp
    · rw [(boSixThreeWeight_eq_four_iff idx).mp h4]; simp
  have hsum : Finsupp.weight boSixThreeWeight d =
      d kappaPontryaginOneSqIndex * 2 + d kappaPontryaginTwoIndex * 2 +
        d kappaPontryaginOneEulerIndex * 4 := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_subset hsupp]
    · have hnotin1 : kappaPontryaginOneSqIndex ∉
          ({kappaPontryaginTwoIndex, kappaPontryaginOneEulerIndex} : Finset BoSixThreeIndex) := by
        simp [idx_p1sq_ne_p2, idx_p1sq_ne_p1e6]
      rw [Finset.sum_insert hnotin1, Finset.sum_pair idx_p2_ne_p1e6]
      change d kappaPontryaginOneSqIndex * 2 +
          (d kappaPontryaginTwoIndex * 2 + d kappaPontryaginOneEulerIndex * 4) = _
      omega
    · intro idx _ hnot; rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
  rw [hsum] at hw
  have hzero : ∀ idx : BoSixThreeIndex, idx ≠ kappaPontryaginOneSqIndex →
      idx ≠ kappaPontryaginTwoIndex → idx ≠ kappaPontryaginOneEulerIndex → d idx = 0 := by
    intro idx h1 h2 h3
    by_contra hdi
    have hmem := hsupp (Finsupp.mem_support_iff.mpr hdi)
    simp [h1, h2, h3] at hmem
  have hcases :
      (d kappaPontryaginOneSqIndex = 0 ∧ d kappaPontryaginTwoIndex = 0 ∧
        d kappaPontryaginOneEulerIndex = 1) ∨
      (d kappaPontryaginOneSqIndex = 2 ∧ d kappaPontryaginTwoIndex = 0 ∧
        d kappaPontryaginOneEulerIndex = 0) ∨
      (d kappaPontryaginOneSqIndex = 1 ∧ d kappaPontryaginTwoIndex = 1 ∧
        d kappaPontryaginOneEulerIndex = 0) ∨
      (d kappaPontryaginOneSqIndex = 0 ∧ d kappaPontryaginTwoIndex = 2 ∧
        d kappaPontryaginOneEulerIndex = 0) := by omega
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨0, Finsupp.ext fun idx ↦ ?_⟩
    by_cases ha : idx = kappaPontryaginOneSqIndex
    · subst ha; simp [boSixThreeExp4, h1, idx_p1sq_ne_p1e6.symm]
    · by_cases hb : idx = kappaPontryaginTwoIndex
      · subst hb; simp [boSixThreeExp4, h2, idx_p2_ne_p1e6.symm]
      · by_cases hc : idx = kappaPontryaginOneEulerIndex
        · subst hc; simp [boSixThreeExp4, h3]
        · simp [boSixThreeExp4, hzero idx ha hb hc, Ne.symm hc]
  · refine ⟨1, Finsupp.ext fun idx ↦ ?_⟩
    by_cases ha : idx = kappaPontryaginOneSqIndex
    · subst ha; simp [boSixThreeExp4, h1]
    · by_cases hb : idx = kappaPontryaginTwoIndex
      · subst hb; simp [boSixThreeExp4, h2, idx_p1sq_ne_p2]
      · by_cases hc : idx = kappaPontryaginOneEulerIndex
        · subst hc; simp [boSixThreeExp4, h3, idx_p1sq_ne_p1e6]
        · simp [boSixThreeExp4, hzero idx ha hb hc, Ne.symm ha]
  · refine ⟨2, Finsupp.ext fun idx ↦ ?_⟩
    by_cases ha : idx = kappaPontryaginOneSqIndex
    · subst ha; simp [boSixThreeExp4, h1, idx_p1sq_ne_p2.symm]
    · by_cases hb : idx = kappaPontryaginTwoIndex
      · subst hb; simp [boSixThreeExp4, h2, idx_p1sq_ne_p2]
      · by_cases hc : idx = kappaPontryaginOneEulerIndex
        · subst hc; simp [boSixThreeExp4, h3, idx_p1sq_ne_p1e6, idx_p2_ne_p1e6]
        · simp [boSixThreeExp4, hzero idx ha hb hc, Ne.symm ha, Ne.symm hb]
  · refine ⟨3, Finsupp.ext fun idx ↦ ?_⟩
    by_cases ha : idx = kappaPontryaginOneSqIndex
    · subst ha; simp [boSixThreeExp4, h1, idx_p1sq_ne_p2.symm]
    · by_cases hb : idx = kappaPontryaginTwoIndex
      · subst hb; simp [boSixThreeExp4, h2]
      · by_cases hc : idx = kappaPontryaginOneEulerIndex
        · subst hc; simp [boSixThreeExp4, h3, idx_p2_ne_p1e6]
        · simp [boSixThreeExp4, hzero idx ha hb hc, Ne.symm hb]

/-- Linear isomorphism $(\mathrm{BoSixThreeKappaRing})_4 \simeq_{\mathbb{Q}} (\mathrm{Fin}\;4 \to
\mathbb{Q})$ extracting coefficients in the basis
$\{\kappa_{p_1 e_6}, \kappa_{p_1^2}^2, \kappa_{p_1^2}\kappa_{p_2}, \kappa_{p_2}^2\}$. -/
def boSixThreeDegFourLinearEquiv : ↥(boSixThreeKappaSubmodule 4) ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun p j := p.1.coeff (boSixThreeExp4 j)
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp
  invFun v :=
    ⟨∑ j : Fin 4, MvPolynomial.monomial (boSixThreeExp4 j) (v j),
      Submodule.sum_mem _ fun j _ ↦
        MvPolynomial.isWeightedHomogeneous_monomial boSixThreeWeight _ _ (boSixThreeExp4_weight j)⟩
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun d ↦ by
    change (∑ j : Fin 4,
      MvPolynomial.monomial (boSixThreeExp4 j) (p.1.coeff (boSixThreeExp4 j))).coeff d = p.1.coeff d
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hmem : ∃ j : Fin 4, d = boSixThreeExp4 j
    · obtain ⟨j₀, rfl⟩ := hmem
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne
        simp [boSixThreeExp4_injective.ne hne]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · have hzero : ∀ j : Fin 4, boSixThreeExp4 j ≠ d := fun j hj ↦ hmem ⟨j, hj.symm⟩
      simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
      by_contra hne
      exact hmem ((boSixThree_weight_eq_four_iff d).mp (p.2 (Ne.symm hne)))
  right_inv v := funext fun i ↦ by
    change (∑ j : Fin 4, MvPolynomial.monomial (boSixThreeExp4 j) (v j)).coeff
        (boSixThreeExp4 i) = v i
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [boSixThreeExp4_injective.ne hne]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot

theorem boSixThreeDegFourLinearEquiv_apply (p : ↥(boSixThreeKappaSubmodule 4))
    (j : Fin 4) :
    boSixThreeDegFourLinearEquiv p j = p.1.coeff (match j with
      | 0 => Finsupp.single kappaPontryaginOneEulerIndex 1
      | 1 => Finsupp.single kappaPontryaginOneSqIndex 2
      | 2 => Finsupp.single kappaPontryaginOneSqIndex 1 + Finsupp.single kappaPontryaginTwoIndex 1
      | 3 => Finsupp.single kappaPontryaginTwoIndex 2) := by
  rfl

theorem finrank_boSixThreeKappaSubmodule_four :
    Module.finrank ℚ ↥(boSixThreeKappaSubmodule 4) = 4 :=
  boSixThreeDegFourLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun (R := ℚ) (n := 4))

/-- **Rational Cohomology Polynomial Calculation for $\Omega^\infty_0 \mathrm{MT}\Theta$**:
under standard Lean axioms, for $\mathrm{MTSO}(2)$ ($\mathbb{Q}[\kappa_1, \kappa_2, \dots]$) and
$\mathrm{MT}(\mathrm{BO}(6)\langle 3\rangle) = \mathrm{MTSpin}(6)$
($\Lambda_{\mathbb{Q}}(H^{*>6}(\mathrm{BSpin}(6); \mathbb{Q})[-6])$):
(1) the Euler-power shift $\{r \mid 2 < 2r\} \simeq \mathbb{N}_+$ matches shifted degrees
$2r - 2 = 2i$,
(2) $\mathbb{Q}[\kappa_1, \kappa_2, \dots]$ vanishes in all odd degrees and has
$\dim_{\mathbb{Q}} = 1, 1, 2$ in degrees $0, 2, 4$, and
(3) `BoSixThreeKappaRing` vanishes in all odd degrees and has
$\dim_{\mathbb{Q}} = 1, 2, 4$ in degrees $0, 2, 4$. -/
theorem rational_cohom_mttheta_polynomial :
    (∀ r : { r : ℕ // 2 < 2 * r }, kappaWeight (eulerPowerShiftEquiv r) = 2 * r.1 - 2) ∧
    (∀ m : ℕ, kappaHomogeneousSubmodule (2 * m + 1) = ⊥) ∧
    Module.finrank ℚ ↥(kappaHomogeneousSubmodule 0) = 1 ∧
    Module.finrank ℚ ↥(kappaHomogeneousSubmodule 2) = 1 ∧
    Module.finrank ℚ ↥(kappaHomogeneousSubmodule 4) = 2 ∧
    (∀ m : ℕ, boSixThreeKappaSubmodule (2 * m + 1) = ⊥) ∧
    Module.finrank ℚ ↥(boSixThreeKappaSubmodule 0) = 1 ∧
    Module.finrank ℚ ↥(boSixThreeKappaSubmodule 2) = 2 ∧
    Module.finrank ℚ ↥(boSixThreeKappaSubmodule 4) = 4 :=
  ⟨eulerPowerShiftEquiv_degree,
    kappaHomogeneousSubmodule_odd_eq_bot,
    finrank_kappaHomogeneousSubmodule_zero,
    finrank_kappaHomogeneousSubmodule_two,
    finrank_kappaHomogeneousSubmodule_four,
    boSixThreeKappaSubmodule_odd_eq_bot,
    finrank_boSixThreeKappaSubmodule_zero,
    finrank_boSixThreeKappaSubmodule_two,
    finrank_boSixThreeKappaSubmodule_four⟩

/-! ### 4. Separation of Low-Degree Generators and Non-Degenerate Witness -/

/-- Distinctness of the degree-$4$ generators $\kappa_1^2 \neq \kappa_2$ in
`KappaPolynomialRing`. -/
theorem kappaGen_one_sq_ne_kappaGen_two : kappaGen 1 ^ 2 ≠ kappaGen 2 := by
  intro h
  have hcoeff := congrArg (fun p : KappaPolynomialRing ↦ p.coeff kappaExpOneSq) h
  rw [coeff_kappaGen_one_sq, coeff_kappaGen_two] at hcoeff
  simp [kappaExpOneSq_ne_two.symm] at hcoeff

/-- Distinctness of the degree-$2$ generators $\kappa_{p_1^2} \neq \kappa_{p_2}$ in
`BoSixThreeKappaRing` arising from $p_1^2, p_2 \in H^8(\mathrm{BSpin}(6); \mathbb{Q})$. -/
theorem kappaPontryaginOneSqGen_ne_kappaPontryaginTwoGen :
    kappaPontryaginOneSqGen ≠ kappaPontryaginTwoGen := by
  intro h
  have hcoeff := congrArg (fun p : BoSixThreeKappaRing ↦ p.coeff boSixThreeExpP1Sq) h
  simp [kappaPontryaginOneSqGen, kappaPontryaginTwoGen, MvPolynomial.coeff_X,
    boSixThreeExpP1Sq] at hcoeff
  exact boSixThreeExpP1Sq_ne_P2 hcoeff.symm

example :
    kappaGen 1 ^ 2 ≠ kappaGen 2 ∧
    kappaPontryaginOneSqGen ≠ kappaPontryaginTwoGen ∧
    Nonempty (omegaInftyZeroMt 2 (orientedTangentialStructure 2)) ∧
    (∀ (k : ℕ) (u : RationalSingularCohomology
        (omegaInftyZeroMt 2 (orientedTangentialStructure 2)) k),
      millerMoritaMumfordKappa
        (𝟙 (omegaInftyZeroMt 2 (orientedTangentialStructure 2))) u = u) :=
  ⟨kappaGen_one_sq_ne_kappaGen_two, kappaPontryaginOneSqGen_ne_kappaPontryaginTwoGen,
    inferInstance, fun _ u ↦ millerMoritaMumfordKappa_id u⟩

end PaperLib.AlgebraicTopology.ClassifyingSpace
