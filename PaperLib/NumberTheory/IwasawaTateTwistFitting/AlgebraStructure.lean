module

public import PaperLib.NumberTheory.LocalField.TeichmullerSeries
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.RingTheory.Iwasawa.CompletedCoordinate
public import TauCeti.RingTheory.Iwasawa.Elementary
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Procyclic

import PaperLib.RingTheory.Iwasawa.ElementaryUniqueness
import Mathlib.RingTheory.OrderOfVanishing.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Iwasawa Algebra Structure, Completed Group Algebra Coordinates, and Weierstrass Decomposition

Let $p$ be a prime and let $\mathcal{O}$ be a local ring complete for its maximal ideal
$\mathfrak{m}_{\mathcal{O}}$ with $p \in \mathfrak{m}_{\mathcal{O}}$ (in particular, a complete
discrete valuation ring of mixed characteristic $(0, p)$ with uniformizer $\varpi$ and finite
residue field $k$). This module assembles and extends the structural foundations of the Iwasawa
algebra $\Lambda = \mathcal{O}\llbracket X \rrbracket$:

1. **Completed group algebra coordinates**:
   - For any commutative compact totally disconnected procyclic pro-$p$ group $\Gamma$ with
     topological generator $\gamma \in \Gamma$ of infinite order,
     `NumberTheory.IwasawaTateTwistFitting.procyclicCompletedGroupAlgebraEquiv` constructs the
     canonical $\mathcal{O}$-algebra
     isomorphism $\mathcal{O}\llbracket X \rrbracket \simeq_{\mathcal{O}}
     \mathcal{O}\llbracket \Gamma \rrbracket$ sending $1 + X \mapsto [\gamma]$ (`X ↦ [\gamma] - 1`).
   - Over $\mathbb{Z}_p$ endowed with the product topology on $\mathbb{Z}_p\llbracket X \rrbracket$
     and the inverse-limit topology on $\mathbb{Z}_p\llbracket \Gamma \rrbracket$,
     `NumberTheory.IwasawaTateTwistFitting.continuousCompletedCoordinateEquiv` upgrades this to a
     bundled topological
     $\mathbb{Z}_p$-algebra equivalence
     $\mathbb{Z}_p\llbracket X \rrbracket \simeq_{A[\mathbb{Z}_p]} \mathbb{Z}_p\llbracket \Gamma
     \rrbracket$,
     and `NumberTheory.IwasawaTateTwistFitting.continuousCompletedCoordinateRingEquiv` provides the
     underlying
     `ContinuousRingEquiv` (`≃ₜ+*`).
2. **Distinguished polynomials and Serre–Iwasawa structure theory**:
   - Explicit coefficient criterion for distinguished polynomials over a discrete valuation ring
     (`NumberTheory.IwasawaTateTwistFitting.isDistinguishedAt_maximalIdeal_iff_dvr`,
      `NumberTheory.IwasawaTateTwistFitting.dvd_coeff_of_isDistinguishedAt_dvr`), building directly
      on Mathlib and TauCeti
     Weierstrass division/preparation and two-dimensional regular local UFD foundations.
   - Explicit torsion elementary decomposition with free rank $r = 0$
     (`NumberTheory.IwasawaTateTwistFitting.structure_isPseudoIsomorphism_elementary_torsion`),
     finiteness characterization of
     pseudo-null modules and pseudo-isomorphisms when $\mathcal{O} / \mathfrak{m}_{\mathcal{O}}$ is
     finite (`NumberTheory.IwasawaTateTwistFitting.isPseudoNull_iff_finite_powerSeries`,
     `NumberTheory.IwasawaTateTwistFitting.isPseudoIsomorphism_iff_finite_powerSeries`), and
     short-exact-sequence invariant
     multiplicativity/additivity
     (`NumberTheory.IwasawaTateTwistFitting.invariants_exact_powerSeries`).
3. **Concrete `[Nontrivial]` witness over $\mathbb{Z}_p\llbracket X \rrbracket$**:
   - `NumberTheory.IwasawaTateTwistFitting.padicInt_iwasawaAlgebra_structure_witness`, exhibiting
     the topological coordinate
     `ℤ_[p]⟦X⟧ ≃A[ℤ_[p]] completedGroupAlgebra ℤ_[p] (Multiplicative ℤ_[p])`, the Weierstrass
     factorization $p(X^2 + p)$ with $\mu = 1$ and $\lambda = 2$ (both for the power series and
     for the quotient module), and the height-one primes $(p)$ and $(X^2 + p)$.
-/

public section

open IsLocalRing PowerSeries
open scoped ContinuousRingEquiv Pointwise Polynomial PowerSeries PowerSeries.WithPiTopology

namespace NumberTheory.IwasawaTateTwistFitting

section GroupAlgebraCoordinates

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [IsMulCommutative Γ]

/-- **Procyclic completed group algebra isomorphism over $\mathcal{O}$.** For a commutative
compact procyclic pro-$p$ group $\Gamma$ with infinite-order topological generator $\gamma$, the
Iwasawa algebra $\mathcal{O}\llbracket X \rrbracket$ is canonically isomorphic as an
$\mathcal{O}$-algebra to $\mathcal{O}\llbracket \Gamma \rrbracket$ via $1 + X \mapsto [\gamma]$. -/
noncomputable def procyclicCompletedGroupAlgebraEquiv
    (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (hp : (p : O) ∈ maximalIdeal O) [IsAdicComplete (maximalIdeal O) O]
    (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤)
    (hfin : ¬ IsOfFinOrder γ) :
    O⟦X⟧ ≃ₐ[O] TauCeti.completedGroupAlgebra O Γ :=
  (TauCeti.Iwasawa.completedCoordinateEquiv hp).trans
    (TauCeti.completedGroupAlgebra.domCongr O (hΓ.padicPowEquiv hγ hfin))

/-- Definitional expansion of
`NumberTheory.IwasawaTateTwistFitting.procyclicCompletedGroupAlgebraEquiv`. -/
theorem procyclicCompletedGroupAlgebraEquiv_def
    (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (hp : (p : O) ∈ maximalIdeal O) [IsAdicComplete (maximalIdeal O) O]
    (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤)
    (hfin : ¬ IsOfFinOrder γ) :
    procyclicCompletedGroupAlgebraEquiv O hp hΓ hγ hfin =
      (TauCeti.Iwasawa.completedCoordinateEquiv hp).trans
        (TauCeti.completedGroupAlgebra.domCongr O (hΓ.padicPowEquiv hγ hfin)) :=
  (rfl)

/-- `procyclicCompletedGroupAlgebraEquiv` sends `1 + X` to the group element `[γ]`. -/
@[grind =]
theorem procyclicCompletedGroupAlgebraEquiv_one_add_X
    (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (hp : (p : O) ∈ maximalIdeal O) [IsAdicComplete (maximalIdeal O) O]
    (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤)
    (hfin : ¬ IsOfFinOrder γ) :
    procyclicCompletedGroupAlgebraEquiv O hp hΓ hγ hfin (1 + PowerSeries.X) =
      TauCeti.completedGroupAlgebra.of O Γ γ := by
  rw [procyclicCompletedGroupAlgebraEquiv_def, AlgEquiv.trans_apply,
    TauCeti.Iwasawa.coe_completedCoordinateEquiv, TauCeti.Iwasawa.completedCoordinate_one_add_X,
    TauCeti.completedGroupAlgebra.domCongr_of, hΓ.padicPowEquiv_apply, toAdd_ofAdd,
    hΓ.padicPow_one]

/-- `procyclicCompletedGroupAlgebraEquiv` sends `X` to `[γ] - 1`. -/
@[simp, grind =]
theorem procyclicCompletedGroupAlgebraEquiv_X
    (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (hp : (p : O) ∈ maximalIdeal O) [IsAdicComplete (maximalIdeal O) O]
    (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤)
    (hfin : ¬ IsOfFinOrder γ) :
    procyclicCompletedGroupAlgebraEquiv O hp hΓ hγ hfin PowerSeries.X =
      TauCeti.completedGroupAlgebra.of O Γ γ - 1 := by
  have h1 := procyclicCompletedGroupAlgebraEquiv_one_add_X O hp hΓ hγ hfin
  rw [map_add, map_one] at h1
  exact eq_sub_of_add_eq' h1

/-- The inverse of `procyclicCompletedGroupAlgebraEquiv` sends `[γ]` to `1 + X`. -/
@[simp, grind =]
theorem procyclicCompletedGroupAlgebraEquiv_symm_of
    (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (hp : (p : O) ∈ maximalIdeal O) [IsAdicComplete (maximalIdeal O) O]
    (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤)
    (hfin : ¬ IsOfFinOrder γ) :
    (procyclicCompletedGroupAlgebraEquiv O hp hΓ hγ hfin).symm
        (TauCeti.completedGroupAlgebra.of O Γ γ) = 1 + PowerSeries.X :=
  (procyclicCompletedGroupAlgebraEquiv O hp hΓ hγ hfin).symm_apply_eq.mpr
    (procyclicCompletedGroupAlgebraEquiv_one_add_X O hp hΓ hγ hfin).symm

/-- **Topological Iwasawa algebra equivalence over $\mathbb{Z}_p$.** For an infinite commutative
compact procyclic pro-$p$ group $\Gamma$ with topological generator $\gamma$, evaluation at
$[\gamma] - 1$ is a homeomorphic $\mathbb{Z}_p$-algebra isomorphism
$\mathbb{Z}_p\llbracket X \rrbracket \simeq_{A[\mathbb{Z}_p]}
\mathbb{Z}_p\llbracket \Gamma \rrbracket$. -/
noncomputable def continuousCompletedCoordinateEquiv
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    ℤ_[p]⟦X⟧ ≃A[ℤ_[p]] TauCeti.completedGroupAlgebra ℤ_[p] Γ where
  __ := TauCeti.completedGroupAlgebra.powerSeriesCoordinate hΓ hγ
  continuous_toFun := TauCeti.completedGroupAlgebra.continuous_powerSeriesCoordinate hΓ hγ
  continuous_invFun := TauCeti.completedGroupAlgebra.continuous_powerSeriesCoordinate_symm hΓ hγ

/-- Definitional expansion of
`NumberTheory.IwasawaTateTwistFitting.continuousCompletedCoordinateEquiv` as an `AlgEquiv`. -/
theorem toAlgEquiv_continuousCompletedCoordinateEquiv
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    (continuousCompletedCoordinateEquiv hΓ hγ).toAlgEquiv =
      TauCeti.completedGroupAlgebra.powerSeriesCoordinate hΓ hγ :=
  (rfl)

/-- `continuousCompletedCoordinateEquiv` sends `X` to `[γ] - 1`. -/
@[simp, grind =]
theorem continuousCompletedCoordinateEquiv_X
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    continuousCompletedCoordinateEquiv hΓ hγ PowerSeries.X =
      TauCeti.completedGroupAlgebra.of ℤ_[p] Γ γ - 1 :=
  TauCeti.completedGroupAlgebra.powerSeriesCoordinate_X hΓ hγ

/-- `continuousCompletedCoordinateEquiv` sends `1 + X` to `[γ]`. -/
@[grind =]
theorem continuousCompletedCoordinateEquiv_one_add_X
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    continuousCompletedCoordinateEquiv hΓ hγ (1 + PowerSeries.X) =
      TauCeti.completedGroupAlgebra.of ℤ_[p] Γ γ :=
  TauCeti.completedGroupAlgebra.powerSeriesCoordinate_one_add_X hΓ hγ

/-- The inverse of `continuousCompletedCoordinateEquiv` sends `[γ]` to `1 + X`. -/
@[simp, grind =]
theorem continuousCompletedCoordinateEquiv_symm_of
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    (continuousCompletedCoordinateEquiv hΓ hγ).symm
        (TauCeti.completedGroupAlgebra.of ℤ_[p] Γ γ) = 1 + PowerSeries.X :=
  TauCeti.completedGroupAlgebra.powerSeriesCoordinate_symm_of hΓ hγ

/-- `continuousCompletedCoordinateEquiv` sends the binomial series `(1 + X) ^ u` to `[γ ^ u]`. -/
@[simp, grind =]
theorem continuousCompletedCoordinateEquiv_binomialSeries
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (u : ℤ_[p]) :
    continuousCompletedCoordinateEquiv hΓ hγ (PowerSeries.binomialSeries ℤ_[p] u) =
      TauCeti.completedGroupAlgebra.of ℤ_[p] Γ (hΓ.padicPow γ u) :=
  TauCeti.completedGroupAlgebra.powerSeriesCoordinate_binomialSeries hΓ hγ u

/-- Bundled topological ring isomorphism
$\mathbb{Z}_p\llbracket X \rrbracket \simeq_t^{+*} \mathbb{Z}_p\llbracket \Gamma \rrbracket$
underlying `NumberTheory.IwasawaTateTwistFitting.continuousCompletedCoordinateEquiv`. -/
noncomputable def continuousCompletedCoordinateRingEquiv
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    ℤ_[p]⟦X⟧ ≃ₜ+* TauCeti.completedGroupAlgebra ℤ_[p] Γ where
  __ := (continuousCompletedCoordinateEquiv hΓ hγ).toRingEquiv
  continuous_toFun := (continuousCompletedCoordinateEquiv hΓ hγ).continuous_toFun
  continuous_invFun := (continuousCompletedCoordinateEquiv hΓ hγ).continuous_invFun

/-- Underlying `RingEquiv` of
`NumberTheory.IwasawaTateTwistFitting.continuousCompletedCoordinateRingEquiv`. -/
theorem toRingEquiv_continuousCompletedCoordinateRingEquiv
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    (continuousCompletedCoordinateRingEquiv hΓ hγ).toRingEquiv =
      (continuousCompletedCoordinateEquiv hΓ hγ).toRingEquiv :=
  (rfl)

/-- `continuousCompletedCoordinateRingEquiv` agrees pointwise with
`continuousCompletedCoordinateEquiv`. -/
theorem continuousCompletedCoordinateRingEquiv_apply
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (f : ℤ_[p]⟦X⟧) :
    continuousCompletedCoordinateRingEquiv hΓ hγ f =
      continuousCompletedCoordinateEquiv hΓ hγ f :=
  (rfl)

/-- `(continuousCompletedCoordinateRingEquiv ...).symm` agrees pointwise with
`(continuousCompletedCoordinateEquiv ...).symm`. -/
theorem continuousCompletedCoordinateRingEquiv_symm_apply
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤)
    (y : TauCeti.completedGroupAlgebra ℤ_[p] Γ) :
    (continuousCompletedCoordinateRingEquiv hΓ hγ).symm y =
      (continuousCompletedCoordinateEquiv hΓ hγ).symm y :=
  (rfl)

/-- `continuousCompletedCoordinateRingEquiv` sends `X` to `[γ] - 1`. -/
@[simp, grind =]
theorem continuousCompletedCoordinateRingEquiv_X
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    continuousCompletedCoordinateRingEquiv hΓ hγ PowerSeries.X =
      TauCeti.completedGroupAlgebra.of ℤ_[p] Γ γ - 1 :=
  continuousCompletedCoordinateEquiv_X hΓ hγ

/-- `continuousCompletedCoordinateRingEquiv` sends `1 + X` to `[γ]`. -/
@[grind =]
theorem continuousCompletedCoordinateRingEquiv_one_add_X
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    continuousCompletedCoordinateRingEquiv hΓ hγ (1 + PowerSeries.X) =
      TauCeti.completedGroupAlgebra.of ℤ_[p] Γ γ :=
  continuousCompletedCoordinateEquiv_one_add_X hΓ hγ

/-- The inverse of `continuousCompletedCoordinateRingEquiv` sends `[γ]` to `1 + X`. -/
@[simp, grind =]
theorem continuousCompletedCoordinateRingEquiv_symm_of
    [Infinite Γ] (hΓ : TauCeti.IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) :
    (continuousCompletedCoordinateRingEquiv hΓ hγ).symm
        (TauCeti.completedGroupAlgebra.of ℤ_[p] Γ γ) = 1 + PowerSeries.X :=
  continuousCompletedCoordinateEquiv_symm_of hΓ hγ

end GroupAlgebraCoordinates

section PadicIwasawa

/-- Canonical topological $\mathbb{Z}_p$-algebra equivalence
$\mathbb{Z}_p\llbracket X \rrbracket \simeq_{A[\mathbb{Z}_p]}
\mathbb{Z}_p\llbracket \mathbb{Z}_p \rrbracket$
for $\Gamma = \mathrm{Multiplicative}\,\mathbb{Z}_p$ and $\gamma = [1]$. -/
noncomputable def continuousPadicIwasawaEquiv (p : ℕ) [Fact p.Prime] :
    ℤ_[p]⟦X⟧ ≃A[ℤ_[p]] TauCeti.completedGroupAlgebra ℤ_[p] (Multiplicative ℤ_[p]) :=
  continuousCompletedCoordinateEquiv (TauCeti.isProP_multiplicative_padicInt p)
    (TauCeti.topologicallyGenerates_ofAdd_one_padicInt p)

/-- Definitional expansion of `NumberTheory.IwasawaTateTwistFitting.continuousPadicIwasawaEquiv`. -/
theorem continuousPadicIwasawaEquiv_def (p : ℕ) [Fact p.Prime] :
    continuousPadicIwasawaEquiv p =
      continuousCompletedCoordinateEquiv (TauCeti.isProP_multiplicative_padicInt p)
        (TauCeti.topologicallyGenerates_ofAdd_one_padicInt p) :=
  (rfl)

/-- `continuousPadicIwasawaEquiv` sends `X` to `[Multiplicative.ofAdd 1] - 1`. -/
@[simp, grind =]
theorem continuousPadicIwasawaEquiv_X (p : ℕ) [Fact p.Prime] :
    continuousPadicIwasawaEquiv p PowerSeries.X =
      TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1) - 1 :=
  continuousCompletedCoordinateEquiv_X _ _

/-- `continuousPadicIwasawaEquiv` sends `1 + X` to `[Multiplicative.ofAdd 1]`. -/
@[grind =]
theorem continuousPadicIwasawaEquiv_one_add_X (p : ℕ) [Fact p.Prime] :
    continuousPadicIwasawaEquiv p (1 + PowerSeries.X) =
      TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1) :=
  continuousCompletedCoordinateEquiv_one_add_X _ _

/-- The inverse of `continuousPadicIwasawaEquiv` sends `[Multiplicative.ofAdd 1]` to `1 + X`. -/
@[simp, grind =]
theorem continuousPadicIwasawaEquiv_symm_of (p : ℕ) [Fact p.Prime] :
    (continuousPadicIwasawaEquiv p).symm
        (TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p])
          (Multiplicative.ofAdd 1)) = 1 + PowerSeries.X :=
  continuousCompletedCoordinateEquiv_symm_of _ _

/-- `continuousPadicIwasawaEquiv` sends the binomial series `(1 + X) ^ u` to
`[(Multiplicative.ofAdd 1) ^ u]`. -/
@[simp, grind =]
theorem continuousPadicIwasawaEquiv_binomialSeries (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) :
    continuousPadicIwasawaEquiv p (PowerSeries.binomialSeries ℤ_[p] u) =
      TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p])
        ((TauCeti.isProP_multiplicative_padicInt p).padicPow (Multiplicative.ofAdd 1) u) :=
  continuousCompletedCoordinateEquiv_binomialSeries _ _ u

/-- Over $\mathbb{Z}_p$ and $\Gamma = \mathrm{Multiplicative}\,\mathbb{Z}_p$,
`Multiplicative.ofAdd (1 : ℤ_[p])` has infinite order. -/
theorem not_isOfFinOrder_ofAdd_one_padicInt (p : ℕ) [Fact p.Prime] :
    ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ_[p])) := by
  intro hfin
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have h1 : (n : ℕ) • (1 : ℤ_[p]) = 0 := by
    simpa using congrArg Multiplicative.toAdd hpow
  rw [nsmul_one, Nat.cast_eq_zero] at h1
  exact hn.ne' h1

/-- Over $\mathbb{Z}_p$ and $\Gamma = \mathrm{Multiplicative}\,\mathbb{Z}_p$,
`procyclicCompletedGroupAlgebraEquiv` agrees with `continuousPadicIwasawaEquiv` as a
$\mathbb{Z}_p$-algebra isomorphism. -/
theorem procyclicCompletedGroupAlgebraEquiv_eq_continuousPadicIwasawaEquiv (p : ℕ) [Fact p.Prime] :
    procyclicCompletedGroupAlgebraEquiv ℤ_[p]
        ((mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p)))
        (TauCeti.isProP_multiplicative_padicInt p)
        (TauCeti.topologicallyGenerates_ofAdd_one_padicInt p)
        (not_isOfFinOrder_ofAdd_one_padicInt p) =
      (continuousPadicIwasawaEquiv p).toAlgEquiv := by
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] :=
    (mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
  apply AlgEquiv.coe_toAlgHom_injective
  have hL :
      (procyclicCompletedGroupAlgebraEquiv ℤ_[p] hp
        (TauCeti.isProP_multiplicative_padicInt p)
        (TauCeti.topologicallyGenerates_ofAdd_one_padicInt p)
        (not_isOfFinOrder_ofAdd_one_padicInt p)).toAlgHom PowerSeries.X =
      TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1) - 1 :=
    procyclicCompletedGroupAlgebraEquiv_X _ _ _ _ _
  have hR :
      ((continuousPadicIwasawaEquiv p).toAlgEquiv).toAlgHom PowerSeries.X =
      TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1) - 1 :=
    TauCeti.completedGroupAlgebra.powerSeriesCoordinate_X
      (TauCeti.isProP_multiplicative_padicInt p)
      (TauCeti.topologicallyGenerates_ofAdd_one_padicInt p)
  exact (TauCeti.Iwasawa.completedCoordinate_unique hp hL).trans
    (TauCeti.Iwasawa.completedCoordinate_unique hp hR).symm

end PadicIwasawa

section DistinguishedAndStructure

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Explicit coefficient criterion for a distinguished polynomial over a DVR.** Over a discrete
valuation ring $\mathcal{O}$ with uniformizer $\varpi$, a polynomial $P \in \mathcal{O}[X]$ is
distinguished at $\mathfrak{m}_{\mathcal{O}} = (\varpi)$ if and only if $P$ is monic and every
coefficient of degree strictly less than $\deg P$ lies in $(\varpi)$. -/
theorem isDistinguishedAt_maximalIdeal_iff_dvr {ϖ : O} (hϖ : Irreducible ϖ) (P : O[X]) :
    P.IsDistinguishedAt (maximalIdeal O) ↔
      P.Monic ∧ ∀ k < P.natDegree, P.coeff k ∈ Ideal.span {ϖ} := by
  rw [← hϖ.maximalIdeal_eq]
  exact ⟨fun h ↦ ⟨h.monic, fun _ hk ↦ h.mem hk⟩, fun ⟨hm, hmem⟩ ↦ ⟨⟨fun hk ↦ hmem _ hk⟩, hm⟩⟩

/-- Every non-leading coefficient of a polynomial distinguished at the maximal ideal of a discrete
valuation ring $\mathcal{O}$ is divisible by any uniformizer $\varpi$. -/
theorem dvd_coeff_of_isDistinguishedAt_dvr {ϖ : O} (hϖ : Irreducible ϖ) {P : O[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal O)) {k : ℕ} (hk : k < P.natDegree) :
    ϖ ∣ P.coeff k := by
  rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
  exact hP.mem hk

/-- **Structure theorem for finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$
modules.** Every finitely generated torsion $\Lambda$-module $M$ has free rank $r = 0$, so it
admits a pseudo-isomorphism
$M \to \prod_{i=1}^a \Lambda / (\varpi^{m_i}) \times \prod_{j=1}^b \Lambda / (F_j^{n_j})$
with $m_i, n_j \ge 1$ and each $F_j$ irreducible and distinguished, identifying $\mu(M) = \sum m_i$,
$\lambda(M) = \sum n_j \deg F_j$, $F_M = \prod F_j^{n_j}$, and
$\mathrm{char}_{\Lambda}(M) = (\varpi^{\sum m_i} \prod F_j^{n_j})$. -/
theorem structure_isPseudoIsomorphism_elementary_torsion [IsAdicComplete (maximalIdeal O) O]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) :
    ∃ (a b : ℕ) (m : Fin a → ℕ) (F : Fin b → O[X]) (n : Fin b → ℕ),
      (∀ i, m i ≠ 0) ∧
        (∀ j, (F j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F j) ∧ n j ≠ 0) ∧
        (∃ f : M →ₗ[O⟦X⟧]
            (∀ i : Fin a, O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}) ×
              (∀ j : Fin b, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}),
          TauCeti.Iwasawa.IsPseudoIsomorphism f) ∧
        TauCeti.Iwasawa.muInvariant O M = ∑ i, m i ∧
        TauCeti.Iwasawa.lambdaInvariant O M = ∑ j, n j * (F j).natDegree ∧
        TauCeti.Iwasawa.charPoly O M = ∏ j, F j ^ n j ∧
        TauCeti.Iwasawa.charIdeal O⟦X⟧ M =
          Ideal.span {C (ϖ ^ ∑ i, m i) * ∏ j, ((F j ^ n j : O[X]) : O⟦X⟧)} := by
  obtain ⟨r, a, b, m, F, n, hm, hF, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary hϖ (M := M)
  have hF_ne : ∀ j, F j ≠ 0 := fun j ↦ (hF j).1.monic.ne_zero
  have hr : r = 0 := by
    have h1 := hf.torsionFreeRank_eq
    rw [hM.torsionFreeRank_eq_zero,
      TauCeti.Iwasawa.torsionFreeRank_elementary hϖ.ne_zero r m hF_ne n] at h1
    exact h1.symm
  subst hr
  let T := (∀ i : Fin a, O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}) ×
    (∀ j : Fin b, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)})
  have hbij : Function.Bijective (LinearMap.snd O⟦X⟧ (Fin 0 → O⟦X⟧) T) :=
    ⟨fun x y h ↦ Prod.ext (Subsingleton.elim _ _) h, LinearMap.snd_surjective⟩
  have hpi : TauCeti.Iwasawa.IsPseudoIsomorphism (LinearMap.snd O⟦X⟧ (Fin 0 → O⟦X⟧) T ∘ₗ f) :=
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective hbij).comp hf
  have hμ : TauCeti.Iwasawa.muInvariant O M = ∑ i, m i :=
    hf.muInvariant_eq_sum hϖ fun j ↦ (hF j).1.monic
  have hlam : TauCeti.Iwasawa.lambdaInvariant O M = ∑ j, n j * (F j).natDegree :=
    hf.lambdaInvariant_eq_sum hϖ (fun j ↦ (hF j).1) fun j ↦ (hF j).2.1
  have hP : TauCeti.Iwasawa.charPoly O M = ∏ j, F j ^ n j :=
    hf.charPoly_eq_prod hϖ (fun j ↦ (hF j).1) fun j ↦ (hF j).2.1
  have hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M =
      Ideal.span {C (ϖ ^ ∑ i, m i) * ∏ j, ((F j ^ n j : O[X]) : O⟦X⟧)} := by
    have hcoe : ((∏ j, F j ^ n j : O[X]) : O⟦X⟧) = ∏ j, ((F j ^ n j : O[X]) : O⟦X⟧) :=
      map_prod Polynomial.coeToPowerSeries.ringHom _ _
    rw [TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM, hμ, hP, hcoe]
  exact ⟨a, b, m, F, n, hm, hF, ⟨_, hpi⟩, hμ, hlam, hP, hchar⟩

/-- Over a complete DVR $\mathcal{O}$ with finite residue field, a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module $M$ is pseudo-null if and only if $M$ is finite. -/
theorem isPseudoNull_iff_finite_powerSeries [Finite (ResidueField O)]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ M ↔ Finite M := by
  have : Finite (ResidueField O⟦X⟧) := inferInstance
  exact TauCeti.Iwasawa.isPseudoNull_iff_finite
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing

/-- A map between finitely generated $\mathcal{O}\llbracket X \rrbracket$-modules over a DVR
$\mathcal{O}$ with finite residue field is a pseudo-isomorphism if and only if its kernel
and cokernel are finite. -/
theorem isPseudoIsomorphism_iff_finite_powerSeries [Finite (ResidueField O)]
    {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    (f : M →ₗ[O⟦X⟧] N) :
    TauCeti.Iwasawa.IsPseudoIsomorphism f ↔
      Finite (LinearMap.ker f) ∧ Finite (N ⧸ LinearMap.range f) :=
  TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing

/-- **Exact-sequence multiplicativity of $\mathrm{char}_{\Lambda}$, $\mathrm{charPoly}$, $\mu$, and
$\lambda$.** For any short exact sequence $0 \to M_1 \to M_2 \to M_3 \to 0$ of finitely generated
torsion $\mathcal{O}\llbracket X \rrbracket$-modules:
1. $\mathrm{char}_{\Lambda}(M_2) = \mathrm{char}_{\Lambda}(M_1) \cdot \mathrm{char}_{\Lambda}(M_3)$,
2. $F_{M_2}(X) = F_{M_1}(X) \cdot F_{M_3}(X)$,
3. $\mu(M_2) = \mu(M_1) + \mu(M_3)$, and
4. $\lambda(M_2) = \lambda(M_1) + \lambda(M_3)$. -/
theorem invariants_exact_powerSeries
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module O⟦X⟧ M₁]
    [AddCommGroup M₂] [Module O⟦X⟧ M₂] [Module.Finite O⟦X⟧ M₂]
    [AddCommGroup M₃] [Module O⟦X⟧ M₃]
    (hM₂ : Module.IsTorsion O⟦X⟧ M₂)
    {f : M₁ →ₗ[O⟦X⟧] M₂} {g : M₂ →ₗ[O⟦X⟧] M₃}
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ M₂ =
        TauCeti.Iwasawa.charIdeal O⟦X⟧ M₁ * TauCeti.Iwasawa.charIdeal O⟦X⟧ M₃ ∧
      TauCeti.Iwasawa.charPoly O M₂ =
        TauCeti.Iwasawa.charPoly O M₁ * TauCeti.Iwasawa.charPoly O M₃ ∧
      TauCeti.Iwasawa.muInvariant O M₂ =
        TauCeti.Iwasawa.muInvariant O M₁ + TauCeti.Iwasawa.muInvariant O M₃ ∧
      TauCeti.Iwasawa.lambdaInvariant O M₂ =
        TauCeti.Iwasawa.lambdaInvariant O M₁ + TauCeti.Iwasawa.lambdaInvariant O M₃ :=
  ⟨TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM₂ hfg hf hg,
   TauCeti.Iwasawa.charPoly_eq_mul_of_exact hM₂ hfg hf hg,
   TauCeti.Iwasawa.muInvariant_eq_add_of_exact hM₂ hfg hf hg,
   TauCeti.Iwasawa.lambdaInvariant_eq_add_of_exact hM₂ hfg hf hg⟩

end DistinguishedAndStructure

section PadicWitness

/-- **Concrete `[Nontrivial]` Iwasawa algebra structure witness over $\mathbb{Z}_p$.** For every
prime $p$:
1. $\mathbb{Z}_p\llbracket X \rrbracket \simeq_{A[\mathbb{Z}_p]}
   \mathbb{Z}_p\llbracket \mathbb{Z}_p \rrbracket$
   via `continuousPadicIwasawaEquiv p`, sending $1 + X$ to the topological generator $[1]$,
2. $f = p(X^2 + p)$ satisfies $\mu(f) = 1$, $\lambda(f) = 2$, $\mu(\Lambda / (f)) = 1$, and
   $\lambda(\Lambda / (f)) = 2$, with distinguished polynomial $X^2 + p$ and unit $1$, and
3. $(p)$ and $(X^2 + p)$ are height-one prime ideals of $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem padicInt_iwasawaAlgebra_structure_witness (p : ℕ) [Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧
    let P : ℤ_[p][X] := Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p])
    let f : Λ := C (p : ℤ_[p]) * (P : Λ)
    Nontrivial Λ ∧
      continuousPadicIwasawaEquiv p (1 + PowerSeries.X) =
        TauCeti.completedGroupAlgebra.of ℤ_[p] (Multiplicative ℤ_[p]) (Multiplicative.ofAdd 1) ∧
      f.muInvariant = 1 ∧
      f.lambdaInvariant = 2 ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (Λ ⧸ Ideal.span {f}) = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (Λ ⧸ Ideal.span {f}) = 2 ∧
      (Ideal.span {(C (p : ℤ_[p]) : Λ)}).height = 1 ∧
      (Ideal.span {(P : Λ)}).height = 1 := by
  dsimp only
  let Λ := ℤ_[p]⟦X⟧
  let P : ℤ_[p][X] := Polynomial.X ^ 2 + Polynomial.C (p : ℤ_[p])
  let f : Λ := C (p : ℤ_[p]) * (P : Λ)
  have hP_eis : P.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    have h0 : ((Polynomial.X ^ 2 + Polynomial.C (0 : ℤ_[p]) * Polynomial.X +
        Polynomial.C (p : ℤ_[p]) : ℤ_[p][X])).IsEisensteinAt (maximalIdeal ℤ_[p]) :=
      TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible (zero_mem _)
        PadicInt.irreducible_p (by decide)
    simpa [P] using h0
  have hq_deg : (Polynomial.C (p : ℤ_[p])).degree < (Polynomial.X ^ 2 : ℤ_[p][X]).degree := by
    nontriviality ℤ_[p]
    have hC : (Polynomial.C (p : ℤ_[p])).degree ≤ 0 := Polynomial.degree_C_le
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt hC (by decide)
  have hP_monic : P.Monic := by
    simpa [P] using (Polynomial.monic_X_pow 2).add_of_left hq_deg
  have hP_dist : P.IsDistinguishedAt (maximalIdeal ℤ_[p]) :=
    ⟨hP_eis.isWeaklyEisensteinAt, hP_monic⟩
  have hP_deg2 : P.natDegree = 2 := by
    nontriviality ℤ_[p]
    have hq_nd :
        (Polynomial.C (p : ℤ_[p])).natDegree < (Polynomial.X ^ 2 : ℤ_[p][X]).natDegree := by
      simp
    simpa [P] using Polynomial.natDegree_add_eq_left_of_natDegree_lt hq_nd
  have hP_irr : Irreducible P :=
    hP_eis.irreducible (maximalIdeal.isMaximal _).isPrime hP_monic.isPrimitive
      (by rw [hP_deg2]; decide)
  have hP_ne : (P : Λ) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff (R := ℤ_[p]) 2) h0
    simp [P] at h1
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hCp_ne : (C (p : ℤ_[p]) : Λ) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) h0
    simp [hp_ne] at h1
  have hWF : (P : Λ).IsWeierstrassFactorization P 1 :=
    ⟨hP_dist, isUnit_one, (mul_one _).symm⟩
  have hf_mu : f.muInvariant = 1 := by
    rw [show f = C (p : ℤ_[p]) * (P : Λ) from rfl, PowerSeries.muInvariant_C_mul,
      IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p,
      hWF.muInvariant_eq_zero, add_zero]
  have hf_lam : f.lambdaInvariant = 2 := by
    rw [show f = C (p : ℤ_[p]) * (P : Λ) from rfl, PowerSeries.lambdaInvariant_C_mul hp_ne,
      ← hWF.natDegree_eq_lambdaInvariant, hP_deg2]
  have hCp_nzd : (C (p : ℤ_[p]) : Λ) ∈ nonZeroDivisors Λ :=
    mem_nonZeroDivisors_of_ne_zero hCp_ne
  have hP_nzd : (P : Λ) ∈ nonZeroDivisors Λ :=
    mem_nonZeroDivisors_of_ne_zero hP_ne
  have hab : (C (p : ℤ_[p]) : Λ) • Ideal.span {(P : Λ)} = Ideal.span {f} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul,
      Ideal.span_singleton_mul_span_singleton]
  have hN : Module.IsTorsion Λ (Λ ⧸ (C (p : ℤ_[p]) : Λ) • Ideal.span {(P : Λ)}) :=
    Ideal.isTorsion_quotient_of_mem
      (Submodule.smul_mem_pointwise_smul _ _ _ (Ideal.mem_span_singleton_self _))
      (mul_mem hCp_nzd hP_nzd)
  have hEx := invariants_exact_powerSeries hN
    (Ideal.exact_mulQuot_quotOfMul (Ideal.span {(P : Λ)}))
    (Ideal.mulQuot_injective (Ideal.span {(P : Λ)}) hCp_nzd)
    (Ideal.quotOfMul_surjective (Ideal.span {(P : Λ)}))
  have hEqv := Submodule.quotEquivOfEq _ _ hab
  have hμCp : TauCeti.Iwasawa.muInvariant ℤ_[p] (Λ ⧸ Ideal.span {(C (p : ℤ_[p]) : Λ)}) = 1 := by
    have h := TauCeti.Iwasawa.muInvariant_quotient_span_C_pow (PadicInt.irreducible_p (p := p)) 1
    rwa [pow_one] at h
  have hμP : TauCeti.Iwasawa.muInvariant ℤ_[p] (Λ ⧸ Ideal.span {(P : Λ)}) = 0 :=
    TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦
      TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hP_dist.monic
        (hle (Ideal.mem_span_singleton_self _))
  have hlamCp :
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (Λ ⧸ Ideal.span {(C (p : ℤ_[p]) : Λ)}) = 0 := by
    have h :=
      TauCeti.Iwasawa.lambdaInvariant_quotient_span_C_pow (PadicInt.irreducible_p (p := p)) 1
    rwa [pow_one] at h
  have hlamP : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (Λ ⧸ Ideal.span {(P : Λ)}) = 2 := by
    have h := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hP_dist hP_irr 1
    rw [pow_one, one_mul, hP_deg2] at h
    exact h
  have hmod_mu : TauCeti.Iwasawa.muInvariant ℤ_[p] (Λ ⧸ Ideal.span {f}) = 1 := by
    rw [← hEqv.muInvariant_eq, hEx.2.2.1, hμP, hμCp, zero_add]
  have hmod_lam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (Λ ⧸ Ideal.span {f}) = 2 := by
    rw [← hEqv.lambdaInvariant_eq, hEx.2.2.2, hlamP, hlamCp, add_zero]
  have hP_prime_coe : Prime (P : Λ) :=
    (hP_dist.prime_coe_iff).mpr hP_irr.prime
  have hp_span : (Ideal.span {(P : Λ)}).IsPrime :=
    (Ideal.span_singleton_prime hP_ne).mpr hP_prime_coe
  have hhtP : (Ideal.span {(P : Λ)}).height = 1 :=
    (PowerSeries.height_eq_one_iff_of_isDiscreteValuationRing PadicInt.irreducible_p
      (Ideal.span {(P : Λ)})).mpr (Or.inr ⟨P, hP_dist, hP_irr, rfl⟩)
  exact ⟨inferInstance,
    continuousPadicIwasawaEquiv_one_add_X p,
    hf_mu, hf_lam, hmod_mu, hmod_lam, PadicInt.height_span_C_p, hhtP⟩

end PadicWitness

end NumberTheory.IwasawaTateTwistFitting
