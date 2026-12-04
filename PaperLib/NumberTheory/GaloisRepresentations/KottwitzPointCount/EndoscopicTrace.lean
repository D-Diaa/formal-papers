module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endoscopic Trace Stabilization and Hecke Spectral Separation

Algebraic formalism of elliptic endoscopic trace stabilization, anisotropic local transfer
vanishing at a division-algebra place, and away-from-$S$ spherical Hecke spectral projector
isolation in the Langlands-Kottwitz point-counting and cohomology method for PEL-type Shimura
varieties (Kottwitz, 1992, Sections 7 and 19, and Shin, 2011, Sections 4.3-4.5 and 5.2).

Two complementary algebraic mechanisms reduce the stabilized Lefschetz trace formula to an exact
identity for a single cuspidal automorphic eigenconstituent across all Frobenius powers
$j \in \mathbb{N}$ simultaneously:

1. **Division-algebra proper endoscopic vanishing**: In an elliptic endoscopic expansion indexed
   by a finite set $E$ with distinguished principal group `principal : E` and Kottwitz
   outer-automorphism constants satisfying `iotaCoeff principal = 1`, splitting off `principal`
   decomposes `totalStabilizedTrace j` into the principal contribution plus
   `properEndoscopicRemainder j`. Whenever local endoscopic orbital transfers at an auxiliary
   division-algebra place vanish on every proper endoscopic datum (`∀ e ≠ principal, ramFactor e
   = 0`), `properEndoscopicRemainder j = 0` for all $j \in \mathbb{N}$, collapsing the stabilized
   trace to the principal group alone.
2. **Single-place and multi-place Hecke spectral projectors**: Given a finite admissible spectral
   trace decomposition `spectralSum t j` over the commuting unramified Hecke polynomial algebra
   `MvPolynomial Ω K`, single-place Lagrange basis polynomials isolate eigenconstituents whenever
   a single place $v \in \Omega$ separates eigenvalues, while the multivariate product projector
   over varying separating places $v_\pi \in \Omega$ evaluates to $1$ on $\pi_0$ and $0$ on every
   $\pi \neq \pi_0$ without requiring any single place (or any single scalar operator over small
   finite fields) to separate the spectrum simultaneously.

## Main declarations

* `ShinEndoscopicTrace.EndoscopicExpansion`: elliptic endoscopic trace expansion over a
  commutative ring with principal datum normalization `iotaCoeff principal = 1`.
* `ShinEndoscopicTrace.EndoscopicExpansion.totalStabilizedTrace`,
  `ShinEndoscopicTrace.EndoscopicExpansion.properEndoscopicRemainder`: total stabilized trace sum
  and proper endoscopic remainder at Frobenius exponent $j \in \mathbb{N}$.
* `ShinEndoscopicTrace.EndoscopicExpansion.totalStabilizedTrace_eq_add_properEndoscopicRemainder`,
  `ShinEndoscopicTrace.EndoscopicExpansion.properEndoscopicRemainder_eq_zero_of_ramFactor_eq_zero`,
  `ShinEndoscopicTrace.EndoscopicExpansion.totalStabilizedTrace_eq_principal_of_ramFactor_eq_zero`:
  principal-plus-remainder splitting and Shin's division-algebra endoscopic vanishing theorem.
* `ShinEndoscopicTrace.kottwitzIota`,
  `ShinEndoscopicTrace.EndoscopicExpansion.ofKottwitzWeights`: rational Kottwitz
  outer-automorphism constants $\iota(G, H) = \tau(G) / (\tau(H) \cdot |\mathrm{Out}(H)|)$ and
  their automatic principal normalization.
* `ShinEndoscopicTrace.SpectralDecomposition`: finite admissible spectral trace decomposition
  equipped with away-from-$S$ spherical Hecke eigenvalue systems and local Satake traces.
* `ShinEndoscopicTrace.SpectralDecomposition.singlePlaceLagrangePoly`,
  `ShinEndoscopicTrace.SpectralDecomposition.singlePlaceProjector`,
  `ShinEndoscopicTrace.SpectralDecomposition.spectralSum_singlePlaceProjector`: univariate
  Lagrange interpolating polynomials and single-place spectral isolation.
* `ShinEndoscopicTrace.SpectralDecomposition.elementaryHeckeFactor`,
  `ShinEndoscopicTrace.SpectralDecomposition.multiPlaceProjectorWith`,
  `ShinEndoscopicTrace.SpectralDecomposition.multiPlaceProjector`,
  `ShinEndoscopicTrace.SpectralDecomposition.spectralSum_multiPlaceProjector`,
  `ShinEndoscopicTrace.SpectralDecomposition.stabilized_principal_eq_isolated_satake`:
  multivariate product projectors, simultaneous spectral isolation across all $j \in \mathbb{N}$,
  spectral rigidity, and combined endoscopic-to-spectral isolation.
* `ShinEndoscopicTrace.u3DivisionExpansion`, `ShinEndoscopicTrace.u2SplitExpansion`,
  `ShinEndoscopicTrace.u2QuaternionExpansion`, `ShinEndoscopicTrace.threeEigenformDecomp`,
  `ShinEndoscopicTrace.f2ThreeEigenformDecomp`: concrete ground instances and hypothesis
  sharpness counterexamples over $\mathbb{Q}$ and $\mathbb{F}_2$.

## Source correspondence

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), 373-444, Sections 7 and 19.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) 173 (2011), 1645-1741, Sections 4.3-4.5 and 5.2.
-/

@[expose] public section

namespace ShinEndoscopicTrace

open Polynomial

universe u v w

/-! ### Elliptic Endoscopic Trace Expansions -/

section EndoscopicExpansionBasic

/-- An elliptic endoscopic trace expansion over a commutative ring `R` indexed by `E`, consisting
of a distinguished `principal` endoscopic datum representing the ambient reductive group $G$,
Kottwitz outer-automorphism constants `iotaCoeff` normalized by `iotaCoeff principal = 1`, local
endoscopic orbital transfer factors `ramFactor` at an auxiliary ramified or division-algebra
place, away-from-$p$ unramified orbital factors `awayFactor`, and at-$p$ twisted local
Frobenius-Satake traces `localFactor`. -/
@[ext]
structure EndoscopicExpansion (E : Type u) (R : Type v) [CommRing R] where
  /-- The distinguished index representing the principal endoscopic group $G$. -/
  principal : E
  /-- Kottwitz outer-automorphism stabilization weight $\iota(G, H)$ for each $H \in E$. -/
  iotaCoeff : E → R
  /-- Principal normalization $\iota(G, G) = 1$. -/
  iotaCoeff_principal : iotaCoeff principal = 1
  /-- Local endoscopic orbital transfer factor at the designated division-algebra place. -/
  ramFactor : E → R
  /-- Product of unramified away-from-$p$ endoscopic orbital transfer factors. -/
  awayFactor : E → R
  /-- Transferred local stable trace at $p$ indexed by Frobenius exponent $j \in \mathbb{N}$. -/
  localFactor : E → ℕ → R

namespace EndoscopicExpansion

variable {E : Type u} {R : Type v} [CommRing R]

@[scoped simp]
theorem iotaCoeff_principal_eq (exp : EndoscopicExpansion E R) :
    exp.iotaCoeff exp.principal = 1 :=
  exp.iotaCoeff_principal

/-- Individual stabilized trace summand attached to endoscopic index `e` and Frobenius exponent
`j`. -/
def term (exp : EndoscopicExpansion E R) (e : E) (j : ℕ) : R :=
  exp.iotaCoeff e * exp.ramFactor e * exp.awayFactor e * exp.localFactor e j

theorem term_def (exp : EndoscopicExpansion E R) (e : E) (j : ℕ) :
    exp.term e j = exp.iotaCoeff e * exp.ramFactor e * exp.awayFactor e * exp.localFactor e j :=
  rfl

/-- Contribution of the distinguished principal endoscopic group $G$ at Frobenius exponent `j`,
simplified using $\iota(G, G) = 1$. -/
def principalContribution (exp : EndoscopicExpansion E R) (j : ℕ) : R :=
  exp.ramFactor exp.principal * exp.awayFactor exp.principal * exp.localFactor exp.principal j

theorem principalContribution_def (exp : EndoscopicExpansion E R) (j : ℕ) :
    exp.principalContribution j =
      exp.ramFactor exp.principal * exp.awayFactor exp.principal *
        exp.localFactor exp.principal j :=
  rfl

@[scoped simp]
theorem term_principal (exp : EndoscopicExpansion E R) (j : ℕ) :
    exp.term exp.principal j = exp.principalContribution j := by
  rw [term_def, principalContribution_def, exp.iotaCoeff_principal, one_mul]

section FintypeSums

variable [Fintype E]

/-- Total stabilized endoscopic trace at Frobenius exponent `j`, summing over all elliptic
endoscopic indices `e : E`. -/
def totalStabilizedTrace (exp : EndoscopicExpansion E R) (j : ℕ) : R :=
  ∑ e : E, exp.iotaCoeff e * exp.ramFactor e * exp.awayFactor e * exp.localFactor e j

theorem totalStabilizedTrace_def (exp : EndoscopicExpansion E R) (j : ℕ) :
    exp.totalStabilizedTrace j =
      ∑ e : E, exp.iotaCoeff e * exp.ramFactor e * exp.awayFactor e * exp.localFactor e j :=
  rfl

section DecidableRemainder

variable [DecidableEq E]

/-- Sum of all proper elliptic endoscopic contributions ($e \neq \text{principal}$) at Frobenius
exponent `j`. -/
def properEndoscopicRemainder (exp : EndoscopicExpansion E R) (j : ℕ) : R :=
  ∑ e ∈ Finset.univ.erase exp.principal,
    exp.iotaCoeff e * exp.ramFactor e * exp.awayFactor e * exp.localFactor e j

theorem properEndoscopicRemainder_def (exp : EndoscopicExpansion E R) (j : ℕ) :
    exp.properEndoscopicRemainder j =
      ∑ e ∈ Finset.univ.erase exp.principal,
        exp.iotaCoeff e * exp.ramFactor e * exp.awayFactor e * exp.localFactor e j :=
  rfl

/-- Principal-plus-remainder decomposition of the total stabilized trace: isolating the
distinguished principal group $G$ and applying $\iota(G, G) = 1$ splits `totalStabilizedTrace j`
into the principal product plus `properEndoscopicRemainder j`. -/
theorem totalStabilizedTrace_eq_add_properEndoscopicRemainder
    (exp : EndoscopicExpansion E R) (j : ℕ) :
    exp.totalStabilizedTrace j =
      exp.ramFactor exp.principal * exp.awayFactor exp.principal *
        exp.localFactor exp.principal j + exp.properEndoscopicRemainder j := by
  rw [totalStabilizedTrace_def, properEndoscopicRemainder_def]
  have hmem : exp.principal ∈ (Finset.univ : Finset E) := Finset.mem_univ exp.principal
  rw [← Finset.add_sum_erase Finset.univ _ hmem, exp.iotaCoeff_principal, one_mul]

/-- Variant of `totalStabilizedTrace_eq_add_properEndoscopicRemainder` written in terms of
`principalContribution`. -/
theorem totalStabilizedTrace_eq_principalContribution_add
    (exp : EndoscopicExpansion E R) (j : ℕ) :
    exp.totalStabilizedTrace j =
      exp.principalContribution j + exp.properEndoscopicRemainder j := by
  rw [principalContribution_def]
  exact exp.totalStabilizedTrace_eq_add_properEndoscopicRemainder j

/-- The proper endoscopic remainder equals the difference between the total stabilized trace and
the principal contribution. -/
theorem properEndoscopicRemainder_eq_sub (exp : EndoscopicExpansion E R) (j : ℕ) :
    exp.properEndoscopicRemainder j =
      exp.totalStabilizedTrace j - exp.principalContribution j := by
  rw [exp.totalStabilizedTrace_eq_principalContribution_add j, add_sub_cancel_left]

/-- Exact collapse of `totalStabilizedTrace j` to `principalContribution j` is equivalent to
vanishing of `properEndoscopicRemainder j`. -/
theorem totalStabilizedTrace_eq_principalContribution_iff
    (exp : EndoscopicExpansion E R) (j : ℕ) :
    exp.totalStabilizedTrace j = exp.principalContribution j ↔
      exp.properEndoscopicRemainder j = 0 := by
  rw [exp.totalStabilizedTrace_eq_principalContribution_add j]
  constructor
  · intro h
    have hsub := congrArg (fun x ↦ x - exp.principalContribution j) h
    simpa [sub_self] using hsub
  · intro h
    rw [h, add_zero]

/-! ### Division-Algebra Endoscopic Vanishing Theorem -/

/-- Vanishing of the proper endoscopic remainder under local anisotropic or division-algebra
vanishing (Shin, 2011, Theorem 4.5 and Corollary 4.7): whenever `ramFactor e = 0` for every
proper endoscopic datum `e ≠ exp.principal`, the proper endoscopic remainder vanishes for all
Frobenius powers `j : ℕ`. -/
theorem properEndoscopicRemainder_eq_zero_of_ramFactor_eq_zero
    (exp : EndoscopicExpansion E R)
    (hram : ∀ e : E, e ≠ exp.principal → exp.ramFactor e = 0) (j : ℕ) :
    exp.properEndoscopicRemainder j = 0 := by
  rw [properEndoscopicRemainder_def]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [hram e (Finset.ne_of_mem_erase he), mul_zero, zero_mul, zero_mul]

/-- When `E` is a subsingleton (reductive groups admitting no proper elliptic endoscopic data),
`properEndoscopicRemainder j` vanishes identically for all `j : ℕ`. -/
theorem properEndoscopicRemainder_eq_zero_of_subsingleton [Subsingleton E]
    (exp : EndoscopicExpansion E R) (j : ℕ) :
    exp.properEndoscopicRemainder j = 0 := by
  refine exp.properEndoscopicRemainder_eq_zero_of_ramFactor_eq_zero ?_ j
  intro e he
  exact False.elim (he (Subsingleton.elim e exp.principal))

end DecidableRemainder

/-- Shin's division-algebra endoscopic vanishing theorem: if the local transfer factor
`ramFactor` at an auxiliary division-algebra place vanishes on every proper elliptic endoscopic
datum `e ≠ exp.principal`, then the total stabilized trace collapses to the single principal
group contribution for every Frobenius power `j : ℕ`. -/
theorem totalStabilizedTrace_eq_principal_of_ramFactor_eq_zero
    (exp : EndoscopicExpansion E R)
    (hram : ∀ e : E, e ≠ exp.principal → exp.ramFactor e = 0) (j : ℕ) :
    exp.totalStabilizedTrace j =
      exp.ramFactor exp.principal * exp.awayFactor exp.principal *
        exp.localFactor exp.principal j := by
  classical
  rw [exp.totalStabilizedTrace_eq_add_properEndoscopicRemainder j,
    exp.properEndoscopicRemainder_eq_zero_of_ramFactor_eq_zero hram j, add_zero]

end FintypeSums

/-- Explicit formula for `properEndoscopicRemainder` on a two-element endoscopic index set
`Fin 2` with `principal = 0`: the remainder reduces to the single $e = 1$ summand. -/
theorem properEndoscopicRemainder_fin_two (exp : EndoscopicExpansion (Fin 2) R)
    (hprin : exp.principal = 0) (j : ℕ) :
    exp.properEndoscopicRemainder j =
      exp.iotaCoeff 1 * exp.ramFactor 1 * exp.awayFactor 1 * exp.localFactor 1 j := by
  have herase : (Finset.univ : Finset (Fin 2)).erase exp.principal = {1} := by
    rw [hprin]
    ext x
    fin_cases x
    · simp
    · simp
  rw [properEndoscopicRemainder_def, herase, Finset.sum_singleton]

/-- Explicit two-term formula for `totalStabilizedTrace` on `Fin 2` when `principal = 0`. -/
theorem totalStabilizedTrace_fin_two (exp : EndoscopicExpansion (Fin 2) R)
    (hprin : exp.principal = 0) (j : ℕ) :
    exp.totalStabilizedTrace j =
      exp.ramFactor 0 * exp.awayFactor 0 * exp.localFactor 0 j +
        exp.iotaCoeff 1 * exp.ramFactor 1 * exp.awayFactor 1 * exp.localFactor 1 j := by
  rw [exp.totalStabilizedTrace_eq_add_properEndoscopicRemainder j,
    exp.properEndoscopicRemainder_fin_two hprin j, hprin]

end EndoscopicExpansion

end EndoscopicExpansionBasic

/-! ### Kottwitz Outer-Automorphism Weights -/

section KottwitzWeights

variable {E : Type u} {K : Type v} [Field K]

/-- Rational Kottwitz stabilization weight
$\iota(G, H) = \tau(G) / (\tau(H) \cdot |\mathrm{Out}_G(H)|)$ in a field `K`, computed from
Tamagawa numbers `tamagawa : E → ℕ` and outer-automorphism group orders `outerOrder : E → ℕ`. -/
def kottwitzIota (tamagawa outerOrder : E → ℕ) (principal e : E) : K :=
  (tamagawa principal : K) / ((tamagawa e : K) * (outerOrder e : K))

theorem kottwitzIota_def (tamagawa outerOrder : E → ℕ) (principal e : E) :
    kottwitzIota (K := K) tamagawa outerOrder principal e =
      (tamagawa principal : K) / ((tamagawa e : K) * (outerOrder e : K)) :=
  rfl

/-- Over a characteristic-zero field `K`, `kottwitzIota` automatically satisfies the principal
normalization `kottwitzIota tamagawa outerOrder principal principal = 1` whenever
`tamagawa principal ≠ 0` and `outerOrder principal = 1`. -/
theorem kottwitzIota_principal [CharZero K] (tamagawa outerOrder : E → ℕ) (principal : E)
    (htam : tamagawa principal ≠ 0) (hout : outerOrder principal = 1) :
    kottwitzIota (K := K) tamagawa outerOrder principal principal = 1 := by
  rw [kottwitzIota_def, hout, Nat.cast_one, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr htam)

/-- Over a characteristic-zero field `K`, `kottwitzIota` is nonzero whenever the Tamagawa numbers
and outer-automorphism group order are nonzero. -/
theorem kottwitzIota_ne_zero [CharZero K] (tamagawa outerOrder : E → ℕ)
    (principal e : E) (htamP : tamagawa principal ≠ 0) (htamE : tamagawa e ≠ 0)
    (houtE : outerOrder e ≠ 0) :
    kottwitzIota (K := K) tamagawa outerOrder principal e ≠ 0 := by
  rw [kottwitzIota_def]
  exact div_ne_zero (Nat.cast_ne_zero.mpr htamP)
    (mul_ne_zero (Nat.cast_ne_zero.mpr htamE) (Nat.cast_ne_zero.mpr houtE))

/-- Construct an `EndoscopicExpansion` over a characteristic-zero field `K` from Tamagawa
multiplicities `tamagawa` and outer-automorphism orders `outerOrder` satisfying
`tamagawa principal ≠ 0` and `outerOrder principal = 1`. -/
def EndoscopicExpansion.ofKottwitzWeights [CharZero K] (principal : E)
    (tamagawa outerOrder : E → ℕ) (htam : tamagawa principal ≠ 0)
    (hout : outerOrder principal = 1) (ramFactor awayFactor : E → K)
    (localFactor : E → ℕ → K) : EndoscopicExpansion E K where
  principal := principal
  iotaCoeff := kottwitzIota tamagawa outerOrder principal
  iotaCoeff_principal := kottwitzIota_principal tamagawa outerOrder principal htam hout
  ramFactor := ramFactor
  awayFactor := awayFactor
  localFactor := localFactor

@[scoped simp]
theorem EndoscopicExpansion.ofKottwitzWeights_iotaCoeff [CharZero K] (principal : E)
    (tamagawa outerOrder : E → ℕ) (htam : tamagawa principal ≠ 0)
    (hout : outerOrder principal = 1) (ramFactor awayFactor : E → K)
    (localFactor : E → ℕ → K) (e : E) :
    (EndoscopicExpansion.ofKottwitzWeights principal tamagawa outerOrder htam hout
      ramFactor awayFactor localFactor).iotaCoeff e =
      kottwitzIota tamagawa outerOrder principal e :=
  rfl

end KottwitzWeights

/-! ### Admissible Away-from-$S$ Hecke Spectral Decompositions -/

section SpectralDecompositionBasic

/-- Finite admissible away-from-$S$ spectral trace decomposition over a commutative ring `R`,
indexed by representation type `ι` and unramified place set `Ω`. Consists of a finite admissible
index set `specIdx : Finset ι`, multiplicity scalars `mult : ι → R`, away-from-$S$ spherical
Hecke eigenvalue assignments `heckeChar : ι → Ω → R`, and local Frobenius-Satake trace sequences
`localSatakeTrace : ι → ℕ → R`. -/
@[ext]
structure SpectralDecomposition (ι : Type u) (Ω : Type w) (R : Type v) [CommRing R] where
  /-- Finite set of admissible representations contributing at fixed level and weight. -/
  specIdx : Finset ι
  /-- Cohomological or automorphic multiplicity scalar $m(\pi) \in R$. -/
  mult : ι → R
  /-- Unramified away-from-$S$ spherical Hecke eigenvalue $\chi_\pi(T_v)$ at $v \in \Omega$. -/
  heckeChar : ι → Ω → R
  /-- Local Frobenius-Satake trace $\sigma(\pi, j)$ at $p$ for exponent $j \in \mathbb{N}$. -/
  localSatakeTrace : ι → ℕ → R

namespace SpectralDecomposition

variable {ι : Type u} {Ω : Type w} {R : Type v} [CommRing R]

/-- Canonical $R$-algebra homomorphism evaluating an away-from-$S$ Hecke polynomial
`t : MvPolynomial Ω R` on the spherical Hecke eigenvalues of `π`. -/
noncomputable def evalHecke (D : SpectralDecomposition ι Ω R) (π : ι) :
    MvPolynomial Ω R →ₐ[R] R :=
  MvPolynomial.aeval (D.heckeChar π)

theorem evalHecke_def (D : SpectralDecomposition ι Ω R) (π : ι) :
    D.evalHecke π = MvPolynomial.aeval (D.heckeChar π) :=
  rfl

@[scoped simp]
theorem evalHecke_X (D : SpectralDecomposition ι Ω R) (π : ι) (v : Ω) :
    D.evalHecke π (MvPolynomial.X v) = D.heckeChar π v :=
  MvPolynomial.aeval_X (D.heckeChar π) v

@[scoped simp]
theorem evalHecke_C (D : SpectralDecomposition ι Ω R) (π : ι) (c : R) :
    D.evalHecke π (MvPolynomial.C c) = c :=
  MvPolynomial.aeval_C (D.heckeChar π) c

/-- Finite admissible spectral trace sum attached to a Hecke polynomial `t : MvPolynomial Ω R`
and Frobenius exponent `j : ℕ`. -/
noncomputable def spectralSum (D : SpectralDecomposition ι Ω R)
    (t : MvPolynomial Ω R) (j : ℕ) : R :=
  ∑ π ∈ D.specIdx, D.mult π * D.evalHecke π t * D.localSatakeTrace π j

theorem spectralSum_def (D : SpectralDecomposition ι Ω R) (t : MvPolynomial Ω R) (j : ℕ) :
    D.spectralSum t j =
      ∑ π ∈ D.specIdx, D.mult π * D.evalHecke π t * D.localSatakeTrace π j :=
  rfl

@[scoped simp]
theorem spectralSum_zero (D : SpectralDecomposition ι Ω R) (j : ℕ) :
    D.spectralSum 0 j = 0 := by
  rw [spectralSum_def]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  rw [map_zero, mul_zero, zero_mul]

@[scoped simp]
theorem spectralSum_one (D : SpectralDecomposition ι Ω R) (j : ℕ) :
    D.spectralSum 1 j = ∑ π ∈ D.specIdx, D.mult π * D.localSatakeTrace π j := by
  rw [spectralSum_def]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [map_one, mul_one]

/-- Additivity of `spectralSum` in the Hecke operator polynomial `t`. -/
theorem spectralSum_add (D : SpectralDecomposition ι Ω R)
    (t₁ t₂ : MvPolynomial Ω R) (j : ℕ) :
    D.spectralSum (t₁ + t₂) j = D.spectralSum t₁ j + D.spectralSum t₂ j := by
  rw [spectralSum_def, spectralSum_def, spectralSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [map_add]
  ring

/-- Subtraction linearity of `spectralSum` in the Hecke operator polynomial `t`. -/
theorem spectralSum_sub (D : SpectralDecomposition ι Ω R)
    (t₁ t₂ : MvPolynomial Ω R) (j : ℕ) :
    D.spectralSum (t₁ - t₂) j = D.spectralSum t₁ j - D.spectralSum t₂ j := by
  rw [spectralSum_def, spectralSum_def, spectralSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [map_sub]
  ring

/-- Scalar linearity of `spectralSum` in the Hecke operator polynomial `t`. -/
theorem spectralSum_smul (D : SpectralDecomposition ι Ω R) (c : R)
    (t : MvPolynomial Ω R) (j : ℕ) :
    D.spectralSum (c • t) j = c * D.spectralSum t j := by
  rw [spectralSum_def, spectralSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, smul_eq_mul]
  ring

/-- Bundled $R$-linear functional $t \mapsto \mathcal{S}(t, j)$ on `MvPolynomial Ω R` at fixed
Frobenius exponent `j : ℕ`. -/
noncomputable def spectralLinearFunctional (D : SpectralDecomposition ι Ω R) (j : ℕ) :
    MvPolynomial Ω R →ₗ[R] R where
  toFun t := D.spectralSum t j
  map_add' t₁ t₂ := D.spectralSum_add t₁ t₂ j
  map_smul' c t := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact D.spectralSum_smul c t j

@[scoped simp]
theorem spectralLinearFunctional_apply (D : SpectralDecomposition ι Ω R) (j : ℕ)
    (t : MvPolynomial Ω R) :
    D.spectralLinearFunctional j t = D.spectralSum t j :=
  rfl

/-- Evaluation at a single generator `MvPolynomial.X v` recovers the trace weighted by
`D.heckeChar π v`. -/
theorem spectralSum_X (D : SpectralDecomposition ι Ω R) (v : Ω) (j : ℕ) :
    D.spectralSum (MvPolynomial.X v) j =
      ∑ π ∈ D.specIdx, D.mult π * D.heckeChar π v * D.localSatakeTrace π j := by
  rw [spectralSum_def]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [evalHecke_X]

/-- Realization of `spectralSum` inside any commutative $R$-algebra `H_alg` equipped with
spherical Hecke operators `heckeOp : Ω → H_alg` and $R$-algebra characters
`χ : ι → (H_alg →ₐ[R] R)` agreeing with `D.heckeChar` on the generators `heckeOp v`. -/
theorem spectralSum_realizeAlg {H_alg : Type*} [CommRing H_alg] [Algebra R H_alg]
    (D : SpectralDecomposition ι Ω R) (heckeOp : Ω → H_alg) (χ : ι → (H_alg →ₐ[R] R))
    (hcompat : ∀ π ∈ D.specIdx, ∀ v : Ω, χ π (heckeOp v) = D.heckeChar π v)
    (t : MvPolynomial Ω R) (j : ℕ) :
    (∑ π ∈ D.specIdx, D.mult π * χ π (MvPolynomial.aeval heckeOp t) * D.localSatakeTrace π j) =
      D.spectralSum t j := by
  rw [spectralSum_def]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  have hhom : (χ π).comp (MvPolynomial.aeval heckeOp) = D.evalHecke π := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, evalHecke_X, hcompat π hπ v]
  have heval : χ π (MvPolynomial.aeval heckeOp t) = D.evalHecke π t :=
    AlgHom.congr_fun hhom t
  rw [heval]

/-- General Kronecker-delta projector isolation principle: if `P : MvPolynomial Ω R` evaluates
to `1` on `π₀` and `0` on every `π ∈ D.specIdx` with `π ≠ π₀`, then for `π₀ ∈ D.specIdx` the
spectral sum `D.spectralSum P j` isolates `D.mult π₀ * D.localSatakeTrace π₀ j` simultaneously
for all `j : ℕ`. -/
theorem spectralSum_of_projector_on_specIdx
    (D : SpectralDecomposition ι Ω R) {π₀ : ι} (hπ₀ : π₀ ∈ D.specIdx)
    (P : MvPolynomial Ω R) (hself : D.evalHecke π₀ P = 1)
    (hne : ∀ π ∈ D.specIdx, π ≠ π₀ → D.evalHecke π P = 0) (j : ℕ) :
    D.spectralSum P j = D.mult π₀ * D.localSatakeTrace π₀ j := by
  classical
  rw [spectralSum_def, ← Finset.add_sum_erase D.specIdx _ hπ₀, hself, mul_one]
  have hrest : (∑ π ∈ D.specIdx.erase π₀,
      D.mult π * D.evalHecke π P * D.localSatakeTrace π j) = 0 := by
    refine Finset.sum_eq_zero fun π hπ ↦ ?_
    rw [hne π (Finset.mem_of_mem_erase hπ) (Finset.ne_of_mem_erase hπ), mul_zero, zero_mul]
  rw [hrest, add_zero]

/-- Companion outside-spectrum vanishing: if `π₀ ∉ D.specIdx` and `P` vanishes on all
`π ∈ D.specIdx` with `π ≠ π₀`, then `D.spectralSum P j = 0` for all `j : ℕ`. -/
theorem spectralSum_eq_zero_of_notMem_of_projector (D : SpectralDecomposition ι Ω R)
    {π₀ : ι} (hπ₀ : π₀ ∉ D.specIdx) (P : MvPolynomial Ω R)
    (hne : ∀ π ∈ D.specIdx, π ≠ π₀ → D.evalHecke π P = 0) (j : ℕ) :
    D.spectralSum P j = 0 := by
  rw [spectralSum_def]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  have hneq : π ≠ π₀ := fun heq ↦ hπ₀ (heq ▸ hπ)
  rw [hne π hπ hneq, mul_zero, zero_mul]

end SpectralDecomposition

end SpectralDecompositionBasic

/-! ### Single-Place Lagrange Interpolation Projectors -/

section SinglePlaceLagrange

/-- Canonical $R$-algebra embedding sending a univariate polynomial $P \in R[X]$ to
$P(T_v) \in R[\{T_w\}_{w \in \Omega}]$ at a chosen unramified place `v : Ω`. -/
noncomputable def singlePlaceAlgHom (R : Type v) [CommSemiring R] {Ω : Type w} (v : Ω) :
    Polynomial R →ₐ[R] MvPolynomial Ω R :=
  Polynomial.aeval (MvPolynomial.X v)

@[scoped simp]
theorem singlePlaceAlgHom_X (R : Type v) [CommSemiring R] {Ω : Type w} (v : Ω) :
    singlePlaceAlgHom R v Polynomial.X = MvPolynomial.X v :=
  Polynomial.aeval_X (MvPolynomial.X v)

@[scoped simp]
theorem singlePlaceAlgHom_C (R : Type v) [CommSemiring R] {Ω : Type w} (v : Ω) (c : R) :
    singlePlaceAlgHom R v (Polynomial.C c) = MvPolynomial.C c := by
  rw [singlePlaceAlgHom, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]

namespace SpectralDecomposition

variable {ι : Type u} {Ω : Type w} {K : Type v} [Field K]

/-- Evaluating `singlePlaceAlgHom K v P` under `D.evalHecke π` agrees with univariate polynomial
evaluation `P.eval (D.heckeChar π v)`. -/
theorem evalHecke_singlePlaceAlgHom (D : SpectralDecomposition ι Ω K) (v : Ω) (π : ι)
    (P : Polynomial K) :
    D.evalHecke π (singlePlaceAlgHom K v P) = P.eval (D.heckeChar π v) := by
  rw [singlePlaceAlgHom, evalHecke_def]
  have hcomp :
      (MvPolynomial.aeval (D.heckeChar π)) (Polynomial.aeval (MvPolynomial.X v) P) =
        Polynomial.aeval (MvPolynomial.aeval (D.heckeChar π) (MvPolynomial.X v)) P :=
    (Polynomial.aeval_algHom_apply (MvPolynomial.aeval (D.heckeChar π))
      (MvPolynomial.X v) P).symm
  rw [hcomp, MvPolynomial.aeval_X]
  exact congrFun (Polynomial.coe_aeval_eq_eval (D.heckeChar π v)) P

/-- Univariate Lagrange basis polynomial $P_{\pi_0, v} \in K[X]$ interpolating `1` at
`D.heckeChar π₀ v` and `0` at `D.heckeChar π v` for `π ∈ D.specIdx \ {π₀}`. -/
noncomputable def singlePlaceLagrangePoly [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (v : Ω) (π₀ : ι) : Polynomial K :=
  Lagrange.basis D.specIdx (fun π ↦ D.heckeChar π v) π₀

theorem singlePlaceLagrangePoly_def [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (v : Ω) (π₀ : ι) :
    D.singlePlaceLagrangePoly v π₀ =
      Lagrange.basis D.specIdx (fun π ↦ D.heckeChar π v) π₀ :=
  rfl

/-- Explicit product-of-basis-divisors polynomial at a single place `v`, isolating `π₀` whenever
`D.heckeChar π v ≠ D.heckeChar π₀ v` for all `π ∈ D.specIdx` with `π ≠ π₀`, even if
`π ↦ D.heckeChar π v` fails to be globally injective away from `π₀`. -/
noncomputable def singlePlaceTargetPoly [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (v : Ω) (π₀ : ι) : Polynomial K :=
  ∏ π ∈ D.specIdx.erase π₀, Lagrange.basisDivisor (D.heckeChar π₀ v) (D.heckeChar π v)

/-- Pointwise self-evaluation of `singlePlaceTargetPoly`: if `v` separates `π₀` from every other
element of `D.specIdx`, then `singlePlaceTargetPoly` evaluates to `1` at `D.heckeChar π₀ v`. -/
theorem singlePlaceTargetPoly_eval_self [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (v : Ω) {π₀ : ι}
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ → D.heckeChar π v ≠ D.heckeChar π₀ v) :
    (D.singlePlaceTargetPoly v π₀).eval (D.heckeChar π₀ v) = 1 := by
  rw [singlePlaceTargetPoly, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun π hπ ↦ ?_
  exact Lagrange.eval_basisDivisor_left_of_ne
    (hsep π (Finset.mem_of_mem_erase hπ) (Finset.ne_of_mem_erase hπ)).symm

/-- Off-diagonal evaluation of `singlePlaceTargetPoly`: vanishes at `D.heckeChar π v` for every
`π ∈ D.specIdx` with `π ≠ π₀`. -/
theorem singlePlaceTargetPoly_eval_of_ne [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (v : Ω) {π₀ π : ι}
    (hπ : π ∈ D.specIdx) (hne : π ≠ π₀) :
    (D.singlePlaceTargetPoly v π₀).eval (D.heckeChar π v) = 0 := by
  rw [singlePlaceTargetPoly, Polynomial.eval_prod]
  have hmem : π ∈ D.specIdx.erase π₀ := Finset.mem_erase.mpr ⟨hne, hπ⟩
  rw [← Finset.mul_prod_erase (D.specIdx.erase π₀) _ hmem,
    Lagrange.eval_basisDivisor_right, zero_mul]

/-- When `π ↦ D.heckeChar π v` is injective on `D.specIdx`, the univariate Lagrange polynomial
`singlePlaceLagrangePoly` evaluates to `1` at `D.heckeChar π₀ v` for every `π₀ ∈ D.specIdx`. -/
theorem singlePlaceLagrangePoly_eval_self [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {v : Ω}
    (hinj : Set.InjOn (fun π ↦ D.heckeChar π v) D.specIdx) {π₀ : ι}
    (hπ₀ : π₀ ∈ D.specIdx) :
    (D.singlePlaceLagrangePoly v π₀).eval (D.heckeChar π₀ v) = 1 := by
  rw [singlePlaceLagrangePoly_def]
  exact Lagrange.eval_basis_self hinj hπ₀

/-- Off-diagonal vanishing of `singlePlaceLagrangePoly`: for every `π ∈ D.specIdx` with
`π ≠ π₀`, `(D.singlePlaceLagrangePoly v π₀).eval (D.heckeChar π v) = 0`. -/
theorem singlePlaceLagrangePoly_eval_of_ne [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (v : Ω) {π₀ π : ι}
    (hπ : π ∈ D.specIdx) (hne : π ≠ π₀) :
    (D.singlePlaceLagrangePoly v π₀).eval (D.heckeChar π v) = 0 := by
  rw [singlePlaceLagrangePoly_def]
  exact Lagrange.eval_basis_of_ne (v := fun π' ↦ D.heckeChar π' v) hne.symm hπ

/-- Degree bound for `singlePlaceLagrangePoly` at an injective place `v`. -/
theorem singlePlaceLagrangePoly_natDegree [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {v : Ω}
    (hinj : Set.InjOn (fun π ↦ D.heckeChar π v) D.specIdx) {π₀ : ι}
    (hπ₀ : π₀ ∈ D.specIdx) :
    (D.singlePlaceLagrangePoly v π₀).natDegree = D.specIdx.card - 1 := by
  rw [singlePlaceLagrangePoly_def]
  exact Lagrange.natDegree_basis hinj hπ₀

/-- Partition of unity for `singlePlaceLagrangePoly` in `K[X]` when `D.specIdx` is nonempty and
separated by `v`. -/
theorem sum_singlePlaceLagrangePoly_eq_one [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {v : Ω}
    (hinj : Set.InjOn (fun π ↦ D.heckeChar π v) D.specIdx)
    (hne : D.specIdx.Nonempty) :
    (∑ π ∈ D.specIdx, D.singlePlaceLagrangePoly v π) = 1 := by
  simp only [singlePlaceLagrangePoly_def]
  exact Lagrange.sum_basis hinj hne

/-- Single-place Hecke projector in `MvPolynomial Ω K` obtained by substituting `T_v` into
`singlePlaceLagrangePoly`. -/
noncomputable def singlePlaceProjector [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (v : Ω) (π₀ : ι) : MvPolynomial Ω K :=
  singlePlaceAlgHom K v (D.singlePlaceLagrangePoly v π₀)

/-- Single-place target projector in `MvPolynomial Ω K` obtained from `singlePlaceTargetPoly`,
requiring separation only from `π₀`. -/
noncomputable def singlePlaceTargetProjector [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (v : Ω) (π₀ : ι) : MvPolynomial Ω K :=
  singlePlaceAlgHom K v (D.singlePlaceTargetPoly v π₀)

/-- Evaluation of `singlePlaceProjector` at `π₀` equals `1` when `v` is injective on
`D.specIdx`. -/
theorem evalHecke_singlePlaceProjector_self [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {v : Ω}
    (hinj : Set.InjOn (fun π ↦ D.heckeChar π v) D.specIdx) {π₀ : ι}
    (hπ₀ : π₀ ∈ D.specIdx) :
    D.evalHecke π₀ (D.singlePlaceProjector v π₀) = 1 := by
  rw [singlePlaceProjector, D.evalHecke_singlePlaceAlgHom v π₀]
  exact D.singlePlaceLagrangePoly_eval_self hinj hπ₀

/-- Evaluation of `singlePlaceProjector` at `π ≠ π₀` in `D.specIdx` equals `0`. -/
theorem evalHecke_singlePlaceProjector_of_ne [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (v : Ω) {π₀ π : ι}
    (hπ : π ∈ D.specIdx) (hne : π ≠ π₀) :
    D.evalHecke π (D.singlePlaceProjector v π₀) = 0 := by
  rw [singlePlaceProjector, D.evalHecke_singlePlaceAlgHom v π]
  exact D.singlePlaceLagrangePoly_eval_of_ne v hπ hne

/-- Single-place Lagrange spectral isolation: when a single place `v : Ω` separates all
eigenvalues on `D.specIdx`, applying `singlePlaceProjector v π₀` isolates
`D.mult π₀ * D.localSatakeTrace π₀ j` across all Frobenius exponents `j : ℕ`. -/
theorem spectralSum_singlePlaceProjector [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {v : Ω}
    (hinj : Set.InjOn (fun π ↦ D.heckeChar π v) D.specIdx) {π₀ : ι}
    (hπ₀ : π₀ ∈ D.specIdx) (j : ℕ) :
    D.spectralSum (D.singlePlaceProjector v π₀) j =
      D.mult π₀ * D.localSatakeTrace π₀ j := by
  refine D.spectralSum_of_projector_on_specIdx hπ₀ (D.singlePlaceProjector v π₀)
    (D.evalHecke_singlePlaceProjector_self hinj hπ₀) ?_ j
  intro π hπ hne
  exact D.evalHecke_singlePlaceProjector_of_ne v hπ hne

/-- Pointwise single-place spectral isolation around `π₀`: even without global injectivity on
`D.specIdx`, if a single place `v` separates `π₀` from every `π ∈ D.specIdx` with `π ≠ π₀`, then
`singlePlaceTargetProjector v π₀` isolates `D.mult π₀ * D.localSatakeTrace π₀ j` for all `j`. -/
theorem spectralSum_singlePlaceTargetProjector [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {v : Ω} {π₀ : ι} (hπ₀ : π₀ ∈ D.specIdx)
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ → D.heckeChar π v ≠ D.heckeChar π₀ v) (j : ℕ) :
    D.spectralSum (D.singlePlaceTargetProjector v π₀) j =
      D.mult π₀ * D.localSatakeTrace π₀ j := by
  refine D.spectralSum_of_projector_on_specIdx hπ₀ (D.singlePlaceTargetProjector v π₀) ?_ ?_ j
  · rw [singlePlaceTargetProjector, D.evalHecke_singlePlaceAlgHom v π₀]
    exact D.singlePlaceTargetPoly_eval_self v hsep
  · intro π hπ hne
    rw [singlePlaceTargetProjector, D.evalHecke_singlePlaceAlgHom v π]
    exact D.singlePlaceTargetPoly_eval_of_ne v hπ hne

/-- Partition of unity for `singlePlaceProjector` in `MvPolynomial Ω K` when `v` separates a
nonempty `D.specIdx`. -/
theorem sum_singlePlaceProjector_eq_one [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {v : Ω}
    (hinj : Set.InjOn (fun π ↦ D.heckeChar π v) D.specIdx)
    (hne : D.specIdx.Nonempty) :
    (∑ π ∈ D.specIdx, D.singlePlaceProjector v π) = 1 := by
  simp only [singlePlaceProjector]
  rw [← map_sum, D.sum_singlePlaceLagrangePoly_eq_one hinj hne, map_one]

end SpectralDecomposition

end SinglePlaceLagrange

/-! ### Multi-Place Hecke Product Projectors and Spectral Isolation -/

section MultiPlaceProjectors

namespace SpectralDecomposition

variable {ι : Type u} {Ω : Type w} {K : Type v} [Field K]

/-- Non-vanishing of the eigenvalue difference denominator `D.heckeChar π₀ v - D.heckeChar π v`
whenever `D.heckeChar π v ≠ D.heckeChar π₀ v`. -/
theorem heckeChar_sub_ne_zero (D : SpectralDecomposition ι Ω K) {v : Ω} {π₀ π : ι}
    (hne : D.heckeChar π v ≠ D.heckeChar π₀ v) :
    D.heckeChar π₀ v - D.heckeChar π v ≠ 0 :=
  sub_ne_zero.mpr hne.symm

/-- Elementary normalized linear Hecke factor
$(T_v - \chi_\pi(v)) / (\chi_{\pi_0}(v) - \chi_\pi(v)) \in K[\{T_w\}_{w \in \Omega}]$
separating target representation `π₀` from competing representation `π` at place `v`. -/
noncomputable def elementaryHeckeFactor (D : SpectralDecomposition ι Ω K)
    (v : Ω) (π₀ π : ι) : MvPolynomial Ω K :=
  MvPolynomial.C (D.heckeChar π₀ v - D.heckeChar π v)⁻¹ *
    (MvPolynomial.X v - MvPolynomial.C (D.heckeChar π v))

theorem elementaryHeckeFactor_def (D : SpectralDecomposition ι Ω K)
    (v : Ω) (π₀ π : ι) :
    D.elementaryHeckeFactor v π₀ π =
      MvPolynomial.C (D.heckeChar π₀ v - D.heckeChar π v)⁻¹ *
        (MvPolynomial.X v - MvPolynomial.C (D.heckeChar π v)) :=
  rfl

/-- Evaluation formula for `elementaryHeckeFactor` under any character `D.evalHecke π'`. -/
theorem evalHecke_elementaryHeckeFactor_apply (D : SpectralDecomposition ι Ω K)
    (v : Ω) (π₀ π π' : ι) :
    D.evalHecke π' (D.elementaryHeckeFactor v π₀ π) =
      (D.heckeChar π₀ v - D.heckeChar π v)⁻¹ * (D.heckeChar π' v - D.heckeChar π v) := by
  rw [elementaryHeckeFactor_def, map_mul, map_sub, evalHecke_C, evalHecke_X, evalHecke_C]

/-- When `D.heckeChar π v ≠ D.heckeChar π₀ v`, the elementary Hecke factor evaluates to `1` at
the target representation `π₀`. -/
theorem evalHecke_elementaryHeckeFactor_self (D : SpectralDecomposition ι Ω K)
    {v : Ω} {π₀ π : ι} (hne : D.heckeChar π v ≠ D.heckeChar π₀ v) :
    D.evalHecke π₀ (D.elementaryHeckeFactor v π₀ π) = 1 := by
  rw [D.evalHecke_elementaryHeckeFactor_apply v π₀ π π₀]
  exact inv_mul_cancel₀ (D.heckeChar_sub_ne_zero hne)

/-- The elementary Hecke factor at `(v, π₀, π)` evaluates to `0` at `π`. -/
@[scoped simp]
theorem evalHecke_elementaryHeckeFactor_right (D : SpectralDecomposition ι Ω K)
    (v : Ω) (π₀ π : ι) :
    D.evalHecke π (D.elementaryHeckeFactor v π₀ π) = 0 := by
  rw [D.evalHecke_elementaryHeckeFactor_apply v π₀ π π, sub_self, mul_zero]

/-- Multi-place Hecke product projector in `MvPolynomial Ω K` formed from an explicit place
selector `sepPlace : ι → Ω` assigning to each `π ∈ D.specIdx \ {π₀}` a separating place:
$\prod_{\pi \in \Sigma \setminus \{\pi_0\}}
  (T_{v_\pi} - \chi_\pi(v_\pi)) / (\chi_{\pi_0}(v_\pi) - \chi_\pi(v_\pi))$. -/
noncomputable def multiPlaceProjectorWith [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (π₀ : ι) (sepPlace : ι → Ω) : MvPolynomial Ω K :=
  ∏ π ∈ D.specIdx.erase π₀, D.elementaryHeckeFactor (sepPlace π) π₀ π

theorem multiPlaceProjectorWith_def [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (π₀ : ι) (sepPlace : ι → Ω) :
    D.multiPlaceProjectorWith π₀ sepPlace =
      ∏ π ∈ D.specIdx.erase π₀, D.elementaryHeckeFactor (sepPlace π) π₀ π :=
  rfl

/-- Self-evaluation of `multiPlaceProjectorWith`: if `sepPlace π` separates `π` from `π₀` for
every `π ∈ D.specIdx` with `π ≠ π₀`, then `multiPlaceProjectorWith` evaluates to `1` on `π₀`. -/
theorem evalHecke_multiPlaceProjectorWith_self [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {π₀ : ι} {sepPlace : ι → Ω}
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ →
      D.heckeChar π (sepPlace π) ≠ D.heckeChar π₀ (sepPlace π)) :
    D.evalHecke π₀ (D.multiPlaceProjectorWith π₀ sepPlace) = 1 := by
  rw [multiPlaceProjectorWith_def, map_prod]
  refine Finset.prod_eq_one fun π hπ ↦ ?_
  exact D.evalHecke_elementaryHeckeFactor_self
    (hsep π (Finset.mem_of_mem_erase hπ) (Finset.ne_of_mem_erase hπ))

/-- Off-diagonal vanishing of `multiPlaceProjectorWith`: evaluates to `0` on every
`π ∈ D.specIdx` with `π ≠ π₀`. -/
theorem evalHecke_multiPlaceProjectorWith_of_ne [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {π₀ π : ι} (sepPlace : ι → Ω)
    (hπ : π ∈ D.specIdx) (hne : π ≠ π₀) :
    D.evalHecke π (D.multiPlaceProjectorWith π₀ sepPlace) = 0 := by
  rw [multiPlaceProjectorWith_def, map_prod]
  have hmem : π ∈ D.specIdx.erase π₀ := Finset.mem_erase.mpr ⟨hne, hπ⟩
  rw [← Finset.mul_prod_erase (D.specIdx.erase π₀) _ hmem,
    D.evalHecke_elementaryHeckeFactor_right (sepPlace π) π₀ π, zero_mul]

/-- Exact spectral isolation for `multiPlaceProjectorWith`: isolates
`D.mult π₀ * D.localSatakeTrace π₀ j` for every Frobenius power `j : ℕ`. -/
theorem spectralSum_multiPlaceProjectorWith [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {π₀ : ι} (hπ₀ : π₀ ∈ D.specIdx)
    {sepPlace : ι → Ω}
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ →
      D.heckeChar π (sepPlace π) ≠ D.heckeChar π₀ (sepPlace π))
    (j : ℕ) :
    D.spectralSum (D.multiPlaceProjectorWith π₀ sepPlace) j =
      D.mult π₀ * D.localSatakeTrace π₀ j := by
  refine D.spectralSum_of_projector_on_specIdx hπ₀ (D.multiPlaceProjectorWith π₀ sepPlace)
    (D.evalHecke_multiPlaceProjectorWith_self hsep) ?_ j
  intro π hπ hne
  exact D.evalHecke_multiPlaceProjectorWith_of_ne sepPlace hπ hne

/-- Multi-place Hecke product projector in `MvPolynomial Ω K` constructed from the existential
separation condition `∀ π ∈ D.specIdx, π ≠ π₀ → ∃ v, heckeChar π v ≠ heckeChar π₀ v` without
requiring `Ω` to be inhabited when `D.specIdx.erase π₀ = ∅`. -/
noncomputable def multiPlaceProjector [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (π₀ : ι)
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ → ∃ v : Ω, D.heckeChar π v ≠ D.heckeChar π₀ v) :
    MvPolynomial Ω K :=
  ∏ π ∈ (D.specIdx.erase π₀).attach,
    D.elementaryHeckeFactor
      (Classical.choose (hsep π.1 (Finset.mem_of_mem_erase π.2) (Finset.ne_of_mem_erase π.2)))
      π₀ π.1

/-- Self-evaluation of `multiPlaceProjector`: evaluates to `1` on the target `π₀`. -/
theorem evalHecke_multiPlaceProjector_self [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (π₀ : ι)
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ → ∃ v : Ω, D.heckeChar π v ≠ D.heckeChar π₀ v) :
    D.evalHecke π₀ (D.multiPlaceProjector π₀ hsep) = 1 := by
  rw [multiPlaceProjector, map_prod]
  refine Finset.prod_eq_one fun π _ ↦ ?_
  exact D.evalHecke_elementaryHeckeFactor_self
    (Classical.choose_spec (hsep π.1 (Finset.mem_of_mem_erase π.2) (Finset.ne_of_mem_erase π.2)))

/-- Off-diagonal vanishing of `multiPlaceProjector`: evaluates to `0` on every `π ∈ D.specIdx`
with `π ≠ π₀`. -/
theorem evalHecke_multiPlaceProjector_of_ne [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) (π₀ : ι)
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ → ∃ v : Ω, D.heckeChar π v ≠ D.heckeChar π₀ v)
    {π : ι} (hπ : π ∈ D.specIdx) (hne : π ≠ π₀) :
    D.evalHecke π (D.multiPlaceProjector π₀ hsep) = 0 := by
  rw [multiPlaceProjector, map_prod]
  let u : {x // x ∈ D.specIdx.erase π₀} := ⟨π, Finset.mem_erase.mpr ⟨hne, hπ⟩⟩
  have hu : u ∈ (D.specIdx.erase π₀).attach := Finset.mem_attach _ u
  rw [← Finset.mul_prod_erase (D.specIdx.erase π₀).attach _ hu,
    D.evalHecke_elementaryHeckeFactor_right _ π₀ π, zero_mul]

/-- Exact multi-place spectral isolation: even when no single place `v : Ω` separates all
`π ∈ D.specIdx` simultaneously, pairwise separation from `π₀ ∈ D.specIdx` across varying places
suffices for `multiPlaceProjector` to isolate `D.mult π₀ * D.localSatakeTrace π₀ j` for every
Frobenius power `j : ℕ`. -/
theorem spectralSum_multiPlaceProjector [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {π₀ : ι} (hπ₀ : π₀ ∈ D.specIdx)
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ → ∃ v : Ω, D.heckeChar π v ≠ D.heckeChar π₀ v) (j : ℕ) :
    D.spectralSum (D.multiPlaceProjector π₀ hsep) j = D.mult π₀ * D.localSatakeTrace π₀ j := by
  refine D.spectralSum_of_projector_on_specIdx hπ₀ (D.multiPlaceProjector π₀ hsep)
    (D.evalHecke_multiPlaceProjector_self π₀ hsep) ?_ j
  intro π hπ hne
  exact D.evalHecke_multiPlaceProjector_of_ne π₀ hsep hπ hne

/-- Outside-spectrum vanishing for `multiPlaceProjector`: if `π₀ ∉ D.specIdx`, then
`D.spectralSum (D.multiPlaceProjector π₀ hsep) j = 0` for all `j : ℕ`. -/
theorem spectralSum_multiPlaceProjector_of_notMem [DecidableEq ι]
    (D : SpectralDecomposition ι Ω K) {π₀ : ι} (hπ₀ : π₀ ∉ D.specIdx)
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ → ∃ v : Ω, D.heckeChar π v ≠ D.heckeChar π₀ v) (j : ℕ) :
    D.spectralSum (D.multiPlaceProjector π₀ hsep) j = 0 := by
  refine D.spectralSum_eq_zero_of_notMem_of_projector hπ₀ (D.multiPlaceProjector π₀ hsep) ?_ j
  intro π hπ hne
  exact D.evalHecke_multiPlaceProjector_of_ne π₀ hsep hπ hne

/-- Global pairwise Hecke separation theorem: if away-from-$S$ Hecke eigenvalue systems are
pairwise distinct across `D.specIdx`, then every `π₀ ∈ D.specIdx` admits an isolating
multivariate Hecke projector `P : MvPolynomial Ω K` evaluating to `1` at `π₀`, `0` at every
other `π ∈ D.specIdx`, and isolating `D.mult π₀ * D.localSatakeTrace π₀ j` for all `j : ℕ`. -/
theorem exists_projector_of_pairwise_distinct (D : SpectralDecomposition ι Ω K)
    (hdist : ∀ π₁ ∈ D.specIdx, ∀ π₂ ∈ D.specIdx, π₁ ≠ π₂ →
      ∃ v : Ω, D.heckeChar π₁ v ≠ D.heckeChar π₂ v)
    {π₀ : ι} (hπ₀ : π₀ ∈ D.specIdx) :
    ∃ P : MvPolynomial Ω K,
      D.evalHecke π₀ P = 1 ∧
      (∀ π ∈ D.specIdx, π ≠ π₀ → D.evalHecke π P = 0) ∧
      ∀ j : ℕ, D.spectralSum P j = D.mult π₀ * D.localSatakeTrace π₀ j := by
  classical
  have hsep : ∀ π ∈ D.specIdx, π ≠ π₀ → ∃ v : Ω, D.heckeChar π v ≠ D.heckeChar π₀ v :=
    fun π hπ hne ↦ hdist π hπ π₀ hπ₀ hne
  exact ⟨D.multiPlaceProjector π₀ hsep, D.evalHecke_multiPlaceProjector_self π₀ hsep,
    fun π hπ hne ↦ D.evalHecke_multiPlaceProjector_of_ne π₀ hsep hπ hne,
    fun j ↦ D.spectralSum_multiPlaceProjector hπ₀ hsep j⟩

/-- Spectral rigidity of local Frobenius-Satake traces: if two spectral decompositions `D₁, D₂`
share the same admissible index set `specIdx` and pairwise distinct away-from-$S$ Hecke
characters `heckeChar`, and their spectral sums agree for all Hecke polynomials
`t : MvPolynomial Ω K` at exponent `j`, then
`D₁.mult π₀ * D₁.localSatakeTrace π₀ j = D₂.mult π₀ * D₂.localSatakeTrace π₀ j` for every
`π₀ ∈ specIdx`. -/
theorem mult_mul_localSatakeTrace_unique_of_spectralSum_eq
    (D₁ D₂ : SpectralDecomposition ι Ω K) (hidx : D₁.specIdx = D₂.specIdx)
    (hchar : ∀ π ∈ D₁.specIdx, D₁.heckeChar π = D₂.heckeChar π)
    (hdist : ∀ π₁ ∈ D₁.specIdx, ∀ π₂ ∈ D₁.specIdx, π₁ ≠ π₂ →
      ∃ v : Ω, D₁.heckeChar π₁ v ≠ D₁.heckeChar π₂ v)
    {j : ℕ} (hsum : ∀ t : MvPolynomial Ω K, D₁.spectralSum t j = D₂.spectralSum t j)
    {π₀ : ι} (hπ₀ : π₀ ∈ D₁.specIdx) :
    D₁.mult π₀ * D₁.localSatakeTrace π₀ j = D₂.mult π₀ * D₂.localSatakeTrace π₀ j := by
  classical
  have hsep : ∀ π ∈ D₁.specIdx, π ≠ π₀ → ∃ v : Ω, D₁.heckeChar π v ≠ D₁.heckeChar π₀ v :=
    fun π hπ hne ↦ hdist π hπ π₀ hπ₀ hne
  let P := D₁.multiPlaceProjector π₀ hsep
  have h₁ : D₁.spectralSum P j = D₁.mult π₀ * D₁.localSatakeTrace π₀ j :=
    D₁.spectralSum_multiPlaceProjector hπ₀ hsep j
  have hπ₀₂ : π₀ ∈ D₂.specIdx := hidx ▸ hπ₀
  have hevalEq : ∀ π ∈ D₂.specIdx, D₂.evalHecke π P = D₁.evalHecke π P := by
    intro π hπ
    rw [evalHecke_def, evalHecke_def, hchar π (hidx.symm ▸ hπ)]
  have h₂ : D₂.spectralSum P j = D₂.mult π₀ * D₂.localSatakeTrace π₀ j := by
    refine D₂.spectralSum_of_projector_on_specIdx hπ₀₂ P ?_ ?_ j
    · rw [hevalEq π₀ hπ₀₂]
      exact D₁.evalHecke_multiPlaceProjector_self π₀ hsep
    · intro π hπ hne
      rw [hevalEq π hπ]
      exact D₁.evalHecke_multiPlaceProjector_of_ne π₀ hsep (hidx.symm ▸ hπ) hne
  rw [← h₁, ← h₂, hsum P]

/-- Cancellation form of spectral rigidity: when `D₁.mult π₀ = D₂.mult π₀ ≠ 0`, equality of
`spectralSum t j` across all `t : MvPolynomial Ω K` uniquely determines
`localSatakeTrace π₀ j`. -/
theorem localSatakeTrace_unique_of_spectralSum_eq
    (D₁ D₂ : SpectralDecomposition ι Ω K) (hidx : D₁.specIdx = D₂.specIdx)
    (hchar : ∀ π ∈ D₁.specIdx, D₁.heckeChar π = D₂.heckeChar π)
    (hdist : ∀ π₁ ∈ D₁.specIdx, ∀ π₂ ∈ D₁.specIdx, π₁ ≠ π₂ →
      ∃ v : Ω, D₁.heckeChar π₁ v ≠ D₁.heckeChar π₂ v)
    {j : ℕ} (hsum : ∀ t : MvPolynomial Ω K, D₁.spectralSum t j = D₂.spectralSum t j)
    {π₀ : ι} (hπ₀ : π₀ ∈ D₁.specIdx)
    (hmultEq : D₁.mult π₀ = D₂.mult π₀) (hmultNe : D₁.mult π₀ ≠ 0) :
    D₁.localSatakeTrace π₀ j = D₂.localSatakeTrace π₀ j := by
  have hprod := mult_mul_localSatakeTrace_unique_of_spectralSum_eq
    D₁ D₂ hidx hchar hdist hsum hπ₀
  rw [← hmultEq] at hprod
  exact mul_left_cancel₀ hmultNe hprod

/-- Combined endoscopic vanishing and multi-place Hecke spectral isolation (Shin, 2011,
Theorem 4.5, Corollary 4.7, and Section 5.2): if for each Hecke polynomial
`t : MvPolynomial Ω K` an elliptic endoscopic expansion `exp t` satisfies local division-algebra
vanishing on proper endoscopic groups and matches the spectral trace sum
`(exp t).totalStabilizedTrace j = D.spectralSum t j`, then evaluating at
`P = D.multiPlaceProjector π₀ hsep` collapses the geometric side to the principal group and
isolates `D.mult π₀ * D.localSatakeTrace π₀ j` on the spectral side for all `j : ℕ`. -/
theorem stabilized_principal_eq_isolated_satake {E : Type*} [Fintype E]
    [DecidableEq ι] (D : SpectralDecomposition ι Ω K)
    (exp : MvPolynomial Ω K → EndoscopicExpansion E K)
    (hram : ∀ t : MvPolynomial Ω K, ∀ e : E, e ≠ (exp t).principal → (exp t).ramFactor e = 0)
    (htrace : ∀ t : MvPolynomial Ω K, ∀ j : ℕ,
      (exp t).totalStabilizedTrace j = D.spectralSum t j)
    {π₀ : ι} (hπ₀ : π₀ ∈ D.specIdx)
    (hsep : ∀ π ∈ D.specIdx, π ≠ π₀ → ∃ v : Ω, D.heckeChar π v ≠ D.heckeChar π₀ v)
    (j : ℕ) :
    let P := D.multiPlaceProjector π₀ hsep
    (exp P).ramFactor (exp P).principal * (exp P).awayFactor (exp P).principal *
        (exp P).localFactor (exp P).principal j =
      D.mult π₀ * D.localSatakeTrace π₀ j := by
  intro P
  have hgeom := (exp P).totalStabilizedTrace_eq_principal_of_ramFactor_eq_zero (hram P) j
  have hspec := D.spectralSum_multiPlaceProjector hπ₀ hsep j
  rw [← hgeom, htrace P j, hspec]

end SpectralDecomposition

end MultiPlaceProjectors

/-! ### Concrete Ground Instances and Sharpness Counterexamples -/

section GroundProducers

/-! #### Producer 1: Division-Algebra $\mathrm{GU}(3)$ Principal-Only Expansion over $\mathbb{Q}$ -/

/-- Concrete elliptic endoscopic expansion over `ℚ` modeling a division-algebra unitary
similitude group $\mathrm{GU}(3)$ (`0 : Fin 2`, principal) together with its proper elliptic
endoscopic group $\mathrm{G}(\mathrm{U}(2) \times \mathrm{U}(1))$ (`1 : Fin 2`), where the
degree-$3$ division-algebra place forces `ramFactor 1 = 0` while unramified and local factors
remain nonzero. -/
def u3DivisionExpansion : EndoscopicExpansion (Fin 2) ℚ where
  principal := 0
  iotaCoeff := ![1, 1]
  iotaCoeff_principal := rfl
  ramFactor := ![3, 0]
  awayFactor := ![2, 5]
  localFactor := fun e j ↦ if e = 0 then 1 + (3 : ℚ) ^ j + (9 : ℚ) ^ j else 1 + (3 : ℚ) ^ j

/-- Proper endoscopic vanishing of `ramFactor` on `u3DivisionExpansion`. -/
theorem u3DivisionExpansion_ramFactor_vanishing (e : Fin 2)
    (he : e ≠ u3DivisionExpansion.principal) :
    u3DivisionExpansion.ramFactor e = 0 := by
  fin_cases e
  · exact False.elim (he rfl)
  · rfl

/-- Exact vanishing of `properEndoscopicRemainder` on `u3DivisionExpansion` for every `j : ℕ`. -/
theorem u3DivisionExpansion_properEndoscopicRemainder_eq_zero (j : ℕ) :
    u3DivisionExpansion.properEndoscopicRemainder j = 0 :=
  u3DivisionExpansion.properEndoscopicRemainder_eq_zero_of_ramFactor_eq_zero
    u3DivisionExpansion_ramFactor_vanishing j

/-- Exact collapsed formula for `u3DivisionExpansion.totalStabilizedTrace j` across all `j`. -/
theorem u3DivisionExpansion_totalStabilizedTrace_eq (j : ℕ) :
    u3DivisionExpansion.totalStabilizedTrace j = 6 * (1 + (3 : ℚ) ^ j + (9 : ℚ) ^ j) := by
  rw [u3DivisionExpansion.totalStabilizedTrace_eq_principal_of_ramFactor_eq_zero
    u3DivisionExpansion_ramFactor_vanishing j]
  change (3 : ℚ) * 2 * (1 + (3 : ℚ) ^ j + (9 : ℚ) ^ j) = 6 * (1 + (3 : ℚ) ^ j + (9 : ℚ) ^ j)
  ring

/-- Non-degeneracy check on `u3DivisionExpansion` at Frobenius exponents $j = 0, 1, 2$. -/
theorem u3DivisionExpansion_trace_values :
    u3DivisionExpansion.totalStabilizedTrace 0 = 18 ∧
      u3DivisionExpansion.totalStabilizedTrace 1 = 78 ∧
      u3DivisionExpansion.totalStabilizedTrace 2 = 546 := by
  rw [u3DivisionExpansion_totalStabilizedTrace_eq 0,
    u3DivisionExpansion_totalStabilizedTrace_eq 1,
    u3DivisionExpansion_totalStabilizedTrace_eq 2]
  norm_num

/-! #### Producer 2: Endoscopic $\mathrm{GU}(2)$ Expansion with $\iota = 1/2$ -/

/-- Verification that `kottwitzIota` for $\mathrm{GU}(2)$ (`0 : Fin 2`, Tamagawa `1`, outer
order `1`) and $\mathrm{G}(\mathrm{U}(1) \times \mathrm{U}(1))$ (`1 : Fin 2`, Tamagawa `1`, Weyl
outer transposition order `2`) equals `1 / 2` over `ℚ`. -/
theorem u2KottwitzIota_one :
    kottwitzIota (K := ℚ) ![1, 1] ![1, 2] (0 : Fin 2) 1 = 1 / 2 := by
  rw [kottwitzIota_def]
  norm_num

/-- Parameterized $\mathrm{GU}(2)$ endoscopic expansion over `ℚ` on `Fin 2`, combining principal
$\mathrm{GU}(2)$ at `0` ($\iota(0) = 1$) and elliptic endoscopic
$\mathrm{G}(\mathrm{U}(1) \times \mathrm{U}(1))$ at `1` ($\iota(1) = 1/2$) with ramified orbital
transfer parameter `ram1 : ℚ`. -/
def u2EndoscopicExpansion (ram1 : ℚ) : EndoscopicExpansion (Fin 2) ℚ :=
  EndoscopicExpansion.ofKottwitzWeights (0 : Fin 2) ![1, 1] ![1, 2] (by decide) rfl
    ![2, ram1] ![3, 6] (fun e j ↦ if e = 0 then 1 + (2 : ℚ) ^ j else (2 : ℚ) ^ j)

/-- Split $\mathrm{GU}(2)$ endoscopic expansion (`ramFactor 1 = 4 ≠ 0`), exhibiting a genuinely
nonzero proper endoscopic remainder. -/
def u2SplitExpansion : EndoscopicExpansion (Fin 2) ℚ :=
  u2EndoscopicExpansion 4

/-- Quaternion-ramified $\mathrm{GU}(2)$ endoscopic expansion (`ramFactor 1 = 0`), exhibiting
exact collapse of the proper endoscopic remainder. -/
def u2QuaternionExpansion : EndoscopicExpansion (Fin 2) ℚ :=
  u2EndoscopicExpansion 0

/-- Closed-form formula for the proper endoscopic remainder of `u2EndoscopicExpansion`: equals
`3 * ram1 * 2 ^ j` via the Kottwitz factor `1 / 2`. -/
theorem u2EndoscopicExpansion_properEndoscopicRemainder (ram1 : ℚ) (j : ℕ) :
    (u2EndoscopicExpansion ram1).properEndoscopicRemainder j = 3 * ram1 * (2 : ℚ) ^ j := by
  rw [(u2EndoscopicExpansion ram1).properEndoscopicRemainder_fin_two rfl j]
  change kottwitzIota (K := ℚ) ![1, 1] ![1, 2] 0 1 * ram1 * 6 * (2 : ℚ) ^ j =
    3 * ram1 * (2 : ℚ) ^ j
  rw [u2KottwitzIota_one]
  ring

/-- Sharpness of Shin's division-algebra vanishing hypothesis: at split transfer
`ramFactor 1 = 4 ≠ 0`, `u2SplitExpansion.properEndoscopicRemainder j = 12 * 2 ^ j` is strictly
positive and hence nonzero for every Frobenius exponent `j : ℕ`. -/
theorem u2SplitExpansion_properEndoscopicRemainder_ne_zero (j : ℕ) :
    u2SplitExpansion.properEndoscopicRemainder j ≠ 0 := by
  rw [u2SplitExpansion, u2EndoscopicExpansion_properEndoscopicRemainder 4 j]
  have hpow : (0 : ℚ) < (2 : ℚ) ^ j := pow_pos (by norm_num) j
  have hpos : (0 : ℚ) < 3 * 4 * (2 : ℚ) ^ j := by nlinarith
  exact ne_of_gt hpos

/-- At split transfer `ramFactor 1 = 4`, the total stabilized trace of `u2SplitExpansion`
differs from the principal contribution for every `j : ℕ`. -/
theorem u2SplitExpansion_total_ne_principal (j : ℕ) :
    u2SplitExpansion.totalStabilizedTrace j ≠ u2SplitExpansion.principalContribution j := by
  intro heq
  exact u2SplitExpansion_properEndoscopicRemainder_ne_zero j
    ((u2SplitExpansion.totalStabilizedTrace_eq_principalContribution_iff j).mp heq)

/-- Exact collapse of `u2QuaternionExpansion` when `ramFactor 1 = 0`: the proper endoscopic
remainder vanishes and `totalStabilizedTrace j = 6 * (1 + 2 ^ j)` for all `j : ℕ`. -/
theorem u2QuaternionExpansion_collapse (j : ℕ) :
    u2QuaternionExpansion.properEndoscopicRemainder j = 0 ∧
      u2QuaternionExpansion.totalStabilizedTrace j = 6 * (1 + (2 : ℚ) ^ j) := by
  have hrem : u2QuaternionExpansion.properEndoscopicRemainder j = 0 := by
    rw [u2QuaternionExpansion, u2EndoscopicExpansion_properEndoscopicRemainder 0 j]
    ring
  refine ⟨hrem, ?_⟩
  rw [u2QuaternionExpansion.totalStabilizedTrace_eq_add_properEndoscopicRemainder j,
    hrem, add_zero]
  change (2 : ℚ) * 3 * (1 + (2 : ℚ) ^ j) = 6 * (1 + (2 : ℚ) ^ j)
  ring

/-! #### Producer 3: Three-Eigenform Multi-Place Hecke System over $\mathbb{Q}$ -/

/-- Away-from-$S$ Hecke eigenvalue table on `Fin 3` across two unramified places `Fin 2`:
$\chi_0 = (2, 3)$, $\chi_1 = (2, 5)$, $\chi_2 = (7, 3)$. -/
def threeEigenformChars : Fin 3 → Fin 2 → ℚ
  | 0 => ![2, 3]
  | 1 => ![2, 5]
  | 2 => ![7, 3]

/-- Local Frobenius-Satake trace sequences on `Fin 3` over `ℚ`. -/
def threeEigenformSatake : Fin 3 → ℕ → ℚ
  | 0, j => (3 : ℚ) ^ j + (5 : ℚ) ^ j
  | 1, j => (2 : ℚ) ^ j + (11 : ℚ) ^ j
  | 2, j => (7 : ℚ) ^ j + (13 : ℚ) ^ j

/-- Concrete admissible three-eigenform spectral decomposition over `ℚ` across two unramified
places `Fin 2`, where no single place separates all three eigenforms. -/
def threeEigenformDecomp : SpectralDecomposition (Fin 3) (Fin 2) ℚ where
  specIdx := Finset.univ
  mult := ![2, 3, 5]
  heckeChar := threeEigenformChars
  localSatakeTrace := threeEigenformSatake

/-- Pairwise distinctness of the three Hecke eigenvalue systems across `Fin 2`. -/
theorem threeEigenformDecomp_pairwise_distinct :
    ∀ π₁ ∈ threeEigenformDecomp.specIdx, ∀ π₂ ∈ threeEigenformDecomp.specIdx, π₁ ≠ π₂ →
      ∃ v : Fin 2, threeEigenformDecomp.heckeChar π₁ v ≠ threeEigenformDecomp.heckeChar π₂ v := by
  intro π₁ _ π₂ _ hne
  fin_cases π₁
  · fin_cases π₂
    · exact False.elim (hne rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · fin_cases π₂
    · exact ⟨1, by decide⟩
    · exact False.elim (hne rfl)
    · exact ⟨0, by decide⟩
  · fin_cases π₂
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact False.elim (hne rfl)

/-- Sharpness of multi-place separation on `threeEigenformDecomp`: no single place `v : Fin 2`
is injective on `threeEigenformDecomp.specIdx`. -/
theorem threeEigenformDecomp_no_single_injective_place (v : Fin 2) :
    ¬ Set.InjOn (fun π : Fin 3 ↦ threeEigenformDecomp.heckeChar π v)
      threeEigenformDecomp.specIdx := by
  intro hinj
  fin_cases v
  · have h01 : (0 : Fin 3) = 1 :=
      hinj (Finset.mem_coe.mpr (Finset.mem_univ 0)) (Finset.mem_coe.mpr (Finset.mem_univ 1)) rfl
    exact absurd h01 (by decide)
  · have h02 : (0 : Fin 3) = 2 :=
      hinj (Finset.mem_coe.mpr (Finset.mem_univ 0)) (Finset.mem_coe.mpr (Finset.mem_univ 2)) rfl
    exact absurd h02 (by decide)

/-- Stronger sharpness around target `π₀ = 0`: no single place `v : Fin 2` even separates
eigenform `0` from both competing eigenforms `1` and `2`. -/
theorem threeEigenformDecomp_no_single_place_separating_zero :
    ¬ ∃ v : Fin 2, ∀ π ∈ threeEigenformDecomp.specIdx, π ≠ 0 →
        threeEigenformDecomp.heckeChar π v ≠ threeEigenformDecomp.heckeChar 0 v := by
  rintro ⟨v, hv⟩
  fin_cases v
  · exact hv 1 (Finset.mem_univ 1) (by decide) rfl
  · exact hv 2 (Finset.mem_univ 2) (by decide) rfl

/-- Explicit place selector separating `π₀ = 0` from `1` at place `1` ($5 \neq 3$) and from `2`
at place `0` ($7 \neq 2$). -/
def threeEigenformSepZero : Fin 3 → Fin 2 :=
  ![0, 1, 0]

/-- Verification that `threeEigenformSepZero` separates every `π ≠ 0` from `0`. -/
theorem threeEigenformSepZero_separates :
    ∀ π ∈ threeEigenformDecomp.specIdx, π ≠ 0 →
      threeEigenformDecomp.heckeChar π (threeEigenformSepZero π) ≠
        threeEigenformDecomp.heckeChar 0 (threeEigenformSepZero π) := by
  intro π _ hne
  fin_cases π
  · exact False.elim (hne rfl)
  · decide
  · decide

/-- Explicit bivariate Hecke projector isolating eigenform `0` in `threeEigenformDecomp`. -/
noncomputable def threeEigenformProjectorZero : MvPolynomial (Fin 2) ℚ :=
  threeEigenformDecomp.multiPlaceProjectorWith 0 threeEigenformSepZero

/-- Exact Kronecker-delta evaluations of `threeEigenformProjectorZero` on `0, 1, 2`. -/
theorem threeEigenformProjectorZero_evals :
    threeEigenformDecomp.evalHecke 0 threeEigenformProjectorZero = 1 ∧
      threeEigenformDecomp.evalHecke 1 threeEigenformProjectorZero = 0 ∧
      threeEigenformDecomp.evalHecke 2 threeEigenformProjectorZero = 0 :=
  ⟨threeEigenformDecomp.evalHecke_multiPlaceProjectorWith_self threeEigenformSepZero_separates,
    threeEigenformDecomp.evalHecke_multiPlaceProjectorWith_of_ne
      threeEigenformSepZero (Finset.mem_univ 1) (by decide),
    threeEigenformDecomp.evalHecke_multiPlaceProjectorWith_of_ne
      threeEigenformSepZero (Finset.mem_univ 2) (by decide)⟩

/-- Simultaneous multi-place spectral isolation of eigenform `0` in `threeEigenformDecomp`: for
every Frobenius power `j : ℕ`, applying `threeEigenformProjectorZero` extracts
`2 * (3 ^ j + 5 ^ j)` despite no single place separating `0` from `{1, 2}`. -/
theorem threeEigenform_spectralSum_projectorZero (j : ℕ) :
    threeEigenformDecomp.spectralSum threeEigenformProjectorZero j =
      2 * ((3 : ℚ) ^ j + (5 : ℚ) ^ j) := by
  rw [threeEigenformProjectorZero,
    threeEigenformDecomp.spectralSum_multiPlaceProjectorWith (Finset.mem_univ 0)
      threeEigenformSepZero_separates j]
  rfl

/-- Pointwise single-place isolation of eigenform `1` at place `v = 1` (where $\chi_1(1) = 5$ is
distinct from $\chi_0(1) = \chi_2(1) = 3$, even though $v = 1$ fails to separate `0` and `2`). -/
theorem threeEigenform_spectralSum_singlePlaceTarget_one (j : ℕ) :
    threeEigenformDecomp.spectralSum
        (threeEigenformDecomp.singlePlaceTargetProjector 1 1) j =
      3 * ((2 : ℚ) ^ j + (11 : ℚ) ^ j) := by
  have hsep1 : ∀ π ∈ threeEigenformDecomp.specIdx, π ≠ 1 →
      threeEigenformDecomp.heckeChar π 1 ≠ threeEigenformDecomp.heckeChar 1 1 := by
    intro π _ hne
    fin_cases π
    · decide
    · exact False.elim (hne rfl)
    · decide
  rw [threeEigenformDecomp.spectralSum_singlePlaceTargetProjector (Finset.mem_univ 1) hsep1 j]
  rfl

/-! #### Producer 4: Finite-Field $\mathbb{F}_2$ Pigeonhole Separation Counterexample -/

/-- Hecke eigenvalue table over `ZMod 2` on `Fin 3` across `Fin 2`:
$\chi_0 = (0, 0)$, $\chi_1 = (0, 1)$, $\chi_2 = (1, 0)$. -/
def f2ThreeEigenformChars : Fin 3 → Fin 2 → ZMod 2
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 0]

/-- Concrete spectral decomposition over `ZMod 2` demonstrating that multi-place product
projectors isolate eigenconstituents even over finite fields whose cardinality is smaller than
the number of admissible representations. -/
def f2ThreeEigenformDecomp : SpectralDecomposition (Fin 3) (Fin 2) (ZMod 2) where
  specIdx := Finset.univ
  mult := ![1, 1, 1]
  heckeChar := f2ThreeEigenformChars
  localSatakeTrace := fun π j ↦ if π = 0 then 1 else (j : ZMod 2)

/-- Over `ZMod 2`, no single operator `t : MvPolynomial (Fin 2) (ZMod 2)` (including any linear
combination of generators) can assign pairwise distinct scalar eigenvalues to the three
representations in `Fin 3`, by pigeonhole (`3 > 2`). -/
theorem f2ThreeEigenform_no_single_operator_injective (t : MvPolynomial (Fin 2) (ZMod 2)) :
    ¬ Function.Injective (fun π : Fin 3 ↦ f2ThreeEigenformDecomp.evalHecke π t) := by
  intro hinj
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card (ZMod 2) :=
    Fintype.card_le_of_injective _ hinj
  have hlt : Fintype.card (ZMod 2) < Fintype.card (Fin 3) := by decide
  exact Nat.not_le_of_gt hlt hcard

/-- Pairwise separation from `0` across `Fin 2` over `ZMod 2`. -/
theorem f2ThreeEigenform_sep_zero :
    ∀ π ∈ f2ThreeEigenformDecomp.specIdx, π ≠ 0 →
      ∃ v : Fin 2,
        f2ThreeEigenformDecomp.heckeChar π v ≠ f2ThreeEigenformDecomp.heckeChar 0 v := by
  intro π _ hne
  fin_cases π
  · exact False.elim (hne rfl)
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-- Despite no single operator in `MvPolynomial (Fin 2) (ZMod 2)` separating `Fin 3`,
`multiPlaceProjector` over `ZMod 2` cleanly isolates `π₀ = 0` for all `j : ℕ`. -/
theorem f2ThreeEigenform_spectralSum_projectorZero (j : ℕ) :
    f2ThreeEigenformDecomp.spectralSum
        (f2ThreeEigenformDecomp.multiPlaceProjector 0 f2ThreeEigenform_sep_zero) j = 1 := by
  rw [f2ThreeEigenformDecomp.spectralSum_multiPlaceProjector (Finset.mem_univ 0)
    f2ThreeEigenform_sep_zero j]
  rfl

end GroundProducers

end ShinEndoscopicTrace

end
