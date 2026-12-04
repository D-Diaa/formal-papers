module

public import PaperLib.Algebra.Lie.CommutingVariety
public import PaperLib.AlgebraicGeometry.HilbertScheme.PunctualPlane

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Lie Hilbert Schemes, Idealic Maps, and Sign-Invariant Plane Ideals

This module develops the foundational definitions for generalized punctual Hilbert schemes
`Hilb(g)` attached to a Lie algebra `L` of rank `r` with a group action `G`, their zero-fibers,
regular parts, cyclic loci, conjugation-invariant idealic maps, and sign-invariant colength-`n`
ideals in `K[x, y]`, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.LieHilbertQuotient`,
  `PaperLib.AlgebraicGeometry.lieHilbertQuotientMk`,
  `PaperLib.AlgebraicGeometry.GeneralizedLieHilbertScheme`,
  `PaperLib.AlgebraicGeometry.GeneralizedLieHilbertZeroFiber`,
  `PaperLib.AlgebraicGeometry.GeneralizedLieHilbertRegularPart`: the orbit quotient `(L × L) / G`
  and the subsets corresponding to regular commuting pairs, the zero-fiber, and pairs with a
  regular coordinate.
* `PaperLib.AlgebraicGeometry.IsCyclicLiePair`,
  `PaperLib.AlgebraicGeometry.GeneralizedLieHilbertCyclicPart`: commuting Lie algebra pairs
  admitting a cyclic vector under a matrix representation `ρ`.
* `PaperLib.AlgebraicGeometry.idealicMap`,
  `PaperLib.AlgebraicGeometry.negPlaneInvolution`,
  `PaperLib.AlgebraicGeometry.IsSignInvariantPlaneIdeal`: the annihilator ideal map on commuting
  matrix pairs, its invariance under `GL_m` conjugation, the sign involution
  `(x, y) ↦ (-x, -y)`, and colength-`n` ideals in `K[x, y]` stable under it.

## References

* B. Kostant, *The Principal Three-Dimensional Subgroup and the Betti Numbers of a Complex
  Simple Lie Group*, Amer. J. Math. 81 (1959), 973–1032, doi:10.2307/2372999.
* B. Kostant, *Lie Group Representations on Polynomial Rings*, Amer. J. Math. 85 (1963),
  327–404, doi:10.2307/2373130.
* P. Slodowy, *Simple Singularities and Simple Algebraic Groups*, Lecture Notes in Mathematics
  815, Springer-Verlag, Berlin, 1980, doi:10.1007/bfb0090294.
* H. Nakajima, *Lectures on Hilbert Schemes of Points on Surfaces*, University Lecture Series 18,
  American Mathematical Society, Providence, RI, 1999, doi:10.1090/ulect/018.
-/

namespace PaperLib.AlgebraicGeometry

open scoped BigOperators
open LieAlgebra
open _root_.AlgebraicGeometry

/-! ### Section 1: Generalized `g`-Hilbert scheme quotient, subsets, and idealic map -/

section GeneralizedHilbert

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The orbit quotient `(L × L) / G` of pairs in `L` under the diagonal action of `G`. -/
public abbrev LieHilbertQuotient (L G : Type*) [Group G] [MulAction G L] : Type _ :=
  Quotient (MulAction.orbitRel G (L × L))

/-- Canonical projection `L × L → LieHilbertQuotient L G`. -/
public def lieHilbertQuotientMk (G : Type*) {L : Type*} [Group G] [MulAction G L] (p : L × L) :
    LieHilbertQuotient L G :=
  Quotient.mk (MulAction.orbitRel G (L × L)) p

/-- Unfolding identity for `lieHilbertQuotientMk`. -/
public theorem lieHilbertQuotientMk_def (G : Type*) {L : Type*} [Group G] [MulAction G L]
    (p : L × L) :
    lieHilbertQuotientMk G p = Quotient.mk (MulAction.orbitRel G (L × L)) p := by
  rfl

/-- Characterization of equality in `LieHilbertQuotient L G`. -/
public theorem lieHilbertQuotientMk_eq_iff (G : Type*) {L : Type*} [Group G] [MulAction G L]
    (p q : L × L) :
    lieHilbertQuotientMk G p = lieHilbertQuotientMk G q ↔ ∃ g : G, g • q = p := by
  exact Quotient.eq''

/-- The generalized `g`-Hilbert scheme `Hilb(g)` of rank `r` inside `(L × L) / G`, consisting of
orbits of regular commuting pairs `(A, B)` whose common centralizer has dimension `r`. -/
public def GeneralizedLieHilbertScheme (K L G : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [Group G] [MulAction G L] (r : ℕ) : Set (LieHilbertQuotient L G) :=
  {q : LieHilbertQuotient L G | ∃ p : L × L, lieHilbertQuotientMk G p = q ∧
    IsRegularCommutingPair K r p}

/-- Unfolding identity for `GeneralizedLieHilbertScheme`. -/
public theorem generalizedLieHilbertScheme_def (K L G : Type*) [CommRing K] [LieRing L]
    [LieAlgebra K L] [Group G] [MulAction G L] (r : ℕ) :
    GeneralizedLieHilbertScheme K L G r =
      {q : LieHilbertQuotient L G | ∃ p : L × L, lieHilbertQuotientMk G p = q ∧
        IsRegularCommutingPair K r p} := by
  rfl

/-- Membership characterization for `GeneralizedLieHilbertScheme`. -/
public theorem mem_generalizedLieHilbertScheme_iff (K L G : Type*) [CommRing K] [LieRing L]
    [LieAlgebra K L] [Group G] [MulAction G L] (r : ℕ) (q : LieHilbertQuotient L G) :
    q ∈ GeneralizedLieHilbertScheme K L G r ↔
      ∃ p : L × L, lieHilbertQuotientMk G p = q ∧ IsRegularCommutingPair K r p := by
  rfl

/-- When `G` acts on `L` by `K`-Lie algebra automorphisms, an orbit `[p]` lies in
`GeneralizedLieHilbertScheme K L G r` if and only if `IsRegularCommutingPair K r p`. -/
public theorem lieHilbertQuotientMk_mem_generalizedLieHilbertScheme_iff {K L G : Type*}
    [CommRing K] [LieRing L] [LieAlgebra K L] [Group G] [MulAction G L]
    (hact : ∀ g : G, ∃ e : L ≃ₗ⁅K⁆ L, ∀ x : L, g • x = e x) (r : ℕ) (p : L × L) :
    lieHilbertQuotientMk G p ∈ GeneralizedLieHilbertScheme K L G r ↔
      IsRegularCommutingPair K r p := by
  simp only [mem_generalizedLieHilbertScheme_iff, lieHilbertQuotientMk_eq_iff]
  constructor
  · rintro ⟨p', ⟨g, hg⟩, hp'⟩
    subst hg
    obtain ⟨e, he⟩ := hact g
    have hsmul : g • p = (e p.1, e p.2) := Prod.ext (he p.1) (he p.2)
    rw [hsmul, isRegularCommutingPair_map_iff] at hp'
    exact hp'
  · intro hp
    exact ⟨p, ⟨1, one_smul G p⟩, hp⟩

/-- The zero-fiber `Hilb_0(g)` of rank `r` inside `(L × L) / G`, consisting of orbits of regular
commuting pairs `(A, B)` with both `A` and `B` adjoint-nilpotent. -/
public def GeneralizedLieHilbertZeroFiber (K L G : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [Group G] [MulAction G L] (r : ℕ) : Set (LieHilbertQuotient L G) :=
  {q : LieHilbertQuotient L G | ∃ p : L × L, lieHilbertQuotientMk G p = q ∧
    IsRegularCommutingPairZeroFiber K r p}

/-- Unfolding identity for `GeneralizedLieHilbertZeroFiber`. -/
public theorem generalizedLieHilbertZeroFiber_def (K L G : Type*) [CommRing K] [LieRing L]
    [LieAlgebra K L] [Group G] [MulAction G L] (r : ℕ) :
    GeneralizedLieHilbertZeroFiber K L G r =
      {q : LieHilbertQuotient L G | ∃ p : L × L, lieHilbertQuotientMk G p = q ∧
        IsRegularCommutingPairZeroFiber K r p} := by
  rfl

/-- Membership characterization for `GeneralizedLieHilbertZeroFiber`. -/
public theorem mem_generalizedLieHilbertZeroFiber_iff (K L G : Type*) [CommRing K] [LieRing L]
    [LieAlgebra K L] [Group G] [MulAction G L] (r : ℕ) (q : LieHilbertQuotient L G) :
    q ∈ GeneralizedLieHilbertZeroFiber K L G r ↔
      ∃ p : L × L, lieHilbertQuotientMk G p = q ∧ IsRegularCommutingPairZeroFiber K r p := by
  rfl

/-- The zero-fiber is contained in the generalized `g`-Hilbert scheme. -/
public theorem generalizedLieHilbertZeroFiber_subset_scheme (K L G : Type*) [CommRing K]
    [LieRing L] [LieAlgebra K L] [Group G] [MulAction G L] (r : ℕ) :
    GeneralizedLieHilbertZeroFiber K L G r ⊆ GeneralizedLieHilbertScheme K L G r := by
  rintro q ⟨p, hpq, hp⟩
  exact ⟨p, hpq, ((isRegularCommutingPairZeroFiber_iff K r p).mp hp).1⟩

/-- When `G` acts on `L` by `K`-Lie algebra automorphisms, an orbit `[p]` lies in
`GeneralizedLieHilbertZeroFiber K L G r` if and only if `IsRegularCommutingPairZeroFiber K r p`.
-/
public theorem lieHilbertQuotientMk_mem_generalizedLieHilbertZeroFiber_iff {K L G : Type*}
    [CommRing K] [LieRing L] [LieAlgebra K L] [Group G] [MulAction G L]
    (hact : ∀ g : G, ∃ e : L ≃ₗ⁅K⁆ L, ∀ x : L, g • x = e x) (r : ℕ) (p : L × L) :
    lieHilbertQuotientMk G p ∈ GeneralizedLieHilbertZeroFiber K L G r ↔
      IsRegularCommutingPairZeroFiber K r p := by
  simp only [mem_generalizedLieHilbertZeroFiber_iff, lieHilbertQuotientMk_eq_iff]
  constructor
  · rintro ⟨p', ⟨g, hg⟩, hp'⟩
    subst hg
    obtain ⟨e, he⟩ := hact g
    have hsmul : g • p = (e p.1, e p.2) := Prod.ext (he p.1) (he p.2)
    rw [hsmul, isRegularCommutingPairZeroFiber_map_iff] at hp'
    exact hp'
  · intro hp
    exact ⟨p, ⟨1, one_smul G p⟩, hp⟩

/-- The regular part `Hilb^{reg}(g)` of rank `r` inside `(L × L) / G`, consisting of orbits of
regular commuting pairs where at least one coordinate is a regular element of `L`. -/
public def GeneralizedLieHilbertRegularPart (K L G : Type*) [CommRing K] [LieRing L]
    [LieAlgebra K L] [Group G] [MulAction G L] (r : ℕ) : Set (LieHilbertQuotient L G) :=
  {q : LieHilbertQuotient L G | ∃ p : L × L, lieHilbertQuotientMk G p = q ∧
    IsRegularCommutingPair K r p ∧ HasRegularCoordinate K r p}

/-- Unfolding identity for `GeneralizedLieHilbertRegularPart`. -/
public theorem generalizedLieHilbertRegularPart_def (K L G : Type*) [CommRing K] [LieRing L]
    [LieAlgebra K L] [Group G] [MulAction G L] (r : ℕ) :
    GeneralizedLieHilbertRegularPart K L G r =
      {q : LieHilbertQuotient L G | ∃ p : L × L, lieHilbertQuotientMk G p = q ∧
        IsRegularCommutingPair K r p ∧ HasRegularCoordinate K r p} := by
  rfl

/-- Membership characterization for `GeneralizedLieHilbertRegularPart`. -/
public theorem mem_generalizedLieHilbertRegularPart_iff (K L G : Type*) [CommRing K] [LieRing L]
    [LieAlgebra K L] [Group G] [MulAction G L] (r : ℕ) (q : LieHilbertQuotient L G) :
    q ∈ GeneralizedLieHilbertRegularPart K L G r ↔
      ∃ p : L × L, lieHilbertQuotientMk G p = q ∧
        IsRegularCommutingPair K r p ∧ HasRegularCoordinate K r p := by
  rfl

/-- The regular part is contained in the generalized `g`-Hilbert scheme. -/
public theorem generalizedLieHilbertRegularPart_subset_scheme (K L G : Type*) [CommRing K]
    [LieRing L] [LieAlgebra K L] [Group G] [MulAction G L] (r : ℕ) :
    GeneralizedLieHilbertRegularPart K L G r ⊆ GeneralizedLieHilbertScheme K L G r := by
  rintro q ⟨p, hpq, hp, _⟩
  exact ⟨p, hpq, hp⟩

/-- When `G` acts on `L` by `K`-Lie algebra automorphisms, an orbit `[p]` lies in
`GeneralizedLieHilbertRegularPart K L G r` if and only if `p` is an `r`-regular commuting pair
with a regular coordinate. -/
public theorem lieHilbertQuotientMk_mem_generalizedLieHilbertRegularPart_iff {K L G : Type*}
    [CommRing K] [LieRing L] [LieAlgebra K L] [Group G] [MulAction G L]
    (hact : ∀ g : G, ∃ e : L ≃ₗ⁅K⁆ L, ∀ x : L, g • x = e x) (r : ℕ) (p : L × L) :
    lieHilbertQuotientMk G p ∈ GeneralizedLieHilbertRegularPart K L G r ↔
      IsRegularCommutingPair K r p ∧ HasRegularCoordinate K r p := by
  simp only [mem_generalizedLieHilbertRegularPart_iff, lieHilbertQuotientMk_eq_iff]
  constructor
  · rintro ⟨p', ⟨g, hg⟩, hp', hreg⟩
    subst hg
    obtain ⟨e, he⟩ := hact g
    have hsmul : g • p = (e p.1, e p.2) := Prod.ext (he p.1) (he p.2)
    rw [hsmul, isRegularCommutingPair_map_iff] at hp'
    rw [hsmul, hasRegularCoordinate_map_iff] at hreg
    exact ⟨hp', hreg⟩
  · rintro ⟨hp, hreg⟩
    exact ⟨p, ⟨1, one_smul G p⟩, hp, hreg⟩

/-- A Lie algebra homomorphism maps a commuting pair in `L` to commuting matrices. -/
public theorem commute_lieHom_apply {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {m : ℕ} (ρ : L →ₗ⁅K⁆ Matrix (Fin m) (Fin m) K) {p : L × L} (hp : IsCommutingPair p) :
    Commute (ρ p.1) (ρ p.2) := by
  have hlie : ⁅ρ p.1, ρ p.2⁆ = 0 := by
    rw [← ρ.map_lie, (isCommutingPair_iff p).mp hp, map_zero]
  rw [LieRing.of_associative_ring_bracket] at hlie
  exact sub_eq_zero.mp hlie

/-- Predicate asserting that `p : L × L` commutes in `L` and `(ρ p.1, ρ p.2)` admits a cyclic
vector in `K^m`. -/
public def IsCyclicLiePair {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {m : ℕ}
    (ρ : L →ₗ⁅K⁆ Matrix (Fin m) (Fin m) K) (p : L × L) : Prop :=
  ∃ hcomm : Commute (ρ p.1) (ρ p.2),
    IsCommutingPair p ∧ HasCyclicVector (ρ p.1) (ρ p.2) hcomm

/-- Unapplied definition of `IsCyclicLiePair`. -/
public theorem isCyclicLiePair_def {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {m : ℕ}
    (ρ : L →ₗ⁅K⁆ Matrix (Fin m) (Fin m) K) :
    IsCyclicLiePair ρ = fun p ↦
      ∃ hcomm : Commute (ρ p.1) (ρ p.2),
        IsCommutingPair p ∧ HasCyclicVector (ρ p.1) (ρ p.2) hcomm := by
  rfl

/-- Characterization of `IsCyclicLiePair`. -/
public theorem isCyclicLiePair_iff {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {m : ℕ}
    (ρ : L →ₗ⁅K⁆ Matrix (Fin m) (Fin m) K) (p : L × L) :
    IsCyclicLiePair ρ p ↔
      ∃ hcomm : Commute (ρ p.1) (ρ p.2),
        IsCommutingPair p ∧ HasCyclicVector (ρ p.1) (ρ p.2) hcomm := by
  rfl

/-- For a commuting pair `p`, `IsCyclicLiePair ρ p` holds if and only if `(ρ p.1, ρ p.2)` has a
cyclic vector. -/
public theorem isCyclicLiePair_iff_of_isCommutingPair {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {m : ℕ} (ρ : L →ₗ⁅K⁆ Matrix (Fin m) (Fin m) K) {p : L × L}
    (hp : IsCommutingPair p) :
    IsCyclicLiePair ρ p ↔ HasCyclicVector (ρ p.1) (ρ p.2) (commute_lieHom_apply ρ hp) :=
  ⟨fun ⟨_, _, hcyc⟩ ↦ hcyc, fun hcyc ↦ ⟨commute_lieHom_apply ρ hp, hp, hcyc⟩⟩

/-- The cyclic locus `Hilb^{cycl}(g)` inside `(L × L) / G` relative to `ρ`. -/
public def GeneralizedLieHilbertCyclicPart {K L G : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Group G] [MulAction G L] {m : ℕ} (ρ : L →ₗ⁅K⁆ Matrix (Fin m) (Fin m) K) :
    Set (LieHilbertQuotient L G) :=
  {q : LieHilbertQuotient L G | ∃ p : L × L, lieHilbertQuotientMk G p = q ∧ IsCyclicLiePair ρ p}

/-- Unfolding identity for `GeneralizedLieHilbertCyclicPart`. -/
public theorem generalizedLieHilbertCyclicPart_def {K L G : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [Group G] [MulAction G L] {m : ℕ} (ρ : L →ₗ⁅K⁆ Matrix (Fin m) (Fin m) K) :
    GeneralizedLieHilbertCyclicPart (G := G) ρ =
      {q : LieHilbertQuotient L G |
        ∃ p : L × L, lieHilbertQuotientMk G p = q ∧ IsCyclicLiePair ρ p} := by
  rfl

/-- Membership characterization for `GeneralizedLieHilbertCyclicPart`. -/
public theorem mem_generalizedLieHilbertCyclicPart_iff {K L G : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [Group G] [MulAction G L] {m : ℕ} (ρ : L →ₗ⁅K⁆ Matrix (Fin m) (Fin m) K)
    (q : LieHilbertQuotient L G) :
    q ∈ GeneralizedLieHilbertCyclicPart (G := G) ρ ↔
      ∃ p : L × L, lieHilbertQuotientMk G p = q ∧ IsCyclicLiePair ρ p := by
  rfl

/-- The idealic map sending a commuting pair of `m × m` matrices `(A, B)` to its polynomial
annihilator ideal `{P ∈ R[x, y] | P(A, B) = 0}`. -/
public noncomputable def idealicMap {R : Type*} [CommRing R] {m : ℕ}
    (p : Matrix (Fin m) (Fin m) R × Matrix (Fin m) (Fin m) R) (hcomm : Commute p.1 p.2) :
    Ideal (PlanePoly R) :=
  annihilatorIdeal p.1 p.2 hcomm

/-- Unfolding identity for `idealicMap`. -/
public theorem idealicMap_def {R : Type*} [CommRing R] {m : ℕ}
    (p : Matrix (Fin m) (Fin m) R × Matrix (Fin m) (Fin m) R) (hcomm : Commute p.1 p.2) :
    idealicMap p hcomm = annihilatorIdeal p.1 p.2 hcomm := by
  rfl

/-- Membership characterization for `idealicMap`. -/
@[simp]
public theorem mem_idealicMap_iff {R : Type*} [CommRing R] {m : ℕ}
    (p : Matrix (Fin m) (Fin m) R × Matrix (Fin m) (Fin m) R) (hcomm : Commute p.1 p.2)
    (P : PlanePoly R) :
    P ∈ idealicMap p hcomm ↔ evalPairHom p.1 p.2 hcomm P = 0 :=
  mem_annihilatorIdeal_iff p.1 p.2 hcomm P

/-- Simultaneous conjugation by `g ∈ GL_m(R)` leaves `idealicMap` invariant. -/
public theorem idealicMap_conj {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R)
    (p : Matrix (Fin m) (Fin m) R × Matrix (Fin m) (Fin m) R) (hcomm : Commute p.1 p.2) :
    idealicMap (conjMatrixLieEquiv g p.1, conjMatrixLieEquiv g p.2)
        (by simpa only [conjMatrixLieEquiv_apply] using commute_conj g hcomm) =
      idealicMap p hcomm := by
  unfold idealicMap
  ext P
  simp only [mem_annihilatorIdeal_iff, conjMatrixLieEquiv_apply]
  rw [← mem_annihilatorIdeal_iff, ← mem_annihilatorIdeal_iff, annihilatorIdeal_conj]

/-- On cyclic pairs over a field `K`, `idealicMap` lands in `Hilb^m(K^2)`. -/
public theorem isPunctualPlaneIdeal_idealicMap_of_hasCyclicVector {K : Type*} [Field K] {m : ℕ}
    (p : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) (hcomm : Commute p.1 p.2)
    (hcyc : HasCyclicVector p.1 p.2 hcomm) :
    IsPunctualPlaneIdeal K m (idealicMap p hcomm) :=
  isPunctualPlaneIdeal_annihilatorIdeal_of_hasCyclicVector hcyc

/-- The central sign involution `(x, y) ↦ (-x, -y)` as an `R`-algebra endomorphism of `R[x, y]`. -/
public noncomputable def negPlaneInvolution (R : Type*) [CommRing R] :
    PlanePoly R →ₐ[R] PlanePoly R :=
  MvPolynomial.aeval fun i : Fin 2 ↦ -MvPolynomial.X i

/-- Unfolding identity for `negPlaneInvolution`. -/
public theorem negPlaneInvolution_def (R : Type*) [CommRing R] :
    negPlaneInvolution R = MvPolynomial.aeval fun i : Fin 2 ↦ -MvPolynomial.X i := by
  rfl

/-- `negPlaneInvolution` maps `x` to `-x`. -/
@[simp]
public theorem negPlaneInvolution_planeX (R : Type*) [CommRing R] :
    negPlaneInvolution R (planeX R) = -planeX R := by
  rw [negPlaneInvolution_def, planeX_def, MvPolynomial.aeval_X]

/-- `negPlaneInvolution` maps `y` to `-y`. -/
@[simp]
public theorem negPlaneInvolution_planeY (R : Type*) [CommRing R] :
    negPlaneInvolution R (planeY R) = -planeY R := by
  rw [negPlaneInvolution_def, planeY_def, MvPolynomial.aeval_X]

/-- `negPlaneInvolution` is an involution on `R[x, y]`. -/
@[simp]
public theorem negPlaneInvolution_involutive (R : Type*) [CommRing R] (P : PlanePoly R) :
    negPlaneInvolution R (negPlaneInvolution R P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [negPlaneInvolution_def]
  | add P Q ihP ihQ => simp [map_add, ihP, ihQ]
  | mul_X P i ih =>
    simp only [map_mul, ih]
    fin_cases i <;> simp [negPlaneInvolution_def]

/-- Predicate characterizing ideals `I ⊆ K[x, y]` of colength `n` invariant under the central sign
involution `(x, y) ↦ (-x, -y)`. -/
public def IsSignInvariantPlaneIdeal (K : Type*) [Field K] (n : ℕ) (I : Ideal (PlanePoly K)) :
    Prop :=
  IsPunctualPlaneIdeal K n I ∧ ∀ P ∈ I, negPlaneInvolution K P ∈ I

/-- Unfolding identity for `IsSignInvariantPlaneIdeal`. -/
public theorem isSignInvariantPlaneIdeal_def (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (PlanePoly K)) :
    IsSignInvariantPlaneIdeal K n I ↔
      (IsPunctualPlaneIdeal K n I ∧ ∀ P ∈ I, negPlaneInvolution K P ∈ I) :=
  Iff.rfl

/-- Characterization of `IsSignInvariantPlaneIdeal`. -/
public theorem isSignInvariantPlaneIdeal_iff (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (PlanePoly K)) :
    IsSignInvariantPlaneIdeal K n I ↔
      (IsPunctualPlaneIdeal K n I ∧ ∀ P ∈ I, negPlaneInvolution K P ∈ I) :=
  Iff.rfl

/-- If every generator `s ∈ S` is even or odd under `(x, y) ↦ (-x, -y)`, then `Ideal.span S` is
invariant under `negPlaneInvolution`. -/
public theorem negPlaneInvolution_mem_span_of_neg_mem {R : Type*} [CommRing R]
    (S : Set (PlanePoly R))
    (hS : ∀ s ∈ S, negPlaneInvolution R s = s ∨ negPlaneInvolution R s = -s)
    {P : PlanePoly R} (hP : P ∈ Ideal.span S) :
    negPlaneInvolution R P ∈ Ideal.span S := by
  have hle : Ideal.span S ≤ (Ideal.span S).comap (negPlaneInvolution R).toRingHom := by
    rw [Ideal.span_le]
    intro s hs
    change negPlaneInvolution R s ∈ Ideal.span S
    rcases hS s hs with heven | hodd
    · rw [heven]; exact Ideal.subset_span hs
    · rw [hodd]; exact (Ideal.span S).neg_mem (Ideal.subset_span hs)
  exact hle hP

end GeneralizedHilbert

/-! ### Private non-vacuity and sharpness checks -/

section NonVacuityChecks

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem conjAct_matrix2_isLieEquiv (g : ConjAct (GL (Fin 2) ℚ)) :
    ∃ e : Matrix (Fin 2) (Fin 2) ℚ ≃ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ,
      ∀ x : Matrix (Fin 2) (Fin 2) ℚ, g • x = e x := by
  refine ⟨conjMatrixLieEquiv (ConjAct.ofConjAct g), fun x ↦ ?_⟩
  rw [ConjAct.units_smul_def, conjMatrixLieEquiv_apply]

example :
    ∃ e : Matrix (Fin 2) (Fin 2) ℚ, e ≠ 0 ∧
      lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) (e, e) ∈
        GeneralizedLieHilbertScheme ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 ∧
      lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) (e, e) ∈
        GeneralizedLieHilbertZeroFiber ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 ∧
      lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) (e, e) ∈
        GeneralizedLieHilbertRegularPart ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 := by
  obtain ⟨e, hne, _, _, hpair, hzero, hreg⟩ := exists_isRegularCommutingPairZeroFiber_matrix2_rat
  refine ⟨e, hne, ?_, ?_, ?_⟩
  · exact (lieHilbertQuotientMk_mem_generalizedLieHilbertScheme_iff
      conjAct_matrix2_isLieEquiv 2 (e, e)).mpr hpair
  · exact (lieHilbertQuotientMk_mem_generalizedLieHilbertZeroFiber_iff
      conjAct_matrix2_isLieEquiv 2 (e, e)).mpr hzero
  · exact (lieHilbertQuotientMk_mem_generalizedLieHilbertRegularPart_iff
      conjAct_matrix2_isLieEquiv 2 (e, e)).mpr ⟨hpair, hreg⟩

example :
    let p : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ :=
      (Matrix.single 0 1 1, Matrix.single 1 0 1)
    lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) p ∉
        GeneralizedLieHilbertScheme ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 ∧
      lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) p ∉
        GeneralizedLieHilbertZeroFiber ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 ∧
      lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) p ∉
        GeneralizedLieHilbertRegularPart ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 := by
  intro p
  have hnot_scheme :
      lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) p ∉
        GeneralizedLieHilbertScheme ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 := by
    rw [lieHilbertQuotientMk_mem_generalizedLieHilbertScheme_iff conjAct_matrix2_isLieEquiv]
    intro hpair
    have hcomm : ⁅p.1, p.2⁆ = 0 := (isCommutingPair_iff p).mp
      ((isRegularCommutingPair_iff ℚ 2 p).mp hpair).1
    rw [LieRing.of_associative_ring_bracket] at hcomm
    have h00 := congrFun (congrFun hcomm 0) 0
    simp [p, Matrix.mul_apply, Matrix.single] at h00
  exact ⟨hnot_scheme,
    fun h ↦ hnot_scheme (generalizedLieHilbertZeroFiber_subset_scheme ℚ _ _ 2 h),
    fun h ↦ hnot_scheme (generalizedLieHilbertRegularPart_subset_scheme ℚ _ _ 2 h)⟩

private def diagMatrix2Rat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, 0]

private def diagMatrix2CentralizerEquiv :
    centralizerSubalgebra ℚ diagMatrix2Rat ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun C := ![C.1 0 0, C.1 1 1]
  invFun v := ⟨Matrix.diagonal v, by
    rw [mem_centralizerSubalgebra_iff, LieRing.of_associative_ring_bracket]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagMatrix2Rat, Matrix.mul_apply, Matrix.diagonal]⟩
  left_inv C := by
    have hC := (mem_centralizerSubalgebra_iff ℚ diagMatrix2Rat C.1).mp C.2
    rw [LieRing.of_associative_ring_bracket] at hC
    have h01 := congrFun (congrFun hC 0) 1
    have h10 := congrFun (congrFun hC 1) 0
    simp [diagMatrix2Rat, Matrix.mul_apply, Matrix.diagonal] at h01 h10
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h01, h10]
  right_inv v := by ext i; fin_cases i <;> simp [Matrix.diagonal]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private theorem isLieAbelian_centralizerSubalgebra_diagMatrix2Rat :
    IsLieAbelian (centralizerSubalgebra ℚ diagMatrix2Rat) := by
  constructor; intro X Y
  apply Subtype.ext
  change ⁅X.1, Y.1⁆ = 0
  have hX := (mem_centralizerSubalgebra_iff ℚ diagMatrix2Rat X.1).mp X.2
  have hY := (mem_centralizerSubalgebra_iff ℚ diagMatrix2Rat Y.1).mp Y.2
  rw [LieRing.of_associative_ring_bracket] at hX hY ⊢
  have hX01 := congrFun (congrFun hX 0) 1
  have hX10 := congrFun (congrFun hX 1) 0
  have hY01 := congrFun (congrFun hY 0) 1
  have hY10 := congrFun (congrFun hY 1) 0
  simp [diagMatrix2Rat, Matrix.mul_apply, Matrix.diagonal] at hX01 hX10 hY01 hY10
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, hX01, hX10, hY01, hY10, mul_comm]

example :
    let H : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, 0]
    lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) (H, H) ∈
        GeneralizedLieHilbertScheme ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 ∧
      lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) (H, H) ∈
        GeneralizedLieHilbertRegularPart ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 ∧
      lieHilbertQuotientMk (ConjAct (GL (Fin 2) ℚ)) (H, H) ∉
        GeneralizedLieHilbertZeroFiber ℚ (Matrix (Fin 2) (Fin 2) ℚ)
          (ConjAct (GL (Fin 2) ℚ)) 2 := by
  have hreg : IsRegularLieElem ℚ 2 diagMatrix2Rat := by
    rw [isRegularLieElem_iff, diagMatrix2CentralizerEquiv.finrank_eq, Module.finrank_fin_fun]
  have hpair : IsRegularCommutingPair ℚ 2 (diagMatrix2Rat, diagMatrix2Rat) :=
    isRegularCommutingPair_of_isRegularLieElem_of_isAbelian ℚ hreg
      isLieAbelian_centralizerSubalgebra_diagMatrix2Rat (isCommutingPair_self diagMatrix2Rat)
  have hnot_nil : ¬ IsNilpotent (ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) diagMatrix2Rat) := by
    rintro ⟨k, hk⟩
    let E : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
    have hstep : ∀ m : ℕ, (ad ℚ (Matrix (Fin 2) (Fin 2) ℚ) diagMatrix2Rat ^ m) E = E := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        change ⁅diagMatrix2Rat, E⁆ = E
        rw [LieRing.of_associative_ring_bracket]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [diagMatrix2Rat, E, Matrix.mul_apply, Matrix.diagonal, Matrix.single]
    have hE0 : E = 0 := by
      rw [← hstep k, hk]; rfl
    have h01 := congrFun (congrFun hE0 0) 1
    simp [E, Matrix.single] at h01
  refine ⟨?_, ?_, ?_⟩
  · exact (lieHilbertQuotientMk_mem_generalizedLieHilbertScheme_iff
      conjAct_matrix2_isLieEquiv 2 (diagMatrix2Rat, diagMatrix2Rat)).mpr hpair
  · exact (lieHilbertQuotientMk_mem_generalizedLieHilbertRegularPart_iff
      conjAct_matrix2_isLieEquiv 2 (diagMatrix2Rat, diagMatrix2Rat)).mpr
        ⟨hpair, (hasRegularCoordinate_iff ℚ 2 _).mpr (Or.inl hreg)⟩
  · rw [lieHilbertQuotientMk_mem_generalizedLieHilbertZeroFiber_iff conjAct_matrix2_isLieEquiv]
    intro hzero
    exact hnot_nil ((isRegularCommutingPairZeroFiber_iff ℚ 2 _).mp hzero).2.1

example :
    IsSignInvariantPlaneIdeal ℚ 3 (genericZeroFiberIdeal ℚ 3 ![0, 1, 0]) := by
  rw [isSignInvariantPlaneIdeal_iff]
  refine ⟨isPunctualPlaneIdeal_genericZeroFiberIdeal ℚ 3 ![0, 1, 0], fun P hP ↦ ?_⟩
  rw [genericZeroFiberIdeal_def] at hP ⊢
  refine negPlaneInvolution_mem_span_of_neg_mem _ (fun s hs ↦ ?_) hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl
  · right
    simp [map_pow, negPlaneInvolution_planeX]
    ring
  · right
    simp [Fin.sum_univ_three, map_add, map_neg, negPlaneInvolution_planeX,
      negPlaneInvolution_planeY]
    ring

example :
    IsPunctualPlaneIdeal ℚ 2 (genericPlaneIdeal ℚ 2 ![1, 0] ![0, 0]) ∧
      ¬ IsSignInvariantPlaneIdeal ℚ 2 (genericPlaneIdeal ℚ 2 ![1, 0] ![0, 0]) := by
  refine ⟨isPunctualPlaneIdeal_genericPlaneIdeal ℚ 2 ![1, 0] ![0, 0], fun hsign ↦ ?_⟩
  have hinv := (isSignInvariantPlaneIdeal_iff ℚ 2 _).mp hsign |>.2
  let g₁ : PlanePoly ℚ :=
    planeX ℚ ^ 2 - ∑ i : Fin 2, MvPolynomial.C ((![1, 0] : Fin 2 → ℚ) i) * planeX ℚ ^ (2 - 1 - i.1)
  have hg₁_mem : g₁ ∈ genericPlaneIdeal ℚ 2 ![1, 0] ![0, 0] := by
    rw [genericPlaneIdeal_def]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hneg_mem : negPlaneInvolution ℚ g₁ ∈ genericPlaneIdeal ℚ 2 ![1, 0] ![0, 0] :=
    hinv g₁ hg₁_mem
  let ev : PlanePoly ℚ →ₐ[ℚ] ℚ := MvPolynomial.aeval (![1, 0] : Fin 2 → ℚ)
  have hle : genericPlaneIdeal ℚ 2 ![1, 0] ![0, 0] ≤ RingHom.ker ev.toRingHom := by
    rw [genericPlaneIdeal_def, Ideal.span_le]
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    change ev s = 0
    rcases hs with rfl | rfl <;>
      simp [ev, Fin.sum_univ_two, planeX_def, planeY_def]
  have hev0 : ev (negPlaneInvolution ℚ g₁) = 0 := hle hneg_mem
  have hneg_g₁ : negPlaneInvolution ℚ g₁ = planeX ℚ ^ 2 + planeX ℚ := by
    simp only [g₁, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, map_sub, map_add, map_mul, map_pow,
      negPlaneInvolution_planeX, map_one, map_zero]
    ring
  have hev2 : ev (negPlaneInvolution ℚ g₁) = 2 := by
    rw [hneg_g₁]
    simp [ev, planeX_def]
    norm_num
  linarith

end NonVacuityChecks

end PaperLib.AlgebraicGeometry
