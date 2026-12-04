/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Matrix Model for Split-Prime PEL Mumford–Raynaud Degeneration

This module formalizes an algebraic matrix model of split-prime unitary PEL Mumford–Raynaud
1-motives, Cartier–Mumford duality, symmetric Raynaud period-lattice pushouts, toroidal cone
monomials, and level-`p ^ m` torsion automorphisms, motivated by G. Faltings and C.-L. Chai
(1990), Ch. II–III and Ch. V, Thm. 1.5, and K.-W. Lan (2013), Thm. 4.2.1.14 and Thm. 5.2.7.14.

In this model, character and cocharacter lattices of rank `2t` at a split prime are represented by
`(Fin t → ℤ) × (Fin t → ℤ)`, the abelian-part points over a commutative ring `R` by `Fin d → R`,
and the extension homomorphisms, period pairings, and toroidal valuations by explicit matrices over
`ℤ` and `R` with independent conjugate-factor blocks.

## Main definitions

* `UnitaryPelCusp`, `IsOddPrime`, `two_isUnit_levelMod`: discrete boundary cusp invariants
  `(t, r₀, s₀, p, m)` and invertibility of `2` modulo `p ^ m` for odd primes `p ≥ 3`.
* `PelRaynaudMotive`, `polHom`, `charHom`, `cocharHom`, `periodPair`, `quadExpPos`, `quadExpNeg`:
  algebraic matrix model for a split-prime PEL Mumford–Raynaud 1-motive with distinct conjugate
  blocks and `ℤ`-valued toroidal valuation matrices.
* `IsPosPolarized`, `IsConePos`, `IsPelSymmetric`, `IsDegenerating`: Faltings–Chai positivity,
  extension compatibility, and period-symmetry admissibility predicates.
* `dualMotive`, `RaynaudPushout`, `raynaudQuot`, `periodEmbed`, `pelMotiveEquiv`: Cartier–Mumford
  duality for invertible polarizations and the equivalence with symmetric Raynaud pushouts.
* `coneExpIdx`, `coneMonomial`, `cuspMonomial`, `IsCoprimePol`, `torsionEquiv`: toroidal formal
  completion `q`-monomials in `MvPowerSeries ι R` and prime-to-`p` level-`p ^ m` automorphisms.

## Main results

* `charHom_polHom_eq`, `periodPair_polHom_symm`: Raynaud compatibility `c(φ_Y(y)) = λ_B(c∨(y))`
  and period symmetry `τ(y₁, φ_Y(y₂)) = τ(y₂, φ_Y(y₁))`.
* `isDegenerating_dualMotive`, `dualMotive_dualMotive`: preservation of `IsDegenerating` and
  exact biduality under `dualMotive` when `Φ` and `λ_B` have unit determinants.
* `raynaud_exact_seq`, `isDegenerating_iff_isSymmPushout`, `periodEmbed_injective`: exactness of
  `0 → T_fib → G♮ → B → 0`, equivalence of admissible motives and pushouts, and characteristic-zero
  period-lattice injectivity.
* `coneMonomial_mem_maximalIdeal`, `cuspMonomial_mem_maximalIdeal`: membership of nonzero
  cocharacter `q`-monomials in the maximal ideal over local rings.
* `nonpos_quad_violates_conePos`, `charHom_ne_zero_of_pos_ne_neg`, `skewPerturb_breaks_symmetry`:
  sharpness and obstruction results.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Springer (1990),
  `doi:10.1007/978-3-662-02632-8`, ISBN `9783642080883`.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, Princeton Univ. Press
  (2013), ISBN `9780691156545`.
* B. Moonen, *Serre–Tate theory for moduli spaces of PEL type*, Ann. Sci. Éc. Norm. Supér. (4)
  **37** (2004), 223–269, `doi:10.1016/j.ansens.2003.04.004`.
* N. M. Katz, *p-Adic L-functions for CM fields*, Invent. Math. **49** (1978), 199–297,
  `doi:10.1007/bf01390187`.
-/

public section

namespace PaperLib.AlgebraicGeometry.AbelianVarieties.MumfordRaynaudDeg

open scoped Matrix

/-! ## Section 1: Unitary PEL Boundary Cusps and Odd Primes -/

/-- Discrete boundary cusp invariants for a unitary `GU(r, s)` PEL datum at an odd prime `p`
and principal prime-power level `p ^ m`, parameterized additively by isotropic torus rank
`cuspRank` and anisotropic summands `holAniso`, `antiAniso`. -/
structure UnitaryPelCusp where
  /-- Isotropic boundary torus rank `t`. -/
  cuspRank : ℕ
  /-- Anisotropic holomorphic rank summand `r₀` with `r = t + r₀`. -/
  holAniso : ℕ
  /-- Anisotropic antiholomorphic rank summand `s₀` with `s = t + s₀`. -/
  antiAniso : ℕ
  /-- Odd rational prime `p` for the level modulus `p ^ m`. -/
  levelPrime : ℕ
  /-- Principal level exponent `m` defining modulus `p ^ m`. -/
  levelExp : ℕ

/-- Holomorphic unitary signature `r = t + r₀` of a PEL boundary cusp. -/
@[expose] def holRank (C : UnitaryPelCusp) : ℕ := C.cuspRank + C.holAniso

/-- Antiholomorphic unitary signature `s = t + s₀` of a PEL boundary cusp. -/
@[expose] def antiRank (C : UnitaryPelCusp) : ℕ := C.cuspRank + C.antiAniso

/-- Ambient Hermitian module rank `n = r + s` of a unitary PEL cusp. -/
@[expose] def ambiRank (C : UnitaryPelCusp) : ℕ := holRank C + antiRank C

/-- Boundary abelian-part rank `r₀ + s₀` along a cusp stratum. -/
@[expose] def abelRank (C : UnitaryPelCusp) : ℕ := C.holAniso + C.antiAniso

/-- Principal prime-power level modulus `p ^ m` at `C.levelPrime`. -/
@[expose] def levelMod (C : UnitaryPelCusp) : ℕ := C.levelPrime ^ C.levelExp

/-- Odd prime predicate `Nat.Prime p ∧ 3 ≤ p`. -/
@[expose] def IsOddPrime (p : ℕ) : Prop := Nat.Prime p ∧ 3 ≤ p

/-- The isotropic torus rank `t` is bounded by the Witt index upper bound `min r s`. -/
theorem cuspRank_le_min (C : UnitaryPelCusp) :
    C.cuspRank ≤ min (holRank C) (antiRank C) := by
  rw [le_min_iff]
  unfold holRank antiRank
  omega

/-- Decomposition `abelRank C + 2 * C.cuspRank = ambiRank C` of the ambient rank. -/
theorem abelRank_add_two_mul_cuspRank (C : UnitaryPelCusp) :
    abelRank C + 2 * C.cuspRank = ambiRank C := by
  unfold abelRank ambiRank holRank antiRank
  omega

/-- Every odd prime `p ≥ 3` is odd and coprime to `2`. -/
theorem oddPrime_odd_coprime {p : ℕ} (hp : IsOddPrime p) :
    Odd p ∧ Nat.Coprime 2 p := by
  rcases hp with ⟨hprime, hp3⟩
  have hne2 : p ≠ 2 := by omega
  have hodd : Odd p := hprime.odd_of_ne_two hne2
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hdvd
    rcases hodd with ⟨k, hk⟩
    omega
  exact ⟨hodd, hcop⟩

/-- Over `ZMod (p ^ m)` for an odd prime `p ≥ 3`, `2` is a unit. -/
theorem two_isUnit_levelMod (C : UnitaryPelCusp) (hp : IsOddPrime C.levelPrime) :
    IsUnit (2 : ZMod (levelMod C)) := by
  have hcop2p : Nat.Coprime 2 C.levelPrime := (oddPrime_odd_coprime hp).2
  have hcopPow : Nat.Coprime 2 (levelMod C) := hcop2p.pow_right C.levelExp
  exact (ZMod.isUnit_iff_coprime 2 (levelMod C)).2 hcopPow

/-! ## Section 2: Split-Prime PEL Mumford-Raynaud 1-Motives and Period Pairings -/

/-- Algebraic matrix model for a split-prime PEL Mumford–Raynaud 1-motive of torus rank `t`
and abelian-part rank `d` over a commutative ring `R`, carrying independent `𝔭`- and
`𝔭̄`-conjugate blocks for `c`, `c∨`, `B_τ`, and `M_τ`. -/
@[ext] structure PelRaynaudMotive (t d : ℕ) (R : Type*) [CommRing R] where
  /-- Matrix `Φ` defining the block polarization `φ_Y = Φ ⊕ Φᵀ : Y⁺ ⊕ Y⁻ → X⁺ ⊕ X⁻`. -/
  polMat : Matrix (Fin t) (Fin t) ℤ
  /-- Matrix `λ_B` defining the abelian-part polarization `B(R) →ₗ[R] B∨(R)`. -/
  abelPol : Matrix (Fin d) (Fin d) R
  /-- Raynaud character extension matrix `c⁺ : X⁺ →+ B∨(R)` on the `𝔭`-factor. -/
  extMatPos : Matrix (Fin d) (Fin t) R
  /-- Raynaud character extension matrix `c⁻ : X⁻ →+ B∨(R)` on the `𝔭̄`-factor. -/
  extMatNeg : Matrix (Fin d) (Fin t) R
  /-- Dual Raynaud cocharacter matrix `(c∨)⁺ : Y⁺ →+ B(R)` on the `𝔭`-factor. -/
  dualExtMatPos : Matrix (Fin d) (Fin t) R
  /-- Dual Raynaud cocharacter matrix `(c∨)⁻ : Y⁻ →+ B(R)` on the `𝔭̄`-factor. -/
  dualExtMatNeg : Matrix (Fin d) (Fin t) R
  /-- Algebraic bilinear period matrix `B_τ⁺` on `Y⁺ × X⁺`. -/
  periodBilinPos : Matrix (Fin t) (Fin t) R
  /-- Algebraic bilinear period matrix `B_τ⁻` on `Y⁻ × X⁻`. -/
  periodBilinNeg : Matrix (Fin t) (Fin t) R
  /-- Toroidal cusp valuation matrix `M_τ⁺` in `ℤ` on `Y⁺ × X⁺`. -/
  periodExpPos : Matrix (Fin t) (Fin t) ℤ
  /-- Toroidal cusp valuation matrix `M_τ⁻` in `ℤ` on `Y⁻ × X⁻`. -/
  periodExpNeg : Matrix (Fin t) (Fin t) ℤ

/-- Conjugate-split lattice polarization `φ_Y : Y⁺ ⊕ Y⁻ →+ X⁺ ⊕ X⁻`, acting by `Φ` on the
`𝔭`-component and `Φᵀ` on the `𝔭̄`-component. -/
@[expose] def polHom {t d : ℕ} {R : Type*} [CommRing R] (M : PelRaynaudMotive t d R) :
    ((Fin t → ℤ) × (Fin t → ℤ)) →+ ((Fin t → ℤ) × (Fin t → ℤ)) where
  toFun y := (M.polMat.mulVec y.1, M.polMatᵀ.mulVec y.2)
  map_zero' := by simp
  map_add' y₁ y₂ := by simp [Matrix.mulVec_add]

/-- Full `2t × 2t` block polarization matrix `Φ ⊕ Φᵀ` on `(Fin t ⊕ Fin t) → ℤ`. -/
@[expose] def polBlock {t d : ℕ} {R : Type*} [CommRing R] (M : PelRaynaudMotive t d R) :
    Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) ℤ :=
  Matrix.fromBlocks M.polMat 0 0 M.polMatᵀ

/-- Lattice polarization degree `det(Φ ⊕ Φᵀ)` of `φ_Y : Y → X` over `ℤ`. -/
@[expose] def polDegree {t d : ℕ} {R : Type*} [CommRing R] (M : PelRaynaudMotive t d R) : ℤ :=
  (polBlock M).det

/-- Conjugate-swapping duality pairing `⟨(y⁺, y⁻), (x⁺, x⁻)⟩_conj = y⁺·x⁻ + y⁻·x⁺`. -/
@[expose] def conjPair {t : ℕ} (y x : (Fin t → ℤ) × (Fin t → ℤ)) : ℤ :=
  dotProduct y.1 x.2 + dotProduct y.2 x.1

/-- Diagonal trace pairing `⟨(y⁺, y⁻), (x⁺, x⁻)⟩_tr = y⁺·x⁺ + y⁻·x⁻` on split lattices. -/
@[expose] def tracePair {t : ℕ} (y x : (Fin t → ℤ) × (Fin t → ℤ)) : ℤ :=
  dotProduct y.1 x.1 + dotProduct y.2 x.2

/-- `R`-linear abelian-part polarization `λ_B : (Fin d → R) →ₗ[R] (Fin d → R)`. -/
@[expose] def abelPolLin {t d : ℕ} {R : Type*} [CommRing R] (M : PelRaynaudMotive t d R) :
    (Fin d → R) →ₗ[R] (Fin d → R) :=
  Matrix.mulVecLin M.abelPol

private theorem castVec_zero (t : ℕ) (R : Type*) [CommRing R] :
    (fun i : Fin t => (((0 : Fin t → ℤ) i : ℤ) : R)) = 0 := by
  funext _
  simp

private theorem castVec_add {t : ℕ} (R : Type*) [CommRing R] (u v : Fin t → ℤ) :
    (fun i : Fin t => ((u i + v i : ℤ) : R)) =
      (fun i => (u i : R)) + (fun i => (v i : R)) := by
  funext i
  simp [Int.cast_add]

private theorem castVec_mulVec {t : ℕ} (R : Type*) [CommRing R]
    (A : Matrix (Fin t) (Fin t) ℤ) (v : Fin t → ℤ) :
    (fun i : Fin t => ((A.mulVec v i : ℤ) : R)) =
      (A.map (Int.cast : ℤ → R)).mulVec (fun j => (v j : R)) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- Raynaud character extension homomorphism `c : X⁺ ⊕ X⁻ →+ B∨(R)` with independent
`𝔭`- and `𝔭̄`-component matrices `extMatPos`, `extMatNeg`. -/
@[expose] def charHom {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) :
    ((Fin t → ℤ) × (Fin t → ℤ)) →+ (Fin d → R) where
  toFun x :=
    M.extMatPos.mulVec (fun i => (x.1 i : R)) + M.extMatNeg.mulVec (fun i => (x.2 i : R))
  map_zero' := by
    change M.extMatPos.mulVec (fun i => (((0 : Fin t → ℤ) i : ℤ) : R)) +
        M.extMatNeg.mulVec (fun i => (((0 : Fin t → ℤ) i : ℤ) : R)) = 0
    rw [castVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  map_add' x₁ x₂ := by
    change M.extMatPos.mulVec (fun i => ((x₁.1 i + x₂.1 i : ℤ) : R)) +
        M.extMatNeg.mulVec (fun i => ((x₁.2 i + x₂.2 i : ℤ) : R)) = _
    rw [castVec_add, castVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
    abel

/-- Dual Raynaud cocharacter homomorphism `c∨ : Y⁺ ⊕ Y⁻ →+ B(R)` with independent
`𝔭`- and `𝔭̄`-component matrices `dualExtMatPos`, `dualExtMatNeg`. -/
@[expose] def cocharHom {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) :
    ((Fin t → ℤ) × (Fin t → ℤ)) →+ (Fin d → R) where
  toFun y :=
    M.dualExtMatPos.mulVec (fun i => (y.1 i : R)) +
      M.dualExtMatNeg.mulVec (fun i => (y.2 i : R))
  map_zero' := by
    change M.dualExtMatPos.mulVec (fun i => (((0 : Fin t → ℤ) i : ℤ) : R)) +
        M.dualExtMatNeg.mulVec (fun i => (((0 : Fin t → ℤ) i : ℤ) : R)) = 0
    rw [castVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  map_add' y₁ y₂ := by
    change M.dualExtMatPos.mulVec (fun i => ((y₁.1 i + y₂.1 i : ℤ) : R)) +
        M.dualExtMatNeg.mulVec (fun i => ((y₁.2 i + y₂.2 i : ℤ) : R)) = _
    rw [castVec_add, castVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
    abel

/-- Bilinear trivialization pairing `τ(y, x) ∈ R` on `(Y⁺ ⊕ Y⁻) × (X⁺ ⊕ X⁻)`. -/
@[expose] def periodPair {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R)
    (y x : (Fin t → ℤ) × (Fin t → ℤ)) : R :=
  dotProduct (fun i => (y.1 i : R))
    (M.periodBilinPos.mulVec (fun i => (x.1 i : R))) +
  dotProduct (fun i => (y.2 i : R))
    (M.periodBilinNeg.mulVec (fun i => (x.2 i : R)))

/-- Polarized quadratic cusp valuation form `Q⁺(y) = yᵀ (M_τ⁺ Φ) y` on `Y⁺ ≃ ℤ ^ t`. -/
@[expose] def quadExpPos {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (y : Fin t → ℤ) : ℤ :=
  dotProduct y ((M.periodExpPos * M.polMat).mulVec y)

/-- Polarized quadratic cusp valuation form `Q⁻(y) = yᵀ (M_τ⁻ Φᵀ) y` on `Y⁻ ≃ ℤ ^ t`. -/
@[expose] def quadExpNeg {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (y : Fin t → ℤ) : ℤ :=
  dotProduct y ((M.periodExpNeg * M.polMatᵀ).mulVec y)

/-- Total polarized quadratic cusp exponent `Q⁺(y⁺) + Q⁻(y⁻)` on `Y = Y⁺ ⊕ Y⁻`. -/
@[expose] def splitQuadExp {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (y : (Fin t → ℤ) × (Fin t → ℤ)) : ℤ :=
  quadExpPos M y.1 + quadExpNeg M y.2

/-- Symmetric positive-definite lattice polarization predicate on `Φ ∈ M_t(ℤ)`. -/
@[expose] def IsPosPolarized {t : ℕ} (Φ : Matrix (Fin t) (Fin t) ℤ) : Prop :=
  Φᵀ = Φ ∧ Φ.det ≠ 0 ∧ ∀ y : Fin t → ℤ, y ≠ 0 → 0 < dotProduct y (Φ.mulVec y)

/-- Faltings–Chai toroidal cone positivity and valuation symmetry on `M_τ⁺ Φ` and `M_τ⁻ Φᵀ`. -/
@[expose] def IsConePos {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) : Prop :=
  (M.periodExpPos * M.polMat)ᵀ = M.periodExpPos * M.polMat ∧
  (M.periodExpNeg * M.polMatᵀ)ᵀ = M.periodExpNeg * M.polMatᵀ ∧
  (∀ y : Fin t → ℤ, y ≠ 0 → 0 < quadExpPos M y) ∧
  (∀ y : Fin t → ℤ, y ≠ 0 → 0 < quadExpNeg M y)

/-- PEL polarization symmetry and Raynaud extension compatibility on `(λ_B, c, c∨, τ)`. -/
@[expose] def IsPelSymmetric {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) : Prop :=
  M.abelPolᵀ = M.abelPol ∧
  M.extMatPos * M.polMat.map (Int.cast : ℤ → R) = M.abelPol * M.dualExtMatPos ∧
  M.extMatNeg * M.polMatᵀ.map (Int.cast : ℤ → R) = M.abelPol * M.dualExtMatNeg ∧
  (M.periodBilinPos * M.polMat.map (Int.cast : ℤ → R))ᵀ =
    M.periodBilinPos * M.polMat.map (Int.cast : ℤ → R) ∧
  (M.periodBilinNeg * M.polMatᵀ.map (Int.cast : ℤ → R))ᵀ =
    M.periodBilinNeg * M.polMatᵀ.map (Int.cast : ℤ → R)

/-- Admissibility predicate for a polarized degenerating PEL 1-motive over `R`. -/
@[expose] def IsDegenerating {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) : Prop :=
  IsPosPolarized M.polMat ∧ IsPelSymmetric M ∧ IsConePos M

/-- Functorial ring base change of a `PelRaynaudMotive` along `f : R →+* S`. -/
@[expose] def mapMotive {t d : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : PelRaynaudMotive t d R) : PelRaynaudMotive t d S where
  polMat := M.polMat
  abelPol := M.abelPol.map f
  extMatPos := M.extMatPos.map f
  extMatNeg := M.extMatNeg.map f
  dualExtMatPos := M.dualExtMatPos.map f
  dualExtMatNeg := M.dualExtMatNeg.map f
  periodBilinPos := M.periodBilinPos.map f
  periodBilinNeg := M.periodBilinNeg.map f
  periodExpPos := M.periodExpPos
  periodExpNeg := M.periodExpNeg

/-- Unconditional conjugate-pair symmetry `⟨y₁, φ_Y(y₂)⟩_conj = ⟨y₂, φ_Y(y₁)⟩_conj` for
any split-prime block polarization `φ_Y = Φ ⊕ Φᵀ`. -/
theorem conjPair_polHom_symm {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (y₁ y₂ : (Fin t → ℤ) × (Fin t → ℤ)) :
    conjPair y₁ (polHom M y₂) = conjPair y₂ (polHom M y₁) := by
  unfold conjPair polHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h1 : dotProduct (M.polMat.mulVec y₁.1) y₂.2 = dotProduct y₂.2 (M.polMat.mulVec y₁.1) :=
    dotProduct_comm _ _
  have h2 : dotProduct (M.polMat.vecMul y₁.2) y₂.1 =
      dotProduct y₂.1 (M.polMatᵀ.mulVec y₁.2) := by
    rw [dotProduct_comm, ← Matrix.mulVec_transpose]
  linarith

/-- Symmetric matrices `Φᵀ = Φ` make the diagonal trace pairing `φ_Y`-symmetric. -/
theorem tracePair_polHom_symm {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hsym : M.polMatᵀ = M.polMat)
    (y₁ y₂ : (Fin t → ℤ) × (Fin t → ℤ)) :
    tracePair y₁ (polHom M y₂) = tracePair y₂ (polHom M y₁) := by
  unfold tracePair polHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsym]
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
  rw [← Matrix.mulVec_transpose, hsym, ← Matrix.mulVec_transpose, hsym]
  rw [dotProduct_comm (M.polMat.mulVec y₁.1) y₂.1]
  rw [dotProduct_comm (M.polMat.mulVec y₁.2) y₂.2]

/-- Positive-definiteness of `⟨y, φ_Y(y)⟩_tr > 0` on every nonzero `y ∈ Y⁺ ⊕ Y⁻`. -/
theorem tracePair_polHom_pos {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hpos : IsPosPolarized M.polMat)
    {y : (Fin t → ℤ) × (Fin t → ℤ)} (hy : y ≠ 0) :
    0 < tracePair y (polHom M y) := by
  rcases hpos with ⟨hsym, _, hpd⟩
  unfold tracePair polHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsym]
  by_cases hy1 : y.1 = 0
  · have hy2 : y.2 ≠ 0 := fun h2 => hy (Prod.ext hy1 h2)
    have hp2 : 0 < dotProduct y.2 (M.polMat.mulVec y.2) := hpd y.2 hy2
    simp [hy1, hp2]
  · have hp1 : 0 < dotProduct y.1 (M.polMat.mulVec y.1) := hpd y.1 hy1
    by_cases hy2 : y.2 = 0
    · simp [hy2, hp1]
    · have hp2 : 0 < dotProduct y.2 (M.polMat.mulVec y.2) := hpd y.2 hy2
      linarith

/-- Positive-definiteness of `splitQuadExp M y > 0` on every nonzero `y ∈ Y⁺ ⊕ Y⁻`. -/
theorem splitQuadExp_pos {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hcone : IsConePos M)
    {y : (Fin t → ℤ) × (Fin t → ℤ)} (hy : y ≠ 0) :
    0 < splitQuadExp M y := by
  rcases hcone with ⟨_, _, hpos1, hpos2⟩
  unfold splitQuadExp
  by_cases hy1 : y.1 = 0
  · have hy2 : y.2 ≠ 0 := fun h2 => hy (Prod.ext hy1 h2)
    have hp2 : 0 < quadExpNeg M y.2 := hpos2 y.2 hy2
    have hz1 : quadExpPos M y.1 = 0 := by simp [quadExpPos, hy1]
    linarith
  · have hp1 : 0 < quadExpPos M y.1 := hpos1 y.1 hy1
    by_cases hy2 : y.2 = 0
    · have hz2 : quadExpNeg M y.2 = 0 := by simp [quadExpNeg, hy2]
      linarith
    · have hp2 : 0 < quadExpNeg M y.2 := hpos2 y.2 hy2
      linarith

/-- The lattice polarization degree `det(Φ ⊕ Φᵀ)` equals the exact square `det(Φ) ^ 2`. -/
theorem polDegree_eq_sq {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) :
    polDegree M = M.polMat.det ^ 2 := by
  unfold polDegree polBlock
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, sq]

/-- Positive polarization degree `0 < polDegree M` whenever `det(Φ) ≠ 0`. -/
theorem polDegree_pos {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hdet : M.polMat.det ≠ 0) :
    0 < polDegree M := by
  rw [polDegree_eq_sq]
  exact sq_pos_of_ne_zero hdet

/-- Raynaud extension compatibility `c(φ_Y(y)) = λ_B(c∨(y))` for every `y ∈ Y⁺ ⊕ Y⁻`. -/
theorem charHom_polHom_eq {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hpel : IsPelSymmetric M)
    (y : (Fin t → ℤ) × (Fin t → ℤ)) :
    charHom M (polHom M y) = abelPolLin M (cocharHom M y) := by
  rcases hpel with ⟨_, hcompatPos, hcompatNeg, _, _⟩
  unfold charHom polHom abelPolLin cocharHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVecLin_apply]
  rw [castVec_mulVec R M.polMat y.1, castVec_mulVec R M.polMatᵀ y.2]
  have hmapT : M.polMatᵀ.map (Int.cast : ℤ → R) = (M.polMat.map (Int.cast : ℤ → R))ᵀ := by
    ext i j
    rfl
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcompatPos]
  rw [hmapT]
  rw [hmapT] at hcompatNeg
  rw [hcompatNeg]
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private theorem dotProduct_symm_mulVec {t : ℕ} {R : Type*} [CommRing R]
    {S : Matrix (Fin t) (Fin t) R} (hS : Sᵀ = S) (u v : Fin t → R) :
    dotProduct u (S.mulVec v) = dotProduct v (S.mulVec u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]

/-- Faltings–Chai bilinear period symmetry `τ(y₁, φ_Y(y₂)) = τ(y₂, φ_Y(y₁))` across
both conjugate factors of `Y = Y⁺ ⊕ Y⁻`. -/
theorem periodPair_polHom_symm {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hpel : IsPelSymmetric M)
    (y₁ y₂ : (Fin t → ℤ) × (Fin t → ℤ)) :
    periodPair M y₁ (polHom M y₂) = periodPair M y₂ (polHom M y₁) := by
  rcases hpel with ⟨_, _, _, htauPos, htauNeg⟩
  unfold periodPair polHom
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [castVec_mulVec R M.polMat y₂.1, castVec_mulVec R M.polMatᵀ y₂.2]
  rw [castVec_mulVec R M.polMat y₁.1, castVec_mulVec R M.polMatᵀ y₁.2]
  have hmapT : M.polMatᵀ.map (Int.cast : ℤ → R) = (M.polMat.map (Int.cast : ℤ → R))ᵀ := by
    ext i j
    rfl
  rw [hmapT]
  rw [hmapT] at htauNeg
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [dotProduct_symm_mulVec htauPos (fun i => (y₁.1 i : R)) (fun i => (y₂.1 i : R))]
  rw [dotProduct_symm_mulVec htauNeg (fun i => (y₁.2 i : R)) (fun i => (y₂.2 i : R))]

/-- Base change along a ring homomorphism `f : R →+* S` preserves `IsDegenerating`. -/
theorem isDegenerating_mapMotive {t d : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {M : PelRaynaudMotive t d R} (hM : IsDegenerating M) :
    IsDegenerating (mapMotive f M) := by
  rcases hM with ⟨hpol, ⟨habel, hcPos, hcNeg, htPos, htNeg⟩, hcone⟩
  refine ⟨hpol, ⟨?_, ?_, ?_, ?_, ?_⟩, hcone⟩
  · dsimp only [mapMotive]
    ext i j
    simp [← congrArg (fun A => A i j) habel]
  · dsimp only [mapMotive]
    ext i j
    have hij := congrArg (fun A => A i j) hcPos
    simpa [Matrix.mul_apply, map_sum, map_mul] using congrArg f hij
  · dsimp only [mapMotive]
    ext i j
    have hij := congrArg (fun A => A i j) hcNeg
    simpa [Matrix.transpose_apply, Matrix.mul_apply, map_sum, map_mul] using congrArg f hij
  · dsimp only [mapMotive]
    ext i j
    have hij := congrArg (fun A => A i j) htPos
    simpa [Matrix.transpose_apply, Matrix.mul_apply, map_sum, map_mul] using congrArg f hij
  · dsimp only [mapMotive]
    ext i j
    have hij := congrArg (fun A => A i j) htNeg
    simpa [Matrix.transpose_apply, Matrix.mul_apply, map_sum, map_mul] using congrArg f hij

theorem polDegree_mapMotive {t d : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : PelRaynaudMotive t d R) :
    polDegree (mapMotive f M) = polDegree M :=
  rfl


/-! ## Section 3: Cartier-Mumford Duality and Raynaud Period-Lattice Equivalence -/

private theorem isUnit_det_transpose {t : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin t) (Fin t) R} (hu : IsUnit A.det) : IsUnit Aᵀ.det := by
  simpa [Matrix.det_transpose] using hu

private theorem isUnit_det_inv {t : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin t) (Fin t) R} (hu : IsUnit A.det) : IsUnit A⁻¹.det := by
  have hmul : (A⁻¹ * A).det = (1 : Matrix (Fin t) (Fin t) R).det := by
    rw [Matrix.nonsing_inv_mul A hu]
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  exact isUnit_iff_exists_inv.2 ⟨A.det, hmul⟩

private theorem inv_inv_of_isUnit_det {t : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin t) (Fin t) R} (hu : IsUnit A.det) : A⁻¹⁻¹ = A := by
  have huInv : IsUnit A⁻¹.det := isUnit_det_inv hu
  calc
    A⁻¹⁻¹ = 1 * A⁻¹⁻¹ := by rw [Matrix.one_mul]
    _ = (A * A⁻¹) * A⁻¹⁻¹ := by rw [Matrix.mul_nonsing_inv A hu]
    _ = A * (A⁻¹ * A⁻¹⁻¹) := by rw [Matrix.mul_assoc]
    _ = A * 1 := by rw [Matrix.mul_nonsing_inv A⁻¹ huInv]
    _ = A := by rw [Matrix.mul_one]

private theorem transpose_inv_of_isUnit_det {t : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin t) (Fin t) R} (hu : IsUnit A.det) : (A⁻¹)ᵀ = (Aᵀ)⁻¹ := by
  have huT : IsUnit Aᵀ.det := isUnit_det_transpose hu
  have hmul : Aᵀ * (A⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hu, Matrix.transpose_one]
  calc
    (A⁻¹)ᵀ = 1 * (A⁻¹)ᵀ := by rw [Matrix.one_mul]
    _ = ((Aᵀ)⁻¹ * Aᵀ) * (A⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul Aᵀ huT]
    _ = (Aᵀ)⁻¹ * (Aᵀ * (A⁻¹)ᵀ) := by rw [Matrix.mul_assoc]
    _ = (Aᵀ)⁻¹ * 1 := by rw [hmul]
    _ = (Aᵀ)⁻¹ := by rw [Matrix.mul_one]

private theorem map_inv_of_isUnit_det {t : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {A : Matrix (Fin t) (Fin t) R} (hu : IsUnit A.det) :
    (A⁻¹).map f = (A.map f)⁻¹ := by
  have huMap : IsUnit (A.map f).det := by
    have hdet : (A.map f).det = f A.det := (f.map_det A).symm
    rw [hdet]
    exact hu.map f
  have hmul : A.map f * (A⁻¹).map f = 1 := by
    ext i j
    have hij := congrArg (fun M => M i j) (Matrix.mul_nonsing_inv A hu)
    simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul, apply_ite] using congrArg f hij
  calc
    (A⁻¹).map f = 1 * (A⁻¹).map f := by rw [Matrix.one_mul]
    _ = ((A.map f)⁻¹ * A.map f) * (A⁻¹).map f := by rw [Matrix.nonsing_inv_mul (A.map f) huMap]
    _ = (A.map f)⁻¹ * (A.map f * (A⁻¹).map f) := by rw [Matrix.mul_assoc]
    _ = (A.map f)⁻¹ * 1 := by rw [hmul]
    _ = (A.map f)⁻¹ := by rw [Matrix.mul_one]

/-- Cartier–Mumford dual 1-motive `M∨`, swapping `c ↔ c∨`, transposing the period and
valuation matrices `B_τ, M_τ`, and inverting the polarizations `(Φ, λ_B) ↦ (Φ⁻¹, λ_B⁻¹)`
(valid when `Φ` and `λ_B` have unit determinants). -/
@[expose] noncomputable def dualMotive {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) : PelRaynaudMotive t d R where
  polMat := M.polMat⁻¹
  abelPol := M.abelPol⁻¹
  extMatPos := M.dualExtMatPos
  extMatNeg := M.dualExtMatNeg
  dualExtMatPos := M.extMatPos
  dualExtMatNeg := M.extMatNeg
  periodBilinPos := M.periodBilinPosᵀ
  periodBilinNeg := M.periodBilinNegᵀ
  periodExpPos := M.periodExpPosᵀ
  periodExpNeg := M.periodExpNegᵀ

/-- Exact biduality `dualMotive (dualMotive M) = M` whenever `Φ` and `λ_B` are invertible. -/
theorem dualMotive_dualMotive {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hΦ : IsUnit M.polMat.det) (hB : IsUnit M.abelPol.det) :
    dualMotive (dualMotive M) = M := by
  ext i j <;> simp [dualMotive, inv_inv_of_isUnit_det hΦ, inv_inv_of_isUnit_det hB]

/-- Duality swaps the character and cocharacter arguments of the bilinear period pairing:
`τ∨(x, y) = τ(y, x)`. -/
theorem periodPair_dualMotive {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (x y : (Fin t → ℤ) × (Fin t → ℤ)) :
    periodPair (dualMotive M) x y = periodPair M y x := by
  unfold periodPair dualMotive
  simp only []
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
  rw [Matrix.vecMul_transpose, Matrix.vecMul_transpose]
  rw [dotProduct_comm (M.periodBilinPos.mulVec _) _,
    dotProduct_comm (M.periodBilinNeg.mulVec _) _]

private theorem dotProduct_mulVec_left {t : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin t) (Fin t) R) (y z : Fin t → R) :
    dotProduct (A.mulVec y) z = dotProduct y (Aᵀ.mulVec z) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose]

/-- On the `𝔭`-factor, `quadExpPos (dualMotive M) x` pulls back via `Φ⁻¹`:
`quadExpPos (dualMotive M) x = quadExpPos M (Φ⁻¹ x)` when `(M_τ⁺ Φ)ᵀ = M_τ⁺ Φ`. -/
theorem quadExpPos_dualMotive {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hΦ : IsUnit M.polMat.det)
    (hsym : (M.periodExpPos * M.polMat)ᵀ = M.periodExpPos * M.polMat) (x : Fin t → ℤ) :
    quadExpPos (dualMotive M) x = quadExpPos M (M.polMat⁻¹.mulVec x) := by
  unfold quadExpPos dualMotive
  simp only []
  set y := M.polMat⁻¹.mulVec x
  have hxy : M.polMat.mulVec y = x := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M.polMat hΦ, Matrix.one_mulVec]
  have hRHS : (M.periodExpPosᵀ * M.polMat⁻¹).mulVec x = M.periodExpPosᵀ.mulVec y := by
    rw [← Matrix.mulVec_mulVec]
  calc
    dotProduct x ((M.periodExpPosᵀ * M.polMat⁻¹).mulVec x)
        = dotProduct (M.polMat.mulVec y) (M.periodExpPosᵀ.mulVec y) := by
          rw [hRHS]; nth_rw 1 [← hxy]
    _ = dotProduct y (M.polMatᵀ.mulVec (M.periodExpPosᵀ.mulVec y)) :=
          dotProduct_mulVec_left M.polMat y (M.periodExpPosᵀ.mulVec y)
    _ = dotProduct y ((M.periodExpPos * M.polMat)ᵀ.mulVec y) := by
          rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
    _ = dotProduct y ((M.periodExpPos * M.polMat).mulVec y) := by rw [hsym]

/-- On the `𝔭̄`-factor, `quadExpNeg (dualMotive M) x` pulls back via `(Φ⁻¹)ᵀ`:
`quadExpNeg (dualMotive M) x = quadExpNeg M ((Φ⁻¹)ᵀ x)` when `(M_τ⁻ Φᵀ)ᵀ = M_τ⁻ Φᵀ`. -/
theorem quadExpNeg_dualMotive {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hΦ : IsUnit M.polMat.det)
    (hsym : (M.periodExpNeg * M.polMatᵀ)ᵀ = M.periodExpNeg * M.polMatᵀ) (x : Fin t → ℤ) :
    quadExpNeg (dualMotive M) x = quadExpNeg M ((M.polMat⁻¹)ᵀ.mulVec x) := by
  unfold quadExpNeg dualMotive
  simp only []
  set y := (M.polMat⁻¹)ᵀ.mulVec x
  have hxy : M.polMatᵀ.mulVec y = x := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul M.polMat hΦ,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hRHS : (M.periodExpNegᵀ * (M.polMat⁻¹)ᵀ).mulVec x = M.periodExpNegᵀ.mulVec y := by
    rw [← Matrix.mulVec_mulVec]
  calc
    dotProduct x ((M.periodExpNegᵀ * (M.polMat⁻¹)ᵀ).mulVec x)
        = dotProduct (M.polMatᵀ.mulVec y) (M.periodExpNegᵀ.mulVec y) := by
          rw [hRHS]; nth_rw 1 [← hxy]
    _ = dotProduct y (M.polMat.mulVec (M.periodExpNegᵀ.mulVec y)) := by
          simpa [Matrix.transpose_transpose] using
            dotProduct_mulVec_left M.polMatᵀ y (M.periodExpNegᵀ.mulVec y)
    _ = dotProduct y ((M.periodExpNeg * M.polMatᵀ)ᵀ.mulVec y) := by
          rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = dotProduct y ((M.periodExpNeg * M.polMatᵀ).mulVec y) := by rw [hsym]

/-- Inversion preserves symmetric positive-definite lattice polarizations when `det(Φ)` is a
unit in `ℤ`. -/
theorem isPosPolarized_inv {t : ℕ} {Φ : Matrix (Fin t) (Fin t) ℤ}
    (hΦ : IsPosPolarized Φ) (hu : IsUnit Φ.det) : IsPosPolarized Φ⁻¹ := by
  rcases hΦ with ⟨hsym, _, hpd⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [transpose_inv_of_isUnit_det hu, hsym]
  · exact (isUnit_det_inv hu).ne_zero
  · intro x hx
    set y := Φ⁻¹.mulVec x
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      have hxy : Φ.mulVec y = x := by
        dsimp [y]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Φ hu, Matrix.one_mulVec]
      rw [← hxy, hy0, Matrix.mulVec_zero]
    have hxy : Φ.mulVec y = x := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Φ hu, Matrix.one_mulVec]
    have hEq : dotProduct x (Φ⁻¹.mulVec x) = dotProduct y (Φ.mulVec y) := by
      change dotProduct x y = dotProduct y (Φ.mulVec y)
      rw [← hxy, dotProduct_comm]
    rw [hEq]
    exact hpd y hy

/-- Cartier–Mumford duality preserves `IsPelSymmetric` whenever `Φ` and `λ_B` are invertible. -/
theorem isPelSymmetric_dualMotive {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hpel : IsPelSymmetric M)
    (hΦ : IsUnit M.polMat.det) (hB : IsUnit M.abelPol.det) :
    IsPelSymmetric (dualMotive M) := by
  rcases hpel with ⟨habel, hcPos, hcNeg, htPos, htNeg⟩
  let ΦR : Matrix (Fin t) (Fin t) R := M.polMat.map (Int.cast : ℤ → R)
  have huΦR : IsUnit ΦR.det := by
    have hdet : ΦR.det = ((M.polMat.det : ℤ) : R) :=
      ((Int.castRingHom R).map_det M.polMat).symm
    rw [hdet]
    exact hΦ.map (Int.castRingHom R)
  have huΦRT : IsUnit ΦRᵀ.det := isUnit_det_transpose huΦR
  have hmapInv : (M.polMat⁻¹).map (Int.cast : ℤ → R) = ΦR⁻¹ :=
    map_inv_of_isUnit_det (Int.castRingHom R) hΦ
  have hmapT : M.polMatᵀ.map (Int.cast : ℤ → R) = ΦRᵀ := by
    ext i j
    rfl
  have hmapInvT : (M.polMat⁻¹)ᵀ.map (Int.cast : ℤ → R) = (ΦRᵀ)⁻¹ := by
    rw [transpose_inv_of_isUnit_det hΦ]
    simpa [hmapT] using map_inv_of_isUnit_det (Int.castRingHom R) (isUnit_det_transpose hΦ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [dualMotive]
    rw [transpose_inv_of_isUnit_det hB, habel]
  · dsimp [dualMotive]
    rw [hmapInv]
    calc
      M.dualExtMatPos * ΦR⁻¹ = (M.abelPol⁻¹ * M.abelPol) * (M.dualExtMatPos * ΦR⁻¹) := by
        rw [Matrix.nonsing_inv_mul M.abelPol hB, Matrix.one_mul]
      _ = M.abelPol⁻¹ * ((M.abelPol * M.dualExtMatPos) * ΦR⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = M.abelPol⁻¹ * ((M.extMatPos * ΦR) * ΦR⁻¹) := by rw [hcPos]
      _ = M.abelPol⁻¹ * M.extMatPos := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv ΦR huΦR, Matrix.mul_one]
  · dsimp [dualMotive]
    rw [hmapInvT]
    calc
      M.dualExtMatNeg * (ΦRᵀ)⁻¹ = (M.abelPol⁻¹ * M.abelPol) * (M.dualExtMatNeg * (ΦRᵀ)⁻¹) := by
        rw [Matrix.nonsing_inv_mul M.abelPol hB, Matrix.one_mul]
      _ = M.abelPol⁻¹ * ((M.abelPol * M.dualExtMatNeg) * (ΦRᵀ)⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = M.abelPol⁻¹ * ((M.extMatNeg * ΦRᵀ) * (ΦRᵀ)⁻¹) := by rw [← hmapT, hcNeg]
      _ = M.abelPol⁻¹ * M.extMatNeg := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv ΦRᵀ huΦRT, Matrix.mul_one]
  · dsimp [dualMotive]
    rw [hmapInv]
    have hsym1 : ΦRᵀ * M.periodBilinPosᵀ = M.periodBilinPos * ΦR := by
      simpa [Matrix.transpose_mul] using htPos
    have hprod : M.periodBilinPosᵀ * ΦR⁻¹ = (ΦRᵀ)⁻¹ * M.periodBilinPos := by
      calc
        M.periodBilinPosᵀ * ΦR⁻¹ = ((ΦRᵀ)⁻¹ * ΦRᵀ) * (M.periodBilinPosᵀ * ΦR⁻¹) := by
          rw [Matrix.nonsing_inv_mul ΦRᵀ huΦRT, Matrix.one_mul]
        _ = (ΦRᵀ)⁻¹ * ((ΦRᵀ * M.periodBilinPosᵀ) * ΦR⁻¹) := by
          simp only [Matrix.mul_assoc]
        _ = (ΦRᵀ)⁻¹ * ((M.periodBilinPos * ΦR) * ΦR⁻¹) := by rw [hsym1]
        _ = (ΦRᵀ)⁻¹ * M.periodBilinPos := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv ΦR huΦR, Matrix.mul_one]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_inv_of_isUnit_det huΦR,
      ← hprod]
  · dsimp [dualMotive]
    rw [hmapInvT]
    have hsym2 : ΦR * M.periodBilinNegᵀ = M.periodBilinNeg * ΦRᵀ := by
      rw [hmapT] at htNeg
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using htNeg
    have hprod : M.periodBilinNegᵀ * (ΦRᵀ)⁻¹ = ΦR⁻¹ * M.periodBilinNeg := by
      calc
        M.periodBilinNegᵀ * (ΦRᵀ)⁻¹ = (ΦR⁻¹ * ΦR) * (M.periodBilinNegᵀ * (ΦRᵀ)⁻¹) := by
          rw [Matrix.nonsing_inv_mul ΦR huΦR, Matrix.one_mul]
        _ = ΦR⁻¹ * ((ΦR * M.periodBilinNegᵀ) * (ΦRᵀ)⁻¹) := by
          simp only [Matrix.mul_assoc]
        _ = ΦR⁻¹ * ((M.periodBilinNeg * ΦRᵀ) * (ΦRᵀ)⁻¹) := by rw [hsym2]
        _ = ΦR⁻¹ * M.periodBilinNeg := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv ΦRᵀ huΦRT, Matrix.mul_one]
    have hinvT : ((ΦRᵀ)⁻¹)ᵀ = ΦR⁻¹ := by
      rw [← transpose_inv_of_isUnit_det huΦR, Matrix.transpose_transpose]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hinvT, ← hprod]

/-- Cartier–Mumford duality preserves `IsConePos` whenever `det(Φ)` is a unit in `ℤ`. -/
theorem isConePos_dualMotive {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hcone : IsConePos M) (hΦ : IsUnit M.polMat.det) :
    IsConePos (dualMotive M) := by
  rcases hcone with ⟨hsymPos, hsymNeg, hpdPos, hpdNeg⟩
  have huT : IsUnit M.polMatᵀ.det := isUnit_det_transpose hΦ
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [dualMotive]
    have hsym1 : M.polMatᵀ * M.periodExpPosᵀ = M.periodExpPos * M.polMat := by
      simpa [Matrix.transpose_mul] using hsymPos
    have hprod : M.periodExpPosᵀ * M.polMat⁻¹ = (M.polMatᵀ)⁻¹ * M.periodExpPos := by
      calc
        M.periodExpPosᵀ * M.polMat⁻¹ =
            ((M.polMatᵀ)⁻¹ * M.polMatᵀ) * (M.periodExpPosᵀ * M.polMat⁻¹) := by
          rw [Matrix.nonsing_inv_mul M.polMatᵀ huT, Matrix.one_mul]
        _ = (M.polMatᵀ)⁻¹ * ((M.polMatᵀ * M.periodExpPosᵀ) * M.polMat⁻¹) := by
          simp only [Matrix.mul_assoc]
        _ = (M.polMatᵀ)⁻¹ * ((M.periodExpPos * M.polMat) * M.polMat⁻¹) := by rw [hsym1]
        _ = (M.polMatᵀ)⁻¹ * M.periodExpPos := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv M.polMat hΦ, Matrix.mul_one]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_inv_of_isUnit_det hΦ, ← hprod]
  · dsimp [dualMotive]
    have hsym2 : M.polMat * M.periodExpNegᵀ = M.periodExpNeg * M.polMatᵀ := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hsymNeg
    have hprod : M.periodExpNegᵀ * (M.polMat⁻¹)ᵀ = M.polMat⁻¹ * M.periodExpNeg := by
      calc
        M.periodExpNegᵀ * (M.polMat⁻¹)ᵀ =
            (M.polMat⁻¹ * M.polMat) * (M.periodExpNegᵀ * (M.polMat⁻¹)ᵀ) := by
          rw [Matrix.nonsing_inv_mul M.polMat hΦ, Matrix.one_mul]
        _ = M.polMat⁻¹ * ((M.polMat * M.periodExpNegᵀ) * (M.polMat⁻¹)ᵀ) := by
          simp only [Matrix.mul_assoc]
        _ = M.polMat⁻¹ * ((M.periodExpNeg * M.polMatᵀ) * (M.polMatᵀ)⁻¹) := by
          rw [hsym2, transpose_inv_of_isUnit_det hΦ]
        _ = M.polMat⁻¹ * M.periodExpNeg := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv M.polMatᵀ huT, Matrix.mul_one]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, ← hprod]
  · intro x hx
    rw [quadExpPos_dualMotive M hΦ hsymPos x]
    apply hpdPos
    intro hy0
    apply hx
    have hxy : M.polMat.mulVec (M.polMat⁻¹.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M.polMat hΦ, Matrix.one_mulVec]
    rw [← hxy, hy0, Matrix.mulVec_zero]
  · intro x hx
    rw [quadExpNeg_dualMotive M hΦ hsymNeg x]
    apply hpdNeg
    intro hy0
    apply hx
    have hxy : M.polMatᵀ.mulVec ((M.polMat⁻¹)ᵀ.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, transpose_inv_of_isUnit_det hΦ,
        Matrix.mul_nonsing_inv M.polMatᵀ huT, Matrix.one_mulVec]
    rw [← hxy, hy0, Matrix.mulVec_zero]

/-- Cartier–Mumford duality preserves full degenerating admissibility `IsDegenerating` whenever
`Φ` and `λ_B` have unit determinants. -/
theorem isDegenerating_dualMotive {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hdeg : IsDegenerating M)
    (hΦ : IsUnit M.polMat.det) (hB : IsUnit M.abelPol.det) :
    IsDegenerating (dualMotive M) :=
  ⟨isPosPolarized_inv hdeg.1 hΦ,
   isPelSymmetric_dualMotive M hdeg.2.1 hΦ hB,
   isConePos_dualMotive M hdeg.2.2 hΦ⟩

/-- Lattice polarization degree `det(Φ) ^ 2` is preserved under Cartier–Mumford duality
when `det(Φ)` is a unit in `ℤ`. -/
theorem polDegree_dualMotive {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (hΦ : IsUnit M.polMat.det) :
    polDegree (dualMotive M) = polDegree M := by
  rw [polDegree_eq_sq, polDegree_eq_sq]
  have hmul : (M.polMat * M.polMat⁻¹).det = (1 : Matrix (Fin t) (Fin t) ℤ).det := by
    rw [Matrix.mul_nonsing_inv M.polMat hΦ]
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  have hd1 : M.polMat.det = 1 ∨ M.polMat.det = -1 := Int.isUnit_iff.mp hΦ
  have hd2 : (M.polMat⁻¹).det = 1 ∨ (M.polMat⁻¹).det = -1 := Int.isUnit_iff.mp (isUnit_det_inv hΦ)
  rcases hd1 with h | h <;> rcases hd2 with k | k <;> simp [dualMotive, h, k]

/-- Symmetric degenerating Raynaud period-lattice pushout `(G♮, ι_τ : Y → G♮)` recording
the cocharacter dual polarization, abelian-part polarization, extension pushout matrices,
abelian period lifts, torus fiber period matrices, and `ℤ`-valued cusp valuation matrices. -/
@[ext] structure RaynaudPushout (t d : ℕ) (R : Type*) [CommRing R] where
  /-- Dual cocharacter polarization matrix `Φᵀ`. -/
  cocharPol : Matrix (Fin t) (Fin t) ℤ
  /-- Base abelian-part polarization matrix `λ_B`. -/
  basePol : Matrix (Fin d) (Fin d) R
  /-- Raynaud extension pushout matrix `c⁺` on the `𝔭`-factor. -/
  pushoutExtPos : Matrix (Fin d) (Fin t) R
  /-- Raynaud extension pushout matrix `c⁻` on the `𝔭̄`-factor. -/
  pushoutExtNeg : Matrix (Fin d) (Fin t) R
  /-- Abelian quotient lift `(c∨)⁺` of the period lattice on the `𝔭`-factor. -/
  abelLiftPos : Matrix (Fin d) (Fin t) R
  /-- Abelian quotient lift `(c∨)⁻` of the period lattice on the `𝔭̄`-factor. -/
  abelLiftNeg : Matrix (Fin d) (Fin t) R
  /-- Torus fiber period matrix `(B_τ⁺)ᵀ : Y⁺ → Hom(X⁺, R)`. -/
  torusPeriodPos : Matrix (Fin t) (Fin t) R
  /-- Torus fiber period matrix `(B_τ⁻)ᵀ : Y⁻ → Hom(X⁻, R)`. -/
  torusPeriodNeg : Matrix (Fin t) (Fin t) R
  /-- Transposed dual-cone cusp valuation matrix `(M_τ⁺)ᵀ` in `ℤ`. -/
  cuspValPos : Matrix (Fin t) (Fin t) ℤ
  /-- Transposed dual-cone cusp valuation matrix `(M_τ⁻)ᵀ` in `ℤ`. -/
  cuspValNeg : Matrix (Fin t) (Fin t) ℤ

/-- Inclusion `T_fib(R) →ₗ[R] G♮(R)` of the torus period fiber into the semiabelian
Raynaud extension module. -/
@[expose] def torusInc (t d : ℕ) (R : Type*) [CommRing R] :
    ((Fin t → R) × (Fin t → R)) →ₗ[R] (((Fin t → R) × (Fin t → R)) × (Fin d → R)) :=
  LinearMap.inl R ((Fin t → R) × (Fin t → R)) (Fin d → R)

/-- Projection `G♮(R) →ₗ[R] B(R)` from the semiabelian Raynaud extension to its abelian
quotient module. -/
@[expose] def abelProj (t d : ℕ) (R : Type*) [CommRing R] :
    (((Fin t → R) × (Fin t → R)) × (Fin d → R)) →ₗ[R] (Fin d → R) :=
  LinearMap.snd R ((Fin t → R) × (Fin t → R)) (Fin d → R)

/-- Short exactness of the semiabelian Raynaud extension `0 → T_fib(R) → G♮(R) → B(R) → 0`. -/
theorem raynaud_exact_seq (t d : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (torusInc t d R) ∧
      Function.Surjective (abelProj t d R) ∧
      LinearMap.ker (abelProj t d R) = LinearMap.range (torusInc t d R) := by
  refine ⟨fun u₁ u₂ h => (Prod.mk.inj h).1, fun b => ⟨(0, b), rfl⟩, ?_⟩
  ext g
  simp only [LinearMap.mem_ker, LinearMap.mem_range, torusInc, abelProj,
    LinearMap.inl_apply, LinearMap.snd_apply]
  constructor
  · intro hg2
    exact ⟨g.1, Prod.ext rfl hg2.symm⟩
  · rintro ⟨u, rfl⟩
    rfl

/-- Canonical quotient `R`-linear isomorphism `G♮(R) ⧸ im(torusInc) ≃ₗ[R] B(R)` identifying
the quotient of the Raynaud semiabelian extension by its torus fiber with `B(R)`. -/
@[expose] noncomputable def raynaudQuot (t d : ℕ) (R : Type*) [CommRing R] :
    ((((Fin t → R) × (Fin t → R)) × (Fin d → R)) ⧸ LinearMap.range (torusInc t d R)) ≃ₗ[R]
      (Fin d → R) :=
  (Submodule.quotEquivOfEq _ _ (raynaud_exact_seq t d R).2.2.symm).trans
    (LinearMap.quotKerEquivOfSurjective (abelProj t d R) (raynaud_exact_seq t d R).2.1)

theorem raynaudQuot_mk (t d : ℕ) (R : Type*) [CommRing R]
    (g : ((Fin t → R) × (Fin t → R)) × (Fin d → R)) :
    raynaudQuot t d R (Submodule.Quotient.mk g) = abelProj t d R g :=
  rfl

/-- Discrete period-lattice homomorphism `ι_τ : Y⁺ ⊕ Y⁻ →+ G♮(R)` combining the torus
fiber period maps and the abelian lifts `c∨(y)`. -/
@[expose] def periodEmbed {t d : ℕ} {R : Type*} [CommRing R]
    (P : RaynaudPushout t d R) :
    ((Fin t → ℤ) × (Fin t → ℤ)) →+ (((Fin t → R) × (Fin t → R)) × (Fin d → R)) where
  toFun y :=
    ((P.torusPeriodPos.mulVec (fun i => (y.1 i : R)),
      P.torusPeriodNeg.mulVec (fun i => (y.2 i : R))),
     P.abelLiftPos.mulVec (fun i => (y.1 i : R)) +
       P.abelLiftNeg.mulVec (fun i => (y.2 i : R)))
  map_zero' := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change P.torusPeriodPos.mulVec (fun i => (((0 : Fin t → ℤ) i : ℤ) : R)) = 0
      rw [castVec_zero, Matrix.mulVec_zero]
    · change P.torusPeriodNeg.mulVec (fun i => (((0 : Fin t → ℤ) i : ℤ) : R)) = 0
      rw [castVec_zero, Matrix.mulVec_zero]
    · change P.abelLiftPos.mulVec (fun i => (((0 : Fin t → ℤ) i : ℤ) : R)) +
          P.abelLiftNeg.mulVec (fun i => (((0 : Fin t → ℤ) i : ℤ) : R)) = 0
      rw [castVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  map_add' y₁ y₂ := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change P.torusPeriodPos.mulVec (fun j => ((y₁.1 j + y₂.1 j : ℤ) : R)) = _
      rw [castVec_add, Matrix.mulVec_add]
      rfl
    · change P.torusPeriodNeg.mulVec (fun j => ((y₁.2 j + y₂.2 j : ℤ) : R)) = _
      rw [castVec_add, Matrix.mulVec_add]
      rfl
    · change P.abelLiftPos.mulVec (fun j => ((y₁.1 j + y₂.1 j : ℤ) : R)) +
          P.abelLiftNeg.mulVec (fun j => ((y₁.2 j + y₂.2 j : ℤ) : R)) = _
      rw [castVec_add, castVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
      change _ = (P.abelLiftPos.mulVec (fun j => (y₁.1 j : R)) +
          P.abelLiftNeg.mulVec (fun j => (y₁.2 j : R))) +
        (P.abelLiftPos.mulVec (fun j => (y₂.1 j : R)) +
          P.abelLiftNeg.mulVec (fun j => (y₂.2 j : R)))
      abel

/-- Forward construction sending a `PelRaynaudMotive` to its associated `RaynaudPushout`. -/
@[expose] def toPushout {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) : RaynaudPushout t d R where
  cocharPol := M.polMatᵀ
  basePol := M.abelPol
  pushoutExtPos := M.extMatPos
  pushoutExtNeg := M.extMatNeg
  abelLiftPos := M.dualExtMatPos
  abelLiftNeg := M.dualExtMatNeg
  torusPeriodPos := M.periodBilinPosᵀ
  torusPeriodNeg := M.periodBilinNegᵀ
  cuspValPos := M.periodExpPosᵀ
  cuspValNeg := M.periodExpNegᵀ

/-- Inverse reconstruction of a `PelRaynaudMotive` from a `RaynaudPushout`. -/
@[expose] def ofPushout {t d : ℕ} {R : Type*} [CommRing R]
    (P : RaynaudPushout t d R) : PelRaynaudMotive t d R where
  polMat := P.cocharPolᵀ
  abelPol := P.basePol
  extMatPos := P.pushoutExtPos
  extMatNeg := P.pushoutExtNeg
  dualExtMatPos := P.abelLiftPos
  dualExtMatNeg := P.abelLiftNeg
  periodBilinPos := P.torusPeriodPosᵀ
  periodBilinNeg := P.torusPeriodNegᵀ
  periodExpPos := P.cuspValPosᵀ
  periodExpNeg := P.cuspValNegᵀ

@[scoped simp]
theorem ofPushout_toPushout {t d : ℕ} {R : Type*} [CommRing R] (M : PelRaynaudMotive t d R) :
    ofPushout (toPushout M) = M := by
  ext i j <;> rfl

@[scoped simp]
theorem toPushout_ofPushout {t d : ℕ} {R : Type*} [CommRing R] (P : RaynaudPushout t d R) :
    toPushout (ofPushout P) = P := by
  ext i j <;> rfl

/-- Unconstrained bidirectional equivalence between `PelRaynaudMotive` and `RaynaudPushout`. -/
@[expose] def pushoutEquiv (t d : ℕ) (R : Type*) [CommRing R] :
    PelRaynaudMotive t d R ≃ RaynaudPushout t d R where
  toFun := toPushout
  invFun := ofPushout
  left_inv := ofPushout_toPushout
  right_inv := toPushout_ofPushout

/-- Symmetric degenerating admissibility predicate formulated intrinsically on `RaynaudPushout`. -/
@[expose] def IsSymmPushout {t d : ℕ} {R : Type*} [CommRing R]
    (P : RaynaudPushout t d R) : Prop :=
  IsPosPolarized P.cocharPolᵀ ∧
  (P.basePolᵀ = P.basePol ∧
    P.pushoutExtPos * P.cocharPolᵀ.map (Int.cast : ℤ → R) = P.basePol * P.abelLiftPos ∧
    P.pushoutExtNeg * P.cocharPol.map (Int.cast : ℤ → R) = P.basePol * P.abelLiftNeg ∧
    (P.torusPeriodPosᵀ * P.cocharPolᵀ.map (Int.cast : ℤ → R))ᵀ =
      P.torusPeriodPosᵀ * P.cocharPolᵀ.map (Int.cast : ℤ → R) ∧
    (P.torusPeriodNegᵀ * P.cocharPol.map (Int.cast : ℤ → R))ᵀ =
      P.torusPeriodNegᵀ * P.cocharPol.map (Int.cast : ℤ → R)) ∧
  ((P.cuspValPosᵀ * P.cocharPolᵀ)ᵀ = P.cuspValPosᵀ * P.cocharPolᵀ ∧
    (P.cuspValNegᵀ * P.cocharPol)ᵀ = P.cuspValNegᵀ * P.cocharPol ∧
    (∀ y : Fin t → ℤ, y ≠ 0 → 0 < dotProduct y ((P.cuspValPosᵀ * P.cocharPolᵀ).mulVec y)) ∧
    (∀ y : Fin t → ℤ, y ≠ 0 → 0 < dotProduct y ((P.cuspValNegᵀ * P.cocharPol).mulVec y)))

/-- Equivalence of degenerating 1-motive admissibility and symmetric pushout admissibility. -/
theorem isDegenerating_iff_isSymmPushout {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) :
    IsDegenerating M ↔ IsSymmPushout (toPushout M) := by
  unfold IsDegenerating IsPelSymmetric IsConePos quadExpPos quadExpNeg IsSymmPushout toPushout
  simp only [Matrix.transpose_transpose]

theorem isSymmPushout_iff_isDegenerating {t d : ℕ} {R : Type*} [CommRing R]
    (P : RaynaudPushout t d R) :
    IsSymmPushout P ↔ IsDegenerating (ofPushout P) := by
  have h := isDegenerating_iff_isSymmPushout (ofPushout P)
  rw [toPushout_ofPushout] at h
  exact h.symm

/-- Bidirectional equivalence between admissible degenerating `PelRaynaudMotive`s and
symmetric `RaynaudPushout`s. -/
@[expose] def pelMotiveEquiv (t d : ℕ) (R : Type*) [CommRing R] :
    { M : PelRaynaudMotive t d R // IsDegenerating M } ≃
      { P : RaynaudPushout t d R // IsSymmPushout P } where
  toFun M := ⟨toPushout M.1, (isDegenerating_iff_isSymmPushout M.1).1 M.2⟩
  invFun P := ⟨ofPushout P.1, (isSymmPushout_iff_isDegenerating P.1).1 P.2⟩
  left_inv M := Subtype.ext (ofPushout_toPushout M.1)
  right_inv P := Subtype.ext (toPushout_ofPushout P.1)

theorem pelMotiveEquiv_preserves_degree {t d : ℕ} {R : Type*} [CommRing R]
    (M : { M : PelRaynaudMotive t d R // IsDegenerating M }) :
    ((pelMotiveEquiv t d R M).1.cocharPol.det) ^ 2 = polDegree M.1 := by
  rw [polDegree_eq_sq]
  change (M.1.polMatᵀ.det) ^ 2 = M.1.polMat.det ^ 2
  rw [Matrix.det_transpose]

/-- Projecting the period-lattice embedding `ι_τ(y)` to the abelian quotient `B(R)`
recovers the dual Raynaud extension homomorphism `c∨(y)`. -/
theorem abelProj_periodEmbed {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (y : (Fin t → ℤ) × (Fin t → ℤ)) :
    abelProj t d R (periodEmbed (toPushout M) y) = cocharHom M y := by
  funext i
  rfl

/-- Pairing the torus-fiber coordinates of `ι_τ(y)` with `x ∈ X⁺ ⊕ X⁻` recovers the
bilinear period form `τ(y, x)`. -/
theorem torus_fiber_periodEmbed {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (y x : (Fin t → ℤ) × (Fin t → ℤ)) :
    dotProduct (periodEmbed (toPushout M) y).1.1 (fun i => (x.1 i : R)) +
      dotProduct (periodEmbed (toPushout M) y).1.2 (fun i => (x.2 i : R)) =
      periodPair M y x := by
  unfold periodEmbed toPushout periodPair
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
  rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose]

/-- Over a field `K` of characteristic zero, nonvanishing torus period determinants
`det(torusPeriodPos) ≠ 0` and `det(torusPeriodNeg) ≠ 0` imply injectivity of
`ι_τ : Y⁺ ⊕ Y⁻ →+ G♮(K)`. -/
theorem periodEmbed_injective {t d : ℕ} {K : Type*} [Field K] [CharZero K]
    (P : RaynaudPushout t d K)
    (hdetPos : P.torusPeriodPos.det ≠ 0) (hdetNeg : P.torusPeriodNeg.det ≠ 0) :
    Function.Injective (periodEmbed P) := by
  have huPos : IsUnit P.torusPeriodPos.det := isUnit_iff_ne_zero.2 hdetPos
  have huNeg : IsUnit P.torusPeriodNeg.det := isUnit_iff_ne_zero.2 hdetNeg
  intro y₁ y₂ hEq
  have hfst : (periodEmbed P y₁).1 = (periodEmbed P y₂).1 := congrArg Prod.fst hEq
  have h1 : P.torusPeriodPos.mulVec (fun i => (y₁.1 i : K)) =
      P.torusPeriodPos.mulVec (fun i => (y₂.1 i : K)) := congrArg Prod.fst hfst
  have h2 : P.torusPeriodNeg.mulVec (fun i => (y₁.2 i : K)) =
      P.torusPeriodNeg.mulVec (fun i => (y₂.2 i : K)) := congrArg Prod.snd hfst
  have hcast1 : (fun i => (y₁.1 i : K)) = (fun i => (y₂.1 i : K)) := by
    have hinv := congrArg P.torusPeriodPos⁻¹.mulVec h1
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huPos] using hinv
  have hcast2 : (fun i => (y₁.2 i : K)) = (fun i => (y₂.2 i : K)) := by
    have hinv := congrArg P.torusPeriodNeg⁻¹.mulVec h2
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huNeg] using hinv
  apply Prod.ext
  · funext i
    exact Int.cast_injective (congrFun hcast1 i)
  · funext i
    exact Int.cast_injective (congrFun hcast2 i)


/-! ## Section 4: Toroidal Formal-Completion Monomials and Level Torsion Automorphisms -/

/-- Cone-coordinate multi-index `α_{E, y}(a) = (yᵀ E_a y)₊ ∈ ℕ` attached to a family of
integral quadratic forms `E : ι → Matrix (Fin t) (Fin t) ℤ`. -/
@[expose] noncomputable def coneExpIdx {ι : Type*} [Fintype ι] {t : ℕ}
    (E : ι → Matrix (Fin t) (Fin t) ℤ) (y : Fin t → ℤ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => (dotProduct y ((E a).mulVec y)).toNat)

/-- Toroidal formal-completion `q`-monomial in `MvPowerSeries ι R` attached to `E` and `y`. -/
@[expose] noncomputable def coneMonomial {ι : Type*} [Fintype ι] {t : ℕ}
    (R : Type*) [CommRing R] (E : ι → Matrix (Fin t) (Fin t) ℤ) (y : Fin t → ℤ) :
    MvPowerSeries ι R :=
  MvPowerSeries.monomial (coneExpIdx E y) 1

/-- Single-parameter cusp multi-index `Q⁺(y)₊` on `Unit →₀ ℕ`. -/
@[expose] noncomputable def cuspExpIdx {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (y : Fin t → ℤ) : Unit →₀ ℕ :=
  coneExpIdx (fun _ : Unit => M.periodExpPos * M.polMat) y

/-- Single-parameter toroidal `q`-monomial `q ^ Q⁺(y)₊` in `MvPowerSeries Unit R`. -/
@[expose] noncomputable def cuspMonomial {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) (y : Fin t → ℤ) : MvPowerSeries Unit R :=
  coneMonomial R (fun _ : Unit => M.periodExpPos * M.polMat) y

theorem coneExpIdx_apply {ι : Type*} [Fintype ι] {t : ℕ}
    (E : ι → Matrix (Fin t) (Fin t) ℤ) (y : Fin t → ℤ) (a : ι) :
    coneExpIdx E y a = (dotProduct y ((E a).mulVec y)).toNat :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ a

theorem coneExpIdx_zero {ι : Type*} [Fintype ι] {t : ℕ}
    (E : ι → Matrix (Fin t) (Fin t) ℤ) :
    coneExpIdx E 0 = 0 := by
  ext a
  rw [coneExpIdx_apply]
  simp

@[scoped simp]
theorem coneMonomial_zero {ι : Type*} [Fintype ι] {t : ℕ}
    (R : Type*) [CommRing R] (E : ι → Matrix (Fin t) (Fin t) ℤ) :
    coneMonomial R E 0 = 1 := by
  unfold coneMonomial
  rw [coneExpIdx_zero]
  exact MvPowerSeries.monomial_zero_eq_C_apply 1

@[scoped simp]
theorem cuspMonomial_zero {t d : ℕ} {R : Type*} [CommRing R] (M : PelRaynaudMotive t d R) :
    cuspMonomial M 0 = 1 :=
  coneMonomial_zero R _

/-- For any positive-semidefinite cone decomposition `∑ a, E a = M_τ⁺ Φ`, the total degree of
`coneExpIdx E y` equals `quadExpPos M y` for every cocharacter `y : Fin t → ℤ`. -/
theorem sum_coneExpIdx_eq_quadExpPos {ι : Type*} [Fintype ι] {t d : ℕ}
    {R : Type*} [CommRing R] (M : PelRaynaudMotive t d R)
    {E : ι → Matrix (Fin t) (Fin t) ℤ}
    (hsum : ∑ a : ι, E a = M.periodExpPos * M.polMat)
    (hnonneg : ∀ a : ι, ∀ v : Fin t → ℤ, 0 ≤ dotProduct v ((E a).mulVec v))
    (y : Fin t → ℤ) :
    (∑ a : ι, (coneExpIdx E y a : ℤ)) = quadExpPos M y := by
  have hcast : ∀ a : ι, (coneExpIdx E y a : ℤ) = dotProduct y ((E a).mulVec y) := fun a => by
    rw [coneExpIdx_apply]
    exact Int.toNat_of_nonneg (hnonneg a y)
  simp_rw [hcast]
  unfold quadExpPos
  rw [← hsum]
  simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- Under `IsConePos M`, every nonzero cocharacter `y ≠ 0` has nonzero cone multi-index
`coneExpIdx E y ≠ 0` for any positive-semidefinite decomposition of `M_τ⁺ Φ`. -/
theorem coneExpIdx_ne_zero_of_isConePos {ι : Type*} [Fintype ι] {t d : ℕ}
    {R : Type*} [CommRing R] (M : PelRaynaudMotive t d R) (hcone : IsConePos M)
    {E : ι → Matrix (Fin t) (Fin t) ℤ}
    (hsum : ∑ a : ι, E a = M.periodExpPos * M.polMat)
    (hnonneg : ∀ a : ι, ∀ v : Fin t → ℤ, 0 ≤ dotProduct v ((E a).mulVec v))
    {y : Fin t → ℤ} (hy : y ≠ 0) :
    coneExpIdx E y ≠ 0 := by
  intro hzero
  have hsumZero : (∑ a : ι, (coneExpIdx E y a : ℤ)) = 0 := by
    simp [hzero]
  rw [sum_coneExpIdx_eq_quadExpPos M hsum hnonneg y] at hsumZero
  have hpos : 0 < quadExpPos M y := hcone.2.2.1 y hy
  omega

/-- Every nonzero cocharacter `y ≠ 0` of a cone-positive motive has vanishing constant
coefficient in `MvPowerSeries ι R`. -/
theorem constantCoeff_coneMonomial_eq_zero {ι : Type*} [Fintype ι] {t d : ℕ}
    {R : Type*} [CommRing R] (M : PelRaynaudMotive t d R) (hcone : IsConePos M)
    {E : ι → Matrix (Fin t) (Fin t) ℤ}
    (hsum : ∑ a : ι, E a = M.periodExpPos * M.polMat)
    (hnonneg : ∀ a : ι, ∀ v : Fin t → ℤ, 0 ≤ dotProduct v ((E a).mulVec v))
    {y : Fin t → ℤ} (hy : y ≠ 0) :
    MvPowerSeries.constantCoeff (coneMonomial R E y) = 0 := by
  have hne := coneExpIdx_ne_zero_of_isConePos M hcone hsum hnonneg hy
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold coneMonomial
  rw [MvPowerSeries.coeff_monomial_ne hne.symm]

/-- Boundary `q`-monomial vanishing (Faltings–Chai Ch. V Thm. 1.5, Lan Thm. 5.2.7.14):
over any local commutative ring `R`, for any cone decomposition `E` of `M_τ⁺ Φ` and every
nonzero `y ∈ ℤ ^ t \ {0}`, `coneMonomial R E y` lies in `IsLocalRing.maximalIdeal`. -/
theorem coneMonomial_mem_maximalIdeal {ι : Type*} [Fintype ι] {t d : ℕ}
    {R : Type*} [CommRing R] [IsLocalRing R] (M : PelRaynaudMotive t d R)
    (hcone : IsConePos M) {E : ι → Matrix (Fin t) (Fin t) ℤ}
    (hsum : ∑ a : ι, E a = M.periodExpPos * M.polMat)
    (hnonneg : ∀ a : ι, ∀ v : Fin t → ℤ, 0 ≤ dotProduct v ((E a).mulVec v))
    {y : Fin t → ℤ} (hy : y ≠ 0) :
    coneMonomial R E y ∈ IsLocalRing.maximalIdeal (MvPowerSeries ι R) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  rw [constantCoeff_coneMonomial_eq_zero M hcone hsum hnonneg hy]
  exact not_isUnit_zero

/-- Unconditional 1-parameter boundary `q`-monomial vanishing: over any local commutative ring
`R`, every nonzero `y ∈ ℤ ^ t \ {0}` of a cone-positive motive satisfies
`cuspMonomial M y ∈ IsLocalRing.maximalIdeal (MvPowerSeries Unit R)`. -/
theorem cuspMonomial_mem_maximalIdeal {t d : ℕ} {R : Type*} [CommRing R] [IsLocalRing R]
    (M : PelRaynaudMotive t d R) (hcone : IsConePos M) {y : Fin t → ℤ} (hy : y ≠ 0) :
    cuspMonomial M y ∈ IsLocalRing.maximalIdeal (MvPowerSeries Unit R) := by
  refine coneMonomial_mem_maximalIdeal M hcone (by simp) (fun _ v => ?_) hy
  by_cases hv : v = 0
  · simp [hv]
  · exact le_of_lt (hcone.2.2.1 v hv)

/-- Prime-to-`p` PEL polarization admissibility at a unitary boundary cusp `C`. -/
@[expose] def IsCoprimePol {d : ℕ} {R : Type*} [CommRing R]
    (C : UnitaryPelCusp) (M : PelRaynaudMotive C.cuspRank d R) : Prop :=
  IsOddPrime C.levelPrime ∧ IsDegenerating M ∧ Nat.Coprime M.polMat.det.natAbs C.levelPrime

/-- Reduction modulo `levelMod C = p ^ m` of the lattice polarization matrix `Φ`. -/
@[expose] def levelPolMat {d : ℕ} {R : Type*} [CommRing R]
    (C : UnitaryPelCusp) (M : PelRaynaudMotive C.cuspRank d R) :
    Matrix (Fin C.cuspRank) (Fin C.cuspRank) (ZMod (levelMod C)) :=
  M.polMat.map (Int.castRingHom (ZMod (levelMod C)))

/-- Prime-to-`p` coprimality propagates to the full `2t × 2t` polarization degree
`det(Φ) ^ 2` modulo any prime-power level `p ^ m`. -/
theorem isCoprime_polDegree_levelMod {d : ℕ} {R : Type*} [CommRing R]
    (C : UnitaryPelCusp) (M : PelRaynaudMotive C.cuspRank d R)
    (hcop : IsCoprimePol C M) :
    Nat.Coprime (polDegree M).natAbs (levelMod C) := by
  rcases hcop with ⟨_, _, hcp⟩
  rw [polDegree_eq_sq, Int.natAbs_pow]
  exact (hcp.pow_left 2).pow_right C.levelExp

/-- Under `IsCoprimePol C M`, the level-`p ^ m` polarization determinant is a unit in
`ZMod (p ^ m)`. -/
theorem isUnit_det_levelPolMat {d : ℕ} {R : Type*} [CommRing R]
    (C : UnitaryPelCusp) (M : PelRaynaudMotive C.cuspRank d R)
    (hcop : IsCoprimePol C M) :
    IsUnit (levelPolMat C M).det := by
  rcases hcop with ⟨_, _, hcp⟩
  have hmapDet : (levelPolMat C M).det = (M.polMat.det : ZMod (levelMod C)) := by
    unfold levelPolMat
    simpa using ((Int.castRingHom (ZMod (levelMod C))).map_det M.polMat).symm
  rw [hmapDet]
  have hcopMod : Nat.Coprime M.polMat.det.natAbs (levelMod C) := hcp.pow_right C.levelExp
  have huNat : IsUnit ((M.polMat.det.natAbs : ℕ) : ZMod (levelMod C)) :=
    (ZMod.isUnit_iff_coprime M.polMat.det.natAbs (levelMod C)).2 hcopMod
  rcases Int.natAbs_eq M.polMat.det with hpos | hneg
  · rw [hpos]
    simpa using huNat
  · rw [hneg, Int.cast_neg, IsUnit.neg_iff]
    simpa using huNat

/-- General linear group element in `GL (Fin t) (ZMod (p ^ m))` induced by a prime-to-`p`
polarization with unit determinant modulo `p ^ m`. -/
@[expose] noncomputable def levelPolGL {d : ℕ} {R : Type*} [CommRing R]
    (C : UnitaryPelCusp) (M : PelRaynaudMotive C.cuspRank d R)
    (hu : IsUnit (levelPolMat C M).det) :
    Matrix.GeneralLinearGroup (Fin C.cuspRank) (ZMod (levelMod C)) :=
  Matrix.nonsingInvUnit (levelPolMat C M) hu

/-- Linear automorphism of the principal level-`p ^ m` torsion module induced by a
prime-to-`p` PEL polarization (Lan Thm. 5.2.7.14). -/
@[expose] noncomputable def torsionEquiv {d : ℕ} {R : Type*} [CommRing R]
    (C : UnitaryPelCusp) (M : PelRaynaudMotive C.cuspRank d R)
    (hu : IsUnit (levelPolMat C M).det) :
    (Fin C.cuspRank → ZMod (levelMod C)) ≃ₗ[ZMod (levelMod C)]
      (Fin C.cuspRank → ZMod (levelMod C)) :=
  (Matrix.GeneralLinearGroup.toLin (levelPolGL C M hu)).toLinearEquiv

theorem torsionEquiv_apply {d : ℕ} {R : Type*} [CommRing R] (C : UnitaryPelCusp)
    (M : PelRaynaudMotive C.cuspRank d R) (hu : IsUnit (levelPolMat C M).det)
    (v : Fin C.cuspRank → ZMod (levelMod C)) :
    torsionEquiv C M hu v = (levelPolMat C M).mulVec v := rfl

theorem levelPolGL_val {d : ℕ} {R : Type*} [CommRing R] (C : UnitaryPelCusp)
    (M : PelRaynaudMotive C.cuspRank d R) (hu : IsUnit (levelPolMat C M).det) :
    (levelPolGL C M hu).val = levelPolMat C M := rfl

/-! ## Section 5: Sharpness and Obstruction Theorems -/

/-- Sharpness of positive-definite cone valuation: if a nonzero cocharacter `y ≠ 0` has
`quadExpPos M y ≤ 0`, then `M` fails `IsConePos`, `cuspExpIdx M y = 0`, and over any local
ring `R` its formal monomial equals `1` outside the maximal ideal. -/
theorem nonpos_quad_violates_conePos {t d : ℕ} {R : Type*} [CommRing R] [IsLocalRing R]
    (M : PelRaynaudMotive t d R) {y : Fin t → ℤ} (hy : y ≠ 0) (hle : quadExpPos M y ≤ 0) :
    ¬IsConePos M ∧ cuspExpIdx M y = 0 ∧ cuspMonomial M y = 1 ∧
      cuspMonomial M y ∉ IsLocalRing.maximalIdeal (MvPowerSeries Unit R) := by
  have hnot : ¬IsConePos M := fun hc => by
    have hpos : 0 < quadExpPos M y := hc.2.2.1 y hy
    omega
  have hidx : cuspExpIdx M y = 0 := by
    refine Finsupp.ext fun _ => ?_
    unfold cuspExpIdx
    rw [coneExpIdx_apply]
    exact Int.toNat_of_nonpos hle
  have hmon : cuspMonomial M y = 1 := by
    change MvPowerSeries.monomial (cuspExpIdx M y) 1 = 1
    rw [hidx]
    exact MvPowerSeries.monomial_zero_eq_C_apply 1
  refine ⟨hnot, hidx, hmon, ?_⟩
  rw [hmon, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_not.2 isUnit_one

/-- Conjugate-factor non-collapse: whenever `M.extMatPos i₀ j₀ ≠ M.extMatNeg i₀ j₀`, the
anti-diagonal element `(e_{j₀}, -e_{j₀}) ∈ X⁺ ⊕ X⁻` is not in the kernel of `charHom M`. -/
theorem charHom_ne_zero_of_pos_ne_neg {t d : ℕ} {R : Type*} [CommRing R]
    (M : PelRaynaudMotive t d R) {i₀ : Fin d} {j₀ : Fin t}
    (hne : M.extMatPos i₀ j₀ ≠ M.extMatNeg i₀ j₀) :
    charHom M (Pi.single j₀ (1 : ℤ), -Pi.single j₀ (1 : ℤ)) ≠ 0 := by
  intro hzero
  have hi := congrFun hzero i₀
  unfold charHom at hi
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi
  have hL : M.extMatPos.mulVec (fun k => (((Pi.single j₀ (1 : ℤ) : Fin t → ℤ) k : ℤ) : R)) i₀ =
      M.extMatPos i₀ j₀ := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hR : M.extMatNeg.mulVec (fun k => ((-(Pi.single j₀ (1 : ℤ) : Fin t → ℤ) k : ℤ) : R)) i₀ =
      -M.extMatNeg i₀ j₀ := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hL, hR] at hi
  exact hne (add_neg_eq_zero.mp hi)

/-- Perturbation of `periodBilinPos` over a commutative ring `K` by `A * (Φ_K)⁻¹` when
`IsUnit (det Φ_K)`. -/
@[expose] noncomputable def skewPerturb {t d : ℕ} {K : Type*} [CommRing K]
    (M : PelRaynaudMotive t d K) (A : Matrix (Fin t) (Fin t) K)
    (hu : IsUnit (M.polMat.map (Int.cast : ℤ → K)).det) : PelRaynaudMotive t d K :=
  { M with
    periodBilinPos :=
      M.periodBilinPos + A * (Matrix.nonsingInvUnit (M.polMat.map (Int.cast : ℤ → K)) hu).inv }

private theorem castSingle_one {t : ℕ} (K : Type*) [CommRing K] (a : Fin t) :
    (fun k : Fin t => (((Pi.single a (1 : ℤ) : Fin t → ℤ) k : ℤ) : K)) = Pi.single a (1 : K) := by
  funext k
  by_cases hk : k = a
  · simp [hk]
  · simp [Pi.single_eq_of_ne hk]

/-- Exact antisymmetric period-pairing difference recovered by division by `2` over a field
`K` of characteristic zero when `IsUnit (det Φ_K)` and `Aᵀ = -A`. -/
theorem skewPerturb_antisym_half {t d : ℕ} {K : Type*} [Field K] [CharZero K]
    (M : PelRaynaudMotive t d K) (hpel : IsPelSymmetric M)
    (hu : IsUnit (M.polMat.map (Int.cast : ℤ → K)).det)
    {A : Matrix (Fin t) (Fin t) K} (hskew : Aᵀ = -A) (i j : Fin t) :
    (periodPair (skewPerturb M A hu) (Pi.single i 1, 0)
        (polHom (skewPerturb M A hu) (Pi.single j 1, 0)) -
      periodPair (skewPerturb M A hu) (Pi.single j 1, 0)
        (polHom (skewPerturb M A hu) (Pi.single i 1, 0))) / 2 = A i j := by
  have hinvMul :
      (Matrix.nonsingInvUnit (M.polMat.map (Int.cast : ℤ → K)) hu).inv *
        M.polMat.map (Int.cast : ℤ → K) = 1 :=
    (Matrix.nonsingInvUnit (M.polMat.map (Int.cast : ℤ → K)) hu).inv_val
  have hsymBase := periodPair_polHom_symm M hpel (Pi.single i 1, 0) (Pi.single j 1, 0)
  have heval : ∀ a b : Fin t,
      periodPair (skewPerturb M A hu) (Pi.single a 1, 0)
        (polHom (skewPerturb M A hu) (Pi.single b 1, 0)) =
      periodPair M (Pi.single a 1, 0) (polHom M (Pi.single b 1, 0)) + A a b := by
    intro a b
    change periodPair (skewPerturb M A hu) (Pi.single a 1, 0) (polHom M (Pi.single b 1, 0)) = _
    unfold periodPair skewPerturb polHom
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, castVec_zero, Matrix.mulVec_zero,
      dotProduct_zero, add_zero]
    rw [castVec_mulVec K M.polMat (Pi.single b 1), Matrix.add_mulVec, dotProduct_add]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hinvMul, Matrix.mul_one]
    rw [castSingle_one K a, castSingle_one K b]
    simp [dotProduct, Pi.single_apply]
  rw [heval i j, heval j i, hsymBase]
  have hji : A j i = -A i j := by
    simpa [Matrix.transpose_apply] using congrArg (fun B => B i j) hskew
  rw [hji]
  have hring : (periodPair M (Pi.single j 1, 0) (polHom M (Pi.single i 1, 0)) + A i j -
      (periodPair M (Pi.single j 1, 0) (polHom M (Pi.single i 1, 0)) + -A i j)) =
      2 * A i j := by ring
  rw [hring, mul_div_cancel_left₀ (A i j) (two_ne_zero (α := K))]

/-- Sharpness of Faltings–Chai period symmetry in characteristic zero: adding any nonzero
skew-symmetric perturbation `Aᵀ = -A` (`A i j ≠ 0`) breaks `τ(y₁, φ_Y(y₂)) = τ(y₂, φ_Y(y₁))`
and violates `IsPelSymmetric`. -/
theorem skewPerturb_breaks_symmetry {t d : ℕ} {K : Type*} [Field K] [CharZero K]
    (M : PelRaynaudMotive t d K) (hpel : IsPelSymmetric M)
    (hu : IsUnit (M.polMat.map (Int.cast : ℤ → K)).det)
    {A : Matrix (Fin t) (Fin t) K} (hskew : Aᵀ = -A) {i j : Fin t} (hij : A i j ≠ 0) :
    periodPair (skewPerturb M A hu) (Pi.single i 1, 0)
        (polHom (skewPerturb M A hu) (Pi.single j 1, 0)) ≠
      periodPair (skewPerturb M A hu) (Pi.single j 1, 0)
        (polHom (skewPerturb M A hu) (Pi.single i 1, 0)) ∧
      ¬IsPelSymmetric (skewPerturb M A hu) := by
  have hhalf := skewPerturb_antisym_half M hpel hu hskew i j
  have hneq : periodPair (skewPerturb M A hu) (Pi.single i 1, 0)
        (polHom (skewPerturb M A hu) (Pi.single j 1, 0)) ≠
      periodPair (skewPerturb M A hu) (Pi.single j 1, 0)
        (polHom (skewPerturb M A hu) (Pi.single i 1, 0)) := fun hEq => by
    rw [hEq, sub_self, zero_div] at hhalf
    exact hij hhalf.symm
  exact ⟨hneq, fun hpelPert =>
    hneq (periodPair_polHom_symm (skewPerturb M A hu) hpelPert _ _)⟩

theorem isUnit_det_polMat_cast {t d : ℕ} {K : Type*} [Field K] [CharZero K]
    (M : PelRaynaudMotive t d K) (hdet : M.polMat.det ≠ 0) :
    IsUnit (M.polMat.map (Int.cast : ℤ → K)).det := by
  have hmap : (M.polMat.map (Int.cast : ℤ → K)).det = (M.polMat.det : K) := by
    change (M.polMat.map (Int.castRingHom K)).det = (M.polMat.det : K)
    simpa using ((Int.castRingHom K).map_det M.polMat).symm
  rw [hmap]
  exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hdet)

/-! ## Section 6: Non-Vacuity and Sharpness Examples -/

section Examples

private theorem quad_two_neg_one_pos {y : Fin 2 → ℤ} (hy : y ≠ 0) :
    0 < dotProduct y ((Matrix.of ![![2, -1], ![-1, 2]]).mulVec y) := by
  have hexp : dotProduct y ((Matrix.of ![![2, -1], ![-1, 2]]).mulVec y) =
      (y 0) ^ 2 + (y 0 - y 1) ^ 2 + (y 1) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hexp]
  have hmid : 0 ≤ (y 0 - y 1) ^ 2 := sq_nonneg _
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 => hy (by funext i; fin_cases i <;> assumption)
    have hsq0 : 0 ≤ (y 0) ^ 2 := sq_nonneg _
    have hsq1 : 0 < (y 1) ^ 2 := sq_pos_of_ne_zero h1
    nlinarith
  · have hsq0 : 0 < (y 0) ^ 2 := sq_pos_of_ne_zero h0
    have hsq1 : 0 ≤ (y 1) ^ 2 := sq_nonneg _
    nlinarith

private theorem quad_two_one_pos {y : Fin 2 → ℤ} (hy : y ≠ 0) :
    0 < dotProduct y ((Matrix.of ![![2, 1], ![1, 1]]).mulVec y) := by
  have hexp : dotProduct y ((Matrix.of ![![2, 1], ![1, 1]]).mulVec y) =
      (y 0) ^ 2 + (y 0 + y 1) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hexp]
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 => hy (by funext i; fin_cases i <;> assumption)
    have hsq0 : 0 ≤ (y 0) ^ 2 := sq_nonneg _
    have hsum : 0 < (y 0 + y 1) ^ 2 := by rw [h0, zero_add]; exact sq_pos_of_ne_zero h1
    nlinarith
  · have hsq0 : 0 < (y 0) ^ 2 := sq_pos_of_ne_zero h0
    have hsum : 0 ≤ (y 0 + y 1) ^ 2 := sq_nonneg _
    nlinarith

-- Non-diagonal unimodular degenerating motive over `ℤ` with distinct conjugate blocks,
-- negative off-diagonal entries in `M_τ`, dual invariance, 3-ray cone decomposition, and
-- sharpness obstructions over `ℚ`.
example :
    let M : PelRaynaudMotive 2 2 ℤ :=
      { polMat := Matrix.of ![![2, 1], ![1, 1]]
        abelPol := Matrix.of ![![5, 2], ![2, 1]]
        extMatPos := Matrix.of ![![1, 0], ![0, 1]]
        extMatNeg := Matrix.of ![![2, 1], ![1, 3]]
        dualExtMatPos := Matrix.of ![![0, -1], ![1, 3]]
        dualExtMatNeg := Matrix.of ![![-5, -5], ![15, 14]]
        periodBilinPos := Matrix.of ![![1, 0], ![-2, 5]]
        periodBilinNeg := Matrix.of ![![3, -2], ![-1, 3]]
        periodExpPos := Matrix.of ![![3, -4], ![-3, 5]]
        periodExpNeg := Matrix.of ![![3, -4], ![-3, 5]] }
    let C : UnitaryPelCusp := ⟨2, 0, 0, 3, 2⟩
    let E : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
      ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![1, -1], ![-1, 1]],
        Matrix.of ![![0, 0], ![0, 1]]]
    let M0 : PelRaynaudMotive 2 2 ℚ :=
      { mapMotive (Int.castRingHom ℚ) M with
        periodExpPos := Matrix.of ![![0, 0], ![0, 1]]
        periodExpNeg := Matrix.of ![![0, 0], ![0, 1]] }
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 3], ![-3, 0]]
    let hu : IsUnit (M0.polMat.map (Int.cast : ℤ → ℚ)).det :=
      isUnit_det_polMat_cast M0 (by decide)
    IsDegenerating M ∧ IsDegenerating (dualMotive M) ∧ dualMotive (dualMotive M) = M ∧
      charHom M (Pi.single 0 1, -Pi.single 0 1) ≠ 0 ∧ IsCoprimePol C M ∧
      IsUnit (2 : ZMod (levelMod C)) ∧
      (∀ y : Fin 2 → ℤ, y ≠ 0 →
        coneMonomial ℚ E y ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 3) ℚ)) ∧
      ¬IsConePos M0 ∧
      cuspMonomial M0 (Pi.single 0 1) ∉ IsLocalRing.maximalIdeal (MvPowerSeries Unit ℚ) ∧
      ¬IsPelSymmetric (skewPerturb M0 A hu) := by
  intro M C E M0 A hu
  have hΦu : IsUnit M.polMat.det := by decide
  have hBu : IsUnit M.abelPol.det := by decide
  have hpos : IsPosPolarized M.polMat := ⟨by decide, by decide, fun _ hy => quad_two_one_pos hy⟩
  have hpel : IsPelSymmetric M := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hcone : IsConePos M := by
    refine ⟨by decide, by decide, fun y hy => ?_, fun y hy => ?_⟩
    · have hm : M.periodExpPos * M.polMat = Matrix.of ![![2, -1], ![-1, 2]] := by decide
      unfold quadExpPos; rw [hm]; exact quad_two_neg_one_pos hy
    · have hm : M.periodExpNeg * M.polMatᵀ = Matrix.of ![![2, -1], ![-1, 2]] := by decide
      unfold quadExpNeg; rw [hm]; exact quad_two_neg_one_pos hy
  have hdeg : IsDegenerating M := ⟨hpos, hpel, hcone⟩
  have hsumE : ∑ a : Fin 3, E a = M.periodExpPos * M.polMat := by decide
  have hnonnegE : ∀ a : Fin 3, ∀ v : Fin 2 → ℤ, 0 ≤ dotProduct v ((E a).mulVec v) := by
    intro a v
    fin_cases a
    · have h : dotProduct v ((Matrix.of ![![1, 0], ![0, 0]]).mulVec v) = (v 0) ^ 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq]
      dsimp [E]; rw [h]; exact sq_nonneg _
    · have h : dotProduct v ((Matrix.of ![![1, -1], ![-1, 1]]).mulVec v) = (v 0 - v 1) ^ 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      dsimp [E]; rw [h]; exact sq_nonneg _
    · have h : dotProduct v ((Matrix.of ![![0, 0], ![0, 1]]).mulVec v) = (v 1) ^ 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq]
      dsimp [E]; rw [h]; exact sq_nonneg _
  have hsharp := nonpos_quad_violates_conePos M0 (y := Pi.single 0 1) (by decide) (by
    have hz : quadExpPos M0 (Pi.single 0 1) = 0 := by decide
    omega)
  have hpel0 : IsPelSymmetric M0 := (isDegenerating_mapMotive (Int.castRingHom ℚ) hdeg).2.1
  have hskew := skewPerturb_breaks_symmetry M0 hpel0 hu (by decide) (by decide : A 0 1 ≠ 0)
  exact ⟨hdeg, isDegenerating_dualMotive M hdeg hΦu hBu, dualMotive_dualMotive M hΦu hBu,
    charHom_ne_zero_of_pos_ne_neg M (i₀ := 0) (j₀ := 0) (by decide),
    ⟨⟨Nat.prime_three, le_refl 3⟩, hdeg, by decide⟩,
    two_isUnit_levelMod C ⟨Nat.prime_three, le_refl 3⟩,
    fun y hy => coneMonomial_mem_maximalIdeal (mapMotive (Int.castRingHom ℚ) M)
      hcone hsumE hnonnegE hy,
    hsharp.1, hsharp.2.2.2, hskew.2⟩

end Examples

end PaperLib.AlgebraicGeometry.AbelianVarieties.MumfordRaynaudDeg
