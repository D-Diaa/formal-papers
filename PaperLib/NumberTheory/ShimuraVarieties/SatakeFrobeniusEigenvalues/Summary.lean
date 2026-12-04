module

public import PaperLib.NumberTheory.ShimuraVarieties.DrinfeldLevelBasis.Summary
public
import PaperLib.NumberTheory.ShimuraVarieties.SatakeFrobeniusEigenvalues.UnramifiedHeckeAlgebra
public import PaperLib.NumberTheory.ShimuraVarieties.SatakeFrobeniusEigenvalues.SatakePolynomial
public import PaperLib.NumberTheory.ShimuraVarieties.SatakeFrobeniusEigenvalues.FrobeniusCharpoly
public
import PaperLib.NumberTheory.ShimuraVarieties.SatakeFrobeniusEigenvalues.CongruenceRelation
public import PaperLib.NumberTheory.ShimuraVarieties.SatakeFrobeniusEigenvalues.WeilPurityBounds
public import PaperLib.NumberTheory.ShimuraVarieties.SatakeFrobeniusEigenvalues.LocalEulerFactor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Satake--Frobenius Eigenvalue Compatibility, Purity, and Local Euler Factors

This headline synthesis module unifies the six constituent theories of unramified local-global
compatibility for $\mathrm{GL}_n$ on the $\ell$-adic cohomology of unitary Shimura varieties,
following M. Harris and R. Taylor (2001), *The Geometry and Cohomology of Some Simple Shimura
Varieties*, Annals of Mathematics Studies 151, Chapters III, V, and VII, together with P. Deligne
(1980), *La conjecture de Weil : II*, Publ. Math. IHÉS 52, and R. E. Kottwitz (1992), *Points on
some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5.

## Synthesis Architecture

1. **Unified Unramified Hecke--Satake--Congruence Dictionary**:
   Over any commutative ring $R$, we identify the Satake character evaluation of the bundled
   spherical Hecke operator `UnramifiedHecke.sphericalHeckeElem n qHalf k` with the normalized
   Hecke eigenvalues `UnramifiedHecke.heckeEigenval`, `SatakePolynomial.normHeckeEig`, and
   `CongruenceRelation.satakeHeckeEig`, identify the twisted Satake polynomials
   `SatakePolynomial.htSatakePoly` and `CongruenceRelation.congruenceSatakePoly` (and their
   $q^{1/2} = 1$ specializations to `UnramifiedHecke.satakeCharPoly` and
   `SatakePolynomial.untwistedSatakePoly`), prove the $R$-algebra congruence operator factorization
   `congruenceOp n qHalf (heckeEigenval qHalf α) F = aeval F (htSatakePoly qHalf α)`, establish
   the complex archimedean specialization at $q^{1/2} = \sqrt{q}$ (`0 ≤ q`) matching
   `WeilPurity.frobEigenFromSatake`, `WeilPurity.frobCharPoly`, and
   `WeilPurity.normalizedHeckeEigenvalue`, and unify `UnramifiedHecke.WeylEquivalent` orbit
   rigidity and Gaussian $q$-binomial (`UnramifiedHecke.qBinom`) Grassmannian degrees.
2. **Dual Algebraic & Trace-Formula Determination of Geometric Frobenius**:
   Introducing `IsSatakeCompatibleFrobenius qHalf α M` for $n \times n$ geometric Frobenius
   matrices, we establish Vieta coefficient laws, reciprocal Euler factorizations via
   `FrobeniusCharpoly.frobeniusEulerPoly`, similarity and Weyl-orbit invariance, unconditional
   matrix and eigenbasis producers, **Master Route A** (the Eichler--Shimura--Harris--Taylor
   congruence route via `CongruenceRelation.SatisfiesCongruence`, cyclic minimal polynomials,
   regular eigenvalue realization, and unconditional rank-$2$ trace matching), and **Master
   Route B** (the Arthur--Selberg / Kottwitz--Harris--Taylor trace-power route in characteristic
   zero showing that matching $\mathrm{tr}(M^m)$ for $1 \le m \le n$ forces both
   `IsSatakeCompatibleFrobenius` and vanishing of `CongruenceRelation.congruenceOp`, with
   extension-field descent along $K \hookrightarrow L$).
3. **Deligne Weil II Purity, Ramanujan--Petersson Bounds & Motivic-Automorphic Euler Shift**:
   We bridge `WeilPurity.IsTemperedSatake`, `LocalEulerFactor.IsUnitCircleTuple`, and weight-$(n-1)$
   Deligne purity `WeilPurity.IsWeilPure q (n - 1)`, prove that evaluating the cohomological
   reciprocal Euler polynomial `FrobeniusCharpoly.frobeniusEulerPoly M` at
   `LocalEulerFactor.qNegS q (s + (n - 1) / 2)` recovers `LocalEulerFactor.eulerDenom α q s` and
   identifies the shifted reciprocal polynomial with `LocalEulerFactor.localLFactor` and
   `LocalEulerFactor.geomFrobLFactor`, and derive simultaneous Ramanujan--Petersson bounds,
   Hasse--Weil trace bounds, half-plane non-vanishing, Rankin--Selberg real-axis positivity, and
   Poincaré polarization root symmetry.
4. **End-to-End Concrete Witnesses & Consolidated Sharpness Suite**:
   We construct a non-diagonal rank-$2$ Pythagorean CM Frobenius witness `pythagoreanFrobMat2` at
   $q = 4, q_{1/2} = 2$ satisfying all algebraic, purity, Hasse--Weil, and $L$-factor positivity
   theorems simultaneously; lift the non-diagonal rank-$3$ witnesses
   `CongruenceRelation.frobWitness3` and `FrobeniusCharpoly.qFrobeniusMat3`; and assemble
   sharpness theorems for non-tempered `WeilPurity.alphaTriv` /
   `LocalEulerFactor.nonTemperedPair`, rank-$3$ triangular Tate-twist exponents,
   characteristic-$p$ trace indeterminacy, and non-domain orbit non-uniqueness.
5. **Harris--Taylor Local-Global Parabolic Level-Index & Igusa-Euler Synthesis**:
   Importing `DrinfeldLevelBasis.Summary`, we prove the exact mirabolic/parabolic recursion
   `glFiniteOrder q (n + 1) = (q - 1) * q ^ n * qBinom q (n + 1) 1 * glFiniteOrder q n` (and its
   ring-level spherical Hecke eigenvalue form via `heckeEigenval`), equate the sum of all $n$ Igusa
   stratum dimensions `∑ h < n, igusaStratumDim h` with the top Tate-twist exponent
   `Nat.choose n 2` of `frobeniusEulerPoly M`, identify the rank-$2$ supersingular Newton slope
   `htSlopeVec 2 0 0 = 1 / 2` with the analytic-to-motivic local $L$-factor critical half-shift,
   and instantiate a joint bad-place ($p = 3$) and good-place ($q = 4$) witness.
-/

@[expose] public section

namespace ShimuraVarieties.SatakeFrobenius

open Finset Matrix Polynomial

/-! ### 1. Unified Unramified Hecke--Satake--Congruence Dictionary -/

section AlgebraicDictionary

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
/-- Evaluating `UnramifiedHecke.satakeEvalHom α` on the coerced bundled spherical Hecke element
`UnramifiedHecke.sphericalHeckeElem n qHalf k` recovers `UnramifiedHecke.heckeEigenval`. -/
theorem satakeEvalHom_sphericalHeckeElem (qHalf : R) (α : Fin n → R) (k : ℕ) :
    UnramifiedHecke.satakeEvalHom α
        (UnramifiedHecke.sphericalHeckeElem n qHalf k : MvPolynomial (Fin n) R) =
      UnramifiedHecke.heckeEigenval qHalf α k := by
  rw [UnramifiedHecke.coe_sphericalHeckeElem, ← UnramifiedHecke.heckeEigenval_def]
/-- Elementary symmetric Satake character evaluation agrees with
`FrobeniusCharpoly.spectralEsymm`. -/
theorem satakeEvalHom_esymm_eq_spectralEsymm (α : Fin n → R) (k : ℕ) :
    UnramifiedHecke.satakeEvalHom α (MvPolynomial.esymm (Fin n) R k) =
      FrobeniusCharpoly.spectralEsymm α k := by
  rw [UnramifiedHecke.satakeEvalHom_def, SatakePolynomial.aeval_esymm_eq_ofFn_esymm,
    SatakePolynomial.ofFn_esymm_eq_powersetCard_sum, FrobeniusCharpoly.spectralEsymm_def]
/-- Exact equality between `UnramifiedHecke.heckeEigenval` and `SatakePolynomial.normHeckeEig`
over any commutative ring `R` and in every degree `k : ℕ`. -/
theorem heckeEigenval_eq_normHeckeEig (qHalf : R) (α : Fin n → R) (k : ℕ) :
    UnramifiedHecke.heckeEigenval qHalf α k = SatakePolynomial.normHeckeEig qHalf α k := by
  rw [UnramifiedHecke.heckeEigenval_eq_mul_esymmEval, UnramifiedHecke.satakeEvalHom_def,
    SatakePolynomial.aeval_esymm_eq_ofFn_esymm, SatakePolynomial.normHeckeEig_def]
/-- Exact equality between `SatakePolynomial.normHeckeEig` and
`CongruenceRelation.satakeHeckeEig`. -/
theorem normHeckeEig_eq_satakeHeckeEig (qHalf : R) (α : Fin n → R) (k : ℕ) :
    SatakePolynomial.normHeckeEig qHalf α k = CongruenceRelation.satakeHeckeEig qHalf α k := by
  rw [SatakePolynomial.normHeckeEig_def, CongruenceRelation.satakeHeckeEig_def]
/-- Exact equality between `UnramifiedHecke.heckeEigenval` and
`CongruenceRelation.satakeHeckeEig`. -/
theorem heckeEigenval_eq_satakeHeckeEig (qHalf : R) (α : Fin n → R) (k : ℕ) :
    UnramifiedHecke.heckeEigenval qHalf α k = CongruenceRelation.satakeHeckeEig qHalf α k :=
  (heckeEigenval_eq_normHeckeEig qHalf α k).trans (normHeckeEig_eq_satakeHeckeEig qHalf α k)
/-- Expression of `UnramifiedHecke.heckeEigenval` via `UnramifiedHecke.satakeShiftExp` and
`FrobeniusCharpoly.spectralEsymm`. -/
theorem heckeEigenval_eq_shift_mul_spectralEsymm (qHalf : R) (α : Fin n → R) (k : ℕ) :
    UnramifiedHecke.heckeEigenval qHalf α k =
      qHalf ^ UnramifiedHecke.satakeShiftExp n k * FrobeniusCharpoly.spectralEsymm α k := by
  rw [UnramifiedHecke.heckeEigenval_eq_mul_esymmEval, satakeEvalHom_esymm_eq_spectralEsymm,
    UnramifiedHecke.satakeShiftExp_def]
/-- Functoriality of `UnramifiedHecke.heckeEigenval` along any ring homomorphism `φ : R →+* S`. -/
theorem map_heckeEigenval (φ : R →+* S) (qHalf : R) (α : Fin n → R) (k : ℕ) :
    φ (UnramifiedHecke.heckeEigenval qHalf α k) =
      UnramifiedHecke.heckeEigenval (φ qHalf) (φ ∘ α) k := by
  rw [heckeEigenval_eq_normHeckeEig, heckeEigenval_eq_normHeckeEig,
    SatakePolynomial.map_normHeckeEig]
/-- Exact polynomial identity `SatakePolynomial.htSatakePoly =
CongruenceRelation.congruenceSatakePoly` over any commutative ring `R`. -/
theorem htSatakePoly_eq_congruenceSatakePoly (qHalf : R) (α : Fin n → R) :
    SatakePolynomial.htSatakePoly qHalf α = CongruenceRelation.congruenceSatakePoly qHalf α := by
  rw [SatakePolynomial.htSatakePoly_def, CongruenceRelation.congruenceSatakePoly_def]
/-- Untwisted Satake polynomial compatibility `SatakePolynomial.untwistedSatakePoly α =
UnramifiedHecke.satakeCharPoly α`. -/
theorem untwistedSatakePoly_eq_satakeCharPoly (α : Fin n → R) :
    SatakePolynomial.untwistedSatakePoly α = UnramifiedHecke.satakeCharPoly α := by
  rw [SatakePolynomial.untwistedSatakePoly_def, UnramifiedHecke.satakeCharPoly_def]
/-- At unit half-modulus `qHalf = 1`, both `SatakePolynomial.htSatakePoly` and
`CongruenceRelation.congruenceSatakePoly` specialize to `UnramifiedHecke.satakeCharPoly` and
`SatakePolynomial.untwistedSatakePoly`. -/
theorem htSatakePoly_one_eq_satakeCharPoly (α : Fin n → R) :
    SatakePolynomial.htSatakePoly (1 : R) α = UnramifiedHecke.satakeCharPoly α ∧
      CongruenceRelation.congruenceSatakePoly (1 : R) α =
        SatakePolynomial.untwistedSatakePoly α := by
  refine ⟨?_, ?_⟩
  · rw [SatakePolynomial.htSatakePoly_one_left, untwistedSatakePoly_eq_satakeCharPoly]
  · rw [← htSatakePoly_eq_congruenceSatakePoly, SatakePolynomial.htSatakePoly_one_left]
/-- Substituting `UnramifiedHecke.heckeEigenval qHalf α` into
`CongruenceRelation.congruencePoly` yields `SatakePolynomial.htSatakePoly qHalf α`. -/
@[simp]
theorem congruencePoly_heckeEigenval_eq_htSatakePoly (qHalf : R) (α : Fin n → R) :
    CongruenceRelation.congruencePoly n qHalf (UnramifiedHecke.heckeEigenval qHalf α) =
      SatakePolynomial.htSatakePoly qHalf α := by
  have hfun : UnramifiedHecke.heckeEigenval qHalf α = CongruenceRelation.satakeHeckeEig qHalf α :=
    funext (heckeEigenval_eq_satakeHeckeEig qHalf α)
  rw [hfun, CongruenceRelation.congruencePoly_satakeHeckeEig,
    ← htSatakePoly_eq_congruenceSatakePoly]
/-- **Unified Algebra Congruence Operator Factorization**: in any (possibly noncommutative)
`R`-algebra `A`, the spherical Hecke congruence operator built from `UnramifiedHecke.heckeEigenval`
equals `Polynomial.aeval F (SatakePolynomial.htSatakePoly qHalf α)`. -/
theorem congruenceOp_heckeEigenval_eq_aeval_htSatakePoly {A : Type*} [Ring A] [Algebra R A]
    (qHalf : R) (α : Fin n → R) (F : A) :
    CongruenceRelation.congruenceOp n qHalf (UnramifiedHecke.heckeEigenval qHalf α) F =
      Polynomial.aeval F (SatakePolynomial.htSatakePoly qHalf α) := by
  rw [← CongruenceRelation.aeval_congruencePoly, congruencePoly_heckeEigenval_eq_htSatakePoly]
/-- Linear-factor list product expansion of `CongruenceRelation.congruenceOp` with
`UnramifiedHecke.heckeEigenval` in any `R`-algebra `A`. -/
theorem congruenceOp_heckeEigenval_eq_listProd {A : Type*} [Ring A] [Algebra R A]
    (qHalf : R) (α : Fin n → R) (F : A) :
    CongruenceRelation.congruenceOp n qHalf (UnramifiedHecke.heckeEigenval qHalf α) F =
      (List.ofFn fun i : Fin n ↦
        F - (SatakePolynomial.twistedSatakeRoots qHalf α i) • (1 : A)).prod := by
  rw [congruenceOp_heckeEigenval_eq_aeval_htSatakePoly, htSatakePoly_eq_congruenceSatakePoly,
    CongruenceRelation.aeval_congruenceSatakePoly_eq_listProd]
  rfl
/-- Equivalence of `CongruenceRelation.SatisfiesCongruence` with vanishing of `Polynomial.aeval F
(SatakePolynomial.htSatakePoly qHalf α)` and of `congruenceOp` with `heckeEigenval`. -/
theorem satisfiesCongruence_iff_heckeEigenval_congruenceOp {A : Type*} [Ring A] [Algebra R A]
    (qHalf : R) (α : Fin n → R) (F : A) :
    (CongruenceRelation.SatisfiesCongruence qHalf α F ↔
        Polynomial.aeval F (SatakePolynomial.htSatakePoly qHalf α) = 0) ∧
      (CongruenceRelation.SatisfiesCongruence qHalf α F ↔
        CongruenceRelation.congruenceOp n qHalf (UnramifiedHecke.heckeEigenval qHalf α) F = 0) := by
  refine ⟨?_, ?_⟩
  · rw [CongruenceRelation.satisfiesCongruence_def, ← htSatakePoly_eq_congruenceSatakePoly]
  · rw [CongruenceRelation.satisfiesCongruence_def, ← htSatakePoly_eq_congruenceSatakePoly,
      congruenceOp_heckeEigenval_eq_aeval_htSatakePoly]
/-- `UnramifiedHecke.WeylEquivalent` invariance simultaneously across all algebraic Hecke--Satake
and congruence invariants over `[CommRing R]`. -/
theorem weylEquivalent_invariance_suite {A : Type*} [Ring A] [Algebra R A]
    {α β : Fin n → R} (hW : UnramifiedHecke.WeylEquivalent α β) (qHalf : R) (k : ℕ) (F : A) :
    UnramifiedHecke.heckeEigenval qHalf α k = UnramifiedHecke.heckeEigenval qHalf β k ∧
      SatakePolynomial.normHeckeEig qHalf α k = SatakePolynomial.normHeckeEig qHalf β k ∧
      CongruenceRelation.satakeHeckeEig qHalf α k = CongruenceRelation.satakeHeckeEig qHalf β k ∧
      SatakePolynomial.htSatakePoly qHalf α = SatakePolynomial.htSatakePoly qHalf β ∧
      (CongruenceRelation.SatisfiesCongruence qHalf α F ↔
        CongruenceRelation.SatisfiesCongruence qHalf β F) := by
  rcases (UnramifiedHecke.weylEquivalent_iff α β).mp hW with ⟨σ, rfl⟩
  refine ⟨(UnramifiedHecke.heckeEigenval_comp_perm qHalf α σ k).symm,
    (SatakePolynomial.normHeckeEig_comp_perm qHalf α σ k).symm,
    (CongruenceRelation.satakeHeckeEig_comp_equiv qHalf α σ k).symm,
    (SatakePolynomial.htSatakePoly_comp_perm qHalf α σ).symm,
    (CongruenceRelation.satisfiesCongruence_comp_equiv_iff qHalf α σ F).symm⟩
/-- Twisting `UnramifiedHecke.trivialSatakeParams n u` by `u ^ (n - 1)` when `u ^ 2 = q` produces
the geometric Frobenius tuple `UnramifiedHecke.geomSatakeTuple n q = (1, q, ..., q^(n-1))`. -/
theorem twistedSatakeRoots_trivialSatakeParams (n : ℕ) (u : Rˣ) (q : ℕ)
    (hq : (u : R) ^ 2 = (q : R)) :
    SatakePolynomial.twistedSatakeRoots (u : R) (UnramifiedHecke.trivialSatakeParams n u) =
      UnramifiedHecke.geomSatakeTuple n (q : R) := by
  ext i
  rw [SatakePolynomial.twistedSatakeRoots_apply, UnramifiedHecke.trivialSatakeParams_apply,
    UnramifiedHecke.geomSatakeTuple_apply, hq, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow,
    one_mul]
/-- Gaussian `q`-binomial (`UnramifiedHecke.qBinom`) degree synthesis: for `u ^ 2 = q`, all three
normalized Hecke eigenvalue models at `trivialSatakeParams n u` equal `qBinom q n k`, and
`htSatakePoly` coincides with the untwisted polynomial of `geomSatakeTuple n q`. -/
theorem trivialSatakeParams_qBinom_synthesis (n : ℕ) (u : Rˣ) (q : ℕ)
    (hq : (u : R) ^ 2 = (q : R)) (k : ℕ) :
    UnramifiedHecke.heckeEigenval (u : R) (UnramifiedHecke.trivialSatakeParams n u) k =
        (UnramifiedHecke.qBinom q n k : R) ∧
      SatakePolynomial.normHeckeEig (u : R) (UnramifiedHecke.trivialSatakeParams n u) k =
        (UnramifiedHecke.qBinom q n k : R) ∧
      CongruenceRelation.satakeHeckeEig (u : R) (UnramifiedHecke.trivialSatakeParams n u) k =
        (UnramifiedHecke.qBinom q n k : R) ∧
      SatakePolynomial.htSatakePoly (u : R) (UnramifiedHecke.trivialSatakeParams n u) =
        SatakePolynomial.untwistedSatakePoly (UnramifiedHecke.geomSatakeTuple n (q : R)) := by
  have h1 := UnramifiedHecke.heckeEigenval_trivialSatakeParams n u q hq k
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [← heckeEigenval_eq_normHeckeEig, h1]
  · rw [← heckeEigenval_eq_satakeHeckeEig, h1]
  · rw [SatakePolynomial.htSatakePoly_eq_untwisted,
      twistedSatakeRoots_trivialSatakeParams n u q hq]
/-- At trivial unit parameters `α = fun _ ↦ 1` and `qHalf = 1`, `heckeEigenval` evaluates to
`qBinom 1 n k = Nat.choose n k`. -/
theorem heckeEigenval_ones_eq_qBinom_one (n k : ℕ) :
    UnramifiedHecke.heckeEigenval (1 : R) (fun _ : Fin n ↦ (1 : R)) k =
        (UnramifiedHecke.qBinom 1 n k : R) ∧
      UnramifiedHecke.heckeEigenval (1 : R) (fun _ : Fin n ↦ (1 : R)) k =
        (Nat.choose n k : R) := by
  have htriv : (fun _ : Fin n ↦ (1 : R)) = UnramifiedHecke.trivialSatakeParams n (1 : Rˣ) := by
    ext i
    rw [UnramifiedHecke.trivialSatakeParams_apply]
    simp
  have hq : ((1 : Rˣ) : R) ^ 2 = ((1 : ℕ) : R) := by simp
  have h1 :
      UnramifiedHecke.heckeEigenval (1 : R) (fun _ : Fin n ↦ (1 : R)) k =
        (UnramifiedHecke.qBinom 1 n k : R) := by
    rw [htriv]
    exact UnramifiedHecke.heckeEigenval_trivialSatakeParams n (1 : Rˣ) 1 hq k
  refine ⟨h1, ?_⟩
  rw [h1, UnramifiedHecke.qBinom_one_left]

end AlgebraicDictionary

section DomainWeylRigidity

variable {n : ℕ} {D : Type*} [CommRing D] [IsDomain D]
/-- Over an integral domain `D` with invertible half-modulus `u : Dˣ`, `WeylEquivalent`,
`SameSphericalEigenvalues`, equality of `htSatakePoly`, and multiset equality are all equivalent. -/
theorem weylEquivalent_rigidity_tfae (u : Dˣ) (α β : Fin n → D) :
    (UnramifiedHecke.WeylEquivalent α β ↔
        UnramifiedHecke.SameSphericalEigenvalues (u : D) α β) ∧
      (UnramifiedHecke.WeylEquivalent α β ↔
        SatakePolynomial.htSatakePoly (u : D) α = SatakePolynomial.htSatakePoly (u : D) β) ∧
      (UnramifiedHecke.WeylEquivalent α β ↔
        (List.ofFn α : Multiset D) = (List.ofFn β : Multiset D)) := by
  refine ⟨(UnramifiedHecke.sameSphericalEigenvalues_iff_weylEquivalent u α β).symm, ?_, ?_⟩
  · rw [SatakePolynomial.htSatakePoly_eq_iff_exists_perm u.ne_zero,
      UnramifiedHecke.weylEquivalent_iff]
  · rw [SatakePolynomial.multiset_ofFn_eq_iff_exists_perm, UnramifiedHecke.weylEquivalent_iff]

end DomainWeylRigidity

section ComplexHalfModulusDictionary

private lemma ofReal_rpow_half_pow {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    (((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)) ^ m = ((q ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul hq]
  apply congrArg Complex.ofReal
  apply congrArg (Real.rpow q)
  ring
/-- Over `ℂ` for `0 ≤ q` with `qHalf = ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)`,
`SatakePolynomial.twistedSatakeRoots qHalf α` equals `WeilPurity.frobEigenFromSatake q n α`. -/
theorem twistedSatakeRoots_ofReal_half_eq_frobEigenFromSatake {q : ℝ} (hq : 0 ≤ q) {n : ℕ}
    (α : Fin n → ℂ) :
    SatakePolynomial.twistedSatakeRoots ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α =
      WeilPurity.frobEigenFromSatake q n α := by
  ext i
  rw [SatakePolynomial.twistedSatakeRoots_apply, WeilPurity.frobEigenFromSatake_apply,
    ofReal_rpow_half_pow hq (n - 1)]
/-- Over `ℂ` for `0 ≤ q`, `SatakePolynomial.htSatakePoly` at `qHalf = √q` coincides with
`WeilPurity.frobCharPoly (WeilPurity.frobEigenFromSatake q n α)`. -/
theorem htSatakePoly_ofReal_half_eq_frobCharPoly {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (α : Fin n → ℂ) :
    SatakePolynomial.htSatakePoly ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α =
      WeilPurity.frobCharPoly (WeilPurity.frobEigenFromSatake q n α) := by
  rw [SatakePolynomial.htSatakePoly_eq_untwisted,
    twistedSatakeRoots_ofReal_half_eq_frobEigenFromSatake hq α,
    SatakePolynomial.untwistedSatakePoly_def, WeilPurity.frobCharPoly_def]
/-- Over `ℂ`, `SatakePolynomial.untwistedSatakePoly α` agrees with both
`LocalEulerFactor.satakeCharPoly α` and `WeilPurity.frobCharPoly α`. -/
theorem untwistedSatakePoly_eq_localEuler_and_weil (n : ℕ) (α : Fin n → ℂ) :
    SatakePolynomial.untwistedSatakePoly α = LocalEulerFactor.satakeCharPoly α ∧
      SatakePolynomial.untwistedSatakePoly α = WeilPurity.frobCharPoly α := by
  refine ⟨?_, ?_⟩
  · rw [SatakePolynomial.untwistedSatakePoly_def, LocalEulerFactor.satakeCharPoly_def]
  · rw [SatakePolynomial.untwistedSatakePoly_def, WeilPurity.frobCharPoly_def]
/-- Over `ℂ` for `0 ≤ q`, `UnramifiedHecke.heckeEigenval` at `qHalf = √q` coincides in every
degree `k : ℕ` (both `k ≤ n` and `k > n`) with `WeilPurity.normalizedHeckeEigenvalue q α k`. -/
theorem heckeEigenval_ofReal_half_eq_normalizedHeckeEigenvalue {q : ℝ} (hq : 0 ≤ q) {n : ℕ}
    (α : Fin n → ℂ) (k : ℕ) :
    UnramifiedHecke.heckeEigenval ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α k =
      WeilPurity.normalizedHeckeEigenvalue q α k := by
  rw [heckeEigenval_eq_normHeckeEig, SatakePolynomial.normHeckeEig_def,
    WeilPurity.normalizedHeckeEigenvalue_def, ofReal_rpow_half_pow hq (k * (n - k))]
/-- Complex Satake–Frobenius dictionary at `qHalf = ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)` for `0 ≤ q`. -/
theorem complex_satake_frobenius_dictionary {q : ℝ} (hq : 0 ≤ q) {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    let qHalf : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)
    SatakePolynomial.twistedSatakeRoots qHalf α = WeilPurity.frobEigenFromSatake q n α ∧
      SatakePolynomial.htSatakePoly qHalf α =
        WeilPurity.frobCharPoly (WeilPurity.frobEigenFromSatake q n α) ∧
      CongruenceRelation.congruenceSatakePoly qHalf α =
        WeilPurity.frobCharPoly (WeilPurity.frobEigenFromSatake q n α) ∧
      UnramifiedHecke.heckeEigenval qHalf α k = WeilPurity.normalizedHeckeEigenvalue q α k := by
  dsimp only
  refine ⟨twistedSatakeRoots_ofReal_half_eq_frobEigenFromSatake hq α,
    htSatakePoly_ofReal_half_eq_frobCharPoly hq α, ?_,
    heckeEigenval_ofReal_half_eq_normalizedHeckeEigenvalue hq α k⟩
  rw [← htSatakePoly_eq_congruenceSatakePoly]
  exact htSatakePoly_ofReal_half_eq_frobCharPoly hq α

end ComplexHalfModulusDictionary

/-! ### 2. Dual Algebraic & Trace-Formula Determination of Geometric Frobenius -/

section SatakeCompatibleFrobenius

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
/-- Spectral Satake--Frobenius compatibility for an `n × n` geometric Frobenius matrix `M` over `R`:
`M` has characteristic eigenvalues equal to the weight-`(n - 1)` twisted Satake roots
`SatakePolynomial.twistedSatakeRoots qHalf α`. -/
def IsSatakeCompatibleFrobenius (qHalf : R) (α : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  FrobeniusCharpoly.HasFrobeniusEigenvalues M (SatakePolynomial.twistedSatakeRoots qHalf α)
/-- Explicit definitional unfolding of `IsSatakeCompatibleFrobenius`. -/
theorem isSatakeCompatibleFrobenius_def (qHalf : R) (α : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) :
    IsSatakeCompatibleFrobenius qHalf α M =
      FrobeniusCharpoly.HasFrobeniusEigenvalues M
        (SatakePolynomial.twistedSatakeRoots qHalf α) := rfl
/-- `@[simp]` characterization of `IsSatakeCompatibleFrobenius`. -/
@[simp]
theorem isSatakeCompatibleFrobenius_iff {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} :
    IsSatakeCompatibleFrobenius qHalf α M ↔
      FrobeniusCharpoly.HasFrobeniusEigenvalues M
        (SatakePolynomial.twistedSatakeRoots qHalf α) := Iff.rfl
/-- Characterization of `IsSatakeCompatibleFrobenius` via `M.charpoly = htSatakePoly qHalf α`. -/
theorem isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} :
    IsSatakeCompatibleFrobenius qHalf α M ↔
      M.charpoly = SatakePolynomial.htSatakePoly qHalf α := by
  rw [isSatakeCompatibleFrobenius_iff, FrobeniusCharpoly.hasFrobeniusEigenvalues_iff,
    SatakePolynomial.htSatakePoly_def]
  rfl
/-- Characterization of `IsSatakeCompatibleFrobenius` via
`CongruenceRelation.congruenceSatakePoly`. -/
theorem isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly {qHalf : R}
    {α : Fin n → R} {M : Matrix (Fin n) (Fin n) R} :
    IsSatakeCompatibleFrobenius qHalf α M ↔
      M.charpoly = CongruenceRelation.congruenceSatakePoly qHalf α := by
  rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly,
    htSatakePoly_eq_congruenceSatakePoly]
/-- Characterization of `IsSatakeCompatibleFrobenius` via the reciprocal Euler polynomial
`FrobeniusCharpoly.frobeniusEulerPoly M`. -/
theorem isSatakeCompatibleFrobenius_iff_frobeniusEulerPoly {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} :
    IsSatakeCompatibleFrobenius qHalf α M ↔
      FrobeniusCharpoly.frobeniusEulerPoly M =
        ∏ i : Fin n,
          (1 - Polynomial.C (SatakePolynomial.twistedSatakeRoots qHalf α i) * Polynomial.X) := by
  rw [isSatakeCompatibleFrobenius_iff,
    FrobeniusCharpoly.hasFrobeniusEigenvalues_iff_frobeniusEulerPoly]
/-- Vieta coefficient law for `M.charpoly` under `IsSatakeCompatibleFrobenius`: for `k ≤ n`,
`[X^{n-k}] M.charpoly = (-1)^k * qHalf^(k*(k-1)) * UnramifiedHecke.heckeEigenval qHalf α k`. -/
theorem IsSatakeCompatibleFrobenius.charpoly_coeff_sub {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsSatakeCompatibleFrobenius qHalf α M)
    {k : ℕ} (hk : k ≤ n) :
    M.charpoly.coeff (n - k) =
      (-1) ^ k * qHalf ^ (k * (k - 1)) * UnramifiedHecke.heckeEigenval qHalf α k := by
  rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly.mp hM,
    SatakePolynomial.coeff_htSatakePoly_eq_normHeckeEig hk, ← heckeEigenval_eq_normHeckeEig]
/-- Reciprocal Euler coefficient law for `FrobeniusCharpoly.frobeniusEulerPoly M` in integral
powers of `q_v = qHalf ^ 2` under `IsSatakeCompatibleFrobenius`. -/
theorem IsSatakeCompatibleFrobenius.frobeniusEulerPoly_coeff {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsSatakeCompatibleFrobenius qHalf α M)
    {k : ℕ} (hk : k ≤ n) :
    (FrobeniusCharpoly.frobeniusEulerPoly M).coeff k =
      (-1) ^ k * (qHalf ^ 2) ^ Nat.choose k 2 * UnramifiedHecke.heckeEigenval qHalf α k := by
  rw [FrobeniusCharpoly.coeff_frobeniusEulerPoly_eq_coeff_charpoly M hk,
    hM.charpoly_coeff_sub hk, SatakePolynomial.qHalf_pow_quad_eq_sq_pow_choose]
/-- Exact trace recovery `M.trace = UnramifiedHecke.heckeEigenval qHalf α 1` for every `n : ℕ`. -/
theorem IsSatakeCompatibleFrobenius.trace_eq_heckeEigenval_one {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsSatakeCompatibleFrobenius qHalf α M) :
    M.trace = UnramifiedHecke.heckeEigenval qHalf α 1 := by
  have htr := (isSatakeCompatibleFrobenius_iff.mp hM).trace_eq_sum
  rw [htr, UnramifiedHecke.heckeEigenval_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ SatakePolynomial.twistedSatakeRoots_apply qHalf α i
/-- Exact determinant recovery `M.det = qHalf ^ (n * (n - 1)) * heckeEigenval qHalf α n`. -/
theorem IsSatakeCompatibleFrobenius.det_eq_heckeEigenval_self {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsSatakeCompatibleFrobenius qHalf α M) :
    M.det = qHalf ^ (n * (n - 1)) * UnramifiedHecke.heckeEigenval qHalf α n := by
  rw [CongruenceRelation.det_eq_of_charpoly_eq_congruenceSatakePoly qHalf α M
      (isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly.mp hM),
    UnramifiedHecke.heckeEigenval_self]
/-- Similarity invariance of `IsSatakeCompatibleFrobenius` under
`P : (Matrix (Fin n) (Fin n) R)ˣ`. -/
theorem IsSatakeCompatibleFrobenius.units_conj (P : (Matrix (Fin n) (Fin n) R)ˣ)
    {qHalf : R} {α : Fin n → R} {M : Matrix (Fin n) (Fin n) R}
    (hM : IsSatakeCompatibleFrobenius qHalf α M) :
    IsSatakeCompatibleFrobenius qHalf α (P.val * M * P.inv) := by
  rw [isSatakeCompatibleFrobenius_iff] at hM ⊢
  exact hM.units_conj P
/-- `UnramifiedHecke.WeylEquivalent` invariance of `IsSatakeCompatibleFrobenius`. -/
theorem IsSatakeCompatibleFrobenius.weylEquivalent {qHalf : R} {α β : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsSatakeCompatibleFrobenius qHalf α M)
    (hW : UnramifiedHecke.WeylEquivalent α β) :
    IsSatakeCompatibleFrobenius qHalf β M := by
  rcases (UnramifiedHecke.weylEquivalent_iff α β).mp hW with ⟨σ, rfl⟩
  rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly] at hM ⊢
  rw [SatakePolynomial.htSatakePoly_comp_perm]
  exact hM
/-- Base-change functoriality of `IsSatakeCompatibleFrobenius` along `φ : R →+* S`. -/
theorem IsSatakeCompatibleFrobenius.map (φ : R →+* S) {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsSatakeCompatibleFrobenius qHalf α M) :
    IsSatakeCompatibleFrobenius (φ qHalf) (φ ∘ α) (M.map φ) := by
  rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly] at hM ⊢
  rw [Matrix.charpoly_map, hM, SatakePolynomial.map_htSatakePoly]
/-- Unconditional Producer 1: the twisted Satake diagonal matrix satisfies
`IsSatakeCompatibleFrobenius`. -/
theorem isSatakeCompatibleFrobenius_diagonal (qHalf : R) (α : Fin n → R) :
    IsSatakeCompatibleFrobenius qHalf α
      (Matrix.diagonal (SatakePolynomial.twistedSatakeRoots qHalf α)) :=
  FrobeniusCharpoly.hasFrobeniusEigenvalues_diagonal (SatakePolynomial.twistedSatakeRoots qHalf α)
/-- Unconditional Producer 2: any upper-triangular matrix with diagonal `qHalf ^ (n - 1) * α i`
satisfies `IsSatakeCompatibleFrobenius`. -/
theorem isSatakeCompatibleFrobenius_of_isUpperTriangular {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hTri : M.IsUpperTriangular)
    (hDiag : ∀ i : Fin n, M i i = qHalf ^ (n - 1) * α i) :
    IsSatakeCompatibleFrobenius qHalf α M := by
  have hfun : (fun i : Fin n ↦ M i i) = SatakePolynomial.twistedSatakeRoots qHalf α := by
    ext i
    rw [hDiag i, SatakePolynomial.twistedSatakeRoots_apply]
  rw [isSatakeCompatibleFrobenius_iff, ← hfun]
  exact FrobeniusCharpoly.hasFrobeniusEigenvalues_of_isUpperTriangular hTri
/-- Unconditional Producer 3: any unit-conjugate of the twisted Satake diagonal matrix satisfies
`IsSatakeCompatibleFrobenius`. -/
theorem isSatakeCompatibleFrobenius_units_conj_diagonal (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (qHalf : R) (α : Fin n → R) :
    IsSatakeCompatibleFrobenius qHalf α
      (P.val * Matrix.diagonal (SatakePolynomial.twistedSatakeRoots qHalf α) * P.inv) :=
  (isSatakeCompatibleFrobenius_diagonal qHalf α).units_conj P
/-- Unconditional Producer 4: any matrix admitting a `Fin n` eigenbasis with twisted Satake
eigenvalues satisfies `IsSatakeCompatibleFrobenius`. -/
theorem isSatakeCompatibleFrobenius_of_eigenbasis (b : Module.Basis (Fin n) R (Fin n → R))
    (qHalf : R) (α : Fin n → R) (M : Matrix (Fin n) (Fin n) R)
    (hb : ∀ i : Fin n, M.mulVec (b i) = (qHalf ^ (n - 1) * α i) • b i) :
    IsSatakeCompatibleFrobenius qHalf α M := by
  rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly]
  exact CongruenceRelation.charpoly_eq_of_eigenbasis b qHalf α M hb
/-- Basis-independent bridge to linear endomorphisms `F : Module.End R V` on a finite free
module. -/
theorem isSatakeCompatibleFrobenius_toMatrix_iff {V : Type*} [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (b : Module.Basis (Fin n) R V)
    (qHalf : R) (α : Fin n → R) (F : Module.End R V) :
    IsSatakeCompatibleFrobenius qHalf α (LinearMap.toMatrix b b F) ↔
      F.charpoly = SatakePolynomial.htSatakePoly qHalf α := by
  rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly,
    FrobeniusCharpoly.charpoly_toMatrix_fin]
/-- **Master Route A (Forward Cayley--Hamilton Congruence)**: every `IsSatakeCompatibleFrobenius`
matrix satisfies `CongruenceRelation.SatisfiesCongruence` and annihilates the spherical Hecke
congruence operator `CongruenceRelation.congruenceOp n qHalf (heckeEigenval qHalf α) M = 0`. -/
theorem IsSatakeCompatibleFrobenius.satisfiesCongruence {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsSatakeCompatibleFrobenius qHalf α M) :
    CongruenceRelation.SatisfiesCongruence qHalf α M :=
  CongruenceRelation.satisfiesCongruence_of_charpoly_eq qHalf α M
    (isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly.mp hM)
/-- Vanishing of `CongruenceRelation.congruenceOp` with `UnramifiedHecke.heckeEigenval` on any
`IsSatakeCompatibleFrobenius` matrix `M`. -/
theorem IsSatakeCompatibleFrobenius.congruenceOp_heckeEigenval_eq_zero {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsSatakeCompatibleFrobenius qHalf α M) :
    CongruenceRelation.congruenceOp n qHalf (UnramifiedHecke.heckeEigenval qHalf α) M = 0 :=
  (satisfiesCongruence_iff_heckeEigenval_congruenceOp qHalf α M).2.mp hM.satisfiesCongruence

end SatakeCompatibleFrobenius

section DomainFrobeniusProperties

variable {n : ℕ} {D : Type*} [CommRing D] [IsDomain D]
/-- Over an integral domain `D` with `qHalf ≠ 0`, a Frobenius matrix `M` uniquely determines its
Satake parameter tuple up to `UnramifiedHecke.WeylEquivalent`. -/
theorem IsSatakeCompatibleFrobenius.weylEquivalent_of_compatible {qHalf : D} (hq : qHalf ≠ 0)
    {α β : Fin n → D} {M : Matrix (Fin n) (Fin n) D}
    (hα : IsSatakeCompatibleFrobenius qHalf α M)
    (hβ : IsSatakeCompatibleFrobenius qHalf β M) :
    UnramifiedHecke.WeylEquivalent α β := by
  have heq : SatakePolynomial.htSatakePoly qHalf α = SatakePolynomial.htSatakePoly qHalf β := by
    rw [← isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly.mp hα,
      ← isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly.mp hβ]
  exact (UnramifiedHecke.weylEquivalent_iff α β).mpr
    ((SatakePolynomial.htSatakePoly_eq_iff_exists_perm hq).mp heq)
/-- Over an integral domain `D`, `IsSatakeCompatibleFrobenius` implies all Frobenius power traces
match `(M ^ m).trace = ∑ i, (qHalf ^ (n - 1) * α i) ^ m`, hence `MatchesFrobeniusTraces`. -/
theorem IsSatakeCompatibleFrobenius.matchesFrobeniusTraces {qHalf : D} {α : Fin n → D}
    {M : Matrix (Fin n) (Fin n) D} (hM : IsSatakeCompatibleFrobenius qHalf α M) :
    FrobeniusCharpoly.MatchesFrobeniusTraces M
        (SatakePolynomial.twistedSatakeRoots qHalf α) ∧
      ∀ m : ℕ, (M ^ m).trace = ∑ i : Fin n, (qHalf ^ (n - 1) * α i) ^ m := by
  have hEig := isSatakeCompatibleFrobenius_iff.mp hM
  refine ⟨hEig.matchesFrobeniusTraces, fun m ↦ ?_⟩
  rw [hEig.trace_pow_eq m]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (· ^ m) (SatakePolynomial.twistedSatakeRoots_apply qHalf α i)

end DomainFrobeniusProperties

section RouteACongruenceOverField

variable {n : ℕ} {K : Type*} [Field K]
/-- **Master Route A (Cyclic Minimal-Polynomial Equivalence)**: when `(minpoly K M).degree = n`,
`IsSatakeCompatibleFrobenius qHalf α M` holds if and only if
`CongruenceRelation.SatisfiesCongruence qHalf α M` (equivalently `congruenceOp = 0`). -/
theorem isSatakeCompatibleFrobenius_iff_satisfiesCongruence_of_minpoly_degree
    {qHalf : K} {α : Fin n → K} {M : Matrix (Fin n) (Fin n) K}
    (hdeg : (minpoly K M).degree = n) :
    (IsSatakeCompatibleFrobenius qHalf α M ↔ CongruenceRelation.SatisfiesCongruence qHalf α M) ∧
      (IsSatakeCompatibleFrobenius qHalf α M ↔
        CongruenceRelation.congruenceOp n qHalf (UnramifiedHecke.heckeEigenval qHalf α) M = 0) := by
  have h1 :
      IsSatakeCompatibleFrobenius qHalf α M ↔ CongruenceRelation.SatisfiesCongruence qHalf α M := by
    refine ⟨IsSatakeCompatibleFrobenius.satisfiesCongruence, fun hsat ↦ ?_⟩
    rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly]
    exact CongruenceRelation.charpoly_eq_of_satisfiesCongruence_of_minpoly_degree qHalf α M
      hsat hdeg
  exact ⟨h1, h1.trans (satisfiesCongruence_iff_heckeEigenval_congruenceOp qHalf α M).2⟩
/-- Joint cyclic equivalence: `IsSatakeCompatibleFrobenius qHalf α M ∧ (minpoly K M).degree = n`
is equivalent to `CongruenceRelation.SatisfiesCongruence qHalf α M ∧ (minpoly K M).degree = n`. -/
theorem isSatakeCompatibleFrobenius_and_minpoly_degree_iff {qHalf : K} {α : Fin n → K}
    {M : Matrix (Fin n) (Fin n) K} :
    IsSatakeCompatibleFrobenius qHalf α M ∧ (minpoly K M).degree = n ↔
      CongruenceRelation.SatisfiesCongruence qHalf α M ∧ (minpoly K M).degree = n := by
  constructor
  · rintro ⟨hM, hdeg⟩
    exact ⟨hM.satisfiesCongruence, hdeg⟩
  · rintro ⟨hsat, hdeg⟩
    exact ⟨(isSatakeCompatibleFrobenius_iff_satisfiesCongruence_of_minpoly_degree hdeg).1.mpr hsat,
      hdeg⟩
/-- **Master Route A (Regular Satake Eigenvalue Realization)**: when `qHalf ≠ 0` and
`SatakePolynomial.IsRegularSatakeTuple α`, realizing each twisted Satake root as an eigenvalue of
`M` forces `minpoly K M = htSatakePoly qHalf α`, `(minpoly K M).degree = n`, and
`IsSatakeCompatibleFrobenius qHalf α M`. -/
theorem isSatakeCompatibleFrobenius_of_isRegularSatakeTuple {qHalf : K} (hq : qHalf ≠ 0)
    {α : Fin n → K} (hreg : SatakePolynomial.IsRegularSatakeTuple α)
    (M : Matrix (Fin n) (Fin n) K)
    (heig : ∀ i : Fin n,
      ∃ v : Fin n → K, v ≠ 0 ∧ M.mulVec v = SatakePolynomial.twistedSatakeRoots qHalf α i • v) :
    IsSatakeCompatibleFrobenius qHalf α M ∧
      minpoly K M = SatakePolynomial.htSatakePoly qHalf α ∧
      (minpoly K M).degree = n := by
  have hinj : Function.Injective α := (SatakePolynomial.isRegularSatakeTuple_iff α).mp hreg
  have heig' :
      ∀ i : Fin n, ∃ v : Fin n → K, v ≠ 0 ∧ M.mulVec v = (qHalf ^ (n - 1) * α i) • v := by
    intro i
    simpa only [SatakePolynomial.twistedSatakeRoots_apply] using heig i
  have hmin : minpoly K M = CongruenceRelation.congruenceSatakePoly qHalf α :=
    CongruenceRelation.minpoly_eq_of_injective_of_eigenvalues hq hinj M heig'
  have hcp : M.charpoly = CongruenceRelation.congruenceSatakePoly qHalf α :=
    CongruenceRelation.charpoly_eq_of_injective_of_eigenvalues hq hinj M heig'
  refine ⟨isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly.mpr hcp, ?_, ?_⟩
  · rw [hmin, ← htSatakePoly_eq_congruenceSatakePoly]
  · rw [hmin, CongruenceRelation.congruenceSatakePoly_degree]
/-- **Master Route A (Unconditional Rank-2 Eichler--Shimura Equivalence)**: over any field `K` (in
arbitrary characteristic and for arbitrary Satake multiplicity), `IsSatakeCompatibleFrobenius` in
rank `2` is equivalent to `SatisfiesCongruence qHalf α M ∧ M.trace = heckeEigenval qHalf α 1`. -/
theorem isSatakeCompatibleFrobenius_fin_two_iff_congruence_and_trace (qHalf : K) (α : Fin 2 → K)
    (M : Matrix (Fin 2) (Fin 2) K) :
    IsSatakeCompatibleFrobenius qHalf α M ↔
      CongruenceRelation.SatisfiesCongruence qHalf α M ∧
        M.trace = UnramifiedHecke.heckeEigenval qHalf α 1 := by
  constructor
  · intro hM
    exact ⟨hM.satisfiesCongruence, hM.trace_eq_heckeEigenval_one⟩
  · rintro ⟨hsat, htr⟩
    rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly]
    have htr2 : M.trace = qHalf * (α 0 + α 1) := by
      rw [htr, UnramifiedHecke.heckeEigenval_one, Fin.sum_univ_two]
      ring
    exact CongruenceRelation.charpoly_eq_of_satisfiesCongruence_of_trace_two qHalf α M hsat htr2

end RouteACongruenceOverField

section RouteBTracePowerCharZero

variable {n : ℕ} {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
/-- **Master Route B (Arthur--Selberg / Kottwitz--Harris--Taylor 3-Way Equivalence)**: over a
characteristic-zero field `K`, `IsSatakeCompatibleFrobenius qHalf α M`, finite-window trace
matching `MatchesFrobeniusTraces M (twistedSatakeRoots qHalf α)` (`1 ≤ m ≤ n`), and the reciprocal
Euler factorization `frobeniusEulerPoly M = ∏ i, (1 - C (qHalf^(n-1) * α i) * X)` are equivalent. -/
theorem routeB_trace_euler_compatibility_tfae (qHalf : K) (α : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) :
    (IsSatakeCompatibleFrobenius qHalf α M ↔
        FrobeniusCharpoly.MatchesFrobeniusTraces M
          (SatakePolynomial.twistedSatakeRoots qHalf α)) ∧
      (FrobeniusCharpoly.MatchesFrobeniusTraces M
          (SatakePolynomial.twistedSatakeRoots qHalf α) ↔
        ∀ m ∈ Finset.Icc 1 n, (M ^ m).trace = ∑ i : Fin n, (qHalf ^ (n - 1) * α i) ^ m) ∧
      (FrobeniusCharpoly.MatchesFrobeniusTraces M
          (SatakePolynomial.twistedSatakeRoots qHalf α) ↔
        FrobeniusCharpoly.frobeniusEulerPoly M =
          ∏ i : Fin n, (1 - Polynomial.C (qHalf ^ (n - 1) * α i) * Polynomial.X)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isSatakeCompatibleFrobenius_iff,
      FrobeniusCharpoly.matchesFrobeniusTraces_iff_hasFrobeniusEigenvalues]
  · rw [FrobeniusCharpoly.matchesFrobeniusTraces_iff]
    rfl
  · rw [FrobeniusCharpoly.matchesFrobeniusTraces_iff_hasFrobeniusEigenvalues,
      FrobeniusCharpoly.hasFrobeniusEigenvalues_iff_frobeniusEulerPoly]
    rfl
/-- **Trace-to-Congruence Theorem in Characteristic Zero**: matching `(M ^ m).trace` with
`∑ i, (qHalf ^ (n - 1) * α i) ^ m` for `m ∈ Finset.Icc 1 n` automatically forces
`IsSatakeCompatibleFrobenius qHalf α M`, `SatisfiesCongruence qHalf α M`, and vanishing of
`CongruenceRelation.congruenceOp n qHalf (UnramifiedHecke.heckeEigenval qHalf α) M`. -/
theorem satisfiesCongruence_and_op_eq_zero_of_trace_pow_Icc {qHalf : K} {α : Fin n → K}
    {M : Matrix (Fin n) (Fin n) K}
    (htr : ∀ m ∈ Finset.Icc 1 n, (M ^ m).trace = ∑ i : Fin n, (qHalf ^ (n - 1) * α i) ^ m) :
    IsSatakeCompatibleFrobenius qHalf α M ∧
      CongruenceRelation.SatisfiesCongruence qHalf α M ∧
      CongruenceRelation.congruenceOp n qHalf (UnramifiedHecke.heckeEigenval qHalf α) M = 0 := by
  have hT := routeB_trace_euler_compatibility_tfae qHalf α M
  have hM : IsSatakeCompatibleFrobenius qHalf α M := hT.1.mpr (hT.2.1.mpr htr)
  exact ⟨hM, hM.satisfiesCongruence, hM.congruenceOp_heckeEigenval_eq_zero⟩
/-- **Extension-Field Trace Descent** (`K ↪ L`, e.g. `ℚ ↪ ℂ` or `ℚ_ℓ ↪ ℂ`): if `M.map (algebraMap
K L)` matches the twisted Satake power traces on `Icc 1 n` over `L`, then `M` already satisfies
`IsSatakeCompatibleFrobenius` and `congruenceOp = 0` over `K`. -/
theorem isSatakeCompatibleFrobenius_of_extension_traces {qHalf : K} {α : Fin n → K}
    {M : Matrix (Fin n) (Fin n) K}
    (htrL : FrobeniusCharpoly.MatchesFrobeniusTraces (M.map (algebraMap K L))
      (SatakePolynomial.twistedSatakeRoots (algebraMap K L qHalf) (algebraMap K L ∘ α))) :
    IsSatakeCompatibleFrobenius qHalf α M ∧
      CongruenceRelation.congruenceOp n qHalf (UnramifiedHecke.heckeEigenval qHalf α) M = 0 := by
  let D : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal (SatakePolynomial.twistedSatakeRoots qHalf α)
  have hDmap :
      D.map (algebraMap K L) =
        Matrix.diagonal
          (SatakePolynomial.twistedSatakeRoots (algebraMap K L qHalf) (algebraMap K L ∘ α)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.map_apply, Matrix.diagonal_apply_eq,
        SatakePolynomial.twistedSatakeRoots_apply, Function.comp_apply, map_mul, map_pow]
    · simp [D, hij]
  have hcp : M.charpoly = D.charpoly := by
    refine FrobeniusCharpoly.charpoly_eq_of_algebraMap_trace_pow_eq_Icc (L := L) fun m hm ↦ ?_
    rw [(FrobeniusCharpoly.matchesFrobeniusTraces_iff.mp htrL) m hm, hDmap,
      FrobeniusCharpoly.trace_diagonal_pow]
  have hM : IsSatakeCompatibleFrobenius qHalf α M := by
    rw [isSatakeCompatibleFrobenius_iff, FrobeniusCharpoly.hasFrobeniusEigenvalues_iff, hcp]
    exact FrobeniusCharpoly.charpoly_diagonal_eq_prod (SatakePolynomial.twistedSatakeRoots qHalf α)
  exact ⟨hM, hM.congruenceOp_heckeEigenval_eq_zero⟩

end RouteBTracePowerCharZero

/-! ### 3. Deligne Weil II Purity, Ramanujan--Petersson Bounds & Motivic-Automorphic Shift -/

section PurityAndEulerShift
/-- Exact equivalence between `WeilPurity.IsTemperedSatake` and
`LocalEulerFactor.IsUnitCircleTuple`. -/
theorem isTemperedSatake_iff_isUnitCircleTuple {n : ℕ} (α : Fin n → ℂ) :
    WeilPurity.IsTemperedSatake α ↔ LocalEulerFactor.IsUnitCircleTuple α := by
  rw [WeilPurity.isTemperedSatake_iff, LocalEulerFactor.isUnitCircleTuple_iff]
/-- **Satake--Frobenius Purity & Temperedness Equivalence**: for `1 < q` and `qHalf = √q`,
`WeilPurity.IsTemperedSatake α`, `LocalEulerFactor.IsUnitCircleTuple α`, and weight-`(n - 1)`
Deligne purity `WeilPurity.IsWeilPure q (n - 1) (twistedSatakeRoots qHalf α)` are equivalent. -/
theorem satake_frobenius_purity_tempered_equiv {q : ℝ} (hq : 1 < q) {n : ℕ} (α : Fin n → ℂ) :
    let qHalf : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)
    (WeilPurity.IsTemperedSatake α ↔ LocalEulerFactor.IsUnitCircleTuple α) ∧
      (WeilPurity.IsTemperedSatake α ↔
        WeilPurity.IsWeilPure q (n - 1) (SatakePolynomial.twistedSatakeRoots qHalf α)) ∧
      (LocalEulerFactor.IsUnitCircleTuple α ↔
        WeilPurity.IsWeilPure q (n - 1) (SatakePolynomial.twistedSatakeRoots qHalf α)) := by
  dsimp only
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hWP :
      WeilPurity.IsWeilPure q (n - 1)
          (SatakePolynomial.twistedSatakeRoots ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α) ↔
        WeilPurity.IsTemperedSatake α := by
    rw [twistedSatakeRoots_ofReal_half_eq_frobEigenFromSatake hq0 α]
    exact WeilPurity.isWeilPure_frobEigenFromSatake_iff hq α
  exact ⟨isTemperedSatake_iff_isUnitCircleTuple α, hWP.symm,
    (isTemperedSatake_iff_isUnitCircleTuple α).symm.trans hWP.symm⟩
/-- Evaluating `FrobeniusCharpoly.frobeniusEulerPoly M` of a Satake-compatible complex Frobenius
matrix (`0 ≤ q`) at `LocalEulerFactor.qNegS q w` gives the motivic Euler denominator
`LocalEulerFactor.eulerDenom (WeilPurity.frobEigenFromSatake q n α) q w`. -/
theorem eval_frobeniusEulerPoly_qNegS_eq_motivic_eulerDenom {q : ℝ} (hq : 0 ≤ q) {n : ℕ}
    {α : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsSatakeCompatibleFrobenius ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α M) (w : ℂ) :
    (FrobeniusCharpoly.frobeniusEulerPoly M).eval (LocalEulerFactor.qNegS q w) =
      LocalEulerFactor.eulerDenom (WeilPurity.frobEigenFromSatake q n α) q w := by
  rw [isSatakeCompatibleFrobenius_iff_frobeniusEulerPoly.mp hM,
    twistedSatakeRoots_ofReal_half_eq_frobEigenFromSatake hq α,
    ← LocalEulerFactor.eulerDenom_eq_eval_prod]
/-- Reciprocal evaluation of `FrobeniusCharpoly.frobeniusEulerPoly M` at `qNegS q w` equals the
motivic local $L$-factor `LocalEulerFactor.geomFrobLFactor (frobEigenFromSatake q n α) q w`. -/
theorem inv_eval_frobeniusEulerPoly_qNegS_eq_geomFrobLFactor {q : ℝ} (hq : 0 ≤ q) {n : ℕ}
    {α : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsSatakeCompatibleFrobenius ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α M) (w : ℂ) :
    ((FrobeniusCharpoly.frobeniusEulerPoly M).eval (LocalEulerFactor.qNegS q w))⁻¹ =
      LocalEulerFactor.geomFrobLFactor (WeilPurity.frobEigenFromSatake q n α) q w := by
  rw [eval_frobeniusEulerPoly_qNegS_eq_motivic_eulerDenom hq hM w,
    LocalEulerFactor.geomFrobLFactor_eq_localLFactor, LocalEulerFactor.localLFactor_def]
/-- **Cohomological Motivic-to-Automorphic Euler Factor Shift** (`w = s + (n - 1) / 2`): for
`0 < q` and any `M : Matrix (Fin n) (Fin n) ℂ` satisfying `IsSatakeCompatibleFrobenius √q α M`,
evaluating `frobeniusEulerPoly M` at `qNegS q (s + (n - 1) / 2)` recovers `eulerDenom α q s`, and
its inverse equals both `localLFactor α q s` and the shifted `geomFrobLFactor`. -/
theorem frobeniusEulerPoly_motivic_shift_eq_localLFactor {q : ℝ} (hq : 0 < q) {n : ℕ}
    {α : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsSatakeCompatibleFrobenius ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α M) (s : ℂ) :
    let w : ℂ := s + ((n - 1 : ℕ) : ℂ) / 2
    (FrobeniusCharpoly.frobeniusEulerPoly M).eval (LocalEulerFactor.qNegS q w) =
        LocalEulerFactor.eulerDenom α q s ∧
      ((FrobeniusCharpoly.frobeniusEulerPoly M).eval (LocalEulerFactor.qNegS q w))⁻¹ =
        LocalEulerFactor.localLFactor α q s ∧
      LocalEulerFactor.localLFactor α q s =
        LocalEulerFactor.geomFrobLFactor (WeilPurity.frobEigenFromSatake q n α) q w := by
  dsimp only
  have hβ : ∀ i : Fin n,
      WeilPurity.frobEigenFromSatake q n α i =
        ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i :=
    fun i ↦ WeilPurity.frobEigenFromSatake_apply q n α i
  have hden :
      (FrobeniusCharpoly.frobeniusEulerPoly M).eval
          (LocalEulerFactor.qNegS q (s + ((n - 1 : ℕ) : ℂ) / 2)) =
        LocalEulerFactor.eulerDenom α q s := by
    rw [eval_frobeniusEulerPoly_qNegS_eq_motivic_eulerDenom hq.le hM,
      LocalEulerFactor.eulerDenom_motivic_shift hq hβ s]
  refine ⟨hden, ?_, ?_⟩
  · rw [hden, LocalEulerFactor.localLFactor_def]
  · exact (LocalEulerFactor.geomFrobLFactor_shift_eq_localLFactor hq hβ s).symm
/-- **Generalized Ramanujan--Petersson & Lefschetz Bounds on Satake-Compatible Matrices**: for
`1 < q` and `WeilPurity.IsTemperedSatake α`, every degree-`k` spherical Hecke eigenvalue, Vieta
coefficient (`k ≤ n`), and `m`-th Frobenius power trace satisfies Deligne's archimedean bound. -/
theorem ramanujan_petersson_matrix_bounds {q : ℝ} (hq : 1 < q) {n : ℕ}
    {α : Fin n → ℂ} (hα : WeilPurity.IsTemperedSatake α)
    {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsSatakeCompatibleFrobenius ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α M) :
    (∀ k : ℕ,
      ‖UnramifiedHecke.heckeEigenval ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α k‖ ≤
        (Nat.choose n k : ℝ) * q ^ (((k * (n - k) : ℕ) : ℝ) / 2)) ∧
      (∀ k : ℕ, k ≤ n →
        ‖M.charpoly.coeff (n - k)‖ ≤
          (Nat.choose n k : ℝ) * q ^ (((k * (n - 1) : ℕ) : ℝ) / 2)) ∧
      (∀ m : ℕ,
        ‖(M ^ m).trace‖ ≤ (n : ℝ) * q ^ (((m * (n - 1) : ℕ) : ℝ) / 2)) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hPure : WeilPurity.IsWeilPure q (n - 1) (WeilPurity.frobEigenFromSatake q n α) :=
    (WeilPurity.isWeilPure_frobEigenFromSatake_iff hq α).mpr hα
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [heckeEigenval_ofReal_half_eq_normalizedHeckeEigenvalue hqpos.le α k]
    exact WeilPurity.norm_normalizedHeckeEigenvalue_le hqpos hα k
  · intro k hk
    rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly.mp hM,
      htSatakePoly_ofReal_half_eq_frobCharPoly hqpos.le α]
    exact WeilPurity.norm_coeff_frobCharPoly_le_of_isWeilPure hPure hk
  · intro m
    have hEig := isSatakeCompatibleFrobenius_iff.mp hM
    rw [hEig.trace_pow_eq m, twistedSatakeRoots_ofReal_half_eq_frobEigenFromSatake hqpos.le α]
    exact WeilPurity.norm_sum_pow_le_of_isWeilPure hPure m
/-- Classical Hasse--Weil matrix trace bound `‖M.trace‖ ≤ 2 * q ^ (1 / 2 : ℝ)` for any rank-`2`
Satake-compatible complex Frobenius matrix with tempered Satake parameters (`1 < q`). -/
theorem hasseWeil_matrix_trace_bound {q : ℝ} (hq : 1 < q) {α : Fin 2 → ℂ}
    (hα : WeilPurity.IsTemperedSatake α) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSatakeCompatibleFrobenius ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α M) :
    ‖M.trace‖ ≤ 2 * q ^ (1 / 2 : ℝ) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  rw [hM.trace_eq_heckeEigenval_one,
    heckeEigenval_ofReal_half_eq_normalizedHeckeEigenvalue hqpos.le α 1]
  exact WeilPurity.norm_normalizedHeckeEigenvalue_two_one_le hqpos hα
/-- **Simultaneous Archimedean Consequences of Tempered Satake--Frobenius Compatibility**: under
`1 < q` and `WeilPurity.IsTemperedSatake α`, a Satake-compatible Frobenius matrix `M` enjoys:
(i) Ramanujan--Petersson Hecke bounds, (ii) motivic Euler non-vanishing on `(n - 1) / 2 < w.re`,
(iii) automorphic `localLFactor` non-vanishing on `0 < s.re`, and (iv) Rankin--Selberg positivity
`0 < (rankinSelbergLFactor α q (σ : ℂ)).re` for all real `0 < σ`. -/
theorem tempered_satake_frobenius_master_consequences {q : ℝ} (hq : 1 < q) {n : ℕ}
    {α : Fin n → ℂ} (hα : WeilPurity.IsTemperedSatake α)
    {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsSatakeCompatibleFrobenius ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α M) :
    (∀ k : ℕ,
      ‖UnramifiedHecke.heckeEigenval ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α k‖ ≤
        (Nat.choose n k : ℝ) * q ^ (((k * (n - k) : ℕ) : ℝ) / 2)) ∧
      (∀ w : ℂ, ((n - 1 : ℕ) : ℝ) / 2 < w.re →
        (FrobeniusCharpoly.frobeniusEulerPoly M).eval (LocalEulerFactor.qNegS q w) ≠ 0) ∧
      (∀ s : ℂ, 0 < s.re → LocalEulerFactor.localLFactor α q s ≠ 0) ∧
      (∀ σ : ℝ, 0 < σ → 0 < (LocalEulerFactor.rankinSelbergLFactor α q (σ : ℂ)).re) := by
  have hUnit : LocalEulerFactor.IsUnitCircleTuple α :=
    (isTemperedSatake_iff_isUnitCircleTuple α).mp hα
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hβ : ∀ i : Fin n,
      WeilPurity.frobEigenFromSatake q n α i =
        ((q ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * α i :=
    fun i ↦ WeilPurity.frobEigenFromSatake_apply q n α i
  refine ⟨(ramanujan_petersson_matrix_bounds hq hα hM).1, ?_, ?_, ?_⟩
  · intro w hw
    rw [eval_frobeniusEulerPoly_qNegS_eq_motivic_eulerDenom hq0 hM w,
      LocalEulerFactor.eulerDenom_def]
    exact LocalEulerFactor.motivic_eulerDenom_ne_zero_of_re_gt hUnit hq hβ hw
  · intro s hs
    exact LocalEulerFactor.localLFactor_ne_zero_of_re_pos hUnit hq hs
  · intro σ hσ
    exact LocalEulerFactor.rankinSelbergLFactor_ofReal_re_pos hUnit hq hσ
/-- **Functional-Equation / Poincaré Polarization Symmetry**: if `M` is Satake-compatible with
tempered `α` (`1 < q`) and `M.charpoly` is conjugation-invariant (e.g. has real or rational
coefficients), then the multiset of polarized reciprocals `q^(n - 1) * β_i⁻¹` coincides with the
Frobenius eigenvalue multiset `β = twistedSatakeRoots √q α`, inducing a Weyl permutation `σ ∈ S_n`
with `β (σ i) = (q : ℂ) ^ (n - 1) * (β i)⁻¹`, alongside contragredient `localLFactor`
conjugation. -/
theorem polarization_and_contragredient_symmetry {q : ℝ} (hq : 1 < q) {n : ℕ}
    {α : Fin n → ℂ} (hα : WeilPurity.IsTemperedSatake α)
    {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsSatakeCompatibleFrobenius ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α M)
    (hconj : Polynomial.map (starRingEnd ℂ) M.charpoly = M.charpoly) :
    let qHalf : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)
    let β : Fin n → ℂ := SatakePolynomial.twistedSatakeRoots qHalf α
    (List.ofFn (fun i ↦ ((q ^ ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) * (β i)⁻¹) : Multiset ℂ) =
        (List.ofFn β : Multiset ℂ) ∧
      (∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, β (σ i) = (q : ℂ) ^ (n - 1) * (β i)⁻¹) ∧
      (∀ s : ℂ,
        LocalEulerFactor.localLFactor (fun i ↦ (α i)⁻¹) q (star s) =
          star (LocalEulerFactor.localLFactor α q s)) := by
  dsimp only
  set qHalf : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set β : Fin n → ℂ := SatakePolynomial.twistedSatakeRoots qHalf α
  have hPure : WeilPurity.IsWeilPure q (n - 1) β :=
    (satake_frobenius_purity_tempered_equiv hq α).2.1.mp hα
  have hcp : M.charpoly = WeilPurity.frobCharPoly β := by
    rw [isSatakeCompatibleFrobenius_iff.mp hM, WeilPurity.frobCharPoly_def]
  have hreal : Polynomial.map (starRingEnd ℂ) (WeilPurity.frobCharPoly β) =
      WeilPurity.frobCharPoly β := by
    rwa [← hcp]
  have hmult :
      (List.ofFn (fun i ↦ ((q ^ ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) * (β i)⁻¹) : Multiset ℂ) =
        (List.ofFn β : Multiset ℂ) :=
    WeilPurity.ofFn_rpow_mul_inv_eq_ofFn_of_map_conj_frobCharPoly hPure hreal
  have hpow_eq : ((q ^ ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) = (q : ℂ) ^ (n - 1) := by
    rw [Real.rpow_natCast q (n - 1), Complex.ofReal_pow q (n - 1)]
  refine ⟨hmult, ?_, fun s ↦ LocalEulerFactor.localLFactor_inv_star
    ((isTemperedSatake_iff_isUnitCircleTuple α).mp hα) q s⟩
  obtain ⟨σ, hσ⟩ := SatakePolynomial.multiset_ofFn_eq_iff_exists_perm.mp hmult.symm
  refine ⟨σ, fun i ↦ ?_⟩
  have hi := (congr_fun hσ i).symm
  rw [Function.comp_apply] at hi
  rw [hi, hpow_eq]

end PurityAndEulerShift

/-! ### 4. End-to-End Concrete Witnesses & Consolidated Sharpness Theorems -/

section ConcreteWitnesses

private lemma rpow_four_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma ofReal_rpow_four_half : (((4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 2 := by
  rw [rpow_four_half]
  norm_num
/-- Concrete non-diagonal $2 \times 2$ Frobenius companion matrix over `ℂ` attached to the
tempered non-real Pythagorean CM Satake pair `WeilPurity.pythagoreanSatake =
![(3 + 4i)/5, (3 - 4i)/5]` at $q = 4$, $q_{1/2} = 2$ (eigenvalues $(6 \pm 8i)/5$, trace $12/5$,
determinant $4$). -/
noncomputable def pythagoreanFrobMat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -4], ![1, 12 / 5]]
/-- Explicit definitional unfolding of `pythagoreanFrobMat2`. -/
theorem pythagoreanFrobMat2_def :
    pythagoreanFrobMat2 = Matrix.of ![![(0 : ℂ), -4], ![1, 12 / 5]] := rfl
/-- `@[simp]` entry evaluation of `pythagoreanFrobMat2`. -/
@[simp]
theorem pythagoreanFrobMat2_apply (i j : Fin 2) :
    pythagoreanFrobMat2 i j = ![![(0 : ℂ), -4], ![1, 12 / 5]] i j := rfl
/-- `pythagoreanFrobMat2` is genuinely non-diagonal (`pythagoreanFrobMat2 0 1 = -4 ≠ 0`) with
trace `12 / 5` and determinant `4`. -/
theorem pythagoreanFrobMat2_nonDiag_trace_det :
    pythagoreanFrobMat2 0 1 ≠ 0 ∧
      pythagoreanFrobMat2.trace = (12 / 5 : ℂ) ∧
      pythagoreanFrobMat2.det = (4 : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [pythagoreanFrobMat2_def]
  · simp [pythagoreanFrobMat2_def, Matrix.trace]
  · simp [pythagoreanFrobMat2_def, Matrix.det_fin_two]
/-- Exact characteristic polynomial equality `pythagoreanFrobMat2.charpoly =
SatakePolynomial.htSatakePoly 2 WeilPurity.pythagoreanSatake = X ^ 2 - C (12 / 5) * X + C 4`. -/
theorem charpoly_pythagoreanFrobMat2 :
    pythagoreanFrobMat2.charpoly = Polynomial.X ^ 2 - Polynomial.C (12 / 5 : ℂ) * Polynomial.X +
        Polynomial.C (4 : ℂ) ∧
      SatakePolynomial.htSatakePoly (2 : ℂ) WeilPurity.pythagoreanSatake =
        Polynomial.X ^ 2 - Polynomial.C (12 / 5 : ℂ) * Polynomial.X + Polynomial.C (4 : ℂ) := by
  obtain ⟨_, htr, hdet⟩ := pythagoreanFrobMat2_nonDiag_trace_det
  have hcp :
      pythagoreanFrobMat2.charpoly =
        Polynomial.X ^ 2 - Polynomial.C (12 / 5 : ℂ) * Polynomial.X + Polynomial.C (4 : ℂ) := by
    rw [Matrix.charpoly_fin_two, htr, hdet]
  refine ⟨hcp, ?_⟩
  rw [SatakePolynomial.htSatakePoly_fin_two, SatakePolynomial.normHeckeEig_fin_two_one,
    SatakePolynomial.normHeckeEig_fin_two_two, WeilPurity.pythagoreanSatake_zero,
    WeilPurity.pythagoreanSatake_one]
  have hsum : (2 : ℂ) * ((3 + 4 * Complex.I) / 5 + (3 - 4 * Complex.I) / 5) = 12 / 5 := by ring
  have hprod :
      (2 : ℂ) ^ 2 * ((3 + 4 * Complex.I) / 5 * ((3 - 4 * Complex.I) / 5)) = 4 := by
    have hI : (3 + 4 * Complex.I) * (3 - 4 * Complex.I) = 9 - 16 * Complex.I ^ 2 := by ring
    calc
      (2 : ℂ) ^ 2 * ((3 + 4 * Complex.I) / 5 * ((3 - 4 * Complex.I) / 5)) =
          4 * ((3 + 4 * Complex.I) * (3 - 4 * Complex.I)) / 25 := by ring
      _ = 4 * (9 - 16 * Complex.I ^ 2) / 25 := by rw [hI]
      _ = 4 := by
        rw [Complex.I_sq]
        norm_num
  rw [hsum, hprod]
/-- Unconditional complex producer: `pythagoreanFrobMat2` satisfies
`IsSatakeCompatibleFrobenius` at `q = 4`, `qHalf = ((4 ^ (1/2) : ℝ) : ℂ) = 2`. -/
theorem isSatakeCompatibleFrobenius_pythagoreanFrobMat2 :
    IsSatakeCompatibleFrobenius (((4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
      WeilPurity.pythagoreanSatake pythagoreanFrobMat2 := by
  rw [ofReal_rpow_four_half, isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly,
    charpoly_pythagoreanFrobMat2.1, charpoly_pythagoreanFrobMat2.2]
/-- **Joint Concrete Witness 1 (Tempered Non-Real CM Rank-2 Witness at $q = 4, q_{1/2} = 2$)**:
`pythagoreanFrobMat2` and `WeilPurity.pythagoreanSatake` simultaneously satisfy
`IsSatakeCompatibleFrobenius`, `CongruenceRelation.SatisfiesCongruence`, weight-`1` Deligne purity
`WeilPurity.IsWeilPure 4 1`, the Hasse--Weil trace bound `‖(12 / 5 : ℂ)‖ ≤ 4`, non-vanishing of
`LocalEulerFactor.localLFactor` at `s = 1`, and Rankin--Selberg positivity at `s = 1`. -/
theorem pythagorean_cm_rank2_joint_witness :
    let qHalf : ℂ := ((4 : ℝ) ^ (1 / 2 : ℝ) : ℝ)
    IsSatakeCompatibleFrobenius qHalf WeilPurity.pythagoreanSatake pythagoreanFrobMat2 ∧
      CongruenceRelation.SatisfiesCongruence qHalf
        WeilPurity.pythagoreanSatake pythagoreanFrobMat2 ∧
      WeilPurity.IsWeilPure 4 1
        (SatakePolynomial.twistedSatakeRoots qHalf WeilPurity.pythagoreanSatake) ∧
      ‖(12 / 5 : ℂ)‖ ≤ 4 ∧
      LocalEulerFactor.localLFactor WeilPurity.pythagoreanSatake 4 1 ≠ 0 ∧
      0 < (LocalEulerFactor.rankinSelbergLFactor WeilPurity.pythagoreanSatake 4 (1 : ℂ)).re := by
  dsimp only
  have h4gt : (1 : ℝ) < 4 := by norm_num
  have hTemp : WeilPurity.IsTemperedSatake WeilPurity.pythagoreanSatake :=
    WeilPurity.isTemperedSatake_pythagoreanSatake
  have hCompat := isSatakeCompatibleFrobenius_pythagoreanFrobMat2
  have hMaster := tempered_satake_frobenius_master_consequences h4gt hTemp hCompat
  have hPure :
      WeilPurity.IsWeilPure 4 1
        (SatakePolynomial.twistedSatakeRoots (((4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
          WeilPurity.pythagoreanSatake) :=
    (satake_frobenius_purity_tempered_equiv h4gt WeilPurity.pythagoreanSatake).2.1.mp hTemp
  have hHW : ‖(12 / 5 : ℂ)‖ ≤ 4 := by
    have htr_le := hasseWeil_matrix_trace_bound h4gt hTemp hCompat
    rw [pythagoreanFrobMat2_nonDiag_trace_det.2.1, rpow_four_half] at htr_le
    linarith
  refine ⟨hCompat, hCompat.satisfiesCongruence, hPure, hHW,
    hMaster.2.2.1 1 (by norm_num), hMaster.2.2.2 1 (by norm_num)⟩
/-- Unconditional rational rank-`2` producer lifting `CongruenceRelation.frobWitness2`. -/
theorem isSatakeCompatibleFrobenius_frobWitness2 :
    IsSatakeCompatibleFrobenius (2 : ℚ) ![(1 : ℚ), 2] CongruenceRelation.frobWitness2 :=
  isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly.mpr
    CongruenceRelation.frobWitness2_charpoly
/-- **Joint Concrete Witness 2a (Non-Diagonal Rank-3 Upper-Triangular Frobenius Witness)**:
lifting `CongruenceRelation.frobWitness3` with `SatakePolynomial.ratSatakeWitness3 = ![1, 2, 3]`
at `qHalf = 2` verifies simultaneous agreement of `IsSatakeCompatibleFrobenius`,
`UnramifiedHecke.heckeEigenval`, `SatakePolynomial.htSatakePoly`,
`FrobeniusCharpoly.MatchesFrobeniusTraces`, and `CongruenceRelation.congruenceOp = 0`. -/
theorem rank3_frobWitness3_joint_synthesis :
    let α : Fin 3 → ℚ := SatakePolynomial.ratSatakeWitness3
    let M : Matrix (Fin 3) (Fin 3) ℚ := CongruenceRelation.frobWitness3
    IsSatakeCompatibleFrobenius (2 : ℚ) α M ∧
      (UnramifiedHecke.heckeEigenval (2 : ℚ) α 1 = 24 ∧
        UnramifiedHecke.heckeEigenval (2 : ℚ) α 2 = 44 ∧
        UnramifiedHecke.heckeEigenval (2 : ℚ) α 3 = 6) ∧
      SatakePolynomial.htSatakePoly (2 : ℚ) α =
        Polynomial.X ^ 3 - Polynomial.C 24 * Polynomial.X ^ 2 +
          Polynomial.C 176 * Polynomial.X - Polynomial.C 384 ∧
      FrobeniusCharpoly.MatchesFrobeniusTraces M (SatakePolynomial.twistedSatakeRoots (2 : ℚ) α) ∧
      CongruenceRelation.congruenceOp 3 (2 : ℚ)
        (UnramifiedHecke.heckeEigenval (2 : ℚ) α) M = 0 := by
  dsimp only
  have hCompat :
      IsSatakeCompatibleFrobenius (2 : ℚ) SatakePolynomial.ratSatakeWitness3
        CongruenceRelation.frobWitness3 := by
    rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly,
      SatakePolynomial.ratSatakeWitness3_def]
    exact CongruenceRelation.frobWitness3_charpoly
  obtain ⟨he1, he2, he3, _, _, _⟩ := SatakePolynomial.coeff_htSatakePoly_ratSatakeWitness3
  refine ⟨hCompat, ⟨?_, ?_, ?_⟩, SatakePolynomial.htSatakePoly_ratSatakeWitness3,
    hCompat.matchesFrobeniusTraces.1, hCompat.congruenceOp_heckeEigenval_eq_zero⟩
  · rwa [heckeEigenval_eq_normHeckeEig]
  · rwa [heckeEigenval_eq_normHeckeEig]
  · rwa [heckeEigenval_eq_normHeckeEig]
/-- **Joint Concrete Witness 2b (Non-Diagonal, Non-Triangular Rank-3 Frobenius Witness)**:
lifting `FrobeniusCharpoly.qFrobeniusMat3` at `qHalf = 1` and
`FrobeniusCharpoly.qFrobeniusEigenvalues3 = ![1, 2, 5]` simultaneously realizes
`IsSatakeCompatibleFrobenius`, `MatchesFrobeniusTraces`, and `congruenceOp = 0`. -/
theorem rank3_qFrobeniusMat3_joint_synthesis :
    let α : Fin 3 → ℚ := FrobeniusCharpoly.qFrobeniusEigenvalues3
    let M : Matrix (Fin 3) (Fin 3) ℚ := FrobeniusCharpoly.qFrobeniusMat3
    IsSatakeCompatibleFrobenius (1 : ℚ) α M ∧
      FrobeniusCharpoly.MatchesFrobeniusTraces M (SatakePolynomial.twistedSatakeRoots (1 : ℚ) α) ∧
      CongruenceRelation.SatisfiesCongruence (1 : ℚ) α M ∧
      CongruenceRelation.congruenceOp 3 (1 : ℚ)
        (UnramifiedHecke.heckeEigenval (1 : ℚ) α) M = 0 := by
  dsimp only
  have hCompat :
      IsSatakeCompatibleFrobenius (1 : ℚ) FrobeniusCharpoly.qFrobeniusEigenvalues3
        FrobeniusCharpoly.qFrobeniusMat3 := by
    rw [isSatakeCompatibleFrobenius_iff, SatakePolynomial.twistedSatakeRoots_one_left]
    exact FrobeniusCharpoly.hasFrobeniusEigenvalues_qFrobeniusMat3
  exact ⟨hCompat, hCompat.matchesFrobeniusTraces.1, hCompat.satisfiesCongruence,
    hCompat.congruenceOp_heckeEigenval_eq_zero⟩

end ConcreteWitnesses

section ConsolidatedSharpnessSuite
/-- Exact equality of the two non-tempered trivial-representation $\mathrm{GL}_2$ Satake models
`WeilPurity.alphaTriv q` and `LocalEulerFactor.nonTemperedPair q`. -/
@[simp]
theorem alphaTriv_eq_nonTemperedPair (q : ℝ) :
    WeilPurity.alphaTriv q = LocalEulerFactor.nonTemperedPair q := by
  rw [WeilPurity.alphaTriv_def, LocalEulerFactor.nonTemperedPair_def]
/-- **Consolidated Sharpness 1 (Failure of Cuspidal Temperedness for `alphaTriv q` /
`nonTemperedPair q`)**: for every `1 < q`, `M = diag(frobEigenFromSatake q 2 (alphaTriv q))`
(`= diag(q, 1)`) satisfies `IsSatakeCompatibleFrobenius` and `SatisfiesCongruence`, YET fails
`WeilPurity.IsWeilPure q 1`, strictly violates the Hasse--Weil trace bound (`2 * q^(1/2) <
‖M.trace‖`), and vanishes in the motivic Euler polynomial at `w = 1` (`1 / 2 < w.re`, matching the
`s = 1 / 2` zero of `eulerDenom` in `0 < s.re`)! -/
theorem nonTempered_alphaTriv_sharpness_suite {q : ℝ} (hq : 1 < q) :
    let qHalf : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)
    let α : Fin 2 → ℂ := WeilPurity.alphaTriv q
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal (WeilPurity.frobEigenFromSatake q 2 α)
    IsSatakeCompatibleFrobenius qHalf α M ∧
      CongruenceRelation.SatisfiesCongruence qHalf α M ∧
      ¬ WeilPurity.IsWeilPure q 1 (WeilPurity.frobEigenFromSatake q 2 α) ∧
      2 * q ^ (1 / 2 : ℝ) < ‖M.trace‖ ∧
      (FrobeniusCharpoly.frobeniusEulerPoly M).eval (LocalEulerFactor.qNegS q (1 : ℂ)) = 0 ∧
      LocalEulerFactor.eulerDenom α q (1 / 2 : ℂ) = 0 := by
  dsimp only
  have hqpos : 0 < q := zero_lt_one.trans hq
  set qHalf : ℂ := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  set α : Fin 2 → ℂ := WeilPurity.alphaTriv q
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (WeilPurity.frobEigenFromSatake q 2 α)
  have hCompat : IsSatakeCompatibleFrobenius qHalf α M := by
    have hM_eq : M = Matrix.diagonal (SatakePolynomial.twistedSatakeRoots qHalf α) := by
      rw [twistedSatakeRoots_ofReal_half_eq_frobEigenFromSatake hqpos.le α]
    rw [hM_eq]
    exact isSatakeCompatibleFrobenius_diagonal qHalf α
  have hTraceViolation : 2 * q ^ (1 / 2 : ℝ) < ‖M.trace‖ := by
    have htr : M.trace = ∑ i : Fin 2, WeilPurity.frobEigenFromSatake q 2 α i := by
      simp [M, Matrix.trace]
    rw [htr]
    exact WeilPurity.two_mul_rpow_half_lt_norm_sum_frobEigen_alphaTriv hq
  have hDenomHalf : LocalEulerFactor.eulerDenom (WeilPurity.alphaTriv q) q (1 / 2 : ℂ) = 0 := by
    rw [alphaTriv_eq_nonTemperedPair q]
    exact LocalEulerFactor.eulerDenom_nonTemperedPair_half_eq_zero hq
  have hMotivicOne :
      (FrobeniusCharpoly.frobeniusEulerPoly M).eval (LocalEulerFactor.qNegS q (1 : ℂ)) = 0 := by
    have hw : (1 : ℂ) = (1 / 2 : ℂ) + ((2 - 1 : ℕ) : ℂ) / 2 := by norm_num
    rw [hw, (frobeniusEulerPoly_motivic_shift_eq_localLFactor hqpos hCompat (1 / 2 : ℂ)).1]
    exact hDenomHalf
  exact ⟨hCompat, hCompat.satisfiesCongruence,
    WeilPurity.not_isWeilPure_frobEigenFromSatake_alphaTriv hq, hTraceViolation,
    hMotivicOne, hDenomHalf⟩
/-- **Consolidated Sharpness 2a (Rank-3 Triangular Tate-Twist Exponent Sharpness)**: at `n = 3`,
`qHalf = 2`, `α = ![1, 1, 1]`, and `M = 4 • 1` over `ℚ`, `M` satisfies
`IsSatakeCompatibleFrobenius` and annihilates `congruenceOp` with `heckeEigenval`, whereas
`CongruenceRelation.naiveLinearCongruenceOp` evaluates to `48 • 1 ≠ 0`. -/
theorem rank3_tateTwist_exponent_sharpness :
    let α : Fin 3 → ℚ := ![(1 : ℚ), 1, 1]
    let M : Matrix (Fin 3) (Fin 3) ℚ := (4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
    IsSatakeCompatibleFrobenius (2 : ℚ) α M ∧
      CongruenceRelation.congruenceOp 3 (2 : ℚ) (UnramifiedHecke.heckeEigenval (2 : ℚ) α) M = 0 ∧
      CongruenceRelation.naiveLinearCongruenceOp 3 (2 : ℚ)
          (UnramifiedHecke.heckeEigenval (2 : ℚ) α) M =
        (48 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) ∧
      CongruenceRelation.naiveLinearCongruenceOp 3 (2 : ℚ)
          (UnramifiedHecke.heckeEigenval (2 : ℚ) α) M ≠ 0 := by
  dsimp only
  set α : Fin 3 → ℚ := ![(1 : ℚ), 1, 1]
  set M : Matrix (Fin 3) (Fin 3) ℚ := (4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
  have hM_diag : M = Matrix.diagonal (SatakePolynomial.twistedSatakeRoots (2 : ℚ) α) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · norm_num [M, α, SatakePolynomial.twistedSatakeRoots_apply]
      · norm_num [M, α, SatakePolynomial.twistedSatakeRoots_apply]
      · norm_num [M, α, SatakePolynomial.twistedSatakeRoots_apply]
    · simp [M, hij]
  have hCompat : IsSatakeCompatibleFrobenius (2 : ℚ) α M := by
    rw [hM_diag]
    exact isSatakeCompatibleFrobenius_diagonal (2 : ℚ) α
  have hfun : UnramifiedHecke.heckeEigenval (2 : ℚ) α =
      CongruenceRelation.satakeHeckeEig (2 : ℚ) α :=
    funext (heckeEigenval_eq_satakeHeckeEig (2 : ℚ) α)
  obtain ⟨_, _, hnaive, hne⟩ := CongruenceRelation.tateTwist_exponent_rankThree_sharpness
  rw [← hfun] at hnaive hne
  exact ⟨hCompat, hCompat.congruenceOp_heckeEigenval_eq_zero, hnaive, hne⟩
/-- **Consolidated Sharpness 2b (Multiplicity & Trace Sharpness in Route A)**: for `n = 2`,
`qHalf = 3`, `α = ![1, 2]`, and `M = 3 • 1` over `ℚ`, `SatisfiesCongruence` holds, yet
`(minpoly ℚ M).degree ≠ 2`, `M.trace ≠ heckeEigenval 3 α 1`, and `¬ IsSatakeCompatibleFrobenius`. -/
theorem routeA_multiplicity_without_trace_sharpness :
    let α : Fin 2 → ℚ := ![(1 : ℚ), 2]
    let M : Matrix (Fin 2) (Fin 2) ℚ := (3 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
    CongruenceRelation.SatisfiesCongruence (3 : ℚ) α M ∧
      (minpoly ℚ M).degree ≠ (2 : ℕ) ∧
      M.trace ≠ UnramifiedHecke.heckeEigenval (3 : ℚ) α 1 ∧
      ¬ IsSatakeCompatibleFrobenius (3 : ℚ) α M := by
  dsimp only
  obtain ⟨hsat, hmin, _, hne_cp⟩ := CongruenceRelation.multiplicity_without_trace_sharpness
  have hnotCompat :
      ¬ IsSatakeCompatibleFrobenius (3 : ℚ) ![(1 : ℚ), 2]
        ((3 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_congruenceSatakePoly]
    exact hne_cp
  have hdeg : (minpoly ℚ ((3 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ))).degree ≠ (2 : ℕ) := by
    rw [hmin, Polynomial.degree_X_sub_C]
    decide
  have htr_ne :
      ((3 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)).trace ≠
        UnramifiedHecke.heckeEigenval (3 : ℚ) ![(1 : ℚ), 2] 1 := by
    intro htr
    exact hnotCompat ((isSatakeCompatibleFrobenius_fin_two_iff_congruence_and_trace
      (3 : ℚ) ![(1 : ℚ), 2] ((3 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ))).mpr ⟨hsat, htr⟩)
  exact ⟨hsat, hdeg, htr_ne, hnotCompat⟩
/-- **Consolidated Sharpness 3a (Characteristic-`p` Failure of Route B Trace Determination)**:
over `ZMod p` for any prime `p`, `M₁ = 1 : Matrix (Fin p) (Fin p) (ZMod p)` satisfies
`IsSatakeCompatibleFrobenius 1 (fun _ ↦ 1) M₁` AND `MatchesFrobeniusTraces M₁
(twistedSatakeRoots 1 0)`, yet fails both `IsSatakeCompatibleFrobenius 1 0 M₁` and
`SatisfiesCongruence 1 0 M₁`. -/
theorem charP_trace_indeterminacy_sharpness (p : ℕ) [Fact (Nat.Prime p)] :
    let M₁ : Matrix (Fin p) (Fin p) (ZMod p) := 1
    IsSatakeCompatibleFrobenius (1 : ZMod p) (fun _ : Fin p ↦ (1 : ZMod p)) M₁ ∧
      FrobeniusCharpoly.MatchesFrobeniusTraces M₁
        (SatakePolynomial.twistedSatakeRoots (1 : ZMod p) (0 : Fin p → ZMod p)) ∧
      ¬ IsSatakeCompatibleFrobenius (1 : ZMod p) (0 : Fin p → ZMod p) M₁ ∧
      ¬ CongruenceRelation.SatisfiesCongruence (1 : ZMod p) (0 : Fin p → ZMod p) M₁ := by
  dsimp only
  set M₁ : Matrix (Fin p) (Fin p) (ZMod p) := 1
  obtain ⟨htr_zero, ⟨_, hcp0⟩, _, ⟨hne_cp, _⟩⟩ :=
    FrobeniusCharpoly.zmod_prime_sharpness_charZero p
  have hM1_diag :
      M₁ = Matrix.diagonal
        (SatakePolynomial.twistedSatakeRoots (1 : ZMod p) (fun _ : Fin p ↦ (1 : ZMod p))) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [M₁]
    · simp [M₁, hij]
  have hCompat1 : IsSatakeCompatibleFrobenius (1 : ZMod p) (fun _ : Fin p ↦ (1 : ZMod p)) M₁ := by
    rw [hM1_diag]
    exact isSatakeCompatibleFrobenius_diagonal (1 : ZMod p) _
  have hMatch0 :
      FrobeniusCharpoly.MatchesFrobeniusTraces M₁
        (SatakePolynomial.twistedSatakeRoots (1 : ZMod p) (0 : Fin p → ZMod p)) := by
    rw [SatakePolynomial.twistedSatakeRoots_one_left, FrobeniusCharpoly.matchesFrobeniusTraces_iff]
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [(htr_zero m hm.1).1]
    simp [zero_pow (Nat.pos_iff_ne_zero.mp hm.1)]
  have hSat0_eq :
      SatakePolynomial.htSatakePoly (1 : ZMod p) (0 : Fin p → ZMod p) = Polynomial.X ^ p := by
    rw [SatakePolynomial.htSatakePoly_def]
    simp
  have hNotCompat0 : ¬ IsSatakeCompatibleFrobenius (1 : ZMod p) (0 : Fin p → ZMod p) M₁ := by
    rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly, hSat0_eq, ← hcp0]
    exact hne_cp
  have hNotCong0 :
      ¬ CongruenceRelation.SatisfiesCongruence (1 : ZMod p) (0 : Fin p → ZMod p) M₁ := by
    rw [(satisfiesCongruence_iff_heckeEigenval_congruenceOp (1 : ZMod p) _ M₁).1, hSat0_eq,
      map_pow, Polynomial.aeval_X, one_pow]
    exact one_ne_zero
  exact ⟨hCompat1, hMatch0, hNotCompat0, hNotCong0⟩
/-- **Consolidated Sharpness 3b (Non-Domain Failure of Satake Orbit Uniqueness over `ZMod 8`)**:
for `M = Matrix.diagonal SatakePolynomial.zmod8Alpha`, `M` is simultaneously Satake-compatible with
`zmod8Alpha = ![1, 3]` and `zmod8Beta = ![5, 7]` at `qHalf = 1`, yet `¬ WeylEquivalent zmod8Alpha
zmod8Beta`. -/
theorem zmod8_nonDomain_orbit_sharpness :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 8) := Matrix.diagonal SatakePolynomial.zmod8Alpha
    IsSatakeCompatibleFrobenius (1 : ZMod 8) SatakePolynomial.zmod8Alpha M ∧
      IsSatakeCompatibleFrobenius (1 : ZMod 8) SatakePolynomial.zmod8Beta M ∧
      ¬ UnramifiedHecke.WeylEquivalent SatakePolynomial.zmod8Alpha SatakePolynomial.zmod8Beta := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) (ZMod 8) := Matrix.diagonal SatakePolynomial.zmod8Alpha
  have hAlpha : IsSatakeCompatibleFrobenius (1 : ZMod 8) SatakePolynomial.zmod8Alpha M := by
    have hM : M = Matrix.diagonal
        (SatakePolynomial.twistedSatakeRoots (1 : ZMod 8) SatakePolynomial.zmod8Alpha) := by
      rw [SatakePolynomial.twistedSatakeRoots_one_left]
    rw [hM]
    exact isSatakeCompatibleFrobenius_diagonal (1 : ZMod 8) SatakePolynomial.zmod8Alpha
  have hBeta : IsSatakeCompatibleFrobenius (1 : ZMod 8) SatakePolynomial.zmod8Beta M := by
    rw [isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly,
      ← SatakePolynomial.htSatakePoly_zmod8_eq]
    exact isSatakeCompatibleFrobenius_iff_charpoly_eq_htSatakePoly.mp hAlpha
  refine ⟨hAlpha, hBeta, ?_⟩
  rw [UnramifiedHecke.weylEquivalent_iff]
  exact SatakePolynomial.zmod8_not_exists_perm

end ConsolidatedSharpnessSuite

/-! ### 5. Harris--Taylor Local-Global Parabolic Level-Index & Igusa-Euler Synthesis -/

section HarrisTaylorLocalGlobalSynthesis

/-- **Mirabolic / Parabolic Drinfeld Level-Index & Spherical Hecke Degree Recursion**: for every
`1 ≤ q` and `n : ℕ`, the rank `RegularLocalFlatness.glFiniteOrder q (n + 1) = |GL_{n+1}(𝔽_q)|` of
the `(n + 1)`-step Drinfeld level-`1` deformation tower factors through the degree-`1` spherical
Hecke projective-space index `UnramifiedHecke.qBinom q (n + 1) 1 = #ℙ^n(𝔽_q)` and the rank-`n`
Levi factor `glFiniteOrder q n`. -/
theorem glFiniteOrder_succ_eq_qBinom_mul {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    RegularLocalFlatness.glFiniteOrder q (n + 1) =
      (q - 1) * q ^ n * UnramifiedHecke.qBinom q (n + 1) 1 *
        RegularLocalFlatness.glFiniteOrder q n := by
  rw [RegularLocalFlatness.glFiniteOrder_def, RegularLocalFlatness.glFiniteOrder_def,
    Finset.prod_range_succ']
  have h0 : q ^ (n + 1) - q ^ 0 = (q - 1) * UnramifiedHecke.qBinom q (n + 1) 1 := by
    rw [pow_zero, UnramifiedHecke.mul_qBinom_one_right hq (n + 1)]
  have htail :
      (∏ i ∈ Finset.range n, (q ^ (n + 1) - q ^ (i + 1))) =
        q ^ n * ∏ i ∈ Finset.range n, (q ^ n - q ^ i) := by
    have hfac :
        ∀ i ∈ Finset.range n, q ^ (n + 1) - q ^ (i + 1) = q * (q ^ n - q ^ i) := fun i _ ↦ by
      rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [h0, htail]
  ring

/-- Ring-level spherical Hecke eigenvalue realization of the Drinfeld level-`1` parabolic index:
over any commutative ring `R` with `u : Rˣ` satisfying `u ^ 2 = q` (`1 ≤ q`), casting
`glFiniteOrder q (n + 1)` factors through `heckeEigenval u (trivialSatakeParams (n + 1) u) 1`. -/
theorem cast_glFiniteOrder_succ_eq_heckeEigenval {R : Type*} [CommRing R] (u : Rˣ)
    {q : ℕ} (hq : 1 ≤ q) (hu : (u : R) ^ 2 = (q : R)) (n : ℕ) :
    (RegularLocalFlatness.glFiniteOrder q (n + 1) : R) =
      ((q - 1 : ℕ) : R) * (q : R) ^ n *
        UnramifiedHecke.heckeEigenval (u : R)
          (UnramifiedHecke.trivialSatakeParams (n + 1) u) 1 *
        (RegularLocalFlatness.glFiniteOrder q n : R) := by
  rw [glFiniteOrder_succ_eq_qBinom_mul hq n,
    UnramifiedHecke.heckeEigenval_trivialSatakeParams (n + 1) u q hu 1]
  push_cast
  ring

/-- The sum of the dimensions `NewtonOortStrata.igusaStratumDim h` over all `0 ≤ h < n`
Harris--Taylor Newton--Igusa strata equals the top-degree Tate-twist exponent `Nat.choose n 2`. -/
theorem sum_igusaStratumDim_eq_choose_two (n : ℕ) :
    (∑ h ∈ Finset.range n, NewtonOortStrata.igusaStratumDim h) = Nat.choose n 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, NewtonOortStrata.igusaStratumDim_eq,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- **Igusa Dimension Sum & Top Reciprocal Frobenius Euler Coefficient Law**: for any
`IsSatakeCompatibleFrobenius qHalf α M`, the degree-`n` coefficient of `frobeniusEulerPoly M`
carries `(qHalf ^ 2)` raised to `∑ h ∈ range n, igusaStratumDim h`. -/
theorem IsSatakeCompatibleFrobenius.frobeniusEulerPoly_top_coeff_igusaDim
    {n : ℕ} {R : Type*} [CommRing R] {qHalf : R} {α : Fin n → R}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsSatakeCompatibleFrobenius qHalf α M) :
    (FrobeniusCharpoly.frobeniusEulerPoly M).coeff n =
      (-1) ^ n *
        (qHalf ^ 2) ^ (∑ h ∈ Finset.range n, NewtonOortStrata.igusaStratumDim h) *
        UnramifiedHecke.heckeEigenval qHalf α n := by
  rw [sum_igusaStratumDim_eq_choose_two n]
  exact hM.frobeniusEulerPoly_coeff le_rfl

/-- **Rank-2 Supersingular Newton Slope & Analytic-to-Motivic Euler Shift Bridge**: in rank `2`
for `0 < q`, shifting `s` by the supersingular Harris--Taylor Newton slope
`NewtonOortStrata.htSlopeVec 2 0 0 = 1 / 2` inside `frobeniusEulerPoly M` recovers the automorphic
unramified Euler denominator `LocalEulerFactor.eulerDenom α q s`. -/
theorem frobeniusEulerPoly_shift_supersingular_slope_rank2 {q : ℝ} (hq : 0 < q)
    {α : Fin 2 → ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsSatakeCompatibleFrobenius ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) α M) (s : ℂ) :
    (FrobeniusCharpoly.frobeniusEulerPoly M).eval
        (LocalEulerFactor.qNegS q (s + (NewtonOortStrata.htSlopeVec 2 0 0 : ℂ))) =
      LocalEulerFactor.eulerDenom α q s := by
  have hslope : (NewtonOortStrata.htSlopeVec 2 0 0 : ℂ) = ((2 - 1 : ℕ) : ℂ) / 2 := by
    rw [NewtonOortStrata.htSlopeVec_def]
    norm_num
  rw [hslope]
  exact (frobeniusEulerPoly_motivic_shift_eq_localLFactor hq hM s).1

/-- **Joint Bad-Place ($p = 3$) & Good-Place ($q = 4$) Rank-2 Local-Global Witness**: combines the
bad-place $p = 3, n = 2$ parabolic level-index recursion and formal supersingular Drinfeld basis
with the good-place $q = 4, n = 2$ Pythagorean CM Igusa-exponent reciprocal Euler law and
supersingular-slope Euler shift at $s = 1$. -/
theorem local_global_rank2_parabolic_and_igusa_witness :
    RegularLocalFlatness.glFiniteOrder 3 2 =
      (3 - 1) * 3 ^ 1 * UnramifiedHecke.qBinom 3 2 1 *
        RegularLocalFlatness.glFiniteOrder 3 1 ∧
      DrinfeldLevel.IsFormalDrinfeldBasis (⊥ : Ideal (ZMod 3)) 3 2 1 (· + ·)
        (FormalModuleHeight.lubinTatePoly (0 : ZMod 3) 1 3 2)
        KatzMazurBasis.supersingularModThreeBasis ∧
      (FrobeniusCharpoly.frobeniusEulerPoly pythagoreanFrobMat2).coeff 2 =
        ((2 : ℂ) ^ 2) ^ (∑ h ∈ Finset.range 2, NewtonOortStrata.igusaStratumDim h) *
          UnramifiedHecke.heckeEigenval (2 : ℂ) WeilPurity.pythagoreanSatake 2 ∧
      (FrobeniusCharpoly.frobeniusEulerPoly pythagoreanFrobMat2).eval
          (LocalEulerFactor.qNegS 4 (1 + (NewtonOortStrata.htSlopeVec 2 0 0 : ℂ))) =
        LocalEulerFactor.eulerDenom WeilPurity.pythagoreanSatake 4 1 := by
  have hCompat2 : IsSatakeCompatibleFrobenius (2 : ℂ)
      WeilPurity.pythagoreanSatake pythagoreanFrobMat2 := by
    have h := isSatakeCompatibleFrobenius_pythagoreanFrobMat2
    rwa [ofReal_rpow_four_half] at h
  refine ⟨glFiniteOrder_succ_eq_qBinom_mul (by decide : 1 ≤ 3) 1,
    DrinfeldLevel.isFormalDrinfeldBasis_supersingularModThree, ?_,
    frobeniusEulerPoly_shift_supersingular_slope_rank2 (by norm_num : (0 : ℝ) < 4)
      isSatakeCompatibleFrobenius_pythagoreanFrobMat2 1⟩
  have htop := hCompat2.frobeniusEulerPoly_top_coeff_igusaDim
  simpa using htop

end HarrisTaylorLocalGlobalSynthesis

end ShimuraVarieties.SatakeFrobenius
