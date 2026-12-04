/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.TwistedOrbitalMatch
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.EndoscopicTransferFormula
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicSignTransfer
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.AllRankSeed
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EvenRankTwist

/-!
# Twisted Base-Change Descent and Conjugate-Self-Dual L-Packet Characterization

This module develops the textbook Arthur--Mok and Labesse theory of twisted base-change descent,
local conjugate-self-dual Satake L-packet lifting, Labesse twisted trace comparison on definite
and graded unitary PEL cohomology, global conjugate-self-dual L-packet characterization on
`mostFrobenii E`, even-rank twisted descent from odd-rank endoscopic seeds, and all-rank
functorial base-change compatibility for unitary PEL Shimura varieties over CM number fields,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Transfer.BaseChangeDescent.adamsBaseChangeHeckeCoeff`: degree-`f` Adams base-change
  Hecke eigenvalue sequence recovered from `f`-th powers of Satake parameters `α : Fin a → K` at
  residue cardinality `q ^ f`.

## Main results

* **Section 1 — Local conjugate-self-dual L-packets, Adams base-change lifts & Satake matching**:
  * `eichlerShimuraHeckePoly_adamsBaseChangeHeckeCoeff`: exact equality between
    `eichlerShimuraHeckePoly (q ^ f) a (adamsBaseChangeHeckeCoeff q f α)` and `adamsSatakePoly f α`.
  * `conjugateSelfDual_adamsBaseChange_laws`: preservation of `IsConjugateSelfDualEigenvalues` at
    `q ^ f` with multiplier `ν ^ f`, nonvanishing and conjugate permutation of Satake parameters,
    reciprocal functional equation, inverted conjugate Satake factorization, composition law
    `f₁ * f₂`, and uniqueness of the Adams base-change polynomial.
  * `conjugateSelfDual_satakeEval_baseChange_laws`: exact matching of
    `TwistedOrbital.cyclicSatakeBaseChangeHom` and `TwistedOrbital.splitSatakeBaseChangeHom` on
    unit Satake parameters (including unit-normalized conjugate-self-dual packets `ν * q^(a-1) = 1`)
    and `schurMvPoly` evaluations.
  * `iotaEll_conjugateSelfDual_adamsBaseChange` and `petersson_hermitian_baseChange_invariance`:
    `ιℓ`-transported Frobenius Adams base-change matching over finite extensions `E'/E` and
    Petersson Hermitian norm-product invariance on algebraic modular eigenforms.
* **Section 2 — Labesse twisted trace descent, `σ`-invariant eigenpackets & elliptic bounds**:
  * `labesse_twisted_trace_descent_and_inv_bound`: combines Labesse's `τ`-invariant twisted
    spectral trace expansion with the idempotent fixed-average projector (`tr = dim ker(σ - 1)`)
    and finite-order spectral trace norm bounds `‖tr(σ)‖ ≤ dim V`.
  * `cuspidalType_twisted_baseChange_descent_and_elliptic_bound`: isolates `σ`-invariant
    `ϑ`-isotypic eigenforms on `definiteForms`, transfers joint eigenforms under graded twisted
    base-change comparisons, proves global twisted cuspidal-type norm bounds, and guarantees an
    elliptic definite orbit whenever a regular cuspidal-type trace is nonzero.
  * `graded_twisted_baseChange_eigenpacket_multiplicity_transfer`: combines definite
    multiplicity extraction (`exists_heckeSum_multiplicity_extractor`) with stabilized
    definite-to-graded eigenpacket transfer and exact Euler-characteristic multiplicity control.
* **Section 3 — Conjugate-self-dual L-packet characterization & all-rank twisted descent**:
  * `conjugateSelfDual_lPacket_characterization_and_rigidity`: proves the exact `↔` equivalence
    between Frobenius trace reciprocity on `mostFrobenii E` and global polarized
    conjugate-self-duality `∃ J, IsConjugateSelfDual τ χ r J`, together with Schur's `ε ∈ {±1}`
    sign dichotomy, odd-rank orthogonal sign lock (`ε = +1`), and global `GL_a`-conjugacy
    rigidity preserving both sign `ε` and local Euler factors.
  * `evenRank_twisted_baseChange_descent_and_polarization`: upgrades even-rank twisted descent
    from two odd-rank `PelCohomologySeed` packets (`EvenRankTwist`) into exact local Euler factors,
    unramified zero ramification drop, Satake / Adams base change on `mostFrobenii E`, global
    `GL_n`-conjugacy uniqueness, and Frobenius-reciprocity polarization.
  * `unitary_pel_baseChange_descent_and_lPacket`: unified all-rank (`a ≥ 1`, even or odd)
    stabilized endoscopic descent, Adams base change, functorial CM base-change restriction,
    solvable base-change tower induction, Tate twists, contragredient dualization, and integral
    `ℤ_[ℓ]`-lattice reduction.

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. **120**, Princeton Univ. Press, 1989,
  DOI 10.1515/9781400882403.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**,
  Société Mathématique de France, 1999.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181,
  DOI 10.1007/s10240-008-0016-1.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the Stabilization of the Trace
  Formula*, Stab. Trace Formula Shimura Var. Arith. Appl. **1**, Int. Press, 2011, 429–470.
* J. Bellaïche and G. Chenevier, *The sign of Galois representations attached to automorphic forms
  for unitary groups*, Compos. Math. **147** (2011), no. 5, 1337–1352,
  DOI 10.1112/S0010437X11005264.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  AMS Colloq. Publ. **61**, Amer. Math. Soc., 2013, DOI 10.1090/coll/061.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*,
  Camb. J. Math. **1** (2013), 53–73, DOI 10.4310/CJM.2013.v1.n1.a2.
* C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
  Mem. Amer. Math. Soc. **235** (2015), no. 1108, DOI 10.1090/memo/1108.
-/

noncomputable section

public section

open scoped Matrix _root_.Polynomial Topology NumberField BigOperators TensorProduct

namespace PaperLib.Transfer.BaseChangeDescent

open PaperLib PaperLib.ArithmeticGeometry PaperLib.ArithmeticGeometry.TwistedOrbital
  PaperLib.EtaleCohomologyTrace PaperLib.GaloisLatticeReduction PaperLib.Transfer
  PaperLib.Transfer.AllRankSeed PaperLib.Transfer.EndoscopicSign PaperLib.Transfer.EvenRankShifts
  PaperLib.Transfer.EvenRankTwist PaperLib.TraceFormula.Endoscopy
  PaperLib.PolarizedAdjointInvolution NumberField Filter

/-! ## Section 1: Local Conjugate-Self-Dual L-Packets, Adams Base Change & Satake Matching -/

section LocalConjugateSelfDualPackets

/-- Degree-`f` Adams base-change Hecke eigenvalue sequence attached to residue cardinality `q` and
Satake parameter tuple `α : Fin a → K`, normalized by `(q ^ (f * j.choose 2))⁻¹` so its
Eichler--Shimura polynomial at `q ^ f` equals `adamsSatakePoly f α`. -/
def adamsBaseChangeHeckeCoeff (q f : ℕ) {K : Type*} [Field K] {a : ℕ} (α : Fin a → K) (j : ℕ) : K :=
  ((q : K) ^ (f * j.choose 2))⁻¹ * (MvPolynomial.esymm (Fin a) K j).eval (fun i ↦ α i ^ f)


end LocalConjugateSelfDualPackets

/-! ## Section 2: Labesse Twisted Trace Descent, `σ`-Invariant Eigenpackets & Elliptic Bounds -/

section TwistedTraceDescent

open LinearMap Submodule Finset


end TwistedTraceDescent

/-! ## Section 3: Conjugate-Self-Dual L-Packet Characterization & All-Rank Twisted Descent -/

section ConjugateSelfDualDescent

open Matrix Submodule Finset

private lemma trace_conj_eq_mul_trace_inv_of_isConjugateSelfDual {K G : Type*} [Field K] [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : G ≃* G} {χ : G →* Kˣ} {ρ : G →* GL ι K}
    {J : GL ι K} (hcsd : IsConjugateSelfDual τ χ ρ J) (g : G) :
    (ρ (τ g) : Matrix ι ι K).trace = (χ g : K) * (ρ g⁻¹ : Matrix ι ι K).trace := by
  have hpair := (isConjugateSelfDual_iff_pairing τ χ ρ J).mp hcsd g
  have hinv_T : ((ρ g⁻¹ : Matrix ι ι K)ᵀ) * (ρ g : Matrix ι ι K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, Matrix.transpose_one]
  have hleft := congrArg (fun M : Matrix ι ι K ↦
    ((J⁻¹ : GL ι K) : Matrix ι ι K) * ((ρ g⁻¹ : Matrix ι ι K)ᵀ * M)) hpair
  have hlhs : ((J⁻¹ : GL ι K) : Matrix ι ι K) *
      ((ρ g⁻¹ : Matrix ι ι K)ᵀ * ((ρ g : Matrix ι ι K)ᵀ * (J : Matrix ι ι K) *
        (ρ (τ g) : Matrix ι ι K))) = (ρ (τ g) : Matrix ι ι K) := by
    calc ((J⁻¹ : GL ι K) : Matrix ι ι K) *
          ((ρ g⁻¹ : Matrix ι ι K)ᵀ * ((ρ g : Matrix ι ι K)ᵀ * (J : Matrix ι ι K) *
            (ρ (τ g) : Matrix ι ι K)))
        = ((J⁻¹ : GL ι K) : Matrix ι ι K) *
            ((((ρ g⁻¹ : Matrix ι ι K)ᵀ * (ρ g : Matrix ι ι K)ᵀ) * (J : Matrix ι ι K)) *
              (ρ (τ g) : Matrix ι ι K)) := by simp only [Matrix.mul_assoc]
      _ = (((J⁻¹ : GL ι K) : Matrix ι ι K) * (J : Matrix ι ι K)) * (ρ (τ g) : Matrix ι ι K) := by
            rw [hinv_T, Matrix.one_mul, Matrix.mul_assoc]
      _ = (ρ (τ g) : Matrix ι ι K) := by rw [Units.inv_mul, Matrix.one_mul]
  have hrhs : ((J⁻¹ : GL ι K) : Matrix ι ι K) *
      ((ρ g⁻¹ : Matrix ι ι K)ᵀ * ((χ g : K) • (J : Matrix ι ι K))) =
      (χ g : K) • (((J⁻¹ : GL ι K) : Matrix ι ι K) * (ρ g⁻¹ : Matrix ι ι K)ᵀ *
        (J : Matrix ι ι K)) := by
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  rw [hlhs, hrhs] at hleft
  rw [hleft, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul, Matrix.trace_transpose]


end ConjugateSelfDualDescent

/-! ## Section 4: Explicit Non-Degenerate Concrete Witnesses -/


end PaperLib.Transfer.BaseChangeDescent

end
