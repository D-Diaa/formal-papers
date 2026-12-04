/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Picard-Definite $U(3)$ Endoscopic Deformation Congruence and Residual Splitting

This module develops the algebraic, sign-theoretic, and representation-theoretic foundations of
endoscopic congruence transfer between Picard $U(2, 1)$ and definite $U(3)$ via Landherr–Kottwitz
archimedean signs, Rogawski packet multiplicities, Cayley–Hamilton cubic trace triples, and
$(2, 1)$-partitioned generalized matrix algebras under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.UnitaryArchSig`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.landherrDetSign`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.relKottwitzSign`:
  archimedean Hermitian signatures, Landherr determinant signs, and relative Kottwitz signs.
* `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.rogawskiMultiplicity`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.QuadraticTracePair`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.CubicTraceTriple`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.endoscopicCubicSplit`:
  Rogawski endoscopic packet multiplicity, quadratic and Newton cubic pseudorepresentations, and
  endoscopic `(2, 1)` direct-sum trace triples.
* `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.u3SubalgebraGMA`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.endoReducibilityIdeal`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.EndoCongruenceGMA`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.IsIrreducibleThreeDim`:
  `(2, 1)`-partitioned $U(3)$ GMAs, endoscopic reducibility ideals, constructive congruence GMAs
  $\mathcal{E}_R(\pi_0)$, and strict three-dimensional irreducibility.

## Main results

* `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.relKottwitzSign_odd_eq_one`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.rogawskiMultiplicity_flip_pair`:
  odd-rank Kottwitz sign triviality and paired Jacquet–Langlands–Rogawski sign invariance.
* `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.ext_of_isNewtonCubicTriple`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.isEndoscopicSplitMod_gmaCubic`:
  characteristic-zero Newton cubic trace rigidity and residual endoscopic splitting modulo
  any ideal containing $\pi_0$.
* `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.isIrreducible_of_span_eq_top`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.span_u3SubalgebraGMA_eq_top_iff`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.minimalPrime_not_le_of_ne_bot`,
  `PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3.bellaiche_chenevier_u3_congruence`:
  Burnside 3D irreducibility, GMA matrix-spanning dichotomy, reduced eigenvariety minimal-prime
  avoidance, and the Bellaïche–Chenevier $U(3)$ endoscopic congruence theorem.

## References

* Joël Bellaïche and Gaëtan Chenevier, *Formes non tempérées pour $U(3)$ et conjectures de
  Bloch–Kato*, Ann. Sci. École Norm. Sup. (4) **37** (2004), 611–662, Theorem 2.
* Joël Bellaïche and Gaëtan Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324**, Société Mathématique de France, Paris, 2009, Ch. 1 and §§6.4–6.9.
* Robert E. Kottwitz, *Sign changes in harmonic analysis on reductive groups*, Trans. Amer. Math.
  Soc. **278** (1983), 73–85; *Stable trace formula: cuspidal tempered terms*, Duke Math. J. **51**
  (1984), 611–650.
* Jonathan D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*,
  Annals of Mathematics Studies **123**, Princeton University Press, Princeton, NJ, 1990.
-/

public section

namespace PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3

open Matrix Polynomial

private theorem forall_fin3 {p : Fin 3 → Prop} : (∀ i : Fin 3, p i) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_two.mpr ⟨h1, h2⟩⟩⟩
private theorem ext_mat2 {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h : ((M 0 0, M 0 1), (M 1 0, M 1 1)) = ((N 0 0, N 0 1), (N 1 0, N 1 1))) : M = N := by
  simp only [Prod.mk.injEq] at h
  rw [← Matrix.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  exact h
private theorem ext_mat3 {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (h : ((M 0 0, M 0 1, M 0 2), (M 1 0, M 1 1, M 1 2), (M 2 0, M 2 1, M 2 2)) =
      ((N 0 0, N 0 1, N 0 2), (N 1 0, N 1 1, N 1 2), (N 2 0, N 2 1, N 2 2))) : M = N := by
  simp only [Prod.mk.injEq] at h
  rw [← Matrix.ext_iff, forall_fin3, forall_fin3, forall_fin3, forall_fin3]
  exact h
/-! ### Subsection 1: Archimedean Unitary Signatures and Landherr–Kottwitz Parity -/

/-- Archimedean unitary signature `(posDim, negDim)` of a Hermitian space over `ℂ / ℝ`. -/
structure UnitaryArchSig where
  /-- Positive-definite Hermitian eigenspace dimension `p`. -/
  posDim : ℕ
  /-- Negative-definite Hermitian eigenspace dimension `q`. -/
  negDim : ℕ
/-- Extensionality for `UnitaryArchSig`. -/
@[scoped ext] theorem UnitaryArchSig.ext :
    ∀ {S₁ S₂ : UnitaryArchSig}, S₁.posDim = S₂.posDim → S₁.negDim = S₂.negDim → S₁ = S₂
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Total unitary rank `p + q` of an archimedean signature `S = (p, q)`. -/
@[expose] def sigRank (S : UnitaryArchSig) : ℕ := S.posDim + S.negDim
/-- Definitional unfolding of `sigRank`. -/
theorem sigRank_apply (S : UnitaryArchSig) : sigRank S = S.posDim + S.negDim := rfl
/-- Complex dimension `p * q` of the Hermitian symmetric space `U(p, q) / (U(p) × U(q))`. -/
@[expose] def symComplexDim (S : UnitaryArchSig) : ℕ := S.posDim * S.negDim
/-- Definitional unfolding of `symComplexDim`. -/
theorem symComplexDim_apply (S : UnitaryArchSig) :
    symComplexDim S = S.posDim * S.negDim := rfl
/-- Predicate asserting that an archimedean signature `S = (p, q)` has total rank `n`. -/
@[expose] def IsFixedRankSig (n : ℕ) (S : UnitaryArchSig) : Prop := sigRank S = n
/-- Landherr determinant sign `(-1) ^ q ∈ ℤˣ` of a Hermitian form of signature `(p, q)`. -/
@[expose] def landherrDetSign (S : UnitaryArchSig) : ℤˣ := (-1 : ℤˣ) ^ S.negDim
/-- Definitional unfolding of `landherrDetSign`. -/
theorem landherrDetSign_apply (S : UnitaryArchSig) :
    landherrDetSign S = (-1 : ℤˣ) ^ S.negDim := rfl
/-- Relative Kottwitz sign `(-1) ^ (q_ℂ(S*) - q_ℂ(S)) ∈ ℤˣ` between `S*` and `S`. -/
@[expose] def relKottwitzSign (Sstar S : UnitaryArchSig) : ℤˣ :=
  (-1 : ℤˣ) ^ ((symComplexDim Sstar : ℤ) - (symComplexDim S : ℤ))
/-- Odd-rank quasi-split unitary signature `(m + 1, m)` of rank `2m + 1`. -/
@[expose] def oddQuasiSplitSig (m : ℕ) : UnitaryArchSig := ⟨m + 1, m⟩
/-- Even-rank quasi-split unitary signature `(m, m)` of rank `2m`. -/
@[expose] def evenQuasiSplitSig (m : ℕ) : UnitaryArchSig := ⟨m, m⟩
/-- Totally definite unitary signature `(n, 0)` of rank `n`. -/
@[expose] def definiteSig (n : ℕ) : UnitaryArchSig := ⟨n, 0⟩
/-- Canonical diagonal Hermitian matrix `diag(1, ..., 1, -1, ..., -1)` of signature `S`. -/
@[expose] def hermitianDiagForm (R : Type*) [CommRing R] (S : UnitaryArchSig) :
    Matrix (Fin (sigRank S)) (Fin (sigRank S)) R :=
  Matrix.diagonal fun i ↦ if (i : ℕ) < S.posDim then 1 else -1
/-- Predicate asserting that `g ∈ M_n(R)` preserves the Hermitian matrix `Φ`: `gᴴ * Φ * g = Φ`. -/
@[expose] def IsUnitaryRespecting {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (Φ g : Matrix (Fin n) (Fin n) R) : Prop := g.conjTranspose * Φ * g = Φ
/-- The odd-rank quasi-split signature `oddQuasiSplitSig m` has fixed rank `2 * m + 1`. -/
theorem isFixedRankSig_oddQuasiSplit (m : ℕ) : IsFixedRankSig (2 * m + 1) (oddQuasiSplitSig m) := by
  simp only [IsFixedRankSig, sigRank_apply, oddQuasiSplitSig]
  omega
/-- The totally definite signature `definiteSig n` has fixed rank `n`. -/
theorem isFixedRankSig_definiteSig (n : ℕ) : IsFixedRankSig n (definiteSig n) := by
  simp [IsFixedRankSig, sigRank, definiteSig]
/-- The canonical diagonal Hermitian matrix `hermitianDiagForm R S` is an involution. -/
theorem hermitianDiagForm_sq (R : Type*) [CommRing R] (S : UnitaryArchSig) :
    hermitianDiagForm R S ^ 2 = 1 := by
  rw [sq, hermitianDiagForm, Matrix.diagonal_mul_diagonal]
  refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
  exact if h : (i : ℕ) < S.posDim then by simp [h] else by simp [h]
/-- The canonical diagonal Hermitian matrix `hermitianDiagForm R S` is symmetric. -/
theorem hermitianDiagForm_transpose (R : Type*) [CommRing R] (S : UnitaryArchSig) :
    (hermitianDiagForm R S).transpose = hermitianDiagForm R S := Matrix.diagonal_transpose _
/-- Over `ℤ`, the trace of `hermitianDiagForm ℤ S` equals `p - q`. -/
theorem trace_hermitianDiagForm (S : UnitaryArchSig) :
    (hermitianDiagForm ℤ S).trace = (S.posDim : ℤ) - (S.negDim : ℤ) := by
  rw [hermitianDiagForm, Matrix.trace_diagonal,
    Fin.sum_univ_eq_sum_range (fun x ↦ if x < S.posDim then (1 : ℤ) else -1) (sigRank S),
    sigRank_apply, Finset.sum_range_add]
  have hp : (∑ x ∈ Finset.range S.posDim, if x < S.posDim then (1 : ℤ) else -1) =
      ∑ _x ∈ Finset.range S.posDim, (1 : ℤ) :=
    Finset.sum_congr rfl fun x hx ↦ by simp [Finset.mem_range.mp hx]
  have hn : (∑ x ∈ Finset.range S.negDim, if S.posDim + x < S.posDim then (1 : ℤ) else -1) =
      ∑ _x ∈ Finset.range S.negDim, (-1 : ℤ) :=
    Finset.sum_congr rfl fun x _ ↦ by simp [show ¬ S.posDim + x < S.posDim by omega]
  rw [hp, hn, Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul]
  ring
/-- Over `ℤ`, the determinant of `hermitianDiagForm ℤ S` equals Landherr's sign `(-1) ^ q`. -/
theorem det_hermitianDiagForm (S : UnitaryArchSig) :
    (hermitianDiagForm ℤ S).det = (landherrDetSign S : ℤ) := by
  rw [hermitianDiagForm, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun x ↦ if x < S.posDim then (1 : ℤ) else -1) (sigRank S),
    sigRank_apply, Finset.prod_range_add]
  have hp : (∏ x ∈ Finset.range S.posDim, if x < S.posDim then (1 : ℤ) else -1) =
      ∏ _x ∈ Finset.range S.posDim, (1 : ℤ) :=
    Finset.prod_congr rfl fun x hx ↦ by simp [Finset.mem_range.mp hx]
  have hn : (∏ x ∈ Finset.range S.negDim, if S.posDim + x < S.posDim then (1 : ℤ) else -1) =
      ∏ _x ∈ Finset.range S.negDim, (-1 : ℤ) :=
    Finset.prod_congr rfl fun x _ ↦ by simp [show ¬ S.posDim + x < S.posDim by omega]
  rw [hp, hn, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_range,
    landherrDetSign_apply, Units.val_pow_eq_pow_val]
  rfl
/-- The identity matrix respects every Hermitian matrix `Φ`. -/
theorem isUnitaryRespecting_one {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) R) : IsUnitaryRespecting Φ 1 := by simp [IsUnitaryRespecting]
/-- Matrices respecting a Hermitian matrix `Φ` are closed under matrix multiplication. -/
theorem isUnitaryRespecting_mul {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {Φ g h : Matrix (Fin n) (Fin n) R} (hg : IsUnitaryRespecting Φ g)
    (hh : IsUnitaryRespecting Φ h) : IsUnitaryRespecting Φ (g * h) := by
  rw [IsUnitaryRespecting, Matrix.conjTranspose_mul]
  calc h.conjTranspose * g.conjTranspose * Φ * (g * h)
      = h.conjTranspose * (g.conjTranspose * Φ * g) * h := by simp only [Matrix.mul_assoc]
    _ = Φ := by rw [hg, hh]
/-- Negating the Hermitian matrix `-Φ` leaves the unitary stabilizer condition unchanged. -/
theorem isUnitaryRespecting_neg_iff {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    (Φ g : Matrix (Fin n) (Fin n) R) : IsUnitaryRespecting (-Φ) g ↔ IsUnitaryRespecting Φ g := by
  simp only [IsUnitaryRespecting, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
/-- In odd dimension `n`, negating `Φ ∈ M_n(R)` negates its determinant: `det(-Φ) = -det(Φ)`. -/
theorem det_neg_odd_rank {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    (Φ : Matrix (Fin n) (Fin n) R) : (-Φ).det = -Φ.det := by
  rw [show -Φ = (-1 : R) • Φ by simp, Matrix.det_smul, Fintype.card_fin, hn.neg_one_pow,
    neg_one_mul]
/-- Whenever `sigRank S = p + q` is odd, `symComplexDim S = p * q` is even. -/
theorem even_symComplexDim_of_odd {S : UnitaryArchSig} (hodd : Odd (sigRank S)) :
    Even (symComplexDim S) := by
  rw [symComplexDim_apply]
  rcases hodd with ⟨k, hk⟩
  rw [sigRank_apply] at hk
  rcases Nat.even_or_odd S.posDim with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ⟨a * S.negDim, by rw [ha, add_mul]⟩
  · rw [Nat.even_iff, Nat.mul_mod, show S.negDim % 2 = 0 by omega, mul_zero]
    rfl
private theorem zpow_neg_one_even {z : ℤ} (hz : Even z) : (-1 : ℤˣ) ^ z = 1 := by
  rcases hz with ⟨k, rfl⟩
  rw [show k + k = 2 * k by ring, zpow_mul]
  simp
/-- In odd rank `2m + 1`, `relKottwitzSign (oddQuasiSplitSig m) S = 1` for all rank-`(2m+1)` `S`. -/
theorem relKottwitzSign_odd_eq_one (m : ℕ) {S : UnitaryArchSig}
    (hS : IsFixedRankSig (2 * m + 1) S) : relKottwitzSign (oddQuasiSplitSig m) S = 1 := by
  rcases even_symComplexDim_of_odd ⟨m, isFixedRankSig_oddQuasiSplit m⟩ with ⟨a, ha⟩
  rcases even_symComplexDim_of_odd ⟨m, hS⟩ with ⟨b, hb⟩
  refine zpow_neg_one_even ⟨(a : ℤ) - (b : ℤ), ?_⟩
  rw [ha, hb]
  push_cast
  ring
/-- In even rank `2m`, `relKottwitzSign (evenQuasiSplitSig m) S = (-1) ^ (m - q)`. -/
theorem relKottwitzSign_even_eq_pow (m : ℕ) {S : UnitaryArchSig}
    (hS : IsFixedRankSig (2 * m) S) :
    relKottwitzSign (evenQuasiSplitSig m) S = (-1 : ℤˣ) ^ ((m : ℤ) - (S.negDim : ℤ)) := by
  have hp : (S.posDim : ℤ) = 2 * (m : ℤ) - (S.negDim : ℤ) := by
    have hnat : S.posDim + S.negDim = 2 * m := hS
    omega
  let d : ℤ := (m : ℤ) - (S.negDim : ℤ)
  have hexp : (symComplexDim (evenQuasiSplitSig m) : ℤ) - (symComplexDim S : ℤ) =
      d + d * (d - 1) := by
    simp only [symComplexDim_apply, evenQuasiSplitSig, d]
    push_cast
    rw [hp]
    ring
  have heven : Even (d * (d - 1)) := by
    rcases Int.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (k + k - 1), ?_⟩
      rw [hk]
      ring
    · refine ⟨(2 * k + 1) * k, ?_⟩
      rw [hk]
      ring
  rw [relKottwitzSign, hexp, zpow_add, zpow_neg_one_even heven, mul_one]
/-! ### Subsection 2: Rogawski Endoscopic Sign Multiplicity and Cubic Pseudorepresentations -/

/-- Single-place local packet sign flip negating `ε i` and leaving all `k ≠ i` fixed. -/
@[expose] def flipPlaceSign {r : ℕ} (i : Fin r) (ε : Fin r → ℤˣ) : Fin r → ℤˣ :=
  Function.update ε i (-ε i)
/-- Rogawski's endoscopic discrete multiplicity `m(εGlob, ε) ∈ {0, 1}`. -/
@[expose] def rogawskiMultiplicity {r : ℕ} (εGlob : ℤˣ) (ε : Fin r → ℤˣ) : ℕ :=
  if (∏ k : Fin r, ε k) = εGlob then 1 else 0
/-- Rogawski's endoscopic packet multiplicity is bounded above by `1`. -/
theorem rogawskiMultiplicity_le_one {r : ℕ} (εGlob : ℤˣ) (ε : Fin r → ℤˣ) :
    rogawskiMultiplicity εGlob ε ≤ 1 :=
  if h : (∏ k, ε k) = εGlob then by simp [rogawskiMultiplicity, h]
  else by simp [rogawskiMultiplicity, h]
/-- `rogawskiMultiplicity εGlob ε = 1` if and only if `(∏ k, ε k) = εGlob`. -/
theorem rogawskiMultiplicity_eq_one_iff {r : ℕ} (εGlob : ℤˣ) (ε : Fin r → ℤˣ) :
    rogawskiMultiplicity εGlob ε = 1 ↔ (∏ k : Fin r, ε k) = εGlob := by
  simp [rogawskiMultiplicity]
/-- Flipping the local packet sign at a single place `i` negates the global sign product. -/
theorem prod_flipPlaceSign {r : ℕ} (i : Fin r) (ε : Fin r → ℤˣ) :
    (∏ k : Fin r, flipPlaceSign i ε k) = -(∏ k : Fin r, ε k) := by
  have htail : (∏ k ∈ Finset.univ.erase i, flipPlaceSign i ε k) =
      ∏ k ∈ Finset.univ.erase i, ε k :=
    Finset.prod_congr rfl fun k hk ↦ by simp [flipPlaceSign, Finset.ne_of_mem_erase hk]
  rw [← Finset.mul_prod_erase Finset.univ (flipPlaceSign i ε) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ ε (Finset.mem_univ i),
    show flipPlaceSign i ε i = -ε i by simp [flipPlaceSign], htail, neg_mul]
/-- Paired Jacquet–Langlands–Rogawski two-step local sign switch preserves multiplicity. -/
theorem rogawskiMultiplicity_flip_pair {r : ℕ} (εGlob : ℤˣ) (ε : Fin r → ℤˣ) (i j : Fin r) :
    rogawskiMultiplicity εGlob (flipPlaceSign j (flipPlaceSign i ε)) =
      rogawskiMultiplicity εGlob ε := by
  unfold rogawskiMultiplicity
  rw [prod_flipPlaceSign, prod_flipPlaceSign, neg_neg]
/-- Algebraic pair `(trace, detHom)` of quadratic invariants on a monoid `G` over `R`. -/
structure QuadraticTracePair (G R : Type*) [Monoid G] [CommRing R] where
  /-- First symmetric invariant (trace) `T : G → R`. -/
  trace : G → R
  /-- Multiplicative determinant homomorphism `D : G →* R`. -/
  detHom : G →* R
/-- Extensionality for `QuadraticTracePair`. -/
@[scoped ext] theorem QuadraticTracePair.ext {G R : Type*} [Monoid G] [CommRing R] :
    ∀ {P₁ P₂ : QuadraticTracePair G R}, P₁.trace = P₂.trace → P₁.detHom = P₂.detHom → P₁ = P₂
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Two-dimensional Cayley–Hamilton pseudorepresentation predicate on `QuadraticTracePair G R`. -/
@[expose] def IsQuadraticPseudorep {G R : Type*} [Monoid G] [CommRing R]
    (P : QuadraticTracePair G R) : Prop :=
  P.trace 1 = 2 ∧ (∀ g h : G, P.trace (g * h) = P.trace (h * g)) ∧
    (∀ g : G, 2 * P.detHom g = P.trace g ^ 2 - P.trace (g ^ 2)) ∧
    ∀ g h : G, P.trace (g ^ 2 * h) = P.trace g * P.trace (g * h) - P.detHom g * P.trace h
/-- Quadratic characteristic polynomial `X^2 - T(g) X + D(g) ∈ R[X]`. -/
@[expose] noncomputable def quadCharpoly {G R : Type*} [Monoid G] [CommRing R]
    (P : QuadraticTracePair G R) (g : G) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C (P.trace g) * Polynomial.X + Polynomial.C (P.detHom g)
/-- Scalar pushforward of a `QuadraticTracePair` along a ring homomorphism `φ : R →+* S`. -/
@[expose] def mapQuadraticPair {G R S : Type*} [Monoid G] [CommRing R] [CommRing S] (φ : R →+* S)
    (P : QuadraticTracePair G R) : QuadraticTracePair G S :=
  ⟨fun g ↦ φ (P.trace g), φ.toMonoidHom.comp P.detHom⟩
/-- Canonical `QuadraticTracePair` attached to a `2 × 2` matrix representation `ρ`. -/
@[expose] def quadOfMatrixHom {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix (Fin 2) (Fin 2) R) :
    QuadraticTracePair G R := ⟨fun g ↦ (ρ g).trace, Matrix.detMonoidHom.comp ρ⟩
/-- Canonical `QuadraticTracePair` attached to a `GL_2(R)` group representation `ρ`. -/
@[expose] def quadOfGL2 {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) :
    QuadraticTracePair G R := quadOfMatrixHom ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ)
/-- Every `2 × 2` matrix representation induces a quadratic pseudorepresentation. -/
theorem isQuadraticPseudorep_ofMatrixHom {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix (Fin 2) (Fin 2) R) : IsQuadraticPseudorep (quadOfMatrixHom ρ) := by
  refine ⟨?_, fun g h ↦ ?_, fun g ↦ ?_, fun g h ↦ ?_⟩
  · simp only [quadOfMatrixHom, map_one, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      Matrix.one_apply_eq]
    ring
  · change (ρ (g * h)).trace = (ρ (h * g)).trace
    rw [map_mul, map_mul, Matrix.trace_mul_comm]
  · change 2 * (ρ g).det = (ρ g).trace ^ 2 - (ρ (g ^ 2)).trace
    rw [sq g, map_mul, Matrix.det_fin_two]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    ring
  · change (ρ (g ^ 2 * h)).trace = (ρ g).trace * (ρ (g * h)).trace - (ρ g).det * (ρ h).trace
    rw [sq g, map_mul, map_mul, map_mul, Matrix.det_fin_two]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
    ring
/-- Every `GL_2(R)` representation induces a quadratic pseudorepresentation. -/
theorem isQuadraticPseudorep_ofGL2 {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) R) : IsQuadraticPseudorep (quadOfGL2 ρ) :=
  isQuadraticPseudorep_ofMatrixHom ((Units.coeHom (Matrix (Fin 2) (Fin 2) R)).comp ρ)
/-- `quadCharpoly (quadOfMatrixHom ρ) g` coincides with `(ρ g).charpoly`. -/
theorem quadCharpoly_ofMatrixHom {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix (Fin 2) (Fin 2) R) (g : G) :
    quadCharpoly (quadOfMatrixHom ρ) g = (ρ g).charpoly := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ nomatch h : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ nomatch h : (1 : Fin 2) ≠ 0)]
  change Polynomial.X ^ 2 - Polynomial.C (ρ g).trace * Polynomial.X + Polynomial.C (ρ g).det = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, map_add, map_sub, map_mul]
  ring
/-- Scalar extension of `quadOfMatrixHom` commutes with entrywise matrix pushforward. -/
theorem mapQuadraticPair_ofMatrixHom {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    (φ : R →+* S) (ρ : G →* Matrix (Fin 2) (Fin 2) R) :
    mapQuadraticPair φ (quadOfMatrixHom ρ) = quadOfMatrixHom (φ.mapMatrix.toMonoidHom.comp ρ) :=
  QuadraticTracePair.ext
    (funext fun _ ↦ by simp [mapQuadraticPair, quadOfMatrixHom, Matrix.trace, Fin.sum_univ_two])
    (MonoidHom.ext fun g ↦ by
      change φ ((ρ g).det) = (φ.mapMatrix (ρ g)).det
      simp [Matrix.det_fin_two])
/-- Algebraic triple `(trace1, trace2, detHom)` of cubic invariants on a monoid `G` over `R`. -/
structure CubicTraceTriple (G R : Type*) [Monoid G] [CommRing R] where
  /-- First symmetric invariant (trace) `T₁ : G → R`. -/
  trace1 : G → R
  /-- Second symmetric invariant (exterior-square trace) `T₂ : G → R`. -/
  trace2 : G → R
  /-- Multiplicative determinant homomorphism `D : G →* R`. -/
  detHom : G →* R
/-- Extensionality for `CubicTraceTriple`. -/
@[scoped ext] theorem CubicTraceTriple.ext {G R : Type*} [Monoid G] [CommRing R] :
    ∀ {Q₁ Q₂ : CubicTraceTriple G R},
      Q₁.trace1 = Q₂.trace1 → Q₁.trace2 = Q₂.trace2 → Q₁.detHom = Q₂.detHom → Q₁ = Q₂
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Three-dimensional Newton symmetric-power identity predicate on `CubicTraceTriple G R`. -/
@[expose] def IsNewtonCubicTriple {G R : Type*} [Monoid G] [CommRing R]
    (Q : CubicTraceTriple G R) : Prop :=
  Q.trace1 1 = 3 ∧ (∀ g h : G, Q.trace1 (g * h) = Q.trace1 (h * g)) ∧
    (∀ g : G, 2 * Q.trace2 g = Q.trace1 g ^ 2 - Q.trace1 (g ^ 2)) ∧
    ∀ g : G, 6 * Q.detHom g = Q.trace1 g ^ 3 - 3 * Q.trace1 g * Q.trace1 (g ^ 2) +
      2 * Q.trace1 (g ^ 3)
/-- Cubic characteristic polynomial `X^3 - T₁(g) X^2 + T₂(g) X - D(g) ∈ R[X]`. -/
@[expose] noncomputable def cubicCharpoly {G R : Type*} [Monoid G] [CommRing R]
    (Q : CubicTraceTriple G R) (g : G) : Polynomial R :=
  Polynomial.X ^ 3 - Polynomial.C (Q.trace1 g) * Polynomial.X ^ 2 +
    Polynomial.C (Q.trace2 g) * Polynomial.X - Polynomial.C (Q.detHom g)
/-- Scalar pushforward of a `CubicTraceTriple` along a ring homomorphism `φ : R →+* S`. -/
@[expose] def mapCubicTriple {G R S : Type*} [Monoid G] [CommRing R] [CommRing S] (φ : R →+* S)
    (Q : CubicTraceTriple G R) : CubicTraceTriple G S :=
  ⟨fun g ↦ φ (Q.trace1 g), fun g ↦ φ (Q.trace2 g), φ.toMonoidHom.comp Q.detHom⟩
/-- Sum of the three principal `2 × 2` minors of a `3 × 3` matrix `A ∈ M_3(R)`. -/
@[expose] def secondMinorSum {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)
/-- Canonical `CubicTraceTriple` attached to a `3 × 3` matrix representation `ρ`. -/
@[expose] def cubicOfMatrixHom {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix (Fin 3) (Fin 3) R) :
    CubicTraceTriple G R := ⟨fun g ↦ (ρ g).trace, fun g ↦ secondMinorSum (ρ g), detMonoidHom.comp ρ⟩
/-- Endoscopic `(2, 1)` direct-sum cubic trace triple `P ⊕ χ` from `P` and `χ : G →* R`. -/
@[expose] def endoscopicCubicSplit {G R : Type*} [Monoid G] [CommRing R]
    (P : QuadraticTracePair G R) (χ : G →* R) : CubicTraceTriple G R :=
  ⟨fun g ↦ P.trace g + χ g, fun g ↦ P.detHom g + P.trace g * χ g, P.detHom * χ⟩
/-- `cubicCharpoly (cubicOfMatrixHom ρ) g` coincides with `(ρ g).charpoly`. -/
theorem cubicCharpoly_ofMatrixHom {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix (Fin 3) (Fin 3) R) (g : G) :
    cubicCharpoly (cubicOfMatrixHom ρ) g = (ρ g).charpoly := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ nomatch h : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ nomatch h : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ nomatch h : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ nomatch h : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ nomatch h : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ nomatch h : (2 : Fin 3) ≠ 1)]
  change Polynomial.X ^ 3 - Polynomial.C (ρ g).trace * Polynomial.X ^ 2 +
      Polynomial.C (secondMinorSum (ρ g)) * Polynomial.X - Polynomial.C (ρ g).det = _
  rw [Matrix.det_fin_three]
  simp only [secondMinorSum, Matrix.trace, Matrix.diag, Fin.sum_univ_three, map_add, map_sub,
    map_mul]
  ring
/-- Every `3 × 3` matrix representation induces a `IsNewtonCubicTriple` over any `CommRing R`. -/
theorem isNewtonCubicTriple_ofMatrixHom {G R : Type*} [Monoid G] [CommRing R]
    (ρ : G →* Matrix (Fin 3) (Fin 3) R) : IsNewtonCubicTriple (cubicOfMatrixHom ρ) := by
  refine ⟨?_, fun g h ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · simp only [cubicOfMatrixHom, map_one, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      Matrix.one_apply_eq]
    ring
  · change (ρ (g * h)).trace = (ρ (h * g)).trace
    rw [map_mul, map_mul, Matrix.trace_mul_comm]
  · change 2 * secondMinorSum (ρ g) = (ρ g).trace ^ 2 - (ρ (g ^ 2)).trace
    rw [sq g, map_mul]
    simp only [secondMinorSum, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply]
    ring
  · change 6 * (ρ g).det = (ρ g).trace ^ 3 - 3 * (ρ g).trace * (ρ (g ^ 2)).trace +
      2 * (ρ (g ^ 3)).trace
    have hp2 : ρ (g ^ 2) = ρ g * ρ g := by rw [sq g, map_mul]
    rw [show ρ (g ^ 3) = ρ g * ρ g * ρ g by rw [pow_succ, map_mul, hp2], hp2, Matrix.det_fin_three]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply]
    ring
/-- Over a characteristic-zero field `K`, a `IsNewtonCubicTriple` is determined by `trace1`. -/
theorem ext_of_isNewtonCubicTriple {G K : Type*} [Monoid G] [Field K] [CharZero K]
    {Q₁ Q₂ : CubicTraceTriple G K} (hQ₁ : IsNewtonCubicTriple Q₁) (hQ₂ : IsNewtonCubicTriple Q₂)
    (ht : Q₁.trace1 = Q₂.trace1) : Q₁ = Q₂ := CubicTraceTriple.ext ht
  (funext fun g ↦ mul_left_cancel₀ two_ne_zero (by rw [hQ₁.2.2.1 g, hQ₂.2.2.1 g, ht]))
  (MonoidHom.ext fun g ↦ mul_left_cancel₀ (by norm_num : (6 : K) ≠ 0)
    (by rw [hQ₁.2.2.2 g, hQ₂.2.2.2 g, ht]))
/-- Characteristic polynomial factorization `(P ⊕ χ)_g(X) = P_g(X) * (X - χ(g))`. -/
theorem cubicCharpoly_endoscopicSplit {G R : Type*} [Monoid G] [CommRing R]
    (P : QuadraticTracePair G R) (χ : G →* R) (g : G) :
    cubicCharpoly (endoscopicCubicSplit P χ) g =
      quadCharpoly P g * (Polynomial.X - Polynomial.C (χ g)) := by
  simp only [cubicCharpoly, quadCharpoly, endoscopicCubicSplit, MonoidHom.mul_apply, map_add,
    map_mul]
  ring
/-- If `P` is a quadratic pseudorepresentation, `endoscopicCubicSplit P χ` is Newton cubic. -/
theorem isNewtonCubic_endoscopicSplit {G R : Type*} [Monoid G] [CommRing R]
    {P : QuadraticTracePair G R} (hP : IsQuadraticPseudorep P) (χ : G →* R) :
    IsNewtonCubicTriple (endoscopicCubicSplit P χ) := by
  have h2 : ∀ g : G, P.trace (g ^ 2) = P.trace g ^ 2 - 2 * P.detHom g := fun g ↦
    calc P.trace (g ^ 2) = P.trace g ^ 2 - (P.trace g ^ 2 - P.trace (g ^ 2)) := by ring
      _ = P.trace g ^ 2 - 2 * P.detHom g := by rw [← hP.2.2.1 g]
  refine ⟨?_, fun g h ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · simp only [endoscopicCubicSplit, hP.1, map_one]
    ring
  · simp only [endoscopicCubicSplit, hP.2.1 g h, map_mul, mul_comm (χ g) (χ h)]
  · simp only [endoscopicCubicSplit, map_pow, h2]
    ring
  · have h3 : P.trace (g ^ 3) = P.trace g * P.trace (g ^ 2) - P.detHom g * P.trace g := by
      simpa only [← sq g, ← pow_succ g 2] using hP.2.2.2 g g
    simp only [endoscopicCubicSplit, MonoidHom.mul_apply, map_pow, h3, h2]
    ring
/-- Scalar extension of `endoscopicCubicSplit P χ` commutes with `mapQuadraticPair`. -/
theorem mapCubic_endoscopicSplit {G R S : Type*} [Monoid G] [CommRing R] [CommRing S]
    (φ : R →+* S) (P : QuadraticTracePair G R) (χ : G →* R) :
    mapCubicTriple φ (endoscopicCubicSplit P χ) =
      endoscopicCubicSplit (mapQuadraticPair φ P) (φ.toMonoidHom.comp χ) := CubicTraceTriple.ext
  (funext fun _ ↦ by simp [mapCubicTriple, endoscopicCubicSplit, mapQuadraticPair])
  (funext fun _ ↦ by simp [mapCubicTriple, endoscopicCubicSplit, mapQuadraticPair])
  (MonoidHom.ext fun _ ↦ by simp [mapCubicTriple, endoscopicCubicSplit, mapQuadraticPair])
/-! ### Subsection 3: Partitioned $U(3)$ GMAs and Residual Endoscopic Splitting -/

/-- Embedding of the cuspidal `2 × 2` block indices `{0, 1}` into `Fin 3`. -/
@[expose] def cuspIdx (i : Fin 2) : Fin 3 := ⟨i.1, by omega⟩
/-- Endoscopic reducibility ideal `J_red(B, C) = ι⁻¹(B * C) ⊆ R` of fractional `R`-submodules. -/
@[expose] def endoReducibilityIdeal (R : Type*) {K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (B C : Submodule R K) : Ideal R := Submodule.comap (Algebra.linearMap R K)
  (Submodule.span R (Set.image2 (· * ·) (B : Set K) (C : Set K)))
/-- The `(2, 1)`-partitioned `U(3)` generalized matrix `R`-subalgebra `𝒜_{2, 1}(B, C) ⊆ M_3(K)`. -/
def u3SubalgebraGMA (R : Type*) {K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (B C : Submodule R K)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ LinearMap.range (Algebra.linearMap R K)) :
    Subalgebra R (Matrix (Fin 3) (Fin 3) K) :=
  let rng := LinearMap.range (Algebra.linearMap R K)
  let algMem (r : R) : algebraMap R (Matrix (Fin 3) (Fin 3) K) r ∈
      {M : Matrix (Fin 3) (Fin 3) K | (∀ i j : Fin 2, M (cuspIdx i) (cuspIdx j) ∈ rng) ∧
        (∀ i : Fin 2, M (cuspIdx i) 2 ∈ B) ∧ (∀ j : Fin 2, M 2 (cuspIdx j) ∈ C) ∧ M 2 2 ∈ rng} := by
    let d : Fin 3 → K := fun _ ↦ algebraMap R K r
    simp only [Matrix.algebraMap_eq_diagonal]
    exact ⟨Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨⟨r, rfl⟩, ⟨0, map_zero _⟩⟩,
        Fin.forall_fin_two.mpr ⟨⟨0, map_zero _⟩, ⟨r, rfl⟩⟩⟩, Fin.forall_fin_two.mpr
        ⟨(Matrix.diagonal_apply_ne d (fun h ↦ nomatch h : cuspIdx 0 ≠ 2)).symm ▸ B.zero_mem,
          (Matrix.diagonal_apply_ne d (fun h ↦ nomatch h : cuspIdx 1 ≠ 2)).symm ▸ B.zero_mem⟩,
      Fin.forall_fin_two.mpr
        ⟨(Matrix.diagonal_apply_ne d (fun h ↦ nomatch h : (2 : Fin 3) ≠ cuspIdx 0)).symm ▸
            C.zero_mem,
          (Matrix.diagonal_apply_ne d (fun h ↦ nomatch h : (2 : Fin 3) ≠ cuspIdx 1)).symm ▸
            C.zero_mem⟩,
      ⟨r, rfl⟩⟩
  { carrier := {M | (∀ i j : Fin 2, M (cuspIdx i) (cuspIdx j) ∈ rng) ∧
      (∀ i : Fin 2, M (cuspIdx i) 2 ∈ B) ∧ (∀ j : Fin 2, M 2 (cuspIdx j) ∈ C) ∧ M 2 2 ∈ rng}
    mul_mem' {M N} hM hN := by
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
      · rw [Matrix.mul_apply, Fin.sum_univ_three]
        rcases hM.1 i 0 with ⟨r₁, hr₁⟩
        rcases hN.1 0 j with ⟨r₂, hr₂⟩
        rcases hM.1 i 1 with ⟨s₁, hs₁⟩
        rcases hN.1 1 j with ⟨s₂, hs₂⟩
        exact rng.add_mem (rng.add_mem
          ⟨r₁ * r₂, (map_mul (algebraMap R K) r₁ r₂).trans (congrArg₂ (· * ·) hr₁ hr₂)⟩
          ⟨s₁ * s₂, (map_mul (algebraMap R K) s₁ s₂).trans (congrArg₂ (· * ·) hs₁ hs₂)⟩)
          (hBC _ (hM.2.1 i) _ (hN.2.2.1 j))
      · rw [Matrix.mul_apply, Fin.sum_univ_three]
        rcases hM.1 i 0 with ⟨r₁, hr₁⟩
        rcases hM.1 i 1 with ⟨s₁, hs₁⟩
        rcases hN.2.2.2 with ⟨r₂, hr₂⟩
        exact B.add_mem (B.add_mem
          ((hr₁ ▸ Algebra.smul_def r₁ (N 0 2)).symm ▸ B.smul_mem r₁ (hN.2.1 0))
          ((hs₁ ▸ Algebra.smul_def s₁ (N 1 2)).symm ▸ B.smul_mem s₁ (hN.2.1 1)))
          ((by rw [mul_comm, Algebra.smul_def, ← Algebra.linearMap_apply, hr₂] :
            M (cuspIdx i) 2 * N 2 2 = r₂ • M (cuspIdx i) 2) ▸ B.smul_mem r₂ (hM.2.1 i))
      · rw [Matrix.mul_apply, Fin.sum_univ_three]
        rcases hN.1 0 j with ⟨r₁, hr₁⟩
        rcases hN.1 1 j with ⟨s₁, hs₁⟩
        rcases hM.2.2.2 with ⟨r₂, hr₂⟩
        have h0 : M 2 0 * N 0 (cuspIdx j) = r₁ • M 2 (cuspIdx 0) := by
          rw [mul_comm, Algebra.smul_def, ← Algebra.linearMap_apply, hr₁]
          rfl
        have h1 : M 2 1 * N 1 (cuspIdx j) = s₁ • M 2 (cuspIdx 1) := by
          rw [mul_comm, Algebra.smul_def, ← Algebra.linearMap_apply, hs₁]
          rfl
        exact C.add_mem (C.add_mem (h0 ▸ C.smul_mem r₁ (hM.2.2.1 0))
          (h1 ▸ C.smul_mem s₁ (hM.2.2.1 1)))
          ((hr₂ ▸ Algebra.smul_def r₂ (N 2 (cuspIdx j))).symm ▸ C.smul_mem r₂ (hN.2.2.1 j))
      · rw [Matrix.mul_apply, Fin.sum_univ_three]
        rcases hM.2.2.2 with ⟨r₁, hr₁⟩
        rcases hN.2.2.2 with ⟨r₂, hr₂⟩
        exact rng.add_mem (rng.add_mem
          (mul_comm (M 2 0) (N 0 2) ▸ hBC _ (hN.2.1 0) _ (hM.2.2.1 0))
          (mul_comm (M 2 1) (N 1 2) ▸ hBC _ (hN.2.1 1) _ (hM.2.2.1 1)))
          ⟨r₁ * r₂, (map_mul (algebraMap R K) r₁ r₂).trans (congrArg₂ (· * ·) hr₁ hr₂)⟩
    one_mem' := map_one (algebraMap R (Matrix (Fin 3) (Fin 3) K)) ▸ algMem 1
    add_mem' {M N} hM hN := ⟨fun i j ↦ rng.add_mem (hM.1 i j) (hN.1 i j),
      fun i ↦ B.add_mem (hM.2.1 i) (hN.2.1 i), fun j ↦ C.add_mem (hM.2.2.1 j) (hN.2.2.1 j),
      rng.add_mem hM.2.2.2 hN.2.2.2⟩
    zero_mem' := ⟨fun _ _ ↦ rng.zero_mem, fun _ ↦ B.zero_mem, fun _ ↦ C.zero_mem, rng.zero_mem⟩
    algebraMap_mem' := algMem }
/-- Constructive `(2, 1)` congruence generalized matrix algebra `ℰ_R(π₀)` over `R`. -/
structure EndoCongruenceGMA (R : Type*) [CommRing R] (π₀ : R) where
  /-- Upper-left `2 × 2` cuspidal block `A ∈ M_2(R)`. -/
  cusp : Matrix (Fin 2) (Fin 2) R
  /-- Upper-right `2 × 1` column vector `u ∈ R^2`. -/
  upper : Fin 2 → R
  /-- Lower-left `1 × 2` row vector `v ∈ R^2`. -/
  lower : Fin 2 → R
  /-- Lower-right `1 × 1` character entry `d ∈ R`. -/
  charEntry : R
/-- Extensionality for `EndoCongruenceGMA`. -/
@[scoped ext] theorem EndoCongruenceGMA.ext {R : Type*} [CommRing R] {π₀ : R} :
    ∀ {X Y : EndoCongruenceGMA R π₀}, X.cusp = Y.cusp → X.upper = Y.upper →
      X.lower = Y.lower → X.charEntry = Y.charEntry → X = Y
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Associative unital `Ring` structure on `EndoCongruenceGMA R π₀`. -/
scoped instance instRingEndoCongruenceGMA {R : Type*} [CommRing R] {π₀ : R} :
    Ring (EndoCongruenceGMA R π₀) :=
  let extG := @EndoCongruenceGMA.ext R _ π₀
  let mulGMA (X Y : EndoCongruenceGMA R π₀) : EndoCongruenceGMA R π₀ :=
    ⟨X.cusp * Y.cusp + Matrix.of fun i j ↦ π₀ * X.upper i * Y.lower j,
      fun i ↦ X.cusp i 0 * Y.upper 0 + X.cusp i 1 * Y.upper 1 + X.upper i * Y.charEntry,
      fun j ↦ X.lower 0 * Y.cusp 0 j + X.lower 1 * Y.cusp 1 j + X.charEntry * Y.lower j,
      π₀ * (X.lower 0 * Y.upper 0 + X.lower 1 * Y.upper 1) + X.charEntry * Y.charEntry⟩
  { add X Y := ⟨X.cusp + Y.cusp, X.upper + Y.upper, X.lower + Y.lower, X.charEntry + Y.charEntry⟩
    zero := ⟨0, 0, 0, 0⟩
    neg X := ⟨-X.cusp, -X.upper, -X.lower, -X.charEntry⟩
    sub X Y := ⟨X.cusp - Y.cusp, X.upper - Y.upper, X.lower - Y.lower, X.charEntry - Y.charEntry⟩
    nsmul n X := ⟨n • X.cusp, n • X.upper, n • X.lower, n • X.charEntry⟩
    zsmul z X := ⟨z • X.cusp, z • X.upper, z • X.lower, z • X.charEntry⟩
    mul := mulGMA
    one := ⟨1, 0, 0, 1⟩
    natCast n := ⟨(n : Matrix (Fin 2) (Fin 2) R), 0, 0, (n : R)⟩
    intCast z := ⟨(z : Matrix (Fin 2) (Fin 2) R), 0, 0, (z : R)⟩
    add_assoc _ _ _ := extG (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    zero_add _ := extG (zero_add _) (zero_add _) (zero_add _) (zero_add _)
    add_zero _ := extG (add_zero _) (add_zero _) (add_zero _) (add_zero _)
    add_comm _ _ := extG (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
    sub_eq_add_neg _ _ := extG (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
      (sub_eq_add_neg _ _)
    nsmul_zero _ := extG (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)
    nsmul_succ _ _ := extG (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
    zsmul_zero' _ := extG (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)
    zsmul_succ' n X := extG (SubNegMonoid.zsmul_succ' n X.cusp) (SubNegMonoid.zsmul_succ' n X.upper)
      (SubNegMonoid.zsmul_succ' n X.lower) (SubNegMonoid.zsmul_succ' n X.charEntry)
    zsmul_neg' n X := extG (SubNegMonoid.zsmul_neg' n X.cusp) (SubNegMonoid.zsmul_neg' n X.upper)
      (SubNegMonoid.zsmul_neg' n X.lower) (SubNegMonoid.zsmul_neg' n X.charEntry)
    neg_add_cancel _ := extG (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
      (neg_add_cancel _)
    natCast_zero := extG Nat.cast_zero rfl rfl Nat.cast_zero
    natCast_succ n := extG (Nat.cast_succ n) (zero_add _).symm (zero_add _).symm (Nat.cast_succ n)
    intCast_ofNat n := extG (Int.cast_natCast n) rfl rfl (Int.cast_natCast n)
    intCast_negSucc n := extG (Int.cast_negSucc n) neg_zero.symm neg_zero.symm (Int.cast_negSucc n)
    mul_assoc X Y Z := show mulGMA (mulGMA X Y) Z = mulGMA X (mulGMA Y Z) from extG
      (Matrix.ext fun _ _ ↦ by
        simp only [mulGMA, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
        ring)
      (funext fun _ ↦ by
        simp only [mulGMA, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
        ring)
      (funext fun _ ↦ by
        simp only [mulGMA, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
        ring) (by ring)
    one_mul X := show mulGMA ⟨1, 0, 0, 1⟩ X = X from extG (Matrix.ext fun _ _ ↦ by simp [mulGMA])
      (funext (Fin.forall_fin_two.mpr ⟨by simp [mulGMA], by simp [mulGMA]⟩))
      (funext fun _ ↦ by simp [mulGMA]) (by simp [mulGMA])
    mul_one X := show mulGMA X ⟨1, 0, 0, 1⟩ = X from extG (Matrix.ext fun _ _ ↦ by simp [mulGMA])
      (funext fun _ ↦ by simp [mulGMA])
      (funext (Fin.forall_fin_two.mpr ⟨by simp [mulGMA], by simp [mulGMA]⟩)) (by simp [mulGMA])
    left_distrib X Y Z := show mulGMA X ⟨Y.cusp + Z.cusp, Y.upper + Z.upper, Y.lower + Z.lower,
        Y.charEntry + Z.charEntry⟩ =
        ⟨(mulGMA X Y).cusp + (mulGMA X Z).cusp, (mulGMA X Y).upper + (mulGMA X Z).upper,
          (mulGMA X Y).lower + (mulGMA X Z).lower, (mulGMA X Y).charEntry + (mulGMA X Z).charEntry⟩
      from extG (Matrix.ext fun _ _ ↦ by
          simp only [mulGMA, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
            Pi.add_apply]
          ring)
        (funext fun _ ↦ by
          simp only [mulGMA, Pi.add_apply]
          ring)
        (funext fun _ ↦ by
          simp only [mulGMA, Matrix.add_apply, Pi.add_apply]
          ring)
        (by
          simp only [mulGMA, Pi.add_apply]
          ring)
    right_distrib X Y Z := show mulGMA ⟨X.cusp + Y.cusp, X.upper + Y.upper, X.lower + Y.lower,
        X.charEntry + Y.charEntry⟩ Z =
        ⟨(mulGMA X Z).cusp + (mulGMA Y Z).cusp, (mulGMA X Z).upper + (mulGMA Y Z).upper,
          (mulGMA X Z).lower + (mulGMA Y Z).lower, (mulGMA X Z).charEntry + (mulGMA Y Z).charEntry⟩
      from extG (Matrix.ext fun _ _ ↦ by
          simp only [mulGMA, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
            Pi.add_apply]
          ring)
        (funext fun _ ↦ by
          simp only [mulGMA, Matrix.add_apply, Pi.add_apply]
          ring)
        (funext fun _ ↦ by
          simp only [mulGMA, Pi.add_apply]
          ring)
        (by
          simp only [mulGMA, Pi.add_apply]
          ring)
    zero_mul X := show mulGMA ⟨0, 0, 0, 0⟩ X = ⟨0, 0, 0, 0⟩ from extG
      (Matrix.ext fun _ _ ↦ by simp [mulGMA]) (funext fun _ ↦ by simp [mulGMA])
      (funext fun _ ↦ by simp [mulGMA]) (by simp [mulGMA])
    mul_zero X := show mulGMA X ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ from extG
      (Matrix.ext fun _ _ ↦ by simp [mulGMA]) (funext fun _ ↦ by simp [mulGMA])
      (funext fun _ ↦ by simp [mulGMA]) (by simp [mulGMA]) }
private theorem gma_mul_def {R : Type*} [CommRing R] {π₀ : R} (X Y : EndoCongruenceGMA R π₀) :
    X * Y = ⟨X.cusp * Y.cusp + Matrix.of fun i j ↦ π₀ * X.upper i * Y.lower j,
      fun i ↦ X.cusp i 0 * Y.upper 0 + X.cusp i 1 * Y.upper 1 + X.upper i * Y.charEntry,
      fun j ↦ X.lower 0 * Y.cusp 0 j + X.lower 1 * Y.cusp 1 j + X.charEntry * Y.lower j,
      π₀ * (X.lower 0 * Y.upper 0 + X.lower 1 * Y.upper 1) + X.charEntry * Y.charEntry⟩ := rfl
private theorem gma_one_def {R : Type*} [CommRing R] {π₀ : R} :
    (1 : EndoCongruenceGMA R π₀) = ⟨1, 0, 0, 1⟩ := rfl
/-- Central `R`-algebra structure on `EndoCongruenceGMA R π₀`. -/
scoped instance instAlgebraEndoCongruenceGMA {R : Type*} [CommRing R] {π₀ : R} :
    Algebra R (EndoCongruenceGMA R π₀) :=
  let algGMA (r : R) : EndoCongruenceGMA R π₀ :=
    ⟨algebraMap R (Matrix (Fin 2) (Fin 2) R) r, 0, 0, r⟩
  { smul r X := ⟨r • X.cusp, r • X.upper, r • X.lower, r • X.charEntry⟩
    algebraMap :=
      { toFun := algGMA
        map_one' := EndoCongruenceGMA.ext (map_one _) rfl rfl rfl
        map_mul' r s := by
          rw [gma_mul_def]
          exact EndoCongruenceGMA.ext (Matrix.ext fun _ _ ↦ by simp [algGMA, map_mul])
            (funext fun _ ↦ by simp [algGMA]) (funext fun _ ↦ by simp [algGMA]) (by simp [algGMA])
        map_zero' := EndoCongruenceGMA.ext (map_zero _) rfl rfl rfl
        map_add' r s := EndoCongruenceGMA.ext (map_add _ r s) (add_zero 0).symm
          (add_zero 0).symm rfl }
    commutes' r X := by
      rw [gma_mul_def, gma_mul_def]
      refine EndoCongruenceGMA.ext (Matrix.ext fun _ _ ↦ by simp [algGMA, Algebra.commutes])
        (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)) (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
        (by simp [algGMA, mul_comm])
      · simp [algGMA, Matrix.algebraMap_eq_diagonal]
        ring
      · simp [algGMA, Matrix.algebraMap_eq_diagonal]
        ring
      · simp [algGMA, Matrix.algebraMap_eq_diagonal]
        ring
      · simp [algGMA, Matrix.algebraMap_eq_diagonal]
        ring
    smul_def' r X := EndoCongruenceGMA.ext
      (show r • X.cusp = (algGMA r).cusp * X.cusp +
          Matrix.of fun i j ↦ π₀ * (algGMA r).upper i * X.lower j by
        rw [Algebra.smul_def]
        ext i j
        simp [algGMA])
      (funext (Fin.forall_fin_two.mpr
        ⟨show r * X.upper 0 =
            (algGMA r).cusp 0 0 * X.upper 0 + (algGMA r).cusp 0 1 * X.upper 1 + 0 * X.charEntry by
          simp [algGMA, Matrix.algebraMap_eq_diagonal],
        show r * X.upper 1 =
            (algGMA r).cusp 1 0 * X.upper 0 + (algGMA r).cusp 1 1 * X.upper 1 + 0 * X.charEntry by
          simp [algGMA, Matrix.algebraMap_eq_diagonal]⟩))
      (funext fun j ↦ show r * X.lower j = 0 * X.cusp 0 j + 0 * X.cusp 1 j + r * X.lower j by ring)
      (show r * X.charEntry = π₀ * (0 * X.upper 0 + 0 * X.upper 1) + r * X.charEntry by ring) }
/-- Integral first trace `T₁(X) = tr(A) + d` on `EndoCongruenceGMA R π₀`. -/
@[expose] def gmaTrace1 {R : Type*} [CommRing R] {π₀ : R} (X : EndoCongruenceGMA R π₀) : R :=
  X.cusp.trace + X.charEntry
/-- Integral second trace `T₂(X) = det(A) + tr(A) d - π₀ (u₀ v₀ + u₁ v₁)` on `ℰ_R(π₀)`. -/
@[expose] def gmaTrace2 {R : Type*} [CommRing R] {π₀ : R} (X : EndoCongruenceGMA R π₀) : R :=
  X.cusp.det + X.cusp.trace * X.charEntry - π₀ * (X.upper 0 * X.lower 0 + X.upper 1 * X.lower 1)
/-- Integral determinant `det_{π₀}(X)` on `EndoCongruenceGMA R π₀`. -/
@[expose] def gmaDet {R : Type*} [CommRing R] {π₀ : R} (X : EndoCongruenceGMA R π₀) : R :=
  X.cusp.det * X.charEntry +
    π₀ * (X.cusp 0 1 * X.upper 1 * X.lower 0 + X.cusp 1 0 * X.upper 0 * X.lower 1 -
      X.cusp 0 0 * X.upper 1 * X.lower 1 - X.cusp 1 1 * X.upper 0 * X.lower 0)
/-- Multiplicative monoid homomorphism `det_{π₀} : ℰ_R(π₀) →* R`. -/
def gmaDetMonoidHom {R : Type*} [CommRing R] {π₀ : R} : EndoCongruenceGMA R π₀ →* R where
  toFun := gmaDet
  map_one' := by
    rw [gma_one_def]
    simp [gmaDet]
  map_mul' X Y := by
    rw [gma_mul_def]
    simp only [gmaDet, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    ring
/-- `R`-algebra homomorphism `Ψ_{b₀, c₀} : ℰ_R(π₀) →ₐ[R] M_3(K)` attached to `b₀ * c₀ = ι(π₀)`. -/
@[expose] def gmaToMatrix3AlgHom {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {π₀ : R}
    (b₀ c₀ : K) (hbc : b₀ * c₀ = algebraMap R K π₀) :
    EndoCongruenceGMA R π₀ →ₐ[R] Matrix (Fin 3) (Fin 3) K where
  toFun X := Matrix.of ![![algebraMap R K (X.cusp 0 0), algebraMap R K (X.cusp 0 1),
      algebraMap R K (X.upper 0) * b₀], ![algebraMap R K (X.cusp 1 0), algebraMap R K (X.cusp 1 1),
      algebraMap R K (X.upper 1) * b₀], ![algebraMap R K (X.lower 0) * c₀,
      algebraMap R K (X.lower 1) * c₀, algebraMap R K X.charEntry]]
  map_one' := by
    rw [gma_one_def]
    exact ext_mat3 (by simp)
  map_mul' X Y := by
    rw [gma_mul_def, ← Matrix.ext_iff, forall_fin3, forall_fin3, forall_fin3, forall_fin3]
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_mul, ← hbc]
    exact ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩
  map_zero' := by
    rw [show (0 : EndoCongruenceGMA R π₀) = ⟨0, 0, 0, 0⟩ from rfl]
    exact ext_mat3 (by simp)
  map_add' X Y := by
    rw [show X + Y = ⟨X.cusp + Y.cusp, X.upper + Y.upper, X.lower + Y.lower,
        X.charEntry + Y.charEntry⟩ from rfl]
    exact ext_mat3 (by simp [add_mul])
  commutes' r := by
    rw [show algebraMap R (EndoCongruenceGMA R π₀) r =
        ⟨algebraMap R (Matrix (Fin 2) (Fin 2) R) r, 0, 0, r⟩ from rfl]
    exact ext_mat3 (by simp [Matrix.algebraMap_eq_diagonal])
/-- Residual cuspidal `2 × 2` block `R`-algebra projection `δ_cusp : ℰ_R(π₀) →ₐ[R] M_2(R ⧸ I)`. -/
@[expose] noncomputable def gmaCuspModAlgHom {R : Type*} [CommRing R] {π₀ : R} (I : Ideal R)
    (hI : π₀ ∈ I) : EndoCongruenceGMA R π₀ →ₐ[R] Matrix (Fin 2) (Fin 2) (R ⧸ I) where
  toFun X := (Ideal.Quotient.mk I).mapMatrix X.cusp
  map_one' := by
    rw [gma_one_def]
    simp
  map_mul' X Y := by
    have hπ : Ideal.Quotient.mk I π₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hI
    rw [gma_mul_def]
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, hπ]
  map_zero' := by
    rw [show (0 : EndoCongruenceGMA R π₀) = ⟨0, 0, 0, 0⟩ from rfl]
    simp
  map_add' X Y := by
    rw [show X + Y = ⟨X.cusp + Y.cusp, X.upper + Y.upper, X.lower + Y.lower,
        X.charEntry + Y.charEntry⟩ from rfl]
    ext i j
    exact map_add (Ideal.Quotient.mk I) (X.cusp i j) (Y.cusp i j)
  commutes' r := by
    rw [show algebraMap R (EndoCongruenceGMA R π₀) r =
        ⟨algebraMap R (Matrix (Fin 2) (Fin 2) R) r, 0, 0, r⟩ from rfl]
    exact ext_mat2 (by simp [Matrix.algebraMap_eq_diagonal])
/-- Residual character `R`-algebra projection `δ_char : ℰ_R(π₀) →ₐ[R] R ⧸ I` when `π₀ ∈ I`. -/
@[expose] noncomputable def gmaCharModAlgHom {R : Type*} [CommRing R] {π₀ : R} (I : Ideal R)
    (hI : π₀ ∈ I) : EndoCongruenceGMA R π₀ →ₐ[R] R ⧸ I where
  toFun X := Ideal.Quotient.mk I X.charEntry
  map_one' := map_one (Ideal.Quotient.mk I)
  map_mul' X Y := by
    have hπ : Ideal.Quotient.mk I π₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hI
    change Ideal.Quotient.mk I
        (π₀ * (X.lower 0 * Y.upper 0 + X.lower 1 * Y.upper 1) + X.charEntry * Y.charEntry) = _
    simp [hπ]
  map_zero' := map_zero (Ideal.Quotient.mk I)
  map_add' X Y := map_add (Ideal.Quotient.mk I) X.charEntry Y.charEntry
  commutes' _ := rfl
/-- Residual `GL_2(R ⧸ I)` representation attached to `ρ : G →* (EndoCongruenceGMA R π₀)ˣ`. -/
@[expose] noncomputable def gmaResidualCuspGL2 {G R : Type*} [Group G] [CommRing R] {π₀ : R}
    (I : Ideal R) (hI : π₀ ∈ I) (ρ : G →* (EndoCongruenceGMA R π₀)ˣ) :
    G →* Matrix.GeneralLinearGroup (Fin 2) (R ⧸ I) :=
  (Units.map (gmaCuspModAlgHom I hI).toMonoidHom).comp ρ
/-- Residual character `G →* (R ⧸ I)ˣ` attached to `ρ : G →* (EndoCongruenceGMA R π₀)ˣ`. -/
@[expose] noncomputable def gmaResidualCharUnits {G R : Type*} [Group G] [CommRing R] {π₀ : R}
    (I : Ideal R) (hI : π₀ ∈ I) (ρ : G →* (EndoCongruenceGMA R π₀)ˣ) : G →* (R ⧸ I)ˣ :=
  (Units.map (gmaCharModAlgHom I hI).toMonoidHom).comp ρ
/-- Integral `CubicTraceTriple` over `R` induced by `ρ : G →* (EndoCongruenceGMA R π₀)ˣ`. -/
@[expose] def gmaCubicTriple {G R : Type*} [Group G] [CommRing R] {π₀ : R}
    (ρ : G →* (EndoCongruenceGMA R π₀)ˣ) : CubicTraceTriple G R :=
  ⟨fun g ↦ gmaTrace1 (ρ g).1, fun g ↦ gmaTrace2 (ρ g).1,
    gmaDetMonoidHom.comp ((Units.coeHom (EndoCongruenceGMA R π₀)).comp ρ)⟩
/-- Predicate asserting that `Q : CubicTraceTriple G R` splits endoscopically modulo `I`. -/
@[expose] def IsEndoscopicSplitMod {G R : Type*} [Monoid G] [CommRing R] (I : Ideal R)
    (Q : CubicTraceTriple G R) (P₀ : QuadraticTracePair G (R ⧸ I)) (χ₀ : G →* R ⧸ I) : Prop :=
  mapCubicTriple (Ideal.Quotient.mk I) Q = endoscopicCubicSplit P₀ χ₀
/-- The cuspidal index embedding sends `0 ↦ 0` and `1 ↦ 1` in `Fin 3`. -/
theorem cuspIdx_zero_and_one : cuspIdx 0 = 0 ∧ cuspIdx 1 = 1 := ⟨rfl, rfl⟩
/-- Membership in `endoReducibilityIdeal R B C` holds iff `algebraMap R K r ∈ R · (B * C)`. -/
theorem mem_endoReducibilityIdeal_iff {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (B C : Submodule R K) (r : R) : r ∈ endoReducibilityIdeal R B C ↔
      algebraMap R K r ∈ Submodule.span R (Set.image2 (· * ·) (B : Set K) (C : Set K)) := Iff.rfl
/-- Image of `gmaToMatrix3AlgHom b₀ c₀ hbc` lies in `u3SubalgebraGMA R B C hBC`. -/
theorem gmaToMatrix3_mem_subalgebra {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {π₀ : R} {B C : Submodule R K}
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ LinearMap.range (Algebra.linearMap R K))
    {b₀ c₀ : K} (hb₀ : b₀ ∈ B) (hc₀ : c₀ ∈ C) (hbc : b₀ * c₀ = algebraMap R K π₀)
    (X : EndoCongruenceGMA R π₀) : gmaToMatrix3AlgHom b₀ c₀ hbc X ∈ u3SubalgebraGMA R B C hBC :=
  ⟨Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨⟨X.cusp 0 0, rfl⟩, ⟨X.cusp 0 1, rfl⟩⟩,
      Fin.forall_fin_two.mpr ⟨⟨X.cusp 1 0, rfl⟩, ⟨X.cusp 1 1, rfl⟩⟩⟩, Fin.forall_fin_two.mpr
      ⟨by simpa [gmaToMatrix3AlgHom, cuspIdx, Algebra.smul_def] using B.smul_mem (X.upper 0) hb₀,
        by simpa [gmaToMatrix3AlgHom, cuspIdx, Algebra.smul_def] using B.smul_mem (X.upper 1) hb₀⟩,
    Fin.forall_fin_two.mpr
      ⟨by simpa [gmaToMatrix3AlgHom, cuspIdx, Algebra.smul_def] using C.smul_mem (X.lower 0) hc₀,
        by simpa [gmaToMatrix3AlgHom, cuspIdx, Algebra.smul_def] using C.smul_mem (X.lower 1) hc₀⟩,
    ⟨X.charEntry, rfl⟩⟩
/-- Compatibility of `gmaTrace1`, `gmaTrace2`, `gmaDet`, and `gmaDetMonoidHom` with `M_3(K)`. -/
theorem gmaInvariants_eq_matrixInvariants {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {π₀ : R} {b₀ c₀ : K} (hbc : b₀ * c₀ = algebraMap R K π₀) (X : EndoCongruenceGMA R π₀) :
    (gmaToMatrix3AlgHom b₀ c₀ hbc X).trace = algebraMap R K (gmaTrace1 X) ∧
      secondMinorSum (gmaToMatrix3AlgHom b₀ c₀ hbc X) = algebraMap R K (gmaTrace2 X) ∧
      (gmaToMatrix3AlgHom b₀ c₀ hbc X).det = algebraMap R K (gmaDet X) ∧
      gmaDetMonoidHom X = gmaDet X := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp [gmaToMatrix3AlgHom, gmaTrace1, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]
  · simp [gmaToMatrix3AlgHom, gmaTrace2, secondMinorSum, Matrix.det_fin_two, Matrix.trace,
      Fin.sum_univ_two, ← hbc]
    ring
  · simp [gmaToMatrix3AlgHom, gmaDet, Matrix.det_fin_three, Matrix.det_fin_two, ← hbc]
    ring
/-- Every `ρ : G →* ℰ_R(π₀)ˣ` induces a `IsNewtonCubicTriple` over `R`. -/
theorem isNewtonCubic_gmaCubicTriple {G R : Type*} [Group G] [CommRing R] {π₀ : R}
    (ρ : G →* (EndoCongruenceGMA R π₀)ˣ) : IsNewtonCubicTriple (gmaCubicTriple ρ) := by
  have hbc : π₀ * (1 : R) = algebraMap R R π₀ := mul_one π₀
  let ψ : G →* Matrix (Fin 3) (Fin 3) R := (gmaToMatrix3AlgHom π₀ (1 : R) hbc).toMonoidHom.comp
    ((Units.coeHom (EndoCongruenceGMA R π₀)).comp ρ)
  have heq : gmaCubicTriple ρ = cubicOfMatrixHom ψ := CubicTraceTriple.ext
    (funext fun g ↦ (gmaInvariants_eq_matrixInvariants hbc (ρ g).1).1.symm)
    (funext fun g ↦ (gmaInvariants_eq_matrixInvariants hbc (ρ g).1).2.1.symm)
    (MonoidHom.ext fun g ↦
      show gmaDet (ρ g).1 = (ψ g).det from
        (gmaInvariants_eq_matrixInvariants hbc (ρ g).1).2.2.1.symm)
  exact heq ▸ isNewtonCubicTriple_ofMatrixHom ψ
/-- Modulo any ideal `I ⊆ R` containing `π₀`, `gmaCubicTriple ρ` splits endoscopically. -/
theorem isEndoscopicSplitMod_gmaCubic {G R : Type*} [Group G] [CommRing R] {π₀ : R}
    (I : Ideal R) (hI : π₀ ∈ I) (ρ : G →* (EndoCongruenceGMA R π₀)ˣ) :
    IsEndoscopicSplitMod I (gmaCubicTriple ρ) (quadOfGL2 (gmaResidualCuspGL2 I hI ρ))
      ((Units.coeHom (R ⧸ I)).comp (gmaResidualCharUnits I hI ρ)) := by
  have hπ : Ideal.Quotient.mk I π₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hI
  refine CubicTraceTriple.ext (funext fun g ↦ ?_) (funext fun g ↦ ?_) (MonoidHom.ext fun g ↦ ?_)
  · simp [mapCubicTriple, gmaCubicTriple, gmaTrace1, endoscopicCubicSplit, quadOfGL2,
      quadOfMatrixHom, gmaResidualCuspGL2, gmaResidualCharUnits, gmaCuspModAlgHom,
      gmaCharModAlgHom, Matrix.trace, Fin.sum_univ_two]
  · simp [mapCubicTriple, gmaCubicTriple, gmaTrace2, endoscopicCubicSplit, quadOfGL2,
      quadOfMatrixHom, gmaResidualCuspGL2, gmaResidualCharUnits, gmaCuspModAlgHom,
      gmaCharModAlgHom, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two, hπ]
  · change Ideal.Quotient.mk I (gmaDet (ρ g).1) =
      (((Ideal.Quotient.mk I).mapMatrix (ρ g).1.cusp).det) * Ideal.Quotient.mk I (ρ g).1.charEntry
    simp [gmaDet, Matrix.det_fin_two, hπ]
/-- Modulo `I ∋ π₀`, `cubicCharpoly (gmaCubicTriple ρ)` factors over `R ⧸ I`. -/
theorem charpoly_mod_eq_endoscopicSplit {G R : Type*} [Group G] [CommRing R] {π₀ : R}
    (I : Ideal R) (hI : π₀ ∈ I) (ρ : G →* (EndoCongruenceGMA R π₀)ˣ) (g : G) :
    Polynomial.map (Ideal.Quotient.mk I) (cubicCharpoly (gmaCubicTriple ρ) g) =
      quadCharpoly (quadOfGL2 (gmaResidualCuspGL2 I hI ρ)) g *
        (Polynomial.X - Polynomial.C (gmaResidualCharUnits I hI ρ g : R ⧸ I)) := by
  rw [show Polynomial.map (Ideal.Quotient.mk I) (cubicCharpoly (gmaCubicTriple ρ) g) =
      cubicCharpoly (mapCubicTriple (Ideal.Quotient.mk I) (gmaCubicTriple ρ)) g by
        simp [cubicCharpoly, mapCubicTriple],
    isEndoscopicSplitMod_gmaCubic I hI ρ, cubicCharpoly_endoscopicSplit]
  rfl
/-! ### Subsection 4: Generic-Fiber Irreducibility and Eigenvariety Minimal Primes -/

/-- Strict `3`-dimensional irreducibility of a multiplicative representation `ρ : G →* M_3(K)`. -/
@[expose] def IsIrreducibleThreeDim {G K : Type*} [Monoid G] [Field K]
    (ρ : G →* Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ W : Submodule K (Fin 3 → K), (∀ g : G, ∀ v ∈ W, (ρ g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤
/-- Elementary cuspidal `(0, 1)`-transvection invertible element `I_2 + E_{0, 1}` in `ℰ_R(π₀)ˣ`. -/
def gmaTransvCusp01Unit {R : Type*} [CommRing R] (π₀ : R) : (EndoCongruenceGMA R π₀)ˣ where
  val := ⟨Matrix.of ![![1, 1], ![0, 1]], 0, 0, 1⟩
  inv := ⟨Matrix.of ![![1, -1], ![0, 1]], 0, 0, 1⟩
  val_inv := by
    rw [gma_mul_def, gma_one_def]
    exact EndoCongruenceGMA.ext (ext_mat2 (by simp)) (funext fun _ ↦ by simp)
      (funext fun _ ↦ by simp) (by simp)
  inv_val := by
    rw [gma_mul_def, gma_one_def]
    exact EndoCongruenceGMA.ext (ext_mat2 (by simp)) (funext fun _ ↦ by simp)
      (funext fun _ ↦ by simp) (by simp)
/-- Elementary cuspidal `(1, 0)`-transvection invertible element `I_2 + E_{1, 0}` in `ℰ_R(π₀)ˣ`. -/
def gmaTransvCusp10Unit {R : Type*} [CommRing R] (π₀ : R) : (EndoCongruenceGMA R π₀)ˣ where
  val := ⟨Matrix.of ![![1, 0], ![1, 1]], 0, 0, 1⟩
  inv := ⟨Matrix.of ![![1, 0], ![-1, 1]], 0, 0, 1⟩
  val_inv := by
    rw [gma_mul_def, gma_one_def]
    exact EndoCongruenceGMA.ext (ext_mat2 (by simp)) (funext fun _ ↦ by simp)
      (funext fun _ ↦ by simp) (by simp)
  inv_val := by
    rw [gma_mul_def, gma_one_def]
    exact EndoCongruenceGMA.ext (ext_mat2 (by simp)) (funext fun _ ↦ by simp)
      (funext fun _ ↦ by simp) (by simp)
private theorem gma_upper_mul {R : Type*} [CommRing R] (π₀ : R) (i : Fin 2) (a b : R)
    (hab : b + a = 0) :
    (⟨1, Pi.single i a, 0, 1⟩ : EndoCongruenceGMA R π₀) * ⟨1, Pi.single i b, 0, 1⟩ = 1 := by
  fin_cases i
  · rw [gma_mul_def, gma_one_def]
    exact EndoCongruenceGMA.ext (Matrix.ext fun _ _ ↦ by simp)
      (funext (Fin.forall_fin_two.mpr ⟨by simp [hab], by simp⟩)) (funext fun _ ↦ by simp) (by simp)
  · rw [gma_mul_def, gma_one_def]
    exact EndoCongruenceGMA.ext (Matrix.ext fun _ _ ↦ by simp)
      (funext (Fin.forall_fin_two.mpr ⟨by simp, by simp [hab]⟩)) (funext fun _ ↦ by simp) (by simp)
private theorem gma_lower_mul {R : Type*} [CommRing R] (π₀ : R) (j : Fin 2) (a b : R)
    (hab : a + b = 0) :
    (⟨1, 0, Pi.single j a, 1⟩ : EndoCongruenceGMA R π₀) * ⟨1, 0, Pi.single j b, 1⟩ = 1 := by
  fin_cases j
  · rw [gma_mul_def, gma_one_def]
    exact EndoCongruenceGMA.ext (Matrix.ext fun _ _ ↦ by simp) (funext fun _ ↦ by simp)
      (funext (Fin.forall_fin_two.mpr ⟨by simp [hab], by simp⟩)) (by simp)
  · rw [gma_mul_def, gma_one_def]
    exact EndoCongruenceGMA.ext (Matrix.ext fun _ _ ↦ by simp) (funext fun _ ↦ by simp)
      (funext (Fin.forall_fin_two.mpr ⟨by simp, by simp [hab]⟩)) (by simp)
/-- Elementary upper-right unipotent transvection `(I_2, r e_i, 0, 1) ∈ ℰ_R(π₀)ˣ`. -/
def gmaTransvUpperUnit {R : Type*} [CommRing R] (π₀ : R) (i : Fin 2) (r : R) :
    (EndoCongruenceGMA R π₀)ˣ where
  val := ⟨1, Pi.single i r, 0, 1⟩
  inv := ⟨1, Pi.single i (-r), 0, 1⟩
  val_inv := by exact gma_upper_mul π₀ i r (-r) (neg_add_cancel r)
  inv_val := by exact gma_upper_mul π₀ i (-r) r (add_neg_cancel r)
/-- Elementary lower-left unipotent transvection `(I_2, 0, r e_j, 1) ∈ ℰ_R(π₀)ˣ`. -/
def gmaTransvLowerUnit {R : Type*} [CommRing R] (π₀ : R) (j : Fin 2) (r : R) :
    (EndoCongruenceGMA R π₀)ˣ where
  val := ⟨1, 0, Pi.single j r, 1⟩
  inv := ⟨1, 0, Pi.single j (-r), 1⟩
  val_inv := by exact gma_lower_mul π₀ j r (-r) (add_neg_cancel r)
  inv_val := by exact gma_lower_mul π₀ j (-r) r (neg_add_cancel r)
/-- Generic `GL_3(K)` group representation induced by `gmaToMatrix3AlgHom b₀ c₀ hbc`. -/
@[expose] def gmaGenericGL3Hom {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {π₀ : R}
    (b₀ c₀ : K) (hbc : b₀ * c₀ = algebraMap R K π₀) :
    (EndoCongruenceGMA R π₀)ˣ →* Matrix.GeneralLinearGroup (Fin 3) K :=
  Units.map (gmaToMatrix3AlgHom b₀ c₀ hbc).toMonoidHom
/-- Generic `M_3(K)` monoid representation induced by `gmaGenericGL3Hom b₀ c₀ hbc`. -/
@[expose] def gmaGenericMatrixHom {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {π₀ : R}
    (b₀ c₀ : K) (hbc : b₀ * c₀ = algebraMap R K π₀) :
    (EndoCongruenceGMA R π₀)ˣ →* Matrix (Fin 3) (Fin 3) K :=
  (Units.coeHom (Matrix (Fin 3) (Fin 3) K)).comp (gmaGenericGL3Hom b₀ c₀ hbc)
private theorem span_gmaUnits_aux {R K : Type*} [CommRing R] [Field K] [Algebra R K] {π₀ : R}
    {b₀ c₀ : K} (hbc : b₀ * c₀ = algebraMap R K π₀) (hπ₀ : algebraMap R K π₀ ≠ 0) :
    Submodule.span K (Set.range (gmaGenericMatrixHom b₀ c₀ hbc)) = ⊤ := by
  have hb₀ : b₀ ≠ 0 := left_ne_zero_of_mul (hbc.symm ▸ hπ₀)
  have hc₀ : c₀ ≠ 0 := right_ne_zero_of_mul (hbc.symm ▸ hπ₀)
  let ρ := gmaGenericMatrixHom b₀ c₀ hbc
  let S := Submodule.span K (Set.range ρ)
  let e01 := gmaTransvCusp01Unit π₀
  let e10 := gmaTransvCusp10Unit π₀
  have hmem : ∀ u : (EndoCongruenceGMA R π₀)ˣ, ρ u ∈ S := fun u ↦ Submodule.subset_span ⟨u, rfl⟩
  have hI3 : (1 : Matrix (Fin 3) (Fin 3) K) ∈ S := by simpa only [map_one] using hmem 1
  have hE01 : Matrix.single (0 : Fin 3) 1 (1 : K) ∈ S :=
    (show ρ e01 - 1 = Matrix.single (0 : Fin 3) 1 (1 : K) from
      ext_mat3 (by simp [e01, ρ, gmaGenericMatrixHom, gmaGenericGL3Hom, gmaToMatrix3AlgHom,
        gmaTransvCusp01Unit])) ▸ S.sub_mem (hmem _) hI3
  have hE10 : Matrix.single (1 : Fin 3) 0 (1 : K) ∈ S :=
    (show ρ e10 - 1 = Matrix.single (1 : Fin 3) 0 (1 : K) from
      ext_mat3 (by simp [e10, ρ, gmaGenericMatrixHom, gmaGenericGL3Hom, gmaToMatrix3AlgHom,
        gmaTransvCusp10Unit])) ▸ S.sub_mem (hmem _) hI3
  have hE00 : Matrix.single (0 : Fin 3) 0 (1 : K) ∈ S :=
    (show ρ (e01 * e10) - ρ e01 - ρ e10 + 1 = Matrix.single (0 : Fin 3) 0 (1 : K) by
      rw [map_mul]
      exact ext_mat3 (by simp [e01, e10, ρ, gmaGenericMatrixHom, gmaGenericGL3Hom,
        gmaToMatrix3AlgHom, gmaTransvCusp01Unit, gmaTransvCusp10Unit])) ▸
      S.add_mem (S.sub_mem (S.sub_mem (hmem _) (hmem _)) (hmem _)) hI3
  have hE11 : Matrix.single (1 : Fin 3) 1 (1 : K) ∈ S :=
    (show ρ (e10 * e01) - ρ e10 - ρ e01 + 1 = Matrix.single (1 : Fin 3) 1 (1 : K) by
      rw [map_mul]
      exact ext_mat3 (by simp [e01, e10, ρ, gmaGenericMatrixHom, gmaGenericGL3Hom,
        gmaToMatrix3AlgHom, gmaTransvCusp01Unit, gmaTransvCusp10Unit])) ▸
      S.add_mem (S.sub_mem (S.sub_mem (hmem _) (hmem _)) (hmem _)) hI3
  have hE22 : Matrix.single (2 : Fin 3) 2 (1 : K) ∈ S :=
    (show (1 : Matrix (Fin 3) (Fin 3) K) - Matrix.single (0 : Fin 3) 0 (1 : K) -
        Matrix.single (1 : Fin 3) 1 (1 : K) = Matrix.single (2 : Fin 3) 2 (1 : K) from
      ext_mat3 (by simp)) ▸ S.sub_mem (S.sub_mem hI3 hE00) hE11
  have hEup : ∀ i : Fin 2, Matrix.single (cuspIdx i) 2 (1 : K) ∈ S := fun i ↦
    (show b₀⁻¹ • (ρ (gmaTransvUpperUnit π₀ i 1) - 1) = Matrix.single (cuspIdx i) 2 (1 : K) by
      fin_cases i
      · exact ext_mat3 (by simp [ρ, cuspIdx, gmaGenericMatrixHom, gmaGenericGL3Hom,
          gmaToMatrix3AlgHom, gmaTransvUpperUnit, inv_mul_cancel₀ hb₀])
      · exact ext_mat3 (by simp [ρ, cuspIdx, gmaGenericMatrixHom, gmaGenericGL3Hom,
          gmaToMatrix3AlgHom, gmaTransvUpperUnit, inv_mul_cancel₀ hb₀])) ▸
      S.smul_mem b₀⁻¹ (S.sub_mem (hmem _) hI3)
  have hElo : ∀ j : Fin 2, Matrix.single 2 (cuspIdx j) (1 : K) ∈ S := fun j ↦
    (show c₀⁻¹ • (ρ (gmaTransvLowerUnit π₀ j 1) - 1) = Matrix.single 2 (cuspIdx j) (1 : K) by
      fin_cases j
      · exact ext_mat3 (by simp [ρ, cuspIdx, gmaGenericMatrixHom, gmaGenericGL3Hom,
          gmaToMatrix3AlgHom, gmaTransvLowerUnit, inv_mul_cancel₀ hc₀])
      · exact ext_mat3 (by simp [ρ, cuspIdx, gmaGenericMatrixHom, gmaGenericGL3Hom,
          gmaToMatrix3AlgHom, gmaTransvLowerUnit, inv_mul_cancel₀ hc₀])) ▸
      S.smul_mem c₀⁻¹ (S.sub_mem (hmem _) hI3)
  have hsingle : ∀ a b : Fin 3, Matrix.single a b (1 : K) ∈ S := by
    rw [forall_fin3, forall_fin3, forall_fin3, forall_fin3]
    exact ⟨⟨hE00, hE01, hEup 0⟩, ⟨hE10, hE11, hEup 1⟩, ⟨hElo 0, hElo 1, hE22⟩⟩
  refine eq_top_iff.mpr fun M _ ↦ ?_
  rw [show M = ∑ a : Fin 3, ∑ b : Fin 3, M a b • Matrix.single a b (1 : K) from
    ext_mat3 (by simp [Fin.sum_univ_three])]
  exact Submodule.sum_mem S fun a _ ↦ Submodule.sum_mem S fun b _ ↦
    S.smul_mem (M a b) (hsingle a b)
/-- Burnside's matrix-spanning criterion for `3`-dimensional irreducibility over `K`. -/
theorem isIrreducible_of_span_eq_top {G K : Type*} [Monoid G] [Field K]
    {ρ : G →* Matrix (Fin 3) (Fin 3) K} (hspan : Submodule.span K (Set.range ρ) = ⊤) :
    IsIrreducibleThreeDim ρ := by
  intro W hinv
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · refine Or.inr (eq_top_iff.mpr fun w _ ↦ ?_)
    rcases (Submodule.ne_bot_iff W).mp hW with ⟨v, hvW, hv0⟩
    have hj : ∃ j₀ : Fin 3, v j₀ ≠ 0 := by
      by_cases h0 : v 0 = 0
      · by_cases h1 : v 1 = 0
        · exact ⟨2, fun h2 ↦ hv0 ((funext_iff.trans forall_fin3).mpr ⟨h0, h1, h2⟩)⟩
        · exact ⟨1, h1⟩
      · exact ⟨0, h0⟩
    rcases hj with ⟨j₀, hj₀⟩
    have hact : ∀ M ∈ Submodule.span K (Set.range ρ), M.mulVec v ∈ W := fun M hM ↦
      Submodule.span_induction (fun _ ⟨g, hg⟩ ↦ hg ▸ hinv g v hvW) (by simp)
        (fun M₁ M₂ _ _ h₁ h₂ ↦ Matrix.add_mulVec M₁ M₂ v ▸ W.add_mem h₁ h₂)
        (fun c M₁ _ h₁ ↦ Matrix.smul_mulVec c M₁ v ▸ W.smul_mem c h₁) hM
    let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦ if j = j₀ then w i * (v j₀)⁻¹ else 0
    have hMv : M.mulVec v = w := by
      ext i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single j₀ (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp [mul_assoc, inv_mul_cancel₀ hj₀]
    exact hMv ▸ hact M (hspan ▸ Submodule.mem_top)
/-- Strictly irreducible `ρ : G →* M_3(K)` admits no invariant subspace of dimension `1` or `2`. -/
theorem not_finrank_one_or_two_of_irred {G K : Type*} [Monoid G] [Field K]
    {ρ : G →* Matrix (Fin 3) (Fin 3) K} (hirr : IsIrreducibleThreeDim ρ)
    (W : Submodule K (Fin 3 → K)) [hfd : FiniteDimensional K W]
    (hinv : ∀ g : G, ∀ v ∈ W, (ρ g).mulVec v ∈ W) :
    Module.finrank K W ≠ 1 ∧ Module.finrank K W ≠ 2 := by
  have htop : Module.finrank K (⊤ : Submodule K (Fin 3 → K)) = 3 := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hne : ∀ (hpos : 0 < Module.finrank K W), W ≠ ⊥ := fun hpos hbot ↦ by
    rcases (@Module.finrank_pos_iff K W _ _ _ _ hfd).mp hpos with ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩
    rw [hbot] at hu hv
    exact huv (Subtype.ext
      ((Submodule.mem_bot K).mp hu |>.trans ((Submodule.mem_bot K).mp hv).symm))
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [(hirr W hinv).resolve_left (hne (by omega))] at h1
    omega
  · rw [(hirr W hinv).resolve_left (hne (by omega))] at h2
    omega
/-- GMA spanning dichotomy: `span_K(𝒜_{2, 1}(B, C)) = M_3(K) ↔ endoReducibilityIdeal R B C ≠ ⊥`. -/
theorem span_u3SubalgebraGMA_eq_top_iff {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (B C : Submodule R K)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ LinearMap.range (Algebra.linearMap R K)) :
    Submodule.span K (u3SubalgebraGMA R B C hBC : Set (Matrix (Fin 3) (Fin 3) K)) = ⊤ ↔
      endoReducibilityIdeal R B C ≠ ⊥ := by
  refine ⟨fun hspan hbot ↦ ?_, fun hJ ↦ ?_⟩
  · have hB : B ≠ ⊥ := fun hB0 ↦ one_ne_zero (α := K) <| by
      have h02 : ∀ M ∈ Submodule.span K
          (u3SubalgebraGMA R B C hBC : Set (Matrix (Fin 3) (Fin 3) K)), M 0 2 = 0 := fun M hM ↦
        Submodule.span_induction (fun N hN ↦ (Submodule.mem_bot R).mp (hB0 ▸ hN.2.1 0)) rfl
          (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hM
      simpa using h02 (Matrix.single 0 2 (1 : K)) (hspan ▸ Submodule.mem_top)
    have hC : C ≠ ⊥ := fun hC0 ↦ one_ne_zero (α := K) <| by
      have h20 : ∀ M ∈ Submodule.span K
          (u3SubalgebraGMA R B C hBC : Set (Matrix (Fin 3) (Fin 3) K)), M 2 0 = 0 := fun M hM ↦
        Submodule.span_induction (fun N hN ↦ (Submodule.mem_bot R).mp (hC0 ▸ hN.2.2.1 0)) rfl
          (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hM
      simpa using h20 (Matrix.single 2 0 (1 : K)) (hspan ▸ Submodule.mem_top)
    rcases (Submodule.ne_bot_iff B).mp hB with ⟨b₀, hb₀B, hb₀0⟩
    rcases (Submodule.ne_bot_iff C).mp hC with ⟨c₀, hc₀C, hc₀0⟩
    rcases hBC b₀ hb₀B c₀ hc₀C with ⟨r, hr⟩
    have hrJ : r ∈ endoReducibilityIdeal R B C := (mem_endoReducibilityIdeal_iff B C r).mpr
      (hr.symm ▸ Submodule.subset_span ⟨b₀, hb₀B, c₀, hc₀C, rfl⟩)
    have hr0 : r = 0 := (Submodule.mem_bot R).mp (hbot ▸ hrJ)
    rw [hr0] at hr
    exact mul_ne_zero hb₀0 hc₀0 (by simpa using hr.symm)
  · rcases (Submodule.ne_bot_iff _).mp hJ with ⟨r, hrJ, hr0⟩
    have hkr0 : algebraMap R K r ≠ 0 := fun h0 ↦ hr0 (hinj (h0.trans (map_zero _).symm))
    have hB : B ≠ ⊥ := fun hB0 ↦ by
      have hle : Submodule.span R (Set.image2 (· * ·) (B : Set K) (C : Set K)) ≤ ⊥ :=
        Submodule.span_le.mpr fun _ ⟨b, hb, _, _, hbc'⟩ ↦
          (Submodule.mem_bot R).mpr (by simpa [(Submodule.mem_bot R).mp (hB0 ▸ hb)] using hbc'.symm)
      exact hkr0 ((Submodule.mem_bot R).mp (hle hrJ))
    have hC : C ≠ ⊥ := fun hC0 ↦ by
      have hle : Submodule.span R (Set.image2 (· * ·) (B : Set K) (C : Set K)) ≤ ⊥ :=
        Submodule.span_le.mpr fun _ ⟨_, _, c, hc, hbc'⟩ ↦
          (Submodule.mem_bot R).mpr (by simpa [(Submodule.mem_bot R).mp (hC0 ▸ hc)] using hbc'.symm)
      exact hkr0 ((Submodule.mem_bot R).mp (hle hrJ))
    rcases (Submodule.ne_bot_iff B).mp hB with ⟨b₀, hb₀B, hb₀0⟩
    rcases (Submodule.ne_bot_iff C).mp hC with ⟨c₀, hc₀C, hc₀0⟩
    rcases hBC b₀ hb₀B c₀ hc₀C with ⟨π₀, hπ₀⟩
    have hbc : b₀ * c₀ = algebraMap R K π₀ := hπ₀.symm
    have hsub : Set.range (gmaGenericMatrixHom b₀ c₀ hbc) ⊆
        (u3SubalgebraGMA R B C hBC : Set (Matrix (Fin 3) (Fin 3) K)) := by
      rintro _ ⟨u, rfl⟩
      exact gmaToMatrix3_mem_subalgebra hBC hb₀B hc₀C hbc u.1
    exact top_unique (span_gmaUnits_aux hbc (hbc ▸ mul_ne_zero hb₀0 hc₀0) ▸
      Submodule.span_mono hsub)
/-- Over reduced `R`, if `endoReducibilityIdeal R B C ≠ ⊥`, some `η ∈ minimalPrimes R` avoids it. -/
theorem minimalPrime_not_le_of_ne_bot {R K : Type*} [CommRing R] [IsReduced R] [CommRing K]
    [Algebra R K] {B C : Submodule R K} (hJ : endoReducibilityIdeal R B C ≠ ⊥) :
    ∃ η ∈ minimalPrimes R, ¬ endoReducibilityIdeal R B C ≤ η := by
  by_cases hex : ∃ η ∈ minimalPrimes R, ¬ endoReducibilityIdeal R B C ≤ η
  · exact hex
  · exfalso
    rcases (Submodule.ne_bot_iff _).mp hJ with ⟨x, hxJ, hx0⟩
    have hmem : x ∈ sInf (minimalPrimes R) :=
      Ideal.mem_sInf.mpr fun η hη ↦ (Classical.not_not.mp fun hnle ↦ hex ⟨η, hη, hnle⟩) hxJ
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
    rcases hmem with ⟨n, hn⟩
    exact hx0 (IsNilpotent.eq_zero ⟨n, Ideal.mem_bot.mp hn⟩)
/-- All four elementary GMA transvection generators map to unimodular matrices under `GL_3(K)`. -/
theorem det_gmaTransv_genericGL3 {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {π₀ : R} {b₀ c₀ : K} (hbc : b₀ * c₀ = algebraMap R K π₀) (i : Fin 2) (r : R) :
    ((gmaGenericGL3Hom b₀ c₀ hbc (gmaTransvCusp01Unit π₀) : Matrix (Fin 3) (Fin 3) K)).det = 1 ∧
      ((gmaGenericGL3Hom b₀ c₀ hbc (gmaTransvCusp10Unit π₀) : Matrix (Fin 3) (Fin 3) K)).det = 1 ∧
      ((gmaGenericGL3Hom b₀ c₀ hbc (gmaTransvUpperUnit π₀ i r)).1).det = 1 ∧
      ((gmaGenericGL3Hom b₀ c₀ hbc (gmaTransvLowerUnit π₀ i r)).1).det = 1 := by
  refine ⟨(gmaInvariants_eq_matrixInvariants hbc (gmaTransvCusp01Unit π₀).1).2.2.1.trans
      (by simp [gmaDet, gmaTransvCusp01Unit, Matrix.det_fin_two]),
    (gmaInvariants_eq_matrixInvariants hbc (gmaTransvCusp10Unit π₀).1).2.2.1.trans
      (by simp [gmaDet, gmaTransvCusp10Unit, Matrix.det_fin_two]), ?_, ?_⟩
  · fin_cases i
    · exact (gmaInvariants_eq_matrixInvariants hbc (gmaTransvUpperUnit π₀ 0 r).1).2.2.1.trans
        (by simp [gmaDet, gmaTransvUpperUnit])
    · exact (gmaInvariants_eq_matrixInvariants hbc (gmaTransvUpperUnit π₀ 1 r).1).2.2.1.trans
        (by simp [gmaDet, gmaTransvUpperUnit])
  · fin_cases i
    · exact (gmaInvariants_eq_matrixInvariants hbc (gmaTransvLowerUnit π₀ 0 r).1).2.2.1.trans
        (by simp [gmaDet, gmaTransvLowerUnit])
    · exact (gmaInvariants_eq_matrixInvariants hbc (gmaTransvLowerUnit π₀ 1 r).1).2.2.1.trans
        (by simp [gmaDet, gmaTransvLowerUnit])
/-- If `b₀ * c₀ = algebraMap R K π₀ ≠ 0` in a field `K`, `gmaGenericMatrixHom` spans `M_3(K)`. -/
theorem span_gmaUnits_eq_top {R K : Type*} [CommRing R] [Field K] [Algebra R K] {π₀ : R}
    {b₀ c₀ : K} (hbc : b₀ * c₀ = algebraMap R K π₀) (hπ₀ : algebraMap R K π₀ ≠ 0) :
    Submodule.span K (Set.range (gmaGenericMatrixHom b₀ c₀ hbc)) = ⊤ := span_gmaUnits_aux hbc hπ₀
/-- If `b₀ * c₀ = algebraMap R K π₀ ≠ 0` in a field `K`, `gmaGenericMatrixHom` is irreducible. -/
theorem isIrreducible_gmaGenericMatrixHom {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {π₀ : R} {b₀ c₀ : K} (hbc : b₀ * c₀ = algebraMap R K π₀) (hπ₀ : algebraMap R K π₀ ≠ 0) :
    IsIrreducibleThreeDim (gmaGenericMatrixHom b₀ c₀ hbc) :=
  isIrreducible_of_span_eq_top (span_gmaUnits_eq_top hbc hπ₀)
/-- Bellaïche–Chenevier `U(3)` endoscopic congruence theorem. -/
theorem bellaiche_chenevier_u3_congruence {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) {π₀ : R} (hπ₀ : π₀ ≠ 0)
    (I : Ideal R) (hItop : I ≠ ⊤) (hI : π₀ ∈ I) :
    Nontrivial (R ⧸ I) ∧
      IsIrreducibleThreeDim (gmaGenericMatrixHom (algebraMap R K π₀) (1 : K) (mul_one _)) ∧
      IsEndoscopicSplitMod I (gmaCubicTriple (MonoidHom.id (EndoCongruenceGMA R π₀)ˣ))
        (quadOfGL2 (gmaResidualCuspGL2 I hI (MonoidHom.id (EndoCongruenceGMA R π₀)ˣ)))
        ((Units.coeHom (R ⧸ I)).comp
          (gmaResidualCharUnits I hI (MonoidHom.id (EndoCongruenceGMA R π₀)ˣ))) :=
  ⟨Ideal.Quotient.nontrivial_iff.mpr hItop, isIrreducible_gmaGenericMatrixHom (mul_one _)
      (fun h0 ↦ hπ₀ (hinj (h0.trans (map_zero _).symm))),
    isEndoscopicSplitMod_gmaCubic I hI (MonoidHom.id _)⟩
/-! ### Subsection 5: Internal Arithmetic Ground Realizations and Sharpness Witnesses -/

section PrivateGroundWitnesses

private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private def picardSigU21 : UnitaryArchSig := oddQuasiSplitSig 1
private def definiteSigU3 : UnitaryArchSig := definiteSig 3
private def quasiSplitSigU11 : UnitaryArchSig := evenQuasiSplitSig 1
private def compactSigU20 : UnitaryArchSig := definiteSig 2
example : picardSigU21.posDim = 2 ∧ picardSigU21.negDim = 1 ∧
    definiteSigU3.posDim = 3 ∧ definiteSigU3.negDim = 0 := ⟨rfl, rfl, rfl, rfl⟩
example : IsFixedRankSig 3 picardSigU21 ∧ IsFixedRankSig 3 definiteSigU3 :=
  ⟨isFixedRankSig_oddQuasiSplit 1, isFixedRankSig_definiteSig 3⟩
example : landherrDetSign picardSigU21 = -1 ∧
    landherrDetSign definiteSigU3 = 1 ∧ relKottwitzSign picardSigU21 definiteSigU3 = 1 :=
  ⟨rfl, rfl, relKottwitzSign_odd_eq_one 1 (isFixedRankSig_definiteSig 3)⟩
example :
    IsUnitaryRespecting (hermitianDiagForm ℤ picardSigU21)
      (Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]]) := ext_mat3 rfl
example :
    rogawskiMultiplicity (-1 : ℤˣ) ![-1, 1, 1] = 1 ∧
      rogawskiMultiplicity (-1 : ℤˣ) (flipPlaceSign 1 (flipPlaceSign 0 ![-1, 1, 1])) = 1 :=
  ⟨(rogawskiMultiplicity_eq_one_iff _ _).mpr (Fin.prod_univ_three _),
   (rogawskiMultiplicity_flip_pair _ _ _ _).trans
     ((rogawskiMultiplicity_eq_one_iff _ _).mpr (Fin.prod_univ_three _))⟩
private def congruenceIdealThree : Ideal ℤ := Ideal.span {(3 : ℤ)}
private def congruenceIdealFive : Ideal ℤ := Ideal.span {(5 : ℤ)}
private instance instIsPrimeCongruenceThree : Ideal.IsPrime congruenceIdealThree :=
  (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr Nat.prime_three)
private def upperFracThree : Submodule ℤ ℚ := Submodule.span ℤ {((1 : ℚ) / 5)}
private def lowerFracThree : Submodule ℤ ℚ := Submodule.span ℤ {(15 : ℚ)}
example : endoReducibilityIdeal ℤ upperFracThree lowerFracThree = congruenceIdealThree := by
  ext r
  rw [mem_endoReducibilityIdeal_iff, congruenceIdealThree, Ideal.mem_span_singleton]
  refine ⟨fun hr ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hle : Submodule.span ℤ
        (Set.image2 (· * ·) (upperFracThree : Set ℚ) (lowerFracThree : Set ℚ)) ≤
        Submodule.span ℤ {(3 : ℚ)} := Submodule.span_le.mpr fun _ ⟨b, hb, c, hc, hbc⟩ ↦ by
      rcases Submodule.mem_span_singleton.mp hb with ⟨m, rfl⟩
      rcases Submodule.mem_span_singleton.mp hc with ⟨n, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨m * n, ?_⟩
      rw [← hbc]
      push_cast
      ring
    rcases Submodule.mem_span_singleton.mp (hle hr) with ⟨k, hk⟩
    have hq : ((3 * k : ℤ) : ℚ) = (r : ℚ) := by simpa [zsmul_eq_mul, mul_comm] using hk
    exact ⟨k, by exact_mod_cast hq.symm⟩
  · subst hk
    have hmem : (3 : ℚ) ∈ Set.image2 (· * ·) (upperFracThree : Set ℚ) (lowerFracThree : Set ℚ) :=
      ⟨(1 : ℚ) / 5, Submodule.subset_span (Set.mem_singleton _),
        15, Submodule.subset_span (Set.mem_singleton _), by norm_num⟩
    simpa [zsmul_eq_mul, mul_comm] using Submodule.smul_mem
      (Submodule.span ℤ (Set.image2 (· * ·) (upperFracThree : Set ℚ) (lowerFracThree : Set ℚ)))
      k (Submodule.subset_span hmem)
private def groundGMAElemThree : EndoCongruenceGMA ℤ 3 :=
  ⟨.of ![![1, 1], ![0, 1]], ![1, 0], ![0, 1], 2⟩
private def groundGMAElemFive : EndoCongruenceGMA ℤ 5 :=
  ⟨.of ![![2, 1], ![1, 1]], ![2, 1], ![1, 1], 3⟩
example : groundGMAElemThree.cusp 0 1 = 1 ∧ groundGMAElemThree.upper 0 = 1 ∧
    groundGMAElemFive.lower 1 = 1 ∧ groundGMAElemFive.charEntry = 3 := ⟨rfl, rfl, rfl, rfl⟩
example :
    gmaCuspModAlgHom congruenceIdealThree (Ideal.mem_span_singleton_self 3)
        groundGMAElemThree 0 1 = 1 ∧
      gmaCharModAlgHom congruenceIdealFive (Ideal.mem_span_singleton_self 5)
        groundGMAElemFive = 3 := ⟨rfl, rfl⟩
private noncomputable def groundCuspPairMod3 :
    QuadraticTracePair (EndoCongruenceGMA ℤ 3)ˣ (ℤ ⧸ congruenceIdealThree) :=
  quadOfGL2 (gmaResidualCuspGL2 congruenceIdealThree (Ideal.mem_span_singleton_self 3) (.id _))
private noncomputable def groundCuspPairMod5 :
    QuadraticTracePair (EndoCongruenceGMA ℤ 5)ˣ (ℤ ⧸ congruenceIdealFive) :=
  quadOfGL2 (gmaResidualCuspGL2 congruenceIdealFive (Ideal.mem_span_singleton_self 5) (.id _))
example :
    groundCuspPairMod3.trace (gmaTransvCusp01Unit 3) = 2 ∧
      groundCuspPairMod3.detHom (gmaTransvCusp01Unit 3) = 1 ∧
      groundCuspPairMod5.trace (gmaTransvCusp10Unit 5) = 2 ∧
      groundCuspPairMod5.detHom (gmaTransvCusp10Unit 5) = 1 := by
  refine ⟨?_, by simp [groundCuspPairMod3, quadOfGL2, quadOfMatrixHom, gmaResidualCuspGL2,
      gmaCuspModAlgHom, gmaTransvCusp01Unit, Matrix.det_fin_two], ?_, by simp [groundCuspPairMod5,
      quadOfGL2, quadOfMatrixHom, gmaResidualCuspGL2, gmaCuspModAlgHom, gmaTransvCusp10Unit,
      Matrix.det_fin_two]⟩
  · simp only [groundCuspPairMod3, quadOfGL2, quadOfMatrixHom, gmaResidualCuspGL2,
      gmaCuspModAlgHom, gmaTransvCusp01Unit, Matrix.trace, Fin.sum_univ_two]
    norm_num
  · simp only [groundCuspPairMod5, quadOfGL2, quadOfMatrixHom, gmaResidualCuspGL2,
      gmaCuspModAlgHom, gmaTransvCusp10Unit, Matrix.trace, Fin.sum_univ_two]
    norm_num
example : IsQuadraticPseudorep groundCuspPairMod3 := isQuadraticPseudorep_ofGL2 _
example : IsQuadraticPseudorep groundCuspPairMod5 := isQuadraticPseudorep_ofGL2 _
private def groundCubicTripleThree : CubicTraceTriple (EndoCongruenceGMA ℤ 3)ˣ ℤ :=
  gmaCubicTriple (.id _)
private def groundCubicTripleFive : CubicTraceTriple (EndoCongruenceGMA ℤ 5)ˣ ℤ :=
  gmaCubicTriple (.id _)
example : groundCubicTripleThree.trace1 (gmaTransvCusp01Unit 3) = 3 ∧
    groundCubicTripleThree.trace2 (gmaTransvCusp01Unit 3) = 3 ∧
    groundCubicTripleFive.detHom (gmaTransvCusp10Unit 5) = 1 := ⟨rfl, rfl, rfl⟩
example :
    IsIrreducibleThreeDim (gmaGenericMatrixHom ((1 : ℚ) / 5) (15 : ℚ)
        (by norm_num : (1 : ℚ) / 5 * 15 = algebraMap ℤ ℚ 3)) ∧
      IsEndoscopicSplitMod congruenceIdealThree groundCubicTripleThree groundCuspPairMod3
        ((Units.coeHom (ℤ ⧸ congruenceIdealThree)).comp (gmaResidualCharUnits congruenceIdealThree
          (Ideal.mem_span_singleton_self 3) (.id _))) :=
  ⟨isIrreducible_gmaGenericMatrixHom _ (by norm_num),
    isEndoscopicSplitMod_gmaCubic congruenceIdealThree (Ideal.mem_span_singleton_self 3) (.id _)⟩
example :
    IsIrreducibleThreeDim (gmaGenericMatrixHom ((1 : ℚ) / 7) (35 : ℚ)
        (by norm_num : (1 : ℚ) / 7 * 35 = algebraMap ℤ ℚ 5)) ∧
      IsEndoscopicSplitMod congruenceIdealFive groundCubicTripleFive groundCuspPairMod5
        ((Units.coeHom (ℤ ⧸ congruenceIdealFive)).comp (gmaResidualCharUnits congruenceIdealFive
          (Ideal.mem_span_singleton_self 5) (.id _))) :=
  ⟨isIrreducible_gmaGenericMatrixHom _ (by norm_num),
    isEndoscopicSplitMod_gmaCubic congruenceIdealFive (Ideal.mem_span_singleton_self 5) (.id _)⟩
example :
    ∃ h3m : (3 : Localization.AtPrime congruenceIdealThree) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime congruenceIdealThree),
      Nontrivial (Localization.AtPrime congruenceIdealThree ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime congruenceIdealThree)) ∧
        IsIrreducibleThreeDim (gmaGenericMatrixHom
          (algebraMap (Localization.AtPrime congruenceIdealThree)
            (FractionRing (Localization.AtPrime congruenceIdealThree)) 3) 1 (mul_one _)) ∧
        IsEndoscopicSplitMod (IsLocalRing.maximalIdeal (Localization.AtPrime congruenceIdealThree))
          (gmaCubicTriple (.id (EndoCongruenceGMA (Localization.AtPrime congruenceIdealThree) 3)ˣ))
          (quadOfGL2 (gmaResidualCuspGL2 _ h3m (.id _)))
          ((Units.coeHom _).comp (gmaResidualCharUnits _ h3m (.id _))) := by
  have h3m : (3 : Localization.AtPrime congruenceIdealThree) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime congruenceIdealThree) :=
    (IsLocalRing.mem_maximalIdeal (3 : Localization.AtPrime congruenceIdealThree)).mpr
      (mem_nonunits_iff.mpr fun hu ↦ by
        let φ : Localization.AtPrime congruenceIdealThree →+* ZMod 3 :=
          IsLocalization.lift (M := congruenceIdealThree.primeCompl) (g := Int.castRingHom (ZMod 3))
            fun y ↦ by
              have hy3 : ¬ (3 : ℤ) ∣ y.1 := fun hdvd ↦ y.2 (Ideal.mem_span_singleton.mpr hdvd)
              have hne : (Int.castRingHom (ZMod 3) y.1 : ZMod 3) ≠ 0 := by
                simp only [Int.coe_castRingHom, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
                exact hy3
              exact isUnit_iff_ne_zero.mpr hne
        have h0 : φ 3 = 0 := by
          rw [show (3 : Localization.AtPrime congruenceIdealThree) =
            algebraMap ℤ (Localization.AtPrime congruenceIdealThree) 3 by simp,
            IsLocalization.lift_eq]
          rfl
        exact not_isUnit_zero (h0 ▸ hu.map φ))
  have h3ne : (3 : Localization.AtPrime congruenceIdealThree) ≠ 0 := fun h0 ↦ by
    have hinj := IsLocalization.injective (Localization.AtPrime congruenceIdealThree)
      congruenceIdealThree.primeCompl_le_nonZeroDivisors
    have h3z : (3 : ℤ) = 0 := hinj (by simpa using h0)
    omega
  exact ⟨h3m, bellaiche_chenevier_u3_congruence
    (IsFractionRing.injective (Localization.AtPrime congruenceIdealThree)
      (FractionRing (Localization.AtPrime congruenceIdealThree)))
    h3ne (IsLocalRing.maximalIdeal _)
    (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime congruenceIdealThree)).ne_top h3m⟩
private def charThreePosCubic : CubicTraceTriple (Multiplicative ℕ) (ZMod 3) := cubicOfMatrixHom
  { toFun g := (Matrix.of ![![(0 : ZMod 3), 0, 1], ![1, 0, 0], ![0, 1, 0]]) ^ g.toAdd
    map_one' := pow_zero _
    map_mul' g h := pow_add _ g.toAdd h.toAdd }
private def charThreeNegCubic : CubicTraceTriple (Multiplicative ℕ) (ZMod 3) := cubicOfMatrixHom
  { toFun g := (Matrix.of ![![(0 : ZMod 3), 0, -1], ![1, 0, 0], ![0, 1, 0]]) ^ g.toAdd
    map_one' := pow_zero _
    map_mul' g h := pow_add _ g.toAdd h.toAdd }
example : IsNewtonCubicTriple charThreePosCubic ∧ IsNewtonCubicTriple charThreeNegCubic :=
  ⟨isNewtonCubicTriple_ofMatrixHom _, isNewtonCubicTriple_ofMatrixHom _⟩
example :
    relKottwitzSign quasiSplitSigU11 quasiSplitSigU11 = 1 ∧
      relKottwitzSign quasiSplitSigU11 compactSigU20 = -1 ∧
      relKottwitzSign quasiSplitSigU11 compactSigU20 ≠ 1 := ⟨rfl, rfl, fun h ↦ nomatch h⟩
example {r : ℕ} (εGlob : ℤˣ) (ε : Fin r → ℤˣ) (i : Fin r)
    (hm : rogawskiMultiplicity εGlob ε = 1) :
    rogawskiMultiplicity εGlob (flipPlaceSign i ε) = 0 := by
  have hprod : (∏ k : Fin r, ε k) = εGlob := (rogawskiMultiplicity_eq_one_iff εGlob ε).mp hm
  unfold rogawskiMultiplicity
  rw [prod_flipPlaceSign, hprod]
  have hne : -εGlob ≠ εGlob :=
    (Int.units_eq_one_or εGlob).elim (fun h ↦ h ▸ fun hc ↦ nomatch hc)
      (fun h ↦ h ▸ fun hc ↦ nomatch hc)
  simp [hne]
example {G K : Type*} [Monoid G] [Field K] (B : Submodule K K)
    (ρ : G →* Matrix (Fin 3) (Fin 3) K)
    (hρ : ∀ g : G, ρ g ∈ u3SubalgebraGMA K B ⊥ (fun _ _ c hc ↦ by
      rw [(Submodule.mem_bot K).mp hc, mul_zero]
      exact Submodule.zero_mem _)) :
    Submodule.span K (u3SubalgebraGMA K B ⊥ (fun _ _ c hc ↦ by
        rw [(Submodule.mem_bot K).mp hc, mul_zero]
        exact Submodule.zero_mem _) : Set (Matrix (Fin 3) (Fin 3) K)) ≠ ⊤ ∧
      ¬ IsIrreducibleThreeDim ρ := by
  refine ⟨fun hspan ↦ (span_u3SubalgebraGMA_eq_top_iff Function.injective_id B ⊥ _).mp hspan ?_,
      fun hirr ↦ ?_⟩
  · have hle : Submodule.span K (Set.image2 (· * ·) (B : Set K) ((⊥ : Submodule K K) : Set K)) ≤
        ⊥ := Submodule.span_le.mpr fun _ ⟨_, _, c, hc, hbc⟩ ↦
      (Submodule.mem_bot K).mpr (by simpa [(Submodule.mem_bot K).mp hc] using hbc.symm)
    exact eq_bot_iff.mpr fun r hr ↦ (Submodule.mem_bot K).mpr ((Submodule.mem_bot K).mp (hle hr))
  · let W : Submodule K (Fin 3 → K) :=
      { carrier := {v | v 2 = 0}
        add_mem' {u v} hu hv := show u 2 + v 2 = 0 by rw [hu, hv, add_zero]
        zero_mem' := rfl
        smul_mem' c {v} hv := show c * v 2 = 0 by rw [hv, mul_zero] }
    have hinv : ∀ g : G, ∀ v ∈ W, (ρ g).mulVec v ∈ W := fun g v hv ↦ by
      change ((ρ g).mulVec v) 2 = 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h20 : ρ g 2 0 = 0 := (Submodule.mem_bot K).mp ((hρ g).2.2.1 0)
      have h21 : ρ g 2 1 = 0 := (Submodule.mem_bot K).mp ((hρ g).2.2.1 1)
      rw [h20, h21, show v 2 = 0 from hv]
      ring
    rcases hirr W hinv with hbot | htop
    · have hv : (![(1 : K), 0, 0] : Fin 3 → K) ∈ W := rfl
      have hv0 : (![(1 : K), 0, 0] : Fin 3 → K) ∈ (⊥ : Submodule K (Fin 3 → K)) := hbot ▸ hv
      exact one_ne_zero (congrFun ((Submodule.mem_bot K).mp hv0) 0)
    · have hw : (![(0 : K), 0, 1] : Fin 3 → K) ∈ W := eq_top_iff.mp htop Submodule.mem_top
      exact one_ne_zero hw
example :
    ((Ideal.Quotient.mk congruenceIdealFive).mapMatrix
        ((gmaTransvUpperUnit (3 : ℤ) 0 1 * gmaTransvLowerUnit (3 : ℤ) 0 1 :
          (EndoCongruenceGMA ℤ 3)ˣ).1.cusp)) 0 0 ≠
      (((Ideal.Quotient.mk congruenceIdealFive).mapMatrix (gmaTransvUpperUnit (3 : ℤ) 0 1).1.cusp) *
        ((Ideal.Quotient.mk congruenceIdealFive).mapMatrix
          (gmaTransvLowerUnit (3 : ℤ) 0 1).1.cusp)) 0 0 := by
  intro heq
  have hlhs : ((gmaTransvUpperUnit (3 : ℤ) 0 1 * gmaTransvLowerUnit (3 : ℤ) 0 1 :
      (EndoCongruenceGMA ℤ 3)ˣ).1.cusp) 0 0 = 4 := by
    rw [Units.val_mul, gma_mul_def]
    simp only [gmaTransvUpperUnit, gmaTransvLowerUnit, mul_one, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.of_apply, Pi.single_eq_same]
    norm_num
  have hrhs : (((Ideal.Quotient.mk congruenceIdealFive).mapMatrix
      (gmaTransvUpperUnit (3 : ℤ) 0 1).1.cusp) * ((Ideal.Quotient.mk congruenceIdealFive).mapMatrix
        (gmaTransvLowerUnit (3 : ℤ) 0 1).1.cusp)) 0 0 =
      Ideal.Quotient.mk congruenceIdealFive 1 := by
    simp [gmaTransvUpperUnit, gmaTransvLowerUnit]
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, hlhs, hrhs, Ideal.Quotient.eq] at heq
  rcases Ideal.mem_span_singleton.mp heq with ⟨k, hk⟩
  omega
example :
    charThreePosCubic.trace1 = charThreeNegCubic.trace1 ∧
      charThreePosCubic.trace2 = charThreeNegCubic.trace2 ∧
      charThreePosCubic.detHom (Multiplicative.ofAdd 1) ≠
        charThreeNegCubic.detHom (Multiplicative.ofAdd 1) := by
  let Mpos : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  let Mneg : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of ![![0, 0, -1], ![1, 0, 0], ![0, 1, 0]]
  have hp2 : Mpos ^ 2 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
    rw [sq]
    exact ext_mat3 (by simp [Mpos, Matrix.mul_apply, Fin.sum_univ_three])
  have hn2 : Mneg ^ 2 = Matrix.of ![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]] := by
    rw [sq]
    exact ext_mat3 (by simp [Mneg, Matrix.mul_apply, Fin.sum_univ_three])
  have hpos3 : Mpos ^ 3 = 1 := by
    rw [pow_succ, hp2]
    exact ext_mat3 (by simp [Mpos, Matrix.mul_apply, Fin.sum_univ_three])
  have hneg3 : Mneg ^ 3 = -1 := by
    rw [pow_succ, hn2]
    exact ext_mat3 (by simp [Mneg, Matrix.mul_apply, Fin.sum_univ_three])
  have hzero : ∀ n : ℕ, (Mpos ^ n).trace = 0 ∧ (Mneg ^ n).trace = 0 ∧
      secondMinorSum (Mpos ^ n) = 0 ∧ secondMinorSum (Mneg ^ n) = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        simp only [pow_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
          and_self, and_self_left]
        exact ⟨rfl, rfl⟩
      | 1 => simp [Mpos, Mneg, secondMinorSum, Matrix.trace, Fin.sum_univ_three]
      | 2 => simp [hp2, hn2, secondMinorSum, Matrix.trace, Fin.sum_univ_three]
      | m + 3 =>
        rcases ih m (by omega) with ⟨htp, htn, hsp, hsn⟩
        have hp : Mpos ^ (m + 3) = Mpos ^ m := by rw [pow_add, hpos3, mul_one]
        have hn : Mneg ^ (m + 3) = -(Mneg ^ m) := by rw [pow_add, hneg3, mul_neg_one]
        have hsm_neg : secondMinorSum (-(Mneg ^ m)) = secondMinorSum (Mneg ^ m) := by
          simp only [secondMinorSum, Matrix.neg_apply]
          ring
        exact ⟨hp ▸ htp, hn ▸ (by simp [htn]), hp ▸ hsp, hn ▸ (hsm_neg.trans hsn)⟩
  refine ⟨funext fun g ↦ (hzero (Multiplicative.toAdd g)).1.trans
      (hzero (Multiplicative.toAdd g)).2.1.symm,
    funext fun g ↦ (hzero (Multiplicative.toAdd g)).2.2.1.trans
      (hzero (Multiplicative.toAdd g)).2.2.2.symm, fun h ↦
        absurd (by simpa [charThreePosCubic, charThreeNegCubic, cubicOfMatrixHom,
          Matrix.det_fin_three] using h : (1 : ZMod 3) = -1)
          (fun hc ↦ nomatch congrArg ZMod.val hc)⟩

end PrivateGroundWitnesses

end PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3
