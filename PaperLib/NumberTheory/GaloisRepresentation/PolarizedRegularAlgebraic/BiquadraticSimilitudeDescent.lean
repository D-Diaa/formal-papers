/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.AdelicSatake
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SimilitudeCarriers
public import PaperLib.NumberTheory.GaloisRepresentation.CompatibleSystem
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import PaperLib.NumberTheory.Chebotarev.Representation
import PaperLib.RingTheory.Frobenius.Arithmetic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction

/-!
# Biquadratic CM Base-Change Similitude Peeling and Satake Polynomial Descent

Under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), this module develops
the polynomial reversal dictionary between inverse Satake Euler polynomials
$\prod_{j=0}^{n-1} (1 - \beta_j X)$ (`AutomorphicForm.unramifiedSatakeInvPoly` and
`Matrix.charpolyRev`) and monic characteristic polynomials $\det(X I_n - M)$ (`Matrix.charpoly`),
together with the Clozel--Harris--Taylor (2008, §4.3), Shin (2011, §6), and Chenevier--Harris
(2013, §§1--3) biquadratic CM similitude character-untwisting and Clifford sign-pinning descent
theorems:

1. **Satake inverse Euler polynomials and characteristic-polynomial reversal bridges**:
   `PaperLib.eulerInvPoly`, unit-evaluation reciprocity `(P.reflect n).eval u = u^n * P.eval u⁻¹`
   (`PaperLib.eval_reflect_unit`), involutive reflection between `Matrix.charpolyRev` and
   `Matrix.charpoly` (`PaperLib.reflect_charpolyRev_matrix`), factorization of
   `(unramifiedSatakeInvPoly β).reflect n` into linear factors `∏ j, (X - C (β j))`, root
   characterizations and multiset root formulas (`PaperLib.roots_reflect_unramifiedSatakeInvPoly`),
   and exact trace (`- coeff 1`) and determinant (`(-1)^n * coeff n`) extraction at Tate-normalized
   Satake parameters `N(w)^{(n-1)/2} α_w` (`PaperLib.tateNormalizedSatake_poly_bridge`).
2. **Similitude character untwisting of Euler factors and open quadratic Frobenius density**:
   rescaling `charpolyRev (twistMatrixRep ψ ρ g) = (charpolyRev (ρ g)).comp (C (ψ g) * X)` and its
   inverse peeling formula (`PaperLib.untwist_charpolyRev_twistMatrixRep`), absolute-Galois
   prime/Frobenius existence and conjugation transport
   (`PaperLib.unramified_and_charpolyRev_forall_above_of_exists`), unconditional Krull--Chebotarev
   density (`PaperLib.dense_frobLocus_of_finite`), and Frobenius density in open quadratic subgroups
   cut out by finite extensions $E' / E$ such as CM composita $E' = E \cdot F'$
   (`PaperLib.dense_frobLocus_preimage_openSubgroup`).
3. **CHT biquadratic similitude patching, Satake descent, and two-extension sign pinning**:
   `PaperLib.IsUnramifiedSatakeCompat` (matching the unramified Frobenius--Satake clause of
   `PolarizedGalois` identically), `PaperLib.cht_biquadratic_galois_patching` (connecting
   `SimilitudeShimura.cht_biquadratic_similitude_patching_charpolyRev` to
   `Field.absoluteGaloisGroup E` and Brauer--Nesbitt equivalence),
   `PaperLib.cht_biquadratic_unramifiedSatake_descent` (peeling similitude characters across the
   Klein-$V_4$ covering to establish full `PaperLib.IsUnramifiedSatakeCompat`), and
   `PaperLib.cht_two_extension_satake_sign_pinning` (resolving Clifford quadratic-twist ambiguity
   via a non-vanishing Satake trace sum $\sum_j \alpha_{w_0, j} \neq 0$ in
   $\ker \varepsilon_2 \setminus \ker \varepsilon_1$).
4. **Unconditional realizations and degree-bound sharpness**:
   explicit rank-$2$ polynomial reversal witnesses, failure of `eval_reflect_unit` without
   `P.natDegree ≤ n`, and a CM realization over $\mathbb{Q}(\zeta_4)$ at $\ell = 5$.

## Source correspondence

Citing
`source/.../PolarizedRegularAlgebraic/BiquadraticSimilitudeDescent.tex`
(`\label{sec:pra-bsd-overview}`):

- `\label{thm:bsd-satake-charpoly-bridge}`:
  `PaperLib.eulerInvPoly`, `PaperLib.eulerInvPoly_def`, `PaperLib.map_eulerInvPoly`,
  `PaperLib.eulerInvPoly_eq_charpolyRev_diagonal`,
  `PaperLib.eulerInvPoly_complex_eq_unramifiedSatakeInvPoly`,
  `PaperLib.eval_reflect_unit`, `PaperLib.reflect_charpolyRev_matrix`,
  `PaperLib.eval_charpoly_eq_pow_mul_eval_charpolyRev_inv`,
  `PaperLib.reflect_eulerInvPoly`, `PaperLib.reflect_unramifiedSatakeInvPoly`,
  `PaperLib.charpolyRev_eq_eulerInvPoly_iff_charpoly_eq`,
  `PaperLib.charpolyRev_eq_unramifiedSatakeInvPoly_iff_charpoly_eq`,
  `PaperLib.isRoot_charpoly_iff_isRoot_charpolyRev_inv`,
  `PaperLib.isRoot_reflect_eulerInvPoly_iff`,
  `PaperLib.roots_reflect_eulerInvPoly`,
  `PaperLib.roots_reflect_unramifiedSatakeInvPoly`,
  `PaperLib.trace_and_det_of_charpolyRev`,
  `PaperLib.coeff_one_and_n_eulerInvPoly`,
  `PaperLib.tateNormalizedSatake_poly_bridge`,
  `PaperLib.projectiveCharpolyRev_matrixToLinRep_bridge`.
- `\label{thm:bsd-open-quadratic-frob}`:
  `PaperLib.charpolyRev_twistMatrixRep`,
  `PaperLib.untwist_charpolyRev_twistMatrixRep`,
  `PaperLib.exists_prime_and_isArithFrobAt_heightOneSpectrum`,
  `PaperLib.unramified_and_charpolyRev_forall_above_of_exists`,
  `PaperLib.frobLocus`, `PaperLib.frobLocus_def`, `PaperLib.mem_frobLocus_iff`,
  `PaperLib.finite_places_containing_nat`, `PaperLib.dense_frobLocus_of_finite`,
  `PaperLib.dense_preimage_subtype_of_isOpen`,
  `PaperLib.isOpen_of_open_subgroup_le`,
  `PaperLib.isOpen_ker_mul_of_isOpen_ker`,
  `PaperLib.isOpen_ker_of_fixingSubgroup_le`,
  `PaperLib.dense_frobLocus_preimage_openSubgroup`.
- `\label{thm:bsd-cht-biquadratic-descent}`:
  `PaperLib.IsUnramifiedSatakeCompat`, `PaperLib.isUnramifiedSatakeCompat_iff`,
  `PaperLib.cht_biquadratic_galois_patching`,
  `PaperLib.cht_biquadratic_unramifiedSatake_descent`,
  `PaperLib.cht_two_extension_galois_sign_pinning`,
  `PaperLib.cht_two_extension_satake_sign_pinning`.
- `\label{thm:bsd-realizations-sharpness}`:
  `PaperLib.exists_rank_two_reflect_sharpness`,
  `PaperLib.exists_cyclotomicFour_biquadratic_satake_descent`.
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial
open PaperLib.AutomorphicForm
open PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
open CharacterPeeling SimilitudeShimura
open scoped BigOperators MatrixGroups NumberField Pointwise Topology

namespace PaperLib

/-! ### 1. Satake Inverse Euler Polynomials and Characteristic-Polynomial Reversal Bridges -/

section SatakeCharpolyBridge

/-- Ring-general inverse Euler polynomial $\prod_{j : \mathrm{Fin}\,n} (1 - \beta_j X) \in R[X]$
attached to an $n$-tuple $\beta : \mathrm{Fin}\,n \to R$. -/
@[expose] def eulerInvPoly {R : Type*} [CommRing R] {n : ℕ} (β : Fin n → R) : R[X] :=
  ∏ j : Fin n, (1 - C (β j) * X)

/-- Definitional expansion of `PaperLib.eulerInvPoly`. -/
theorem eulerInvPoly_def {R : Type*} [CommRing R] {n : ℕ} (β : Fin n → R) :
    eulerInvPoly β = ∏ j : Fin n, (1 - C (β j) * X) :=
  rfl

/-- `PaperLib.eulerInvPoly` commutes with any ring homomorphism `φ : R →+* S`. -/
@[simp, grind =]
theorem map_eulerInvPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (β : Fin n → R) :
    (eulerInvPoly β).map φ = eulerInvPoly (fun j ↦ φ (β j)) := by
  rw [eulerInvPoly_def, eulerInvPoly_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

/-- Identification of `PaperLib.eulerInvPoly β` with `(Matrix.diagonal β).charpolyRev`. -/
theorem eulerInvPoly_eq_charpolyRev_diagonal {R : Type*} [CommRing R] {n : ℕ} (β : Fin n → R) :
    eulerInvPoly β = (Matrix.diagonal β).charpolyRev := by
  rw [Matrix.charpolyRev_diagonal, eulerInvPoly_def]

/-- Over `ℂ`, `PaperLib.eulerInvPoly` coincides with `AutomorphicForm.unramifiedSatakeInvPoly`. -/
@[simp, grind =]
theorem eulerInvPoly_complex_eq_unramifiedSatakeInvPoly {n : ℕ} (β : Fin n → ℂ) :
    eulerInvPoly β = unramifiedSatakeInvPoly β := by
  rw [eulerInvPoly_def, unramifiedSatakeInvPoly_def]

/-- **Unit Reciprocal Reflection Identity**: for any polynomial `P : R[X]` of degree at most `n`
and any unit `u : Rˣ`, evaluating `P.reflect n` at `u` equals `(u : R) ^ n * P.eval (u⁻¹)`. -/
theorem eval_reflect_unit {R : Type*} [CommRing R] {n : ℕ} {P : R[X]} (hdeg : P.natDegree ≤ n)
    (u : Rˣ) :
    (P.reflect n).eval (u : R) = (u : R) ^ n * P.eval ((u⁻¹ : Rˣ) : R) := by
  have hrefl_deg : (P.reflect n).natDegree ≤ n :=
    natDegree_reflect_le.trans (max_le le_rfl hdeg)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hrefl_deg),
    eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  have hsum :
      (∑ i ∈ Finset.range (n + 1), (P.reflect n).coeff i * (u : R) ^ i) =
        ∑ i ∈ Finset.range (n + 1), P.coeff (n - i) * (u : R) ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_reflect, revAt_le hle]
  rw [hsum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  have hsub : n - (n - k) = k := Nat.sub_sub_self hle
  rw [hsub]
  have hpow : (u : R) ^ n * ((u⁻¹ : Rˣ) : R) ^ k = (u : R) ^ (n - k) := by
    have hn : n = (n - k) + k := (Nat.sub_add_cancel hle).symm
    conv_lhs => rw [hn, pow_add]
    rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  calc
    P.coeff k * (u : R) ^ (n - k) = P.coeff k * ((u : R) ^ n * ((u⁻¹ : Rˣ) : R) ^ k) := by
      rw [hpow]
    _ = (u : R) ^ n * (P.coeff k * ((u⁻¹ : Rˣ) : R) ^ k) := by ring

/-- Reflecting `M.charpolyRev` at degree `n` recovers the monic characteristic polynomial
`M.charpoly = det(X I_n - M)`. -/
@[simp, grind =]
theorem reflect_charpolyRev_matrix {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.charpolyRev.reflect n = M.charpoly := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  have h := Matrix.charpolyRev_eq_reflect M
  rw [Fintype.card_fin] at h
  rw [h, reflect_reflect]

/-- Pointwise reciprocal bridge `M.charpoly.eval u = u ^ n * M.charpolyRev.eval u⁻¹` for `u : Rˣ`.
-/
theorem eval_charpoly_eq_pow_mul_eval_charpolyRev_inv {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (u : Rˣ) :
    M.charpoly.eval (u : R) = (u : R) ^ n * M.charpolyRev.eval ((u⁻¹ : Rˣ) : R) := by
  rw [← reflect_charpolyRev_matrix M]
  have hdeg : M.charpolyRev.natDegree ≤ n := by
    simpa [Fintype.card_fin] using Matrix.natDegree_charpolyRev_le M
  exact eval_reflect_unit hdeg u

/-- Reflecting `eulerInvPoly β` at degree `n` produces the monic split polynomial
`∏ j : Fin n, (X - C (β j))`. -/
@[simp, grind =]
theorem reflect_eulerInvPoly {R : Type*} [CommRing R] {n : ℕ} (β : Fin n → R) :
    (eulerInvPoly β).reflect n = ∏ j : Fin n, (X - C (β j)) := by
  rw [eulerInvPoly_eq_charpolyRev_diagonal, reflect_charpolyRev_matrix, Matrix.charpoly_diagonal]

/-- Reflecting `AutomorphicForm.unramifiedSatakeInvPoly β` at degree `n` yields
`∏ j : Fin n, (X - C (β j))`. -/
@[simp, grind =]
theorem reflect_unramifiedSatakeInvPoly {n : ℕ} (β : Fin n → ℂ) :
    (unramifiedSatakeInvPoly β).reflect n = ∏ j : Fin n, (X - C (β j)) := by
  rw [← eulerInvPoly_complex_eq_unramifiedSatakeInvPoly, reflect_eulerInvPoly]

/-- Exact equivalence between reversed characteristic-polynomial matching `M.charpolyRev =
eulerInvPoly β` and standard characteristic-polynomial factorization
`M.charpoly = ∏ j, (X - C (β j))`. -/
theorem charpolyRev_eq_eulerInvPoly_iff_charpoly_eq {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (β : Fin n → R) :
    M.charpolyRev = eulerInvPoly β ↔ M.charpoly = ∏ j : Fin n, (X - C (β j)) := by
  rw [eulerInvPoly_eq_charpolyRev_diagonal, Matrix.charpolyRev_eq_charpolyRev_iff rfl,
    Matrix.charpoly_diagonal]

/-- Complex specialization equating `M.charpolyRev = unramifiedSatakeInvPoly β` with
`M.charpoly = ∏ j, (X - C (β j))`. -/
theorem charpolyRev_eq_unramifiedSatakeInvPoly_iff_charpoly_eq {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (β : Fin n → ℂ) :
    M.charpolyRev = unramifiedSatakeInvPoly β ↔ M.charpoly = ∏ j : Fin n, (X - C (β j)) := by
  rw [← eulerInvPoly_complex_eq_unramifiedSatakeInvPoly]
  exact charpolyRev_eq_eulerInvPoly_iff_charpoly_eq M β

/-- Over a field `K`, a unit `u : Kˣ` is a root of `M.charpoly` if and only if `u⁻¹` is a root of
`M.charpolyRev`. -/
theorem isRoot_charpoly_iff_isRoot_charpolyRev_inv {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (u : Kˣ) :
    M.charpoly.IsRoot (u : K) ↔ M.charpolyRev.IsRoot ((u⁻¹ : Kˣ) : K) := by
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    eval_charpoly_eq_pow_mul_eval_charpolyRev_inv M u, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (pow_ne_zero n u.ne_zero), fun h ↦ Or.inr h⟩

/-- Over an integral domain `K`, the roots of `(eulerInvPoly β).reflect n` are precisely the
entries `β j`. -/
theorem isRoot_reflect_eulerInvPoly_iff {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (β : Fin n → K) (x : K) :
    ((eulerInvPoly β).reflect n).IsRoot x ↔ ∃ j : Fin n, β j = x := by
  rw [reflect_eulerInvPoly, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Multiset of roots of `(eulerInvPoly β).reflect n` over an integral domain `K`. -/
theorem roots_reflect_eulerInvPoly {K : Type*} [CommRing K] [IsDomain K] {n : ℕ} (β : Fin n → K) :
    ((eulerInvPoly β).reflect n).roots = Finset.univ.val.map β := by
  rw [reflect_eulerInvPoly]
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin n)), (X - C (β j) : K[X]) ≠ 0 :=
    fun j _ ↦ Polynomial.X_sub_C_ne_zero (β j)
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr hne)]
  simp [Multiset.bind_singleton]

/-- Multiset of roots of `(unramifiedSatakeInvPoly β).reflect n` in `ℂ`. -/
theorem roots_reflect_unramifiedSatakeInvPoly {n : ℕ} (β : Fin n → ℂ) :
    ((unramifiedSatakeInvPoly β).reflect n).roots = Finset.univ.val.map β := by
  rw [← eulerInvPoly_complex_eq_unramifiedSatakeInvPoly]
  exact roots_reflect_eulerInvPoly β

/-- Simultaneous extraction of constant term `1`, trace `- coeff 1`, and determinant
`(-1)^n * coeff n` from `M.charpolyRev`. -/
theorem trace_and_det_of_charpolyRev {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.charpolyRev.coeff 0 = 1 ∧
      M.charpolyRev.coeff 1 = -M.trace ∧
      -M.charpolyRev.coeff 1 = M.trace ∧
      M.charpolyRev.coeff n = (-1 : R) ^ n * M.det ∧
      (-1 : R) ^ n * M.charpolyRev.coeff n = M.det := by
  have hc1 : M.charpolyRev.coeff 1 = -M.trace := Matrix.coeff_charpolyRev_eq_neg_trace M
  have hcn : M.charpolyRev.coeff n = (-1 : R) ^ n * M.det := by
    simpa [Fintype.card_fin] using Matrix.coeff_charpolyRev_card M
  have hsign : (-1 : R) ^ n * ((-1 : R) ^ n * M.det) = M.det := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact ⟨Matrix.coeff_charpolyRev_zero M, hc1, neg_eq_iff_eq_neg.mpr hc1, hcn, hcn ▸ hsign⟩

/-- Trace sum `- coeff 1 = ∑ j, β j` and determinant product `(-1)^n * coeff n = ∏ j, β j` for
`eulerInvPoly β`. -/
theorem coeff_one_and_n_eulerInvPoly {R : Type*} [CommRing R] {n : ℕ} (β : Fin n → R) :
    -(eulerInvPoly β).coeff 1 = (∑ j : Fin n, β j) ∧
      (-1 : R) ^ n * (eulerInvPoly β).coeff n = ∏ j : Fin n, β j := by
  rw [eulerInvPoly_eq_charpolyRev_diagonal]
  have h := trace_and_det_of_charpolyRev (Matrix.diagonal β)
  rw [h.2.2.1, h.2.2.2.2, Matrix.trace_diagonal, Matrix.det_diagonal]
  exact ⟨rfl, rfl⟩

/-- **Tate-Normalized Satake Polynomial Bridge**: for any finite place `w` of a number field `E` and
Satake tuple `αw : Fin n → ℂˣ`, the normalized Satake polynomial
`P = unramifiedSatakeInvPoly (fun j ↦ N(w)^{(n-1)/2} * αw j)` satisfies:
1. `P.coeff 0 = 1`;
2. `-P.coeff 1 = N(w)^{(n-1)/2} * ∑ j, αw j`;
3. `(-1)^n * P.coeff n = (N(w)^{(n-1)/2})^n * ∏ j, αw j`;
4. `P.reflect n = ∏ j, (X - C (N(w)^{(n-1)/2} * αw j))`;
5. `(P.reflect n).roots = Finset.univ.val.map (fun j ↦ N(w)^{(n-1)/2} * αw j)`. -/
theorem tateNormalizedSatake_poly_bridge {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (w : HeightOneSpectrum (𝓞 E)) (αw : Fin n → ℂˣ) :
    let qHalf : ℂ := (Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)
    let P : ℂ[X] := unramifiedSatakeInvPoly (fun j : Fin n ↦ qHalf * (αw j : ℂ))
    P.coeff 0 = 1 ∧
      -P.coeff 1 = qHalf * (∑ j : Fin n, (αw j : ℂ)) ∧
      (-1 : ℂ) ^ n * P.coeff n = qHalf ^ n * (∏ j : Fin n, (αw j : ℂ)) ∧
      P.reflect n = ∏ j : Fin n, (X - C (qHalf * (αw j : ℂ))) ∧
      (P.reflect n).roots = Finset.univ.val.map (fun j : Fin n ↦ qHalf * (αw j : ℂ)) := by
  intro qHalf P
  have hc0 : P.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    exact eval_zero_unramifiedSatakeInvPoly _
  have hc1n := coeff_one_and_n_eulerInvPoly (fun j : Fin n ↦ qHalf * (αw j : ℂ))
  rw [eulerInvPoly_complex_eq_unramifiedSatakeInvPoly] at hc1n
  refine ⟨hc0, ?_, ?_, reflect_unramifiedSatakeInvPoly _, roots_reflect_unramifiedSatakeInvPoly _⟩
  · rw [hc1n.1, ← Finset.mul_sum]
  · rw [hc1n.2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

/-- Bridge between `(matrixToLinRep ρ g).projectiveCharpolyRev`, `(ρ g).val.charpolyRev`,
`(ρ g).val.charpoly`, `matrixTraceFun ρ g`, `LinearMap.trace`, and `(ρ g).val.det`. -/
theorem projectiveCharpolyRev_matrixToLinRep_bridge {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (ρ : G →* GL (Fin n) R) (g : G) :
    (matrixToLinRep ρ g).projectiveCharpolyRev = (ρ g : Matrix (Fin n) (Fin n) R).charpolyRev ∧
      ((matrixToLinRep ρ g).projectiveCharpolyRev).reflect n =
        (ρ g : Matrix (Fin n) (Fin n) R).charpoly ∧
      -((matrixToLinRep ρ g).projectiveCharpolyRev).coeff 1 = matrixTraceFun ρ g ∧
      -((matrixToLinRep ρ g).projectiveCharpolyRev).coeff 1 =
        LinearMap.trace R (Fin n → R) (matrixToLinRep ρ g) ∧
      (-1 : R) ^ n * ((matrixToLinRep ρ g).projectiveCharpolyRev).coeff n =
        (ρ g : Matrix (Fin n) (Fin n) R).det := by
  let b := Pi.basisFun R (Fin n)
  have hproj : (matrixToLinRep ρ g).projectiveCharpolyRev =
      (ρ g : Matrix (Fin n) (Fin n) R).charpolyRev := by
    rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b]
    change (LinearMap.toMatrix b b (Matrix.toLin' (ρ g).val)).charpolyRev = (ρ g).val.charpolyRev
    rw [← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
  have htd := trace_and_det_of_charpolyRev (ρ g : Matrix (Fin n) (Fin n) R)
  have hchar : LinearMap.trace R (Fin n → R) (matrixToLinRep ρ g) = matrixTraceFun ρ g :=
    trace_matrixToLinRep ρ g
  refine ⟨hproj, ?_, ?_, ?_, ?_⟩
  · rw [hproj, reflect_charpolyRev_matrix]
  · rw [hproj, htd.2.2.1, matrixTraceFun_apply]
  · rw [hproj, htd.2.2.1, hchar, matrixTraceFun_apply]
  · rw [hproj, htd.2.2.2.2]

end SatakeCharpolyBridge

/-! ### 2. Similitude Untwisting of Euler Polynomials and Open Quadratic Frobenius Subgroups -/

section SimilitudeUntwistAndOpenFrobenius

/-- Reversed characteristic polynomial of a scalar-twisted representation `twistMatrixRep ψ ρ`. -/
theorem charpolyRev_twistMatrixRep {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (ψ : G →* Rˣ) (ρ : G →* GL (Fin n) R) (g : G) :
    ((twistMatrixRep ψ ρ g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).charpolyRev =
      ((ρ g : Matrix (Fin n) (Fin n) R).charpolyRev).comp (C (ψ g : R) * X) := by
  rw [coe_twistMatrixRep]
  have hdet := (Polynomial.eval₂RingHom C (C (ψ g : R) * X)).map_det
    (1 - (X : R[X]) • (ρ g : Matrix (Fin n) (Fin n) R).map C)
  change ((ρ g : Matrix (Fin n) (Fin n) R).charpolyRev).comp (C (ψ g : R) * X) =
    ((1 - (X : R[X]) • (ρ g : Matrix (Fin n) (Fin n) R).map C).map
      (Polynomial.eval₂RingHom C (C (ψ g : R) * X))).det at hdet
  rw [hdet, Matrix.charpolyRev]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, coe_eval₂RingHom, eval₂_sub, eval₂_one, eval₂_mul, eval₂_X, eval₂_C, map_mul]
    ring
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, zero_sub, coe_eval₂RingHom, eval₂_neg, eval₂_mul, eval₂_X, eval₂_C, map_mul]
    ring

/-- Peeling `ψ g` via composition with `C ((ψ g)⁻¹) * X` recovers `(ρ g).charpolyRev` from
`(twistMatrixRep ψ ρ g).charpolyRev`. -/
theorem untwist_charpolyRev_twistMatrixRep {G R : Type*} [Group G] [CommRing R] {n : ℕ}
    (ψ : G →* Rˣ) (ρ : G →* GL (Fin n) R) (g : G) :
    (ρ g : Matrix (Fin n) (Fin n) R).charpolyRev =
      (((twistMatrixRep ψ ρ g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).charpolyRev).comp
        (C (((ψ g)⁻¹ : Rˣ) : R) * X) := by
  rw [charpolyRev_twistMatrixRep, Polynomial.comp_assoc]
  have hcomp : (C (ψ g : R) * X).comp (C (((ψ g)⁻¹ : Rˣ) : R) * X) = (X : R[X]) := by
    simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  rw [hcomp, Polynomial.comp_X]

section AbsoluteGaloisFrobenius

private lemma liesOver_under_intermediate {E : Type*} [Field E]
    (L : IntermediateField E (AlgebraicClosure E))
    (Q : Ideal (𝓞 (AlgebraicClosure E))) (p : Ideal (𝓞 E)) [Q.LiesOver p] :
    (Q.under (𝓞 L)).LiesOver p :=
  ⟨(Ideal.LiesOver.over (P := Q) (p := p)).trans (Ideal.under_under (B := 𝓞 L) Q).symm⟩

private lemma algebraMap_mapRingHom_incl {E : Type*} [Field E]
    {M₁ M₂ : FiniteGaloisIntermediateField E (AlgebraicClosure E)} (h : M₁ ≤ M₂) (x : 𝓞 M₁) :
    algebraMap (𝓞 M₂) (𝓞 (AlgebraicClosure E))
        (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x) =
      algebraMap (𝓞 M₁) (𝓞 (AlgebraicClosure E)) x :=
  Subtype.ext rfl

private lemma mapRingHom_incl_mem_under {E : Type*} [Field E]
    {M₁ M₂ : FiniteGaloisIntermediateField E (AlgebraicClosure E)} (h : M₁ ≤ M₂)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) (x : 𝓞 M₁) :
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x ∈
      Q.under (𝓞 M₂) ↔ x ∈ Q.under (𝓞 M₁) := by
  simp only [Ideal.mem_under, algebraMap_mapRingHom_incl]

private lemma mapRingHom_incl_restrictNormal_smul {E : Type*} [Field E]
    {M₁ M₂ : FiniteGaloisIntermediateField E (AlgebraicClosure E)} (h : M₁ ≤ M₂)
    (σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (x : 𝓞 M₁) :
    NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom
        (σ.restrictNormal M₁ • x) =
      σ.restrictNormal M₂ •
        NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x := by
  have hinj : Function.Injective (algebraMap (𝓞 M₂) (𝓞 (AlgebraicClosure E))) := fun a b hab ↦ by
    ext
    exact congrArg (algebraMap (𝓞 (AlgebraicClosure E)) (AlgebraicClosure E)) hab
  apply hinj
  rw [algebraMap_mapRingHom_incl, NumberField.algebraMap_restrictNormal_smul,
    NumberField.algebraMap_restrictNormal_smul, algebraMap_mapRingHom_incl]

private lemma exists_gal_of_antitone_nonempty {E : Type*} [Field E]
    (S : FiniteGaloisIntermediateField E (AlgebraicClosure E) →
      Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E))
    (hclosed : ∀ L, IsClosed (S L)) (hanti : Antitone S) (hne : ∀ L, (S L).Nonempty) :
    ∃ σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E, ∀ L, σ ∈ S L := by
  obtain ⟨σ, hσ⟩ := CompactSpace.iInter_nonempty hclosed fun s ↦ by
    obtain ⟨σ, hσ⟩ := hne (s.sup id)
    exact ⟨σ, Set.mem_iInter₂.mpr fun L hL ↦ hanti (s.le_sup (f := id) hL) hσ⟩
  exact ⟨σ, Set.mem_iInter.mp hσ⟩

private lemma exists_prime_over_ringOfIntegers {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver p := by
  have hker : RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) ≤ p := fun x hx ↦ by
    have hval : algebraMap K L (x : K) = 0 := congrArg Subtype.val (RingHom.mem_ker.mp hx)
    have hx0 : x = 0 :=
      Subtype.ext ((map_eq_zero_iff (algebraMap K L) (RingHom.injective _)).mp hval)
    exact hx0 ▸ p.zero_mem
  obtain ⟨Q, hQp, hQu⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L) p hker
  exact ⟨Q, hQp, ⟨hQu.symm⟩⟩

private lemma exists_smul_eq_of_liesOver_aux {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (Q₁ Q₂ : Ideal (𝓞 (AlgebraicClosure E)))
    [Q₁.IsPrime] [Q₂.IsPrime] (hQ₁ : Q₁.LiesOver w.asIdeal) (hQ₂ : Q₂.LiesOver w.asIdeal) :
    ∃ σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E, σ • Q₁ = Q₂ := by
  have : w.asIdeal.IsPrime := w.isPrime
  have : Q₁.LiesOver w.asIdeal := hQ₁
  have : Q₂.LiesOver w.asIdeal := hQ₂
  let S : FiniteGaloisIntermediateField E (AlgebraicClosure E) →
      Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :=
    fun L ↦ {σ | σ.restrictNormal L • Q₁.under (𝓞 L) = Q₂.under (𝓞 L)}
  have hclosed : ∀ L, IsClosed (S L) := fun L ↦
    (isClosed_discrete {τ : L ≃ₐ[E] L | τ • Q₁.under (𝓞 L) = Q₂.under (𝓞 L)}).preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  have hanti : Antitone S := fun M₁ M₂ h σ hσ ↦ by
    ext x
    have hinv₁ : (σ.restrictNormal M₁)⁻¹ = σ⁻¹.restrictNormal M₁ :=
      (map_inv (AlgEquiv.restrictNormalHom M₁.toIntermediateField) σ).symm
    have hinv₂ : (σ.restrictNormal M₂)⁻¹ = σ⁻¹.restrictNormal M₂ :=
      (map_inv (AlgEquiv.restrictNormalHom M₂.toIntermediateField) σ).symm
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← mapRingHom_incl_mem_under h Q₁, hinv₁,
      mapRingHom_incl_restrictNormal_smul h σ⁻¹ x, ← hinv₂,
      ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ, mapRingHom_incl_mem_under h Q₂]
  have hne : ∀ L, (S L).Nonempty := fun L ↦ by
    have : FiniteDimensional ℚ L := Module.Finite.trans E L
    have : NumberField L := ⟨⟩
    have : (Q₁.under (𝓞 L)).LiesOver w.asIdeal :=
      liesOver_under_intermediate L.toIntermediateField Q₁ w.asIdeal
    have : (Q₂.under (𝓞 L)).LiesOver w.asIdeal :=
      liesOver_under_intermediate L.toIntermediateField Q₂ w.asIdeal
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      w.asIdeal (Q₁.under (𝓞 L)) (Q₂.under (𝓞 L)) (L ≃ₐ[E] L)
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) τ
    refine ⟨σ, ?_⟩
    change AlgEquiv.restrictNormalHom L.toIntermediateField σ • _ = _
    rw [hσ, hτ]
  obtain ⟨σ, hσ⟩ := exists_gal_of_antitone_nonempty S hclosed hanti hne
  refine ⟨σ, Ideal.ext fun x ↦ ?_⟩
  let L := FiniteGaloisIntermediateField.adjoin E {(x : AlgebraicClosure E)}
  let xL : 𝓞 L := ⟨⟨(x : AlgebraicClosure E), FiniteGaloisIntermediateField.subset_adjoin E _ rfl⟩,
    (isIntegral_algebraMap_iff (A := L) (B := AlgebraicClosure E)).mp x.2⟩
  have hxL : algebraMap (𝓞 L) (𝓞 (AlgebraicClosure E)) xL = x := Subtype.ext rfl
  have hinv : (σ.restrictNormal L)⁻¹ = σ⁻¹.restrictNormal L :=
    (map_inv (AlgEquiv.restrictNormalHom L.toIntermediateField) σ).symm
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hxL,
    ← NumberField.algebraMap_restrictNormal_smul, ← hinv, ← Ideal.mem_under,
    ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ L, Ideal.mem_under]

private lemma exists_isArithFrobAt_aux {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E))
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    ∃ σ : Field.absoluteGaloisGroup E,
      IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q := by
  have _ : w.asIdeal.IsPrime := w.isPrime
  let S : FiniteGaloisIntermediateField E (AlgebraicClosure E) →
      Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :=
    fun L ↦ {σ | IsArithFrobAt (𝓞 E) (σ.restrictNormal L) (Q.under (𝓞 L))}
  have hclosed : ∀ L, IsClosed (S L) := fun L ↦
    (isClosed_discrete {τ : L ≃ₐ[E] L | IsArithFrobAt (𝓞 E) τ (Q.under (𝓞 L))}).preimage
      (InfiniteGalois.restrictNormalHom_continuous L.toIntermediateField)
  have hanti : Antitone S := fun M₁ M₂ h σ hσ x ↦ by
    rw [MulSemiringAction.toAlgHom_apply, ← mapRingHom_incl_mem_under h Q, map_sub, map_pow,
      mapRingHom_incl_restrictNormal_smul h σ x, Ideal.under_under]
    have hcard : Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) =
        Nat.card (𝓞 E ⧸ (Q.under (𝓞 M₂)).under (𝓞 E)) := by
      rw [Ideal.under_under]
    rw [hcard]
    exact hσ _
  have hne : ∀ L, (S L).Nonempty := fun L ↦ by
    have : FiniteDimensional ℚ L := Module.Finite.trans E L
    have : NumberField L := ⟨⟩
    have : (Q.under (𝓞 L)).LiesOver w.asIdeal :=
      liesOver_under_intermediate L.toIntermediateField Q w.asIdeal
    have hQL_ne_bot : Q.under (𝓞 L) ≠ ⊥ :=
      Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot (Q.under (𝓞 L))
    obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt E (Q.under (𝓞 L)) hQL_ne_bot
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure E) τ
    refine ⟨σ, ?_⟩
    change IsArithFrobAt (𝓞 E) (AlgEquiv.restrictNormalHom L.toIntermediateField σ) _
    rwa [hσ]
  obtain ⟨σ, hσ⟩ := exists_gal_of_antitone_nonempty S hclosed hanti hne
  refine ⟨σ, fun x ↦ ?_⟩
  let L := FiniteGaloisIntermediateField.adjoin E {(x : AlgebraicClosure E)}
  let xL : 𝓞 L :=
    ⟨⟨(x : AlgebraicClosure E), FiniteGaloisIntermediateField.subset_adjoin E _ rfl⟩,
      (isIntegral_algebraMap_iff (A := L) (B := AlgebraicClosure E)).mp x.2⟩
  have hxL : algebraMap (𝓞 L) (𝓞 (AlgebraicClosure E)) xL = x := Subtype.ext rfl
  have hmem := hσ L xL
  rw [Ideal.mem_under, MulSemiringAction.toAlgHom_apply, map_sub,
    NumberField.algebraMap_restrictNormal_smul, map_pow, Ideal.under_under, hxL] at hmem
  exact hmem

/-- Existence of a prime `Q` of `𝓞 (AlgebraicClosure E)` lying over `w.asIdeal` together with an
arithmetic Frobenius element `σ : Field.absoluteGaloisGroup E` at `Q`. -/
theorem exists_prime_and_isArithFrobAt_heightOneSpectrum {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    ∃ (Q : Ideal (𝓞 (AlgebraicClosure E))) (σ : Field.absoluteGaloisGroup E),
      Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
      IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q := by
  have _ : w.asIdeal.IsPrime := w.isPrime
  obtain ⟨Q, hQp, hQl⟩ := exists_prime_over_ringOfIntegers (L := AlgebraicClosure E) w.asIdeal
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_aux w Q
  exact ⟨Q, σ, hQp, hQl, hσ⟩

/-- **Single-Prime-to-All-Primes Galois Transport**: inertia triviality and reversed characteristic
polynomial equality at a single prime `(Q₀, σ₀)` above `w` propagate to every prime `Q` above `w`
and every arithmetic Frobenius `σ` at `Q`. -/
theorem unramified_and_charpolyRev_forall_above_of_exists {E k : Type*} [Field E] [NumberField E]
    [CommRing k] {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) k) (P : k[X])
    {Q₀ : Ideal (𝓞 (AlgebraicClosure E))} (hQ₀p : Q₀.IsPrime) (hQ₀l : Q₀.LiesOver w.asIdeal)
    {σ₀ : Field.absoluteGaloisGroup E}
    (hunram₀ : Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker)
    (hfrob₀ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀)
    (hchar₀ : (matrixToLinRep ρ σ₀).projectiveCharpolyRev = P)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal] :
    Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
      ∀ σ : Field.absoluteGaloisGroup E,
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
        (matrixToLinRep ρ σ).projectiveCharpolyRev = P := by
  have : Q₀.IsPrime := hQ₀p
  have : Q₀.LiesOver w.asIdeal := hQ₀l
  obtain ⟨τ, hτQ⟩ := exists_smul_eq_of_liesOver_aux w Q₀ Q hQ₀l inferInstance
  let τ_abs : Field.absoluteGaloisGroup E := τ
  let σ₀' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ₀
  change IsArithFrobAt (𝓞 E) σ₀' Q₀ at hfrob₀
  have hinertia : Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker := by
    intro γ hγ
    let γ_abs : Field.absoluteGaloisGroup E := γ
    have hconj : τ⁻¹ * γ * τ ∈ Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) := by
      rw [Ideal.mem_inertia] at hγ ⊢
      intro x
      have hx := hγ (τ • x)
      rw [← hτQ] at hx
      have hmem := Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp hx
      rwa [smul_sub, inv_smul_smul, ← mul_smul, ← mul_smul] at hmem
    have hker : ρ (τ_abs⁻¹ * γ_abs * τ_abs) = 1 := hunram₀ hconj
    rw [map_mul, map_mul, map_inv] at hker
    change ρ γ_abs = 1
    have hmul := congrArg (fun u ↦ ρ τ_abs * u * (ρ τ_abs)⁻¹) hker
    simpa [mul_assoc] using hmul
  refine ⟨hinertia, fun σ hσ ↦ ?_⟩
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  change IsArithFrobAt (𝓞 E) σ' Q at hσ
  let σ₁' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := τ * σ₀' * τ⁻¹
  let σ₁ : Field.absoluteGaloisGroup E := τ_abs * σ₀ * τ_abs⁻¹
  have hσ₁_frob : IsArithFrobAt (𝓞 E) σ₁' Q := by
    rw [← hτQ]
    exact (isArithFrobAt_conj_iff τ σ₀' Q₀).mpr hfrob₀
  have hdiff_in : σ'⁻¹ * σ₁' ∈ Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :=
    (IsArithFrobAt.iff_inv_mul_mem_inertia hσ).mp hσ₁_frob
  have hρ_eq : ρ σ = ρ σ₁ := by
    have hk : ρ (σ⁻¹ * σ₁) = 1 := hinertia hdiff_in
    rw [map_mul, map_inv] at hk
    exact inv_mul_eq_one.mp hk
  have hconj_poly : (matrixToLinRep ρ σ₁).projectiveCharpolyRev =
      (matrixToLinRep ρ σ₀).projectiveCharpolyRev :=
    Representation.projectiveCharpolyRev_conj_group (matrixToLinRep ρ) σ₀ τ_abs
  have hlin_eq : matrixToLinRep ρ σ = matrixToLinRep ρ σ₁ := by
    ext v i
    simp [matrixToLinRep_apply, hρ_eq]
  rw [hlin_eq, hconj_poly, hchar₀]

/-- Locus of arithmetic Frobenius elements in `Field.absoluteGaloisGroup E` above finite places
`w ∉ S_bad`. -/
@[expose] def frobLocus {E : Type*} [Field E] (S_bad : Set (HeightOneSpectrum (𝓞 E))) :
    Set (Field.absoluteGaloisGroup E) :=
  {σ | ∃ (w : HeightOneSpectrum (𝓞 E)), w ∉ S_bad ∧
    ∃ Q : Ideal (𝓞 (AlgebraicClosure E)), Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
      IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q}

/-- Definitional expansion of `PaperLib.frobLocus`. -/
theorem frobLocus_def {E : Type*} [Field E] (S_bad : Set (HeightOneSpectrum (𝓞 E))) :
    frobLocus S_bad =
      {σ | ∃ (w : HeightOneSpectrum (𝓞 E)), w ∉ S_bad ∧
        ∃ Q : Ideal (𝓞 (AlgebraicClosure E)), Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q} :=
  rfl

/-- Membership characterization for `PaperLib.frobLocus`. -/
@[grind =]
theorem mem_frobLocus_iff {E : Type*} [Field E] {S_bad : Set (HeightOneSpectrum (𝓞 E))}
    {σ : Field.absoluteGaloisGroup E} :
    σ ∈ frobLocus S_bad ↔
      ∃ (w : HeightOneSpectrum (𝓞 E)), w ∉ S_bad ∧
        ∃ Q : Ideal (𝓞 (AlgebraicClosure E)), Q.IsPrime ∧ Q.LiesOver w.asIdeal ∧
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q :=
  Iff.rfl

/-- Only finitely many height-one primes of `𝓞 E` contain a nonzero natural number `m ≠ 0`. -/
theorem finite_places_containing_nat {E : Type*} [Field E] [NumberField E] {m : ℕ} (hm : m ≠ 0) :
    {w : HeightOneSpectrum (𝓞 E) | (m : 𝓞 E) ∈ w.asIdeal}.Finite := by
  let I : Ideal (𝓞 E) := Ideal.span {(m : 𝓞 E)}
  have hI_ne : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hm
  refine (I.finite_factors hI_ne).subset fun w hw ↦ ?_
  change w.asIdeal ∣ I
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw

/-- **Unconditional Krull--Chebotarev Density in `Field.absoluteGaloisGroup E`**: for every finite
set of places `S_bad` of `𝓞 E`, `PaperLib.frobLocus S_bad` is dense in
`Field.absoluteGaloisGroup E`. -/
theorem dense_frobLocus_of_finite {E : Type*} [Field E] [NumberField E]
    {S_bad : Set (HeightOneSpectrum (𝓞 E))} (hS : S_bad.Finite) :
    Dense (frobLocus S_bad) := by
  intro g
  let g' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := g
  let Fset : Set (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) := frobLocus S_bad
  change g' ∈ closure Fset
  rw [mem_closure_iff_nhds_basis ((galGroupBasis E (AlgebraicClosure E)).nhds_hasBasis g')]
  rintro _ ⟨H, ⟨L, hL_fin, rfl⟩, rfl⟩
  have _ : FiniteDimensional E L := hL_fin
  let N : IntermediateField E (AlgebraicClosure E) :=
    IntermediateField.normalClosure E L (AlgebraicClosure E)
  have _ : FiniteDimensional ℚ N := Module.Finite.trans E N
  have _ : NumberField N := ⟨⟩
  let gN : N ≃ₐ[E] N := g'.restrictNormal N
  obtain ⟨w, hw_frob, hw_not⟩ :=
    NumberField.Chebotarev.nonempty_frobeniusPrimeSet_sdiff_of_finite
      (hS.union (Finset.finite_toSet (NumberField.Chebotarev.ramifiedPrimes E N)))
      (ConjClasses.mk gN)
  have hw_not_bad : w ∉ S_bad := fun h ↦ hw_not (Or.inl h)
  obtain ⟨⟨P, hPp, hPl⟩, hgN_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_frob
  have _ : Algebra.IsUnramifiedAt (𝓞 E) P :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hw_frob P
  obtain ⟨Q, hQp, hQ_over_P⟩ := exists_prime_over_ringOfIntegers (L := AlgebraicClosure E) P
  have hQ_over_w : Q.LiesOver w.asIdeal := Ideal.LiesOver.trans Q P w.asIdeal
  obtain ⟨σ, hσ_frob⟩ := exists_isArithFrobAt_aux w Q
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  change IsArithFrobAt (𝓞 E) σ' Q at hσ_frob
  have hσN_frob : IsArithFrobAt (𝓞 E) (σ'.restrictNormal N) P :=
    hQ_over_P.over ▸ hσ_frob.restrictNormal (M := N)
  have hσN_eq : σ'.restrictNormal N = gN :=
    NumberField.isArithFrobAt_eq_of_isUnramifiedAt hσN_frob hgN_frob
  have hLN : L ≤ N := IntermediateField.le_normalClosure L
  have hfix : g'⁻¹ * σ' ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hcomm_σ : ((σ'.restrictNormal N ⟨y, hLN hy⟩ : N) : AlgebraicClosure E) = σ' y :=
      AlgEquiv.restrictNormal_commutes σ' N ⟨y, hLN hy⟩
    have hcomm_g : ((gN ⟨y, hLN hy⟩ : N) : AlgebraicClosure E) = g' y :=
      AlgEquiv.restrictNormal_commutes g' N ⟨y, hLN hy⟩
    have hgy : σ' y = g' y := hcomm_σ.symm.trans ((congrArg Subtype.val
      (congrArg (fun φ : N ≃ₐ[E] N ↦ φ ⟨y, hLN hy⟩) hσN_eq)).trans hcomm_g)
    change g'⁻¹ (σ' y) = y
    rw [hgy]
    exact g'.symm_apply_apply y
  have hmem_frob : (σ' : Field.absoluteGaloisGroup E) ∈ frobLocus S_bad :=
    ⟨w, hw_not_bad, Q, hQp, hQ_over_w, hσ_frob⟩
  exact ⟨σ', hmem_frob, ⟨g'⁻¹ * σ', hfix, mul_inv_cancel_left g' σ'⟩⟩

end AbsoluteGaloisFrobenius

/-- For any open subset `U` of a topological space `X` and dense subset `D ⊆ X`, the subtype
preimage `(Subtype.val : U → X) ⁻¹' D` is dense in `U`. -/
theorem dense_preimage_subtype_of_isOpen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {D : Set X} (hD : Dense D) :
    Dense ((Subtype.val : U → X) ⁻¹' D) := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨⟨x, hxU⟩, hxV⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨y, ⟨hyU, hyW⟩, hyD⟩ :=
    dense_iff_inter_open.mp hD (U ∩ W) (hU.inter hW) ⟨x, ⟨hxU, hxV⟩⟩
  exact ⟨⟨y, hyU⟩, hyW, hyD⟩

/-- Any subgroup `K` of a topological group `G` containing an open subgroup `N ≤ K` is open. -/
theorem isOpen_of_open_subgroup_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N K : Subgroup G} (hN : IsOpen (N : Set G)) (hNK : N ≤ K) :
    IsOpen (K : Set G) := by
  rw [isOpen_iff_forall_mem_open]
  intro k hk
  refine ⟨(fun g : G ↦ k * g) '' (N : Set G), ?_, (Homeomorph.mulLeft k).isOpenMap _ hN,
    ⟨1, N.one_mem, mul_one k⟩⟩
  rintro _ ⟨n, hn, rfl⟩
  exact K.mul_mem hk (hNK hn)

/-- If two quadratic characters `ε₁, ε₂ : G →* ℤˣ` on a topological group `G` have open kernels,
then `(ε₁ * ε₂).ker` is also open. -/
theorem isOpen_ker_mul_of_isOpen_ker {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ε₁ ε₂ : G →* ℤˣ}
    (h₁ : IsOpen (ε₁.ker : Set G)) (h₂ : IsOpen (ε₂.ker : Set G)) :
    IsOpen (((ε₁ * ε₂).ker : Subgroup G) : Set G) := by
  have hle : ε₁.ker ⊓ ε₂.ker ≤ (ε₁ * ε₂).ker := by
    intro g ⟨hg₁, hg₂⟩
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.mp hg₁,
      MonoidHom.mem_ker.mp hg₂, mul_one]
  exact isOpen_of_open_subgroup_le (h₁.inter h₂) hle

/-- Every quadratic character `ε : Field.absoluteGaloisGroup E →* ℤˣ` trivial on the fixing subgroup
of a finite intermediate extension `E' / E` (such as a CM compositum $E' = E \cdot F'$) has open
kernel in `Field.absoluteGaloisGroup E`. -/
theorem isOpen_ker_of_fixingSubgroup_le {E : Type*} [Field E]
    (E' : IntermediateField E (AlgebraicClosure E)) [FiniteDimensional E E']
    {ε : Field.absoluteGaloisGroup E →* ℤˣ} (hε : E'.fixingSubgroup ≤ ε.ker) :
    IsOpen (ε.ker : Set (Field.absoluteGaloisGroup E)) :=
  isOpen_of_open_subgroup_le E'.fixingSubgroup_isOpen hε

/-- **Chebotarev Density in Open Galois Subgroups**: for any number field `E`, any open subgroup
`H ≤ Field.absoluteGaloisGroup E` (corresponding to a finite extension $E' / E$), and any finite set
`S_bad` of height-one primes of `𝓞 E`, the preimage of `PaperLib.frobLocus S_bad` in `H` is dense
in `H`. -/
theorem dense_frobLocus_preimage_openSubgroup {E : Type*} [Field E] [NumberField E]
    (H : Subgroup (Field.absoluteGaloisGroup E))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup E)))
    {S_bad : Set (HeightOneSpectrum (𝓞 E))} (hS : S_bad.Finite) :
    Dense ((Subtype.val : H → Field.absoluteGaloisGroup E) ⁻¹' frobLocus S_bad) :=
  dense_preimage_subtype_of_isOpen hH (dense_frobLocus_of_finite hS)

end SimilitudeUntwistAndOpenFrobenius

/-! ### 3. CHT Biquadratic Similitude Patching, Satake Descent, and Two-Extension Sign Pinning -/

section BiquadraticSatakeDescent

/-- Global unramified Frobenius--Satake compatibility predicate outside `S ∪ {w | ℓ ∈ w}`,
definitionally identical to the unramified Frobenius clause of
`PolarizedGalois.IsPolarizedAutomorphicGaloisRep`. -/
@[expose] def IsUnramifiedSatakeCompat {E : Type*} [Field E] [NumberField E] (ℓ : ℕ)
    [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
    ∃ Qw : (AlgebraicClosure ℚ)[X],
      Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
        ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
        Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
        ∀ σ : Field.absoluteGaloisGroup E,
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
          (matrixToLinRep ρ σ).projectiveCharpolyRev = Qw.map i_ℓ

/-- Explicit unfolding equivalence for `PaperLib.IsUnramifiedSatakeCompat`. -/
theorem isUnramifiedSatakeCompat_iff {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    {n : ℕ} (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)) :
    IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α ρ ↔
      ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
        ∃ Qw : (AlgebraicClosure ℚ)[X],
          Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
            ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
            Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
            ∀ σ : Field.absoluteGaloisGroup E,
              IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
              (matrixToLinRep ρ σ).projectiveCharpolyRev = Qw.map i_ℓ :=
  Iff.rfl

/-- **CHT §4.3 Biquadratic Galois Similitude Patching Theorem over Number Fields**:
let `ε₁, ε₂ : Field.absoluteGaloisGroup E →* ℤˣ` be open-kernel quadratic characters (such as the
quadratic characters of two CM base-change extensions $E_1 = E \cdot F_1'$ and
$E_2 = E \cdot F_2'$), let `S` be a finite set of finite places of `E`, and let
`ρ₁, ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)` be continuous representations.
If continuous similitude twists `ψ₁, ψ₂, ψ₁₂` on `ε₁.ker`, `ε₂.ker`, and `(ε₁ * ε₂).ker` have equal
traces on arithmetic Frobenius elements outside `S ∪ {w | ℓ ∈ w}`, then `ρ₁` and `ρ₂` have identical
traces, reversed characteristic polynomials, and standard characteristic polynomials on all of
`Field.absoluteGaloisGroup E`, and are globally isomorphic when semisimple. -/
theorem cht_biquadratic_galois_patching {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (ε₁ ε₂ : Field.absoluteGaloisGroup E →* ℤˣ)
    (hε₁ : IsOpen (ε₁.ker : Set (Field.absoluteGaloisGroup E)))
    (hε₂ : IsOpen (ε₂.ker : Set (Field.absoluteGaloisGroup E)))
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hρ₁ : Continuous fun σ ↦ (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hρ₂ : Continuous fun σ ↦ (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    {ψ₁ : ε₁.ker →* (PadicAlgCl ℓ)ˣ} {ψ₂ : ε₂.ker →* (PadicAlgCl ℓ)ˣ}
    {ψ₁₂ : (ε₁ * ε₂).ker →* (PadicAlgCl ℓ)ˣ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) (hψ₁₂ : Continuous ψ₁₂)
    (heq₁ : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
        (σ : Field.absoluteGaloisGroup E) (hσ : σ ∈ ε₁.ker),
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
        matrixTraceFun (twistMatrixRep ψ₁ (ρ₁.comp ε₁.ker.subtype)) ⟨σ, hσ⟩ =
          matrixTraceFun (twistMatrixRep ψ₁ (ρ₂.comp ε₁.ker.subtype)) ⟨σ, hσ⟩)
    (heq₂ : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
        (σ : Field.absoluteGaloisGroup E) (hσ : σ ∈ ε₂.ker),
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
        matrixTraceFun (twistMatrixRep ψ₂ (ρ₁.comp ε₂.ker.subtype)) ⟨σ, hσ⟩ =
          matrixTraceFun (twistMatrixRep ψ₂ (ρ₂.comp ε₂.ker.subtype)) ⟨σ, hσ⟩)
    (heq₁₂ : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
        (σ : Field.absoluteGaloisGroup E) (hσ : σ ∈ (ε₁ * ε₂).ker),
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
        matrixTraceFun (twistMatrixRep ψ₁₂ (ρ₁.comp (ε₁ * ε₂).ker.subtype)) ⟨σ, hσ⟩ =
          matrixTraceFun (twistMatrixRep ψ₁₂ (ρ₂.comp (ε₁ * ε₂).ker.subtype)) ⟨σ, hσ⟩) :
    matrixTraceFun ρ₁ = matrixTraceFun ρ₂ ∧
      (∀ (T : PadicAlgCl ℓ) (σ : Field.absoluteGaloisGroup E),
        revCharPolyEval ρ₁ T σ = revCharPolyEval ρ₂ T σ) ∧
      (∀ σ : Field.absoluteGaloisGroup E,
        (matrixToLinRep ρ₁ σ).projectiveCharpolyRev =
          (matrixToLinRep ρ₂ σ).projectiveCharpolyRev ∧
        (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpoly =
          (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpoly) ∧
      ((matrixToLinRep ρ₁).IsSemisimpleRepresentation →
        (matrixToLinRep ρ₂).IsSemisimpleRepresentation →
        Nonempty ((matrixToLinRep ρ₁).Equiv (matrixToLinRep ρ₂))) := by
  let S_bad : Set (HeightOneSpectrum (𝓞 E)) :=
    (S : Set (HeightOneSpectrum (𝓞 E))) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}
  have hS_bad : S_bad.Finite :=
    (Finset.finite_toSet S).union (finite_places_containing_nat (Fact.out : ℓ.Prime).ne_zero)
  have hε₁₂ : IsOpen ((ε₁ * ε₂).ker : Set (Field.absoluteGaloisGroup E)) :=
    isOpen_ker_mul_of_isOpen_ker hε₁ hε₂
  have hD₁ := dense_frobLocus_preimage_openSubgroup ε₁.ker hε₁ hS_bad
  have hD₂ := dense_frobLocus_preimage_openSubgroup ε₂.ker hε₂ hS_bad
  have hD₁₂ := dense_frobLocus_preimage_openSubgroup (ε₁ * ε₂).ker hε₁₂ hS_bad
  have hpatch := cht_biquadratic_similitude_patching_charpolyRev ε₁ ε₂ hρ₁ hρ₂ hD₁ hD₂ hD₁₂
    hψ₁ hψ₂ hψ₁₂
    (fun ⟨σ, hσ⟩ hmem ↦ by
      rcases mem_frobLocus_iff.mp hmem with ⟨w, hw, Q, _, _, hfrob⟩
      exact heq₁ w (fun h ↦ hw (Or.inl h)) (fun h ↦ hw (Or.inr h)) Q σ hσ hfrob)
    (fun ⟨σ, hσ⟩ hmem ↦ by
      rcases mem_frobLocus_iff.mp hmem with ⟨w, hw, Q, _, _, hfrob⟩
      exact heq₂ w (fun h ↦ hw (Or.inl h)) (fun h ↦ hw (Or.inr h)) Q σ hσ hfrob)
    (fun ⟨σ, hσ⟩ hmem ↦ by
      rcases mem_frobLocus_iff.mp hmem with ⟨w, hw, Q, _, _, hfrob⟩
      exact heq₁₂ w (fun h ↦ hw (Or.inl h)) (fun h ↦ hw (Or.inr h)) Q σ hσ hfrob)
  refine ⟨hpatch.1, hpatch.2.1, fun σ ↦ ?_, fun hss₁ hss₂ ↦ ?_⟩
  · have hb₁ := projectiveCharpolyRev_matrixToLinRep_bridge ρ₁ σ
    have hb₂ := projectiveCharpolyRev_matrixToLinRep_bridge ρ₂ σ
    have hrev := hpatch.2.2 σ
    have hproj_eq :
        (matrixToLinRep ρ₁ σ).projectiveCharpolyRev =
          (matrixToLinRep ρ₂ σ).projectiveCharpolyRev :=
      hb₁.1.trans (hrev.trans hb₂.1.symm)
    exact ⟨hproj_eq,
      hb₁.2.1.symm.trans ((congrArg (Polynomial.reflect n) hproj_eq).trans hb₂.2.1)⟩
  · have _ : (matrixToLinRep ρ₁).IsSemisimpleRepresentation := hss₁
    have _ : (matrixToLinRep ρ₂).IsSemisimpleRepresentation := hss₂
    have hchar_eq : (matrixToLinRep ρ₁).character = (matrixToLinRep ρ₂).character := by
      funext σ
      rw [Representation.character, Representation.character, trace_matrixToLinRep,
        trace_matrixToLinRep, hpatch.1]
    exact Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation
      (matrixToLinRep ρ₁) (matrixToLinRep ρ₂) hchar_eq

private lemma charpolyRev_eq_of_twistMatrixRep_subtype {G R : Type*} [Group G] [CommRing R]
    {n : ℕ} {H : Subgroup G} (ψ : H →* Rˣ) (ρ : G →* GL (Fin n) R) {g : G} (hg : g ∈ H)
    {Q : R[X]}
    (htw : ((twistMatrixRep ψ (ρ.comp H.subtype) ⟨g, hg⟩ : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R).charpolyRev =
      Q.comp (C (ψ ⟨g, hg⟩ : R) * X)) :
    (ρ g : Matrix (Fin n) (Fin n) R).charpolyRev = Q := by
  have hu := untwist_charpolyRev_twistMatrixRep ψ (ρ.comp H.subtype) ⟨g, hg⟩
  have hcoe : ((ρ.comp H.subtype ⟨g, hg⟩ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (ρ g : Matrix (Fin n) (Fin n) R) := rfl
  rw [hcoe, htw, Polynomial.comp_assoc] at hu
  have hc : (C (ψ ⟨g, hg⟩ : R) * X).comp (C (((ψ ⟨g, hg⟩)⁻¹ : Rˣ) : R) * X) = (X : R[X]) := by
    simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  rwa [hc, Polynomial.comp_X] at hu

/-- **CHT §4.3 / Shin §6 Biquadratic Similitude Character-Peeling Descent to
`IsUnramifiedSatakeCompat`**: suppose `ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)`
restricts on `ε₁.ker`, `ε₂.ker`, and `(ε₁ * ε₂).ker` via similitude twists `ψ₁, ψ₂, ψ₁₂` to
representations whose Frobenius reversed characteristic polynomials away from `S ∪ {w | ℓ ∈ w}`
match `(Qw.map i_ℓ).comp (C (ψ_i _) * X)` where `Qw.map i_inf = unramifiedSatakeInvPoly
(N(w)^{(n-1)/2} α_w)`, with `ε₁`, `ψ₁`, and `twistMatrixRep ψ₁ (ρ.comp ε₁.ker.subtype)` unramified
at `w`. Then `ρ` satisfies `PaperLib.IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α ρ` globally. -/
theorem cht_biquadratic_unramifiedSatake_descent {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ε₁ ε₂ : Field.absoluteGaloisGroup E →* ℤˣ)
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ))
    (ψ₁ : ε₁.ker →* (PadicAlgCl ℓ)ˣ) (ψ₂ : ε₂.ker →* (PadicAlgCl ℓ)ˣ)
    (ψ₁₂ : (ε₁ * ε₂).ker →* (PadicAlgCl ℓ)ˣ)
    (hlocal : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ Qw : (AlgebraicClosure ℚ)[X],
        Qw.map i_inf = unramifiedSatakeInvPoly (fun j : Fin n ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
        ∃ (Q₀ : Ideal (𝓞 (AlgebraicClosure E))), Q₀.IsPrime ∧ Q₀.LiesOver w.asIdeal ∧
          (∀ γ : Field.absoluteGaloisGroup E,
            γ ∈ Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →
            ∃ hγ₁ : γ ∈ ε₁.ker,
              ψ₁ ⟨γ, hγ₁⟩ = 1 ∧
                twistMatrixRep ψ₁ (ρ.comp ε₁.ker.subtype) ⟨γ, hγ₁⟩ = 1) ∧
          ∃ σ₀ : Field.absoluteGaloisGroup E,
            IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀ ∧
            (∀ hσ₁ : σ₀ ∈ ε₁.ker,
              ((twistMatrixRep ψ₁ (ρ.comp ε₁.ker.subtype) ⟨σ₀, hσ₁⟩ :
                  GL (Fin n) (PadicAlgCl ℓ)) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev =
                (Qw.map i_ℓ).comp (C (ψ₁ ⟨σ₀, hσ₁⟩ : PadicAlgCl ℓ) * X)) ∧
            (∀ hσ₂ : σ₀ ∈ ε₂.ker,
              ((twistMatrixRep ψ₂ (ρ.comp ε₂.ker.subtype) ⟨σ₀, hσ₂⟩ :
                  GL (Fin n) (PadicAlgCl ℓ)) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev =
                (Qw.map i_ℓ).comp (C (ψ₂ ⟨σ₀, hσ₂⟩ : PadicAlgCl ℓ) * X)) ∧
            (∀ hσ₁₂ : σ₀ ∈ (ε₁ * ε₂).ker,
              ((twistMatrixRep ψ₁₂ (ρ.comp (ε₁ * ε₂).ker.subtype) ⟨σ₀, hσ₁₂⟩ :
                  GL (Fin n) (PadicAlgCl ℓ)) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev =
                (Qw.map i_ℓ).comp (C (ψ₁₂ ⟨σ₀, hσ₁₂⟩ : PadicAlgCl ℓ) * X))) :
    IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α ρ := by
  intro w hw hℓw
  obtain ⟨Qw, hQw_inf, Q₀, hQp, hQl, hinert, σ₀, hfrob₀, htw₁, htw₂, htw₁₂⟩ := hlocal w hw hℓw
  have hunram₀ : Q₀.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker := by
    intro γ hγ
    let γ_abs : Field.absoluteGaloisGroup E := γ
    obtain ⟨hγ₁, hψ₁_one, hσ₁_one⟩ := hinert γ_abs hγ
    change ρ γ_abs = 1
    apply Units.ext
    have hval := congrArg Units.val hσ₁_one
    rw [coe_twistMatrixRep, hψ₁_one, Units.val_one, one_smul] at hval
    exact hval
  have hchar₀ : (matrixToLinRep ρ σ₀).projectiveCharpolyRev = Qw.map i_ℓ := by
    rw [(projectiveCharpolyRev_matrixToLinRep_bridge ρ σ₀).1]
    rcases mem_quadratic_kers ε₁ ε₂ σ₀ with h₁ | h₂ | h₁₂
    · exact charpolyRev_eq_of_twistMatrixRep_subtype ψ₁ ρ h₁ (htw₁ h₁)
    · exact charpolyRev_eq_of_twistMatrixRep_subtype ψ₂ ρ h₂ (htw₂ h₂)
    · exact charpolyRev_eq_of_twistMatrixRep_subtype ψ₁₂ ρ h₁₂ (htw₁₂ h₁₂)
  refine ⟨Qw, hQw_inf, fun Q _ _ ↦ ?_⟩
  exact unramified_and_charpolyRev_forall_above_of_exists w ρ (Qw.map i_ℓ)
    hQp hQl hunram₀ hfrob₀ hchar₀ Q

/-- **CHT Two-Extension Clifford Sign-Pinning on `Field.absoluteGaloisGroup E`**:
resolves the quadratic sign-twist ambiguity
`ρ₂ = ρ₁ ∨ ρ₂ = twistMatrixRep (intUnitsCharToRing (PadicAlgCl ℓ) ε₁) ρ₁` via `ψ₂`-twisted
Frobenius trace agreement outside `S ∪ {w | ℓ ∈ w}` on an open quadratic subgroup `ε₂.ker` together
with a non-vanishing trace witness in `ε₂.ker \ ε₁.ker`. -/
theorem cht_two_extension_galois_sign_pinning {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    {ε₁ ε₂ : Field.absoluteGaloisGroup E →* ℤˣ}
    (hε₂ : IsOpen (ε₂.ker : Set (Field.absoluteGaloisGroup E)))
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hρ₁ : Continuous fun σ ↦ (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hρ₂ : Continuous fun σ ↦ (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hamb : ρ₂ = ρ₁ ∨ ρ₂ = twistMatrixRep (intUnitsCharToRing (PadicAlgCl ℓ) ε₁) ρ₁)
    {ψ₂ : ε₂.ker →* (PadicAlgCl ℓ)ˣ} (hψ₂ : Continuous ψ₂)
    (heq₂ : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
        (σ : Field.absoluteGaloisGroup E) (hσ : σ ∈ ε₂.ker),
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
        matrixTraceFun (twistMatrixRep ψ₂ (ρ₂.comp ε₂.ker.subtype)) ⟨σ, hσ⟩ =
          matrixTraceFun (twistMatrixRep ψ₂ (ρ₁.comp ε₂.ker.subtype)) ⟨σ, hσ⟩)
    (hwit : ∃ σ₀ ∈ (ε₂.ker : Set (Field.absoluteGaloisGroup E)) \
        (ε₁.ker : Set (Field.absoluteGaloisGroup E)),
        matrixTraceFun ρ₁ σ₀ ≠ 0) :
    ρ₂ = ρ₁ ∧ matrixTraceFun ρ₂ = matrixTraceFun ρ₁ := by
  let S_bad : Set (HeightOneSpectrum (𝓞 E)) :=
    (S : Set (HeightOneSpectrum (𝓞 E))) ∪ {w | (ℓ : 𝓞 E) ∈ w.asIdeal}
  have hS_bad : S_bad.Finite :=
    (Finset.finite_toSet S).union (finite_places_containing_nat (Fact.out : ℓ.Prime).ne_zero)
  have hD₂ := dense_frobLocus_preimage_openSubgroup ε₂.ker hε₂ hS_bad
  exact two_extension_sign_pinning_on_dense (by norm_num : (2 : PadicAlgCl ℓ) ≠ 0)
    hρ₁ hρ₂ hamb hD₂ hψ₂
    (fun ⟨σ, hσ⟩ hmem ↦ by
      rcases mem_frobLocus_iff.mp hmem with ⟨w, hw, Q, _, _, hfrob⟩
      exact heq₂ w (fun h ↦ hw (Or.inl h)) (fun h ↦ hw (Or.inr h)) Q σ hσ hfrob)
    hwit

/-- **Satake-Trace Criterion for Two-Extension Sign Pinning**: when `ρ₁` satisfies
`PaperLib.IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α ρ₁`, any unramified place `w₀ ∉ S` (`ℓ ∉ w₀`)
with arithmetic Frobenius `σ₀ ∈ ε₂.ker \ ε₁.ker` (split in $E_2 / E$ and inert in $E_1 / E$) and
non-vanishing Satake trace sum `∑ j, (α w₀ j : ℂ) ≠ 0` supplies the non-vanishing trace witness and
pins `ρ₂ = ρ₁`. -/
theorem cht_two_extension_satake_sign_pinning {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    {ε₁ ε₂ : Field.absoluteGaloisGroup E →* ℤˣ}
    (hε₂ : IsOpen (ε₂.ker : Set (Field.absoluteGaloisGroup E)))
    (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)}
    (hρ₁ : Continuous fun σ ↦ (ρ₁ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hρ₂ : Continuous fun σ ↦ (ρ₂ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hunram₁ : IsUnramifiedSatakeCompat ℓ i_inf i_ℓ S α ρ₁)
    (hamb : ρ₂ = ρ₁ ∨ ρ₂ = twistMatrixRep (intUnitsCharToRing (PadicAlgCl ℓ) ε₁) ρ₁)
    {ψ₂ : ε₂.ker →* (PadicAlgCl ℓ)ˣ} (hψ₂ : Continuous ψ₂)
    (heq₂ : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal]
        (σ : Field.absoluteGaloisGroup E) (hσ : σ ∈ ε₂.ker),
        IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
        matrixTraceFun (twistMatrixRep ψ₂ (ρ₂.comp ε₂.ker.subtype)) ⟨σ, hσ⟩ =
          matrixTraceFun (twistMatrixRep ψ₂ (ρ₁.comp ε₂.ker.subtype)) ⟨σ, hσ⟩)
    {w₀ : HeightOneSpectrum (𝓞 E)} (hw₀ : w₀ ∉ S) (hℓw₀ : (ℓ : 𝓞 E) ∉ w₀.asIdeal)
    {Q₀ : Ideal (𝓞 (AlgebraicClosure E))} [Q₀.IsPrime] [Q₀.LiesOver w₀.asIdeal]
    {σ₀ : Field.absoluteGaloisGroup E}
    (hfrob₀ : IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ₀ Q₀)
    (hσ₀_mem : σ₀ ∈ (ε₂.ker : Set (Field.absoluteGaloisGroup E)) \
      (ε₁.ker : Set (Field.absoluteGaloisGroup E)))
    (hsum_ne : (∑ j : Fin n, (α w₀ j : ℂ)) ≠ 0) :
    ρ₂ = ρ₁ ∧ matrixTraceFun ρ₂ = matrixTraceFun ρ₁ := by
  obtain ⟨Qw₀, hQw₀_inf, hQw₀_all⟩ := hunram₁ w₀ hw₀ hℓw₀
  have hpoly := (hQw₀_all Q₀).2 σ₀ hfrob₀
  have htr_eq : matrixTraceFun ρ₁ σ₀ = i_ℓ (-Qw₀.coeff 1) := by
    rw [← (projectiveCharpolyRev_matrixToLinRep_bridge ρ₁ σ₀).2.2.1, hpoly, coeff_map, ← map_neg]
  have hqHalf_ne :
      ((Ideal.absNorm w₀.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) ≠ 0 := by
    have hN_pos : (0 : ℝ) < (Ideal.absNorm w₀.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w₀.ne_bot))
    have hcast : (Ideal.absNorm w₀.asIdeal : ℂ) = ((Ideal.absNorm w₀.asIdeal : ℝ) : ℂ) := by
      norm_cast
    rw [hcast, ← Complex.ofReal_cpow hN_pos.le]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hN_pos _).ne'
  have hinf_ne : i_inf (-Qw₀.coeff 1) ≠ 0 := by
    rw [map_neg, ← coeff_map, hQw₀_inf, (tateNormalizedSatake_poly_bridge w₀ (α w₀)).2.1]
    exact mul_ne_zero hqHalf_ne hsum_ne
  have hq_ne : -Qw₀.coeff 1 ≠ 0 := fun h0 ↦ hinf_ne (by rw [h0, map_zero])
  have htr_ne : matrixTraceFun ρ₁ σ₀ ≠ 0 := by
    rw [htr_eq]
    exact (map_ne_zero i_ℓ).mpr hq_ne
  exact cht_two_extension_galois_sign_pinning ℓ hε₂ S hρ₁ hρ₂ hamb hψ₂ heq₂ ⟨σ₀, hσ₀_mem, htr_ne⟩

end BiquadraticSatakeDescent

/-! ### 4. Unconditional Realizations and Degree-Bound Sharpness -/

section RealizationsAndSharpness

/-- **Rank-$2$ Reversal Realization and Degree-Bound Sharpness**:
1. For `β = ![2, 3]` over `ℚ`, `eulerInvPoly β = 1 - 5X + 6X²`, `(eulerInvPoly β).reflect 2 =
   (X - 2)(X - 3)` with trace `5` and determinant `6`.
2. In `eval_reflect_unit`, the degree bound `P.natDegree ≤ n` is sharp: for `P = X² : ℚ[X]` and
   `n = 1` at `u = 2 : ℚˣ`, `(P.reflect 1).eval 2 = 4 ≠ 2^1 * P.eval (1/2) = 1/2`. -/
theorem exists_rank_two_reflect_sharpness :
    let β : Fin 2 → ℚ := ![2, 3]
    (eulerInvPoly β = 1 - C 5 * X + C 6 * X ^ 2 ∧
      (eulerInvPoly β).reflect 2 = (X - C 2) * (X - C 3) ∧
      -(eulerInvPoly β).coeff 1 = 5 ∧
      (-1 : ℚ) ^ 2 * (eulerInvPoly β).coeff 2 = 6) ∧
    (∃ (P : ℚ[X]) (u : ℚˣ),
      ¬ P.natDegree ≤ 1 ∧
      (P.reflect 1).eval (u : ℚ) ≠ (u : ℚ) ^ 1 * P.eval ((u⁻¹ : ℚˣ) : ℚ)) := by
  refine ⟨?_, ?_⟩
  · have hc := coeff_one_and_n_eulerInvPoly (![(2 : ℚ), 3])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eulerInvPoly_def, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_ofNat]
      ring
    · rw [reflect_eulerInvPoly, Fin.prod_univ_two]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · rw [hc.1, Fin.sum_univ_two]
      norm_num
    · rw [hc.2, Fin.prod_univ_two]
      norm_num
  · let u : ℚˣ := Units.mk0 2 (by norm_num)
    refine ⟨X ^ 2, u, ?_, ?_⟩
    · rw [natDegree_X_pow]
      omega
    · have hrefl : ((X ^ 2 : ℚ[X]).reflect 1) = X ^ 2 := by
        rw [reflect_monomial 1 2, revAt_eq_self_of_lt (by omega)]
      rw [hrefl, eval_pow, eval_X]
      have hu : (u : ℚ) = 2 := rfl
      have hu_inv : ((u⁻¹ : ℚˣ) : ℚ) = (2 : ℚ)⁻¹ := rfl
      rw [hu, hu_inv]
      norm_num

/-- **CM Realization of `cht_biquadratic_unramifiedSatake_descent` over $\mathbb{Q}(\zeta_4)$**:
over $E = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$ at $\ell = 5$, biquadratic similitude descent
produces an explicit inhabited witness of `PaperLib.IsUnramifiedSatakeCompat`. -/
theorem exists_cyclotomicFour_biquadratic_satake_descent :
    let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    let _ : IsCMField (CyclotomicField 4 ℚ) :=
      IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4}) ⟨4, rfl, by decide⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_5 : AlgebraicClosure ℚ →+* PadicAlgCl 5)
      (ρ : Field.absoluteGaloisGroup (CyclotomicField 4 ℚ) →* GL (Fin 1) (PadicAlgCl 5)),
      IsUnramifiedSatakeCompat 5 i_inf i_5 ∅ (fun _ _ ↦ 1) ρ := by
  let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let _ : IsCMField (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4}) ⟨4, rfl, by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let i_inf : AlgebraicClosure ℚ →+* ℂ :=
    (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := ℂ)).toRingHom
  let i_5 : AlgebraicClosure ℚ →+* PadicAlgCl 5 :=
    (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := PadicAlgCl 5)).toRingHom
  refine ⟨i_inf, i_5, 1, ?_⟩
  refine cht_biquadratic_unramifiedSatake_descent 5 i_inf i_5 ∅ (fun _ _ ↦ 1) 1 1 1 1 1 1 ?_
  intro w _ _
  obtain ⟨Q₀, σ₀, hQp, hQl, hfrob₀⟩ := exists_prime_and_isArithFrobAt_heightOneSpectrum w
  have h1_char : ((1 : Matrix (Fin 1) (Fin 1) (PadicAlgCl 5))).charpolyRev = 1 - X := by
    have hdiag : (1 : Matrix (Fin 1) (Fin 1) (PadicAlgCl 5)) =
        Matrix.diagonal (fun _ : Fin 1 ↦ (1 : PadicAlgCl 5)) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [hdiag, Matrix.charpolyRev_diagonal, Fin.prod_univ_one]
    simp
  refine ⟨1 - X, ?_, Q₀, hQp, hQl, ?_, σ₀, hfrob₀, ?_, ?_, ?_⟩
  · rw [unramifiedSatakeInvPoly_def, Fin.prod_univ_one]
    simp
  · intro γ _
    exact ⟨MonoidHom.mem_ker.mpr rfl, rfl, by simp⟩
  · intro _
    simpa using h1_char
  · intro _
    simpa using h1_char
  · intro _
    simpa using h1_char

end RealizationsAndSharpness

end PaperLib
