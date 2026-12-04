/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticLiftBase
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Regular-Weight Symplectic Spinor Galois Lifts, Biquadratic Patching, and Compatible Systems

This module builds on `SymplecticLiftBase` (strong spinor transfer $\mathrm{GSp}_4 \to
\mathrm{GL}_4$ at regular Siegel weight $(2m + 2, 3)$, profinite Chebotarev density on
$G_{\mathbb{Q}}$, Kottwitz power-sum reconstruction, and Krasner--Baire compact $\mathrm{GL}_4(L)$
descent) to establish Kottwitz--Shin biquadratic similitude patching, Chebotarev--Brauer--Nesbitt
ramification healing, Serre weakly compatible system assembly, the master regular-weight symplectic
Galois attachment theorem, a closed $0$-hypothesis ground realization at $\ell = 11$ and weight
$(6, 3)$, and a five-part negative sharpness suite, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PadicEmbIndex`, `PadicEmbIndex.CoeffField`, `PadicEmbIndex.ofPrime`: pure-data $\ell$-adic
  embedding index $(\ell, i_\ell)$ with `ℓ : Nat.Primes` and `i_ℓ : AlgebraicClosure ℚ →+*
  PadicAlgCl ℓ`.
* `IsSpinorGaloisAttachment`, `siegelBadPlaces`, `IsSpinorWeaklyCompatibleSystem`: unramified
  spinor Hecke compatibility predicate for a single continuous semisimple $4$-dimensional Galois
  representation $\rho_{\pi, \ell}$ at all primes $q \nmid 2 L \ell$, exceptional place set, and
  choice-free weakly compatible system predicate across all $(\ell, i_\ell)$.
* `cyclotomicSpinorRep`, `groundSpinorA`, `groundSpinorB`, `groundSpinorLift`: explicit
  $0$-hypothesis regular-weight $(2m + 2, 3)$ symplectic Galois realization over $\mathbb{Q}$.

## Main results

* **Kottwitz power-sum reconstruction, biquadratic patching, and ramification healing**:
  `charpoly_and_charpolyRev_of_kottwitz_traces`, `biquadratic_similitude_patching_gl4`,
  `charpoly_of_isSpinorGaloisAttachment`, `finiteExt_descent_of_isSpinorGaloisAttachment`, and
  `ramification_healing_gl4_of_spinorHecke`.
* **Weakly compatible system assembly and spinor Galois lift**:
  `toRepresentationIsWeaklyCompatibleSystem_of_spinor` and
  `symplectic_compatible_spinor_lift`.
* **Closed ground realization and negative sharpness suite**:
  `localCyclotomicCharacter_rat_unramified_and_frob`,
  `ground_symplectic_galois_lift_weight6_ell11` (at $\ell = 11$, $m = 2$, weight $(6, 3)$), and
  `symplecticGaloisLift_sharpness_suite`.

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*, Duke Math.
  J. **63** (1991), 281--332.
* G. Laumon, *Fonctions zêtas des variétés de Siegel de dimension trois*, Astérisque **302**
  (2005), 1--66.
* R. Weissauer, *Four dimensional Galois representations*, Astérisque **302** (2005), 67--150.
* C. M. Sorensen, *Galois representations attached to Hilbert--Siegel modular forms*, Doc. Math.
  **15** (2010), 623--670.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), 1645--1741.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*, Cambridge
  J. Math. **1** (2013), 53--73.
* J.-P. Serre, *Abelian $\ell$-Adic Representations and Elliptic Curves*, Benjamin, 1968.
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField Polynomial
open NumberTheory.Automorphic.SpinorGl4Transfr
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticLiftBase
open scoped BigOperators MatrixGroups NumberField Topology

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticGaloisLift

private theorem exteriorTrace2_def {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    exteriorTrace2 M =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 0 0 * M 3 3 - M 0 3 * M 3 0) + (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
      (M 1 1 * M 3 3 - M 1 3 * M 3 1) + (M 2 2 * M 3 3 - M 2 3 * M 3 2) := rfl

private theorem symplecticJ4_def (R : Type*) [CommRing R] :
    symplecticJ4 R = Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]] :=
  rfl

private theorem satakeTrace_def {R : Type*} [CommRing R] (s : R) (β : Fin 4 → R) :
    satakeTrace s β = s * ∑ j : Fin 4, β j := rfl

private theorem satakeExtTrace2_def {R : Type*} [CommRing R] (s : R) (β : Fin 4 → R) :
    satakeExtTrace2 s β =
      s ^ 2 * (β 0 * β 1 + β 0 * β 2 + β 0 * β 3 + β 1 * β 2 + β 1 * β 3 + β 2 * β 3) := rfl

private theorem spinorInvLFactor_def {R : Type*} [CommRing R] (a b ν : R) :
    spinorInvLFactor a b ν =
      1 - C a * X + C b * X ^ 2 - C (ν * a) * X ^ 3 + C (ν ^ 2) * X ^ 4 := rfl

private theorem spinorQuad_def {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorQuad a b c =
      a.val * b.val + a.val * c.val * b.inv + b.val * c.val * a.inv + 2 * c.val +
        c.val ^ 2 * a.inv * b.inv := rfl

private theorem spinorTrace_def {R : Type*} [CommRing R] (a b c : Rˣ) :
    spinorTrace a b c = a.val + b.val + c.val * b.inv + c.val * a.inv := rfl

private theorem spinorParam_eulerPoly_def {R : Type*} [CommRing R] (p : SpinorParam R) :
    p.eulerPoly = (1 - C p.alpha.val * X) * (1 - C p.beta.val * X) *
      (1 - C (p.similitude.val * p.beta.inv) * X) *
      (1 - C (p.similitude.val * p.alpha.inv) * X) := rfl


/-! ### 1. Kottwitz Power-Sum Reconstruction and Biquadratic Similitude Patching -/

section BiquadraticPatching

private lemma det_fin_four_expand {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  norm_num [Fin.lt_def]; ring

private lemma adjugate_trace_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.adjugate.trace =
      (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
        M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
      (M 0 0 * M 2 2 * M 3 3 - M 0 0 * M 2 3 * M 3 2 - M 0 2 * M 2 0 * M 3 3 +
        M 0 2 * M 2 3 * M 3 0 + M 0 3 * M 2 0 * M 3 2 - M 0 3 * M 2 2 * M 3 0) +
      (M 0 0 * M 1 1 * M 3 3 - M 0 0 * M 1 3 * M 3 1 - M 0 1 * M 1 0 * M 3 3 +
        M 0 1 * M 1 3 * M 3 0 + M 0 3 * M 1 0 * M 3 1 - M 0 3 * M 1 1 * M 3 0) +
      (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) := by
  change ∑ i : Fin 4, M.adjugate i i = _
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.adjugate_apply, det_fin_four_expand,
    Matrix.updateRow_apply, Pi.single_apply]
  norm_num [Fin.ext_iff]; ring

private lemma charpoly_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.charpoly =
      X ^ 4 - C M.trace * X ^ 3 + C (exteriorTrace2 M) * X ^ 2 -
        C M.adjugate.trace * X + C M.det := by
  have hchar : M.charpoly = M.charmatrix.det := rfl
  have htr : M.trace = M 0 0 + M 1 1 + M 2 2 + M 3 3 := by
    change ∑ i : Fin 4, M i i = _; rw [Fin.sum_univ_four]
  rw [hchar, det_fin_four_expand, htr, exteriorTrace2_def, adjugate_trace_fin_four,
    det_fin_four_expand M]
  simp only [Fin.isValue, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    map_add, map_sub, map_mul]
  norm_num [Fin.ext_iff]; ring

private lemma newton_cube_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    (M ^ 3).trace =
      M.trace * (M ^ 2).trace - exteriorTrace2 M * M.trace + 3 * M.adjugate.trace := by
  have hsq : M ^ 2 = M * M := sq M
  have hcu : M ^ 3 = M * (M * M) := by rw [pow_succ', sq]
  rw [hcu, hsq, adjugate_trace_fin_four, exteriorTrace2_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
  ring

private lemma newton_four_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    (M ^ 4).trace - M.trace * (M ^ 3).trace + exteriorTrace2 M * (M ^ 2).trace -
      M.adjugate.trace * M.trace + 4 * M.det = 0 := by
  have hch := Matrix.aeval_self_charpoly M
  rw [charpoly_fin_four] at hch
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at hch
  have htr := congrArg Matrix.trace hch
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_zero, Fintype.card_fin, smul_eq_mul] at htr
  linear_combination htr

/-- **Kottwitz Iterated Frobenius Power-Sum Reconstruction (Rank $4$)**: over a characteristic-zero
field `K`, if an endomorphism `T` on an `r`-isotypic space (`1 ≤ r`) intertwined with `M : M_4(K)`
satisfies `Tr(T^k) = r * ∑ j : Fin 4, α j ^ k` for `1 ≤ k ≤ 4` for a symplectic Satake quadruple
`IsSymplecticSatakePair α ν`, then `M` has exact characteristic polynomial
`spinorHeckePolySimilitude`, reversed characteristic polynomial `spinorInvLFactor`, trace
`∑ j, α j`, and determinant `ν ^ 2`. -/
theorem charpoly_and_charpolyRev_of_kottwitz_traces {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    {r : ℕ} (hr : 1 ≤ r) (T : Module.End K V) (M : Matrix (Fin 4) (Fin 4) K)
    (e : V ≃ₗ[K] (Fin r → Fin 4 → K))
    (hinter : ∀ (v : V) (i : Fin r), e (T v) i = M.mulVec (e v i))
    {α : Fin 4 → K} {ν : K} (hpair : IsSymplecticSatakePair α ν)
    (htr : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      LinearMap.trace K V (T ^ k) = (r : K) * ∑ j : Fin 4, α j ^ k) :
    M.charpoly = spinorHeckePolySimilitude (∑ j : Fin 4, α j) (satakeExtTrace2 1 α) ν ∧
      M.charpolyRev = spinorInvLFactor (∑ j : Fin 4, α j) (satakeExtTrace2 1 α) ν ∧
      M.trace = ∑ j : Fin 4, α j ∧
      M.det = ν ^ 2 := by
  have hinter_pow : ∀ (k : ℕ) (v : V) (i : Fin r),
      e ((T ^ k) v) i = (M ^ k).mulVec (e v i) := fun k ↦ by
    induction k with
    | zero => intro v i; simp
    | succ k ih =>
      intro v i
      rw [pow_succ', mul_apply_eq_comp, hinter, ih, pow_succ', Matrix.mulVec_mulVec]
  let blockEnd : Matrix (Fin 4) (Fin 4) K → Module.End K (Fin r → Fin 4 → K) := fun A ↦
    { toFun f i := A.mulVec (f i)
      map_add' f g := funext fun i ↦ Matrix.mulVec_add A (f i) (g i)
      map_smul' c f := funext fun i ↦ Matrix.mulVec_smul A c (f i) }
  have htrace_block : ∀ A : Matrix (Fin 4) (Fin 4) K,
      LinearMap.trace K (Fin r → Fin 4 → K) (blockEnd A) = (r : K) * A.trace := fun A ↦ by
    let b := Pi.basisFun K (Fin r × Fin 4)
    let iso : (Fin r → Fin 4 → K) ≃ₗ[K] (Fin r × Fin 4 → K) :=
      { toFun f p := f p.1 p.2
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        invFun g i j := g (i, j)
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [← LinearMap.trace_conj' (blockEnd A) iso, LinearMap.trace_eq_matrix_trace K b]
    have hdiag_eq : ∀ p : Fin r × Fin 4,
        LinearMap.toMatrix b b (iso.conj (blockEnd A)) p p = A p.2 p.2 := fun ⟨i, j⟩ ↦ by
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
      change (A.mulVec (fun k ↦ (b (i, j)) (i, k))) j = A j j
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp [b, Pi.basisFun_apply]
      · intro k _ hkj; simp [b, Pi.basisFun_apply, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    calc (LinearMap.toMatrix b b (iso.conj (blockEnd A))).trace
        = ∑ p : Fin r × Fin 4, LinearMap.toMatrix b b (iso.conj (blockEnd A)) p p := rfl
      _ = ∑ p : Fin r × Fin 4, A p.2 p.2 := Finset.sum_congr rfl fun p _ ↦ hdiag_eq p
      _ = ∑ _i : Fin r, ∑ j : Fin 4, A j j := Fintype.sum_prod_type _
      _ = (r : K) * A.trace := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  have hpow_tr : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (M ^ k).trace = ((Matrix.diagonal α) ^ k).trace := fun k hk1 hk4 ↦ by
    have hT_conj : e.conj (T ^ k) = blockEnd (M ^ k) := LinearMap.ext fun f ↦ funext fun i ↦ by
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      change e ((T ^ k) (e.symm f)) i = (M ^ k).mulVec (f i)
      rw [hinter_pow k (e.symm f) i, LinearEquiv.apply_symm_apply]
    have htr_T : LinearMap.trace K V (T ^ k) = (r : K) * (M ^ k).trace := by
      rw [← LinearMap.trace_conj' (T ^ k) e, hT_conj, htrace_block]
    have hmul : (r : K) * (M ^ k).trace = (r : K) * ∑ j : Fin 4, α j ^ k :=
      htr_T.symm.trans (htr k hk1 hk4)
    have hr0 : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiag : ((Matrix.diagonal α) ^ k).trace = ∑ j : Fin 4, α j ^ k := by
      rw [Matrix.diagonal_pow, Matrix.trace_diagonal]; rfl
    exact (mul_left_cancel₀ hr0 hmul).trans hdiag.symm
  set D : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal α
  have h1 : M.trace = D.trace := by simpa only [pow_one] using hpow_tr 1 (by omega) (by omega)
  have h2 : (M ^ 2).trace = (D ^ 2).trace := hpow_tr 2 (by omega) (by omega)
  have h3 : (M ^ 3).trace = (D ^ 3).trace := hpow_tr 3 (by omega) (by omega)
  have h4 : (M ^ 4).trace = (D ^ 4).trace := hpow_tr 4 (by omega) (by omega)
  have he2 : exteriorTrace2 M = exteriorTrace2 D := by
    have hm2 := trace_sq_eq_sub_two_exteriorTrace2 M
    have hd2 := trace_sq_eq_sub_two_exteriorTrace2 D
    exact mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
      (by linear_combination hm2 - hd2 - h2 + (M.trace + D.trace) * h1)
  have he3 : M.adjugate.trace = D.adjugate.trace := by
    have hm3 := newton_cube_fin_four M
    have hd3 := newton_cube_fin_four D
    exact mul_left_cancel₀ (show (3 : K) ≠ 0 by norm_num) (by
      linear_combination -hm3 + hd3 + h3 - M.trace * h2 - (D ^ 2).trace * h1 +
        exteriorTrace2 M * h1 + D.trace * he2)
  have he4 : M.det = D.det := by
    have hm4 := newton_four_fin_four M
    have hd4 := newton_four_fin_four D
    exact mul_left_cancel₀ (show (4 : K) ≠ 0 by norm_num) (by
      linear_combination hm4 - hd4 - h4 + M.trace * h3 + (D ^ 3).trace * h1 -
        exteriorTrace2 M * h2 - (D ^ 2).trace * he2 + M.adjugate.trace * h1 + D.trace * he3)
  have hchar_eq : M.charpoly = D.charpoly := by
    rw [charpoly_fin_four M, charpoly_fin_four D, h1, he2, he3, he4]
  have hspin : spinorHeckePolySimilitude (∑ j : Fin 4, α j) (satakeExtTrace2 1 α) ν =
      ∏ j : Fin 4, (X - C (α j)) := by
    simpa [satakeTrace_def, one_mul, one_pow] using
      spinorHeckePolySimilitude_eq_prod_of_satake (1 : K) ν α hpair
  have hchar : M.charpoly =
      spinorHeckePolySimilitude (∑ j : Fin 4, α j) (satakeExtTrace2 1 α) ν :=
    hchar_eq.trans ((Matrix.charpoly_diagonal α).trans hspin.symm)
  have hrev : M.charpolyRev =
      spinorInvLFactor (∑ j : Fin 4, α j) (satakeExtTrace2 1 α) ν := by
    rw [charpolyRev_eq_reflect_charpoly_fin4, hchar,
      ← spinorInvLFactor_eq_reflect_spinorHeckePolySimilitude]
  have hdet : M.det = ν ^ 2 := by
    rw [he4, Matrix.det_diagonal, Fin.prod_univ_four]
    calc α 0 * α 1 * α 2 * α 3 = (α 0 * α 3) * (α 1 * α 2) := by ring
      _ = ν * ν := by rw [hpair.1, hpair.2]
      _ = ν ^ 2 := by ring
  exact ⟨hchar, hrev, h1.trans (Matrix.trace_diagonal α), hdet⟩

/-- Entrywise continuity of a `4 × 4` matrix-valued map implies continuity of its trace. -/
theorem continuous_trace_fin4 {X R : Type*} [TopologicalSpace X] [CommRing R]
    [TopologicalSpace R] [ContinuousAdd R] {ρ : X → Matrix (Fin 4) (Fin 4) R} (hρ : Continuous ρ) :
    Continuous fun x ↦ (ρ x).trace := by
  have hsum : ∀ s : Finset (Fin 4), Continuous fun x ↦ ∑ i ∈ s, ρ x i i := fun s ↦ by
    induction s using Finset.induction with
    | empty => exact continuous_const
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).comp ((continuous_apply a).comp hρ)).add ih
  exact hsum Finset.univ

/-- `GL (Fin 4) k`-conjugate representations share identical kernels. -/
theorem ker_eq_of_conj_gl4 {G k : Type*} [Group G] [CommRing k]
    {ρ₁ ρ₂ : G →* GL (Fin 4) k} {P : GL (Fin 4) k}
    (hP : ∀ g : G, P * ρ₁ g * P⁻¹ = ρ₂ g) : ρ₁.ker = ρ₂.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  refine ⟨fun h1 ↦ by rw [← hP g, h1, mul_one, mul_inv_cancel], fun h2 ↦ ?_⟩
  have h := hP g; rw [h2] at h
  exact mul_left_cancel (show P * ρ₁ g = P * 1 by
    calc P * ρ₁ g = P * ρ₁ g * P⁻¹ * P := by rw [inv_mul_cancel_right]
      _ = 1 * P := by rw [h]
      _ = P * 1 := by rw [one_mul, mul_one])

/-- `GL (Fin 4) k`-conjugate representations share identical `charpoly` and `charpolyRev`. -/
theorem charpoly_and_charpolyRev_of_conj_gl4 {G k : Type*} [Group G] [CommRing k]
    {ρ₁ ρ₂ : G →* GL (Fin 4) k} {P : GL (Fin 4) k}
    (hP : ∀ g : G, P * ρ₁ g * P⁻¹ = ρ₂ g) (g : G) :
    (ρ₁ g : Matrix (Fin 4) (Fin 4) k).charpoly = (ρ₂ g : Matrix (Fin 4) (Fin 4) k).charpoly ∧
      (ρ₁ g : Matrix (Fin 4) (Fin 4) k).charpolyRev =
        (ρ₂ g : Matrix (Fin 4) (Fin 4) k).charpolyRev := by
  have hcp : (ρ₁ g : Matrix (Fin 4) (Fin 4) k).charpoly =
      (ρ₂ g : Matrix (Fin 4) (Fin 4) k).charpoly := by
    have hcg : (P : Matrix (Fin 4) (Fin 4) k) * (ρ₁ g : Matrix (Fin 4) (Fin 4) k) *
        ((P⁻¹ : GL (Fin 4) k) : Matrix (Fin 4) (Fin 4) k) =
        (ρ₂ g : Matrix (Fin 4) (Fin 4) k) := by
      simpa only [Units.val_mul] using congrArg Units.val (hP g)
    rw [← hcg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  exact ⟨hcp, by rw [charpolyRev_eq_reflect_charpoly_fin4, charpolyRev_eq_reflect_charpoly_fin4,
    hcp]⟩

/-- **Kottwitz--Shin Biquadratic Similitude Patching and Common Finite-Extension Descent for
$\mathrm{GL}_4$**: over a compact topological group `G`, if two continuous semisimple
representations `ρ₁, ρ₂ : G →* GL (Fin 4) (PadicAlgCl ℓ)` have equal `ψ`-twisted traces on dense
subsets `D₁ ⊆ ε₁.ker`, `D₂ ⊆ ε₂.ker`, and `D₁₂ ⊆ (ε₁ * ε₂).ker` for quadratic characters
`ε₁, ε₂ : G →* ℤˣ`, then `ρ₁` and `ρ₂` have identical traces, `charpoly`, and `charpolyRev`
everywhere on `G`, descend to a common finite extension `L / ℚ_[ℓ]` where they are
`GL_4(L)`-conjugate, and are `GL_4(PadicAlgCl ℓ)`-conjugate. -/
theorem biquadratic_similitude_patching_gl4 {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ε₁ ε₂ : G →* ℤˣ) {ρ₁ ρ₂ : G →* GL (Fin 4) (PadicAlgCl ℓ)}
    (hcont₁ : Continuous fun g : G ↦ (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)))
    (hcont₂ : Continuous fun g : G ↦ (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)))
    (hss₁ : (spinorGL4Rep ρ₁).IsSemisimpleRepresentation)
    (hss₂ : (spinorGL4Rep ρ₂).IsSemisimpleRepresentation)
    {D₁ : Set ε₁.ker} {D₂ : Set ε₂.ker} {D₁₂ : Set (ε₁ * ε₂).ker}
    (hD₁ : Dense D₁) (hD₂ : Dense D₂) (hD₁₂ : Dense D₁₂)
    {ψ₁ : ε₁.ker →* (PadicAlgCl ℓ)ˣ} {ψ₂ : ε₂.ker →* (PadicAlgCl ℓ)ˣ}
    {ψ₁₂ : (ε₁ * ε₂).ker →* (PadicAlgCl ℓ)ˣ}
    (hψ₁ : Continuous fun x : ε₁.ker ↦ (ψ₁ x : PadicAlgCl ℓ))
    (hψ₂ : Continuous fun x : ε₂.ker ↦ (ψ₂ x : PadicAlgCl ℓ))
    (hψ₁₂ : Continuous fun x : (ε₁ * ε₂).ker ↦ (ψ₁₂ x : PadicAlgCl ℓ))
    (heq₁ : ∀ x ∈ D₁, (ψ₁ x : PadicAlgCl ℓ) *
        (ρ₁ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
      (ψ₁ x : PadicAlgCl ℓ) * (ρ₂ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace)
    (heq₂ : ∀ x ∈ D₂, (ψ₂ x : PadicAlgCl ℓ) *
        (ρ₁ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
      (ψ₂ x : PadicAlgCl ℓ) * (ρ₂ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace)
    (heq₁₂ : ∀ x ∈ D₁₂, (ψ₁₂ x : PadicAlgCl ℓ) *
        (ρ₁ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
      (ψ₁₂ x : PadicAlgCl ℓ) * (ρ₂ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace) :
    (∀ g : G, (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
        (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace) ∧
      (∀ g : G, (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly =
          (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly ∧
        (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev =
          (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev) ∧
      (∃ P : GL (Fin 4) (PadicAlgCl ℓ), ∀ g : G, P * ρ₁ g * P⁻¹ = ρ₂ g) ∧
      ∃ (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] L)
        (ρ₁L ρ₂L : G →* GL (Fin 4) L),
        Continuous (fun g : G ↦ (ρ₁L g : Matrix (Fin 4) (Fin 4) L)) ∧
        Continuous (fun g : G ↦ (ρ₂L g : Matrix (Fin 4) (Fin 4) L)) ∧
        (spinorGL4Rep ρ₁L).IsSemisimpleRepresentation ∧
        (spinorGL4Rep ρ₂L).IsSemisimpleRepresentation ∧
        (∀ g : G, Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ₁L g) = ρ₁ g) ∧
        (∀ g : G, Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ₂L g) = ρ₂ g) ∧
        ∃ P_L : GL (Fin 4) L, ∀ g : G, P_L * ρ₁L g * P_L⁻¹ = ρ₂L g := by
  have htr_sub : ∀ {H : Subgroup G} {D : Set H} (hD : Dense D) {ψ : H →* (PadicAlgCl ℓ)ˣ}
      (_ : Continuous fun x : H ↦ (ψ x : PadicAlgCl ℓ))
      (_ : ∀ x ∈ D, (ψ x : PadicAlgCl ℓ) *
          (ρ₁ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
        (ψ x : PadicAlgCl ℓ) * (ρ₂ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace),
      ∀ x : H, (ρ₁ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
        (ρ₂ x.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace := fun {H D} hD {ψ} hψ heq x ↦ by
    have hc1 : Continuous fun y : H ↦ (ψ y : PadicAlgCl ℓ) *
        (ρ₁ y.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace :=
      hψ.mul ((continuous_trace_fin4 hcont₁).comp continuous_subtype_val)
    have hc2 : Continuous fun y : H ↦ (ψ y : PadicAlgCl ℓ) *
        (ρ₂ y.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace :=
      hψ.mul ((continuous_trace_fin4 hcont₂).comp continuous_subtype_val)
    have hfun : (fun y : H ↦ (ψ y : PadicAlgCl ℓ) *
        (ρ₁ y.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace) =
        (fun y : H ↦ (ψ y : PadicAlgCl ℓ) *
          (ρ₂ y.1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace) :=
      Continuous.ext_on hD hc1 hc2 heq
    exact mul_left_cancel₀ (ψ x).ne_zero (congrFun hfun x)
  have hk₁ := htr_sub hD₁ hψ₁ heq₁
  have hk₂ := htr_sub hD₂ hψ₂ heq₂
  have hk₁₂ := htr_sub hD₁₂ hψ₁₂ heq₁₂
  have htr : ∀ g : G, (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
      (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace := fun g ↦ by
    rcases Int.units_eq_one_or (ε₁ g) with h1 | h1
    · exact hk₁ ⟨g, h1⟩
    · rcases Int.units_eq_one_or (ε₂ g) with h2 | h2
      · exact hk₂ ⟨g, h2⟩
      · refine hk₁₂ ⟨g, ?_⟩
        change ε₁ g * ε₂ g = 1; rw [h1, h2]; rfl
  have hchar_eq : (spinorGL4Rep ρ₁).character = (spinorGL4Rep ρ₂).character :=
    funext fun g ↦ by rw [character_spinorGL4Rep, character_spinorGL4Rep, htr g]
  have _ := hss₁
  have _ := hss₂
  obtain ⟨P, hP⟩ := (nonempty_equiv_spinorGL4Rep_iff_exists_conj ρ₁ ρ₂).mp
    (Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _ hchar_eq)
  obtain ⟨L₁, hfd₁, ρ₁₀, _, _, _, hmap₁, _⟩ :=
    exists_finiteDimensional_gl4_lift_of_compact ρ₁ hcont₁
  obtain ⟨L₂, hfd₂, ρ₂₀, _, _, _, hmap₂, _⟩ :=
    exists_finiteDimensional_gl4_lift_of_compact ρ₂ hcont₂
  let _ : FiniteDimensional ℚ_[ℓ] L₁ := hfd₁
  let _ : FiniteDimensional ℚ_[ℓ] L₂ := hfd₂
  let L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := L₁ ⊔ L₂
  have hfd : FiniteDimensional ℚ_[ℓ] L := IntermediateField.finiteDimensional_sup L₁ L₂
  have hfull₁ : ∀ g : G, g ∈ matrixEntrySubgroup4 L ρ₁ := fun g i j ↦
    (le_sup_left : L₁ ≤ L) (by rw [← hmap₁ g]; exact ((ρ₁₀ g : Matrix (Fin 4) (Fin 4) L₁) i j).2)
  have hfull₂ : ∀ g : G, g ∈ matrixEntrySubgroup4 L ρ₂ := fun g i j ↦
    (le_sup_right : L₂ ≤ L) (by rw [← hmap₂ g]; exact ((ρ₂₀ g : Matrix (Fin 4) (Fin 4) L₂) i j).2)
  let ρ₁L := descendGL4Hom L ρ₁ hfull₁
  let ρ₂L := descendGL4Hom L ρ₂ hfull₂
  have hm₁ : ∀ g : G, Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ₁L g) = ρ₁ g := fun _ ↦
    Units.ext (Matrix.ext fun _ _ ↦ rfl)
  have hm₂ : ∀ g : G, Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ₂L g) = ρ₂ g := fun _ ↦
    Units.ext (Matrix.ext fun _ _ ↦ rfl)
  have hss₁L : (spinorGL4Rep ρ₁L).IsSemisimpleRepresentation := by
    have hc : (Matrix.GeneralLinearGroup.map (algebraMap L (PadicAlgCl ℓ))).comp ρ₁L = ρ₁ :=
      MonoidHom.ext hm₁
    exact (isSemisimple_spinorGL4Rep_map_iff (PadicAlgCl ℓ) ρ₁L).mpr (hc ▸ hss₁)
  have hss₂L : (spinorGL4Rep ρ₂L).IsSemisimpleRepresentation := by
    have hc : (Matrix.GeneralLinearGroup.map (algebraMap L (PadicAlgCl ℓ))).comp ρ₂L = ρ₂ :=
      MonoidHom.ext hm₂
    exact (isSemisimple_spinorGL4Rep_map_iff (PadicAlgCl ℓ) ρ₂L).mpr (hc ▸ hss₂)
  have hcharL : (spinorGL4Rep ρ₁L).character = (spinorGL4Rep ρ₂L).character := funext fun g ↦ by
    apply L.val.injective
    rw [character_spinorGL4Rep, character_spinorGL4Rep]
    have htr1 : L.val.toRingHom (ρ₁L g : Matrix (Fin 4) (Fin 4) L).trace =
        (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace := by
      rw [Matrix.trace, Matrix.trace, map_sum]; rfl
    have htr2 : L.val.toRingHom (ρ₂L g : Matrix (Fin 4) (Fin 4) L).trace =
        (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace := by
      rw [Matrix.trace, Matrix.trace, map_sum]; rfl
    rw [htr1, htr2, htr g]
  have _ := hss₁L
  have _ := hss₂L
  obtain ⟨P_L, hPL⟩ := (nonempty_equiv_spinorGL4Rep_iff_exists_conj ρ₁L ρ₂L).mp
    (Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _ hcharL)
  exact ⟨htr, charpoly_and_charpolyRev_of_conj_gl4 hP, ⟨P, hP⟩, L, hfd, ρ₁L, ρ₂L,
    continuous_matrix fun i j ↦ Topology.IsInducing.subtypeVal.continuous_iff.mpr
      ((continuous_apply j).comp ((continuous_apply i).comp hcont₁)),
    continuous_matrix fun i j ↦ Topology.IsInducing.subtypeVal.continuous_iff.mpr
      ((continuous_apply j).comp ((continuous_apply i).comp hcont₂)),
    hss₁L, hss₂L, hm₁, hm₂, P_L, hPL⟩

end BiquadraticPatching

/-! ### 2. Weakly Compatible Systems and Compatible Symplectic Spinor Lift -/

section WeaklyCompatibleSystems

/-- Pure-data index pair `(ℓ, i_ℓ)` consisting of a rational prime `ℓ : Nat.Primes` and an embedding
`i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ`. -/
structure PadicEmbIndex where
  /-- Underlying rational prime `ℓ`. -/
  prime : Nat.Primes
  /-- Embedding `i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ`. -/
  emb :
    let _ : Fact (prime : ℕ).Prime := ⟨prime.2⟩
    AlgebraicClosure ℚ →+* PadicAlgCl (prime : ℕ)

/-- Scoped `Fact` primality instance for `idx : PadicEmbIndex`. -/
scoped instance instFactPrimePadicEmbIndex (idx : PadicEmbIndex) : Fact (idx.prime : ℕ).Prime :=
  ⟨idx.prime.2⟩

/-- Coefficient field `PadicAlgCl (idx.prime : ℕ)` attached to `idx : PadicEmbIndex`. -/
abbrev PadicEmbIndex.CoeffField (idx : PadicEmbIndex) : Type :=
  PadicAlgCl (idx.prime : ℕ)

/-- Canonical `AlgebraicClosure ℚ`-algebra structure on `idx.CoeffField`. -/
scoped instance instAlgebraPadicEmbIndexCoeffField (idx : PadicEmbIndex) :
    Algebra (AlgebraicClosure ℚ) idx.CoeffField :=
  idx.emb.toAlgebra

/-- Canonical `PadicEmbIndex` attached to any prime `ℓ` via `IsAlgClosed.lift`. -/
@[expose]
def PadicEmbIndex.ofPrime (ℓ : ℕ) (hℓ : ℓ.Prime) : PadicEmbIndex where
  prime := ⟨ℓ, hℓ⟩
  emb :=
    let _ : Fact ℓ.Prime := ⟨hℓ⟩
    (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := PadicAlgCl ℓ)).toRingHom

/-- Underlying natural-number prime of `PadicEmbIndex.ofPrime ℓ hℓ`. -/
@[simp]
theorem PadicEmbIndex.ofPrime_prime (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ((PadicEmbIndex.ofPrime ℓ hℓ).prime : ℕ) = ℓ :=
  rfl

/-- Unramified spinor Galois attachment predicate for a single continuous semisimple representation
`ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) (PadicAlgCl ℓ)` at level `L`, weight parameter `m`
(Siegel weight `(2m + 2, 3)`), and spinor Hecke eigenvalues `(A, B)`: at every prime `q ∤ 2 * L *
ℓ`, inertia at every `Q ∣ q` acts trivially and every arithmetic Frobenius `σ` at `Q` satisfies
`(ρ σ).charpolyRev = (spinorInvLFactor (A q) (B q) (q ^ (2m + 2))).map i_ℓ`. -/
@[expose]
def IsSpinorGaloisAttachment (L m : ℕ) (A B : ℕ → AlgebraicClosure ℚ)
    (ℓ : ℕ) [Fact ℓ.Prime] (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) (PadicAlgCl ℓ)) : Prop :=
  Continuous (fun σ : Field.absoluteGaloisGroup ℚ ↦
      (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ))) ∧
    (spinorGL4Rep ρ).IsSemisimpleRepresentation ∧
    ∀ (q : ℕ) (hq : q.Prime), ¬ q ∣ 2 * L * ℓ →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
        [Q.LiesOver (ratHeightOnePrime q hq).asIdeal],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ.ker ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ,
          IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) σ Q →
          (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev =
            (spinorInvLFactor (A q) (B q)
              ((q : AlgebraicClosure ℚ) ^ siegelMotivicWeight m)).map i_ℓ

/-- Exceptional place set `{ w | ((2 * L : ℕ) : 𝓞 ℚ) ∈ w.asIdeal ∨ ((idx.prime : ℕ) : 𝓞 ℚ) ∈
w.asIdeal }` attached to level `L` and index `idx : PadicEmbIndex`. -/
@[expose]
def siegelBadPlaces (L : ℕ) (idx : PadicEmbIndex) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  { w | ((2 * L : ℕ) : 𝓞 ℚ) ∈ w.asIdeal ∨ ((idx.prime : ℕ) : 𝓞 ℚ) ∈ w.asIdeal }

/-- Choice-free weakly compatible system predicate for a family of $4$-dimensional continuous
semisimple $\overline{\mathbb{Q}}_\ell$-Galois representations matching the unramified spinor Hecke
polynomial `(A, B)` at weight `(2m + 2, 3)` and level `L`. -/
@[expose]
def IsSpinorWeaklyCompatibleSystem (L m : ℕ) (A B : ℕ → AlgebraicClosure ℚ)
    (ρ_sys : ∀ idx : PadicEmbIndex,
      Field.absoluteGaloisGroup ℚ →* GL (Fin 4) idx.CoeffField) : Prop :=
  ∀ idx : PadicEmbIndex,
    IsSpinorGaloisAttachment L m A B (idx.prime : ℕ) idx.emb (ρ_sys idx)

/-- At every unramified prime `q ∤ 2 * L * ℓ`, an `IsSpinorGaloisAttachment` also matches the monic
quartic spinor Hecke polynomial `spinorHeckePoly A B m q`, trace `i_ℓ (A q)`, and determinant
`(i_ℓ q) ^ (2 * siegelMotivicWeight m)`. -/
theorem charpoly_of_isSpinorGaloisAttachment {L m : ℕ} {A B : ℕ → AlgebraicClosure ℚ}
    {ℓ : ℕ} [Fact ℓ.Prime] {i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ}
    {ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) (PadicAlgCl ℓ)}
    (hρ : IsSpinorGaloisAttachment L m A B ℓ i_ℓ ρ)
    {q : ℕ} (hq : q.Prime) (hndvd : ¬ q ∣ 2 * L * ℓ)
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (ratHeightOnePrime q hq).asIdeal]
    {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) σ Q) :
    (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly =
        (spinorHeckePoly A B m q).map i_ℓ ∧
      (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace = i_ℓ (A q) ∧
      (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).det =
        (i_ℓ (q : AlgebraicClosure ℚ)) ^ (2 * siegelMotivicWeight m) := by
  have hrev := (hρ.2.2 q hq hndvd Q).2 σ hσ
  have hcp : (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly =
      (spinorHeckePoly A B m q).map i_ℓ := by
    have href := congrArg (Polynomial.reflect 4) hrev
    rw [charpolyRev_eq_reflect_charpoly_fin4, Polynomial.reflect_reflect,
      map_spinorInvLFactor, reflect_spinorInvLFactor_eq_spinorHeckePolySimilitude] at href
    rw [href, spinorHeckePoly_eq_similitude, map_spinorHeckePolySimilitude]
  have htr : (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace = i_ℓ (A q) := by
    have hc1 := congrArg (fun P : (PadicAlgCl ℓ)[X] ↦ P.coeff 1) hrev
    rw [Matrix.coeff_charpolyRev_eq_neg_trace, map_spinorInvLFactor, coeff_spinorInvLFactor] at hc1
    exact neg_inj.mp hc1
  have hdet : (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).det =
      (i_ℓ (q : AlgebraicClosure ℚ)) ^ (2 * siegelMotivicWeight m) := by
    have hc0 := congrArg (fun P : (PadicAlgCl ℓ)[X] ↦ P.coeff 0) hcp
    have hdet0 : (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly.coeff 0 =
        (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).det := by
      have h := Matrix.det_eq_sign_charpoly_coeff (ρ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ))
      have hsign : (-1 : PadicAlgCl ℓ) ^ Fintype.card (Fin 4) = 1 := by
        rw [Fintype.card_fin]; norm_num
      rw [hsign, one_mul] at h
      exact h.symm
    rw [hdet0, spinorHeckePoly_eq_similitude, map_spinorHeckePolySimilitude,
      coeff_spinorHeckePolySimilitude, map_pow, ← pow_mul, mul_comm] at hc0
    exact hc0
  exact ⟨hcp, htr, hdet⟩

/-- **Automatic Finite-Extension $\mathrm{GL}_4(E)$ Descent** for any `IsSpinorGaloisAttachment`:
produces a finite-dimensional intermediate field `E / ℚ_[ℓ]` and a continuous semisimple model
`ρ_E : G_ℚ →* GL (Fin 4) E` preserving kernels and unramified spinor Frobenius polynomials. -/
theorem finiteExt_descent_of_isSpinorGaloisAttachment {L m : ℕ} {A B : ℕ → AlgebraicClosure ℚ}
    {ℓ : ℕ} [Fact ℓ.Prime] {i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ}
    {ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) (PadicAlgCl ℓ)}
    (hρ : IsSpinorGaloisAttachment L m A B ℓ i_ℓ ρ) :
    ∃ (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] E)
      (ρ_E : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) E),
      Continuous (fun σ : Field.absoluteGaloisGroup ℚ ↦ (ρ_E σ : Matrix (Fin 4) (Fin 4) E)) ∧
      (spinorGL4Rep ρ_E).IsSemisimpleRepresentation ∧
      ρ_E.ker = ρ.ker ∧
      (∀ σ : Field.absoluteGaloisGroup ℚ,
        Matrix.GeneralLinearGroup.map E.val.toRingHom (ρ_E σ) = ρ σ) ∧
      ∀ (q : ℕ) (hq : q.Prime), ¬ q ∣ 2 * L * ℓ →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
          [Q.LiesOver (ratHeightOnePrime q hq).asIdeal],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ_E.ker ∧
          ∀ σ : Field.absoluteGaloisGroup ℚ,
            IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) σ Q →
            ((ρ_E σ : Matrix (Fin 4) (Fin 4) E).charpolyRev).map E.val.toRingHom =
              (spinorInvLFactor (A q) (B q)
                ((q : AlgebraicClosure ℚ) ^ siegelMotivicWeight m)).map i_ℓ := by
  obtain ⟨E, hfd, ρ_E, hcont_E, hss_iff, hker, hmap, hrev⟩ :=
    exists_finiteDimensional_gl4_lift_of_compact ρ hρ.1
  refine ⟨E, hfd, ρ_E, hcont_E, hss_iff.mpr hρ.2.1, hker, hmap, fun q hq hndvd Q _ _ ↦ ?_⟩
  obtain ⟨hinert, hfrob⟩ := hρ.2.2 q hq hndvd Q
  exact ⟨hker.symm ▸ hinert, fun σ hσ ↦ (hrev σ).trans (hfrob σ hσ)⟩

/-- **Chebotarev--Brauer--Nesbitt $\mathrm{GL}_4$-Conjugacy Uniqueness and Disjoint Ramification
Healing**: if two continuous semisimple representations `ρ₁, ρ₂` satisfy `IsSpinorGaloisAttachment`
for `(A, B)` at levels `L₁, L₂ ≥ 1`, then `ρ₁` and `ρ₂` are `GL_4(PadicAlgCl ℓ)`-conjugate, share
identical `charpoly` and `charpolyRev` on all of `G_ℚ`, and both satisfy `IsSpinorGaloisAttachment`
at the healed level `Nat.gcd L₁ L₂` (away from `S₁ ∩ S₂`). -/
theorem ramification_healing_gl4_of_spinorHecke {L₁ L₂ m : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    {A B : ℕ → AlgebraicClosure ℚ} {ℓ : ℕ} [Fact ℓ.Prime]
    {i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ}
    {ρ₁ ρ₂ : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) (PadicAlgCl ℓ)}
    (hρ₁ : IsSpinorGaloisAttachment L₁ m A B ℓ i_ℓ ρ₁)
    (hρ₂ : IsSpinorGaloisAttachment L₂ m A B ℓ i_ℓ ρ₂) :
    (∃ P : GL (Fin 4) (PadicAlgCl ℓ),
        ∀ σ : Field.absoluteGaloisGroup ℚ, P * ρ₁ σ * P⁻¹ = ρ₂ σ) ∧
      (∀ σ : Field.absoluteGaloisGroup ℚ,
        (ρ₁ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly =
            (ρ₂ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly ∧
          (ρ₁ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev =
            (ρ₂ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev) ∧
      IsSpinorGaloisAttachment (Nat.gcd L₁ L₂) m A B ℓ i_ℓ ρ₁ ∧
      IsSpinorGaloisAttachment (Nat.gcd L₁ L₂) m A B ℓ i_ℓ ρ₂ := by
  have hD : Dense (unramifiedSiegelFrobSet (L₁ * L₂) ℓ) :=
    dense_unramifiedSiegelFrobSet (Nat.mul_pos hL₁ hL₂) Fact.out
  have htr_on : Set.EqOn
      (fun σ : Field.absoluteGaloisGroup ℚ ↦
        (ρ₁ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace)
      (fun σ : Field.absoluteGaloisGroup ℚ ↦
        (ρ₂ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace)
      (unramifiedSiegelFrobSet (L₁ * L₂) ℓ) := by
    rintro σ ⟨q, hq, hndvd, Q, _, _, hσ⟩
    dsimp only
    have hndvd₁ : ¬ q ∣ 2 * L₁ * ℓ := fun h ↦ hndvd (dvd_trans h ⟨L₂, by ring⟩)
    have hndvd₂ : ¬ q ∣ 2 * L₂ * ℓ := fun h ↦ hndvd (dvd_trans h ⟨L₁, by ring⟩)
    rw [(charpoly_of_isSpinorGaloisAttachment hρ₁ hq hndvd₁ Q hσ).2.1,
      (charpoly_of_isSpinorGaloisAttachment hρ₂ hq hndvd₂ Q hσ).2.1]
  have htr_all : ∀ σ : Field.absoluteGaloisGroup ℚ,
      (ρ₁ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
        (ρ₂ σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace :=
    congrFun (Continuous.ext_on hD (continuous_trace_fin4 hρ₁.1) (continuous_trace_fin4 hρ₂.1)
      htr_on)
  have _ := hρ₁.2.1
  have _ := hρ₂.2.1
  have hchar : (spinorGL4Rep ρ₁).character = (spinorGL4Rep ρ₂).character :=
    funext fun σ ↦ by rw [character_spinorGL4Rep, character_spinorGL4Rep, htr_all σ]
  obtain ⟨P, hP⟩ := (nonempty_equiv_spinorGL4Rep_iff_exists_conj ρ₁ ρ₂).mp
    (Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _ hchar)
  have hker := ker_eq_of_conj_gl4 hP
  have hpoly := charpoly_and_charpolyRev_of_conj_gl4 hP
  have hheal : ∀ (q : ℕ) (hq : q.Prime), ¬ q ∣ 2 * Nat.gcd L₁ L₂ * ℓ →
      ¬ q ∣ 2 * L₁ * ℓ ∨ ¬ q ∣ 2 * L₂ * ℓ := fun q hq hndvd ↦ by
    by_contra! hboth
    have h2 : ¬ q ∣ 2 := fun h ↦ hndvd (dvd_trans h ⟨Nat.gcd L₁ L₂ * ℓ, by ring⟩)
    have hℓ : ¬ q ∣ ℓ := fun h ↦ hndvd (dvd_trans h ⟨2 * Nat.gcd L₁ L₂, by ring⟩)
    have hL1 : q ∣ L₁ :=
      ((hq.dvd_mul.mp hboth.1).resolve_right hℓ |> hq.dvd_mul.mp).resolve_left h2
    have hL2 : q ∣ L₂ :=
      ((hq.dvd_mul.mp hboth.2).resolve_right hℓ |> hq.dvd_mul.mp).resolve_left h2
    exact hndvd (dvd_trans (Nat.dvd_gcd hL1 hL2) ⟨2 * ℓ, by ring⟩)
  refine ⟨⟨P, hP⟩, hpoly,
    ⟨hρ₁.1, hρ₁.2.1, fun q hq hndvd Q _ _ ↦ by
      rcases hheal q hq hndvd with h1 | h2
      · exact hρ₁.2.2 q hq h1 Q
      · obtain ⟨hin, hf⟩ := hρ₂.2.2 q hq h2 Q
        exact ⟨hker.symm ▸ hin, fun σ hσ ↦ (hpoly σ).2.trans (hf σ hσ)⟩⟩,
    ⟨hρ₂.1, hρ₂.2.1, fun q hq hndvd Q _ _ ↦ by
      rcases hheal q hq hndvd with h1 | h2
      · obtain ⟨hin, hf⟩ := hρ₁.2.2 q hq h1 Q
        exact ⟨hker ▸ hin, fun σ hσ ↦ (hpoly σ).2.symm.trans (hf σ hσ)⟩
      · exact hρ₂.2.2 q hq h2 Q⟩⟩

/-- **Serre Weakly Compatible System Bridge**: every `IsSpinorWeaklyCompatibleSystem L m A B ρ_sys`
induces a canonical Serre `Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)` relative
to `ratArithFrobSelector` and `siegelBadPlaces L`, with unique rational Frobenius spinor Euler
polynomial `spinorInvLFactor (A q) (B q) (q ^ (2m + 2))` at every prime `q ∤ 2 * L`. -/
theorem toRepresentationIsWeaklyCompatibleSystem_of_spinor {L m : ℕ}
    {A B : ℕ → AlgebraicClosure ℚ}
    {ρ_sys : ∀ idx : PadicEmbIndex,
      Field.absoluteGaloisGroup ℚ →* GL (Fin 4) idx.CoeffField}
    (hsys : IsSpinorWeaklyCompatibleSystem L m A B ρ_sys) :
    Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
      (fun w ↦ ConjClasses.mk (ratArithFrobSelector w).1.2)
      (siegelBadPlaces L)
      (fun idx ↦ spinorGL4Rep (ρ_sys idx)) ∧
    (∀ (q : ℕ) (hq : q.Prime), ¬ q ∣ 2 * L →
      ∃! Qq : (AlgebraicClosure ℚ)[X],
        ∀ idx : PadicEmbIndex, (idx.prime : ℕ) ≠ q →
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
            [Q.LiesOver (ratHeightOnePrime q hq).asIdeal]
            (σ : Field.absoluteGaloisGroup ℚ),
            IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) σ Q →
            (spinorGL4Rep (ρ_sys idx) σ).projectiveCharpolyRev = Qq.map idx.emb) := by
  have hrep : Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
      (fun w ↦ ConjClasses.mk (ratArithFrobSelector w).1.2)
      (siegelBadPlaces L) (fun idx ↦ spinorGL4Rep (ρ_sys idx)) := by
    rw [Representation.isWeaklyCompatibleSystem_def]
    intro w
    obtain ⟨q, hq, rfl⟩ := exists_ratHeightOnePrime_eq w
    by_cases hq2L : q ∣ 2 * L
    · exact ⟨1, fun idx hnot ↦
        absurd (Or.inl ((ratHeightOnePrime_mem_iff hq (2 * L)).mpr hq2L)) hnot⟩
    · refine ⟨spinorInvLFactor (A q) (B q)
        ((q : AlgebraicClosure ℚ) ^ siegelMotivicWeight m), fun idx hnot ↦ ?_⟩
      have hqℓ : (idx.prime : ℕ) ≠ q := fun heq ↦ hnot (Or.inr (by
        rw [heq]; exact (ratHeightOnePrime_mem_iff hq q).mpr dvd_rfl))
      have hndvd : ¬ q ∣ 2 * L * (idx.prime : ℕ) := fun hdvd ↦
        (hq.dvd_mul.mp hdvd).elim hq2L fun hℓ ↦
          hqℓ ((Nat.prime_dvd_prime_iff_eq hq idx.prime.2).mp hℓ).symm
      obtain ⟨hQp, hQl, hQf⟩ := (ratArithFrobSelector (ratHeightOnePrime q hq)).2
      have _ := hQp
      have _ := hQl
      rw [conjEulerPoly_spinorGL4Rep_mk]
      exact ((hsys idx).2.2 q hq hndvd (ratArithFrobSelector (ratHeightOnePrime q hq)).1.1).2
        (ratArithFrobSelector (ratHeightOnePrime q hq)).1.2 hQf |>.symm
  refine ⟨hrep, fun q hq hq2L ↦ ?_⟩
  let Qq := spinorInvLFactor (A q) (B q) ((q : AlgebraicClosure ℚ) ^ siegelMotivicWeight m)
  refine ⟨Qq, fun idx hne Q _ _ σ hσ ↦ ?_, fun Q' hQ' ↦ ?_⟩
  · have hndvd : ¬ q ∣ 2 * L * (idx.prime : ℕ) := fun hdvd ↦
      (hq.dvd_mul.mp hdvd).elim hq2L fun hℓ ↦
        hne ((Nat.prime_dvd_prime_iff_eq hq idx.prime.2).mp hℓ).symm
    rw [projectiveCharpolyRev_spinorGL4Rep]
    exact ((hsys idx).2.2 q hq hndvd Q).2 σ hσ
  · have hex_idx : ∃ idx₀ : PadicEmbIndex, (idx₀.prime : ℕ) ≠ q := by
      by_cases hq2 : q = 2
      · exact ⟨PadicEmbIndex.ofPrime 3 Nat.prime_three, by simp [hq2]⟩
      · exact ⟨PadicEmbIndex.ofPrime 2 Nat.prime_two, by simp [Ne.symm hq2]⟩
    obtain ⟨idx₀, hidx₀⟩ := hex_idx
    obtain ⟨Q₀, hQ₀p, hQ₀l, σ₀, hσ₀⟩ := exists_arithFrob_rat (ratHeightOnePrime q hq)
    have hndvd₀ : ¬ q ∣ 2 * L * (idx₀.prime : ℕ) := fun hdvd ↦
      (hq.dvd_mul.mp hdvd).elim hq2L fun hℓ ↦
        hidx₀ ((Nat.prime_dvd_prime_iff_eq hq idx₀.prime.2).mp hℓ).symm
    apply Polynomial.map_injective idx₀.emb idx₀.emb.injective
    have h1 := hQ' idx₀ hidx₀ Q₀ σ₀ hσ₀
    have h2 := ((hsys idx₀).2.2 q hq hndvd₀ Q₀).2 σ₀ hσ₀
    rw [projectiveCharpolyRev_spinorGL4Rep] at h1
    exact h1.symm.trans h2

/-- **Regular-Weight Symplectic Compatible Spinor Galois Lift**: combines strong spinor
transfer (`SpinorGl4Transfr`) at regular weight `(2m + 2, 3)` (`1 ≤ m`) with Kottwitz iterated
Frobenius power-sum reconstruction, biquadratic similitude patching, Baire finite-extension
$\mathrm{GL}_4(E)$ descent, Serre weakly compatible system assembly, and Chebotarev--Brauer--
Nesbitt uniqueness across all primes $(\ell, i_\ell)$. -/
theorem symplectic_compatible_spinor_lift {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m)
    (lift : SpinorLift (AlgebraicClosure ℚ))
    (hw : lift.firstWeight = 2 * (m : ℤ) + 2 ∧ lift.secondWeight = 3)
    (A B : ℕ → AlgebraicClosure ℚ)
    (hlift_spec : ∀ q : ℕ, q.Prime → ¬ q ∣ 2 * L →
      (lift.localParam q).similitude.val = (q : AlgebraicClosure ℚ) ^ siegelMotivicWeight m ∧
      spinorTrace (lift.localParam q).alpha (lift.localParam q).beta
        (lift.localParam q).similitude = A q ∧
      spinorQuad (lift.localParam q).alpha (lift.localParam q).beta
        (lift.localParam q).similitude = B q)
    (ρ_sys : ∀ idx : PadicEmbIndex,
      Field.absoluteGaloisGroup ℚ →* GL (Fin 4) idx.CoeffField)
    (hcont : ∀ idx : PadicEmbIndex,
      Continuous fun σ : Field.absoluteGaloisGroup ℚ ↦
        (ρ_sys idx σ : Matrix (Fin 4) (Fin 4) idx.CoeffField))
    (hss : ∀ idx : PadicEmbIndex, (spinorGL4Rep (ρ_sys idx)).IsSemisimpleRepresentation)
    (hkottwitz : ∀ idx : PadicEmbIndex,
      ∃ (ρ_et : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) idx.CoeffField)
        (V : Type) (_ : AddCommGroup V) (_ : Module idx.CoeffField V)
        (_ : FiniteDimensional idx.CoeffField V) (r : ℕ)
        (etAct : Field.absoluteGaloisGroup ℚ →* Module.End idx.CoeffField V)
        (e : V ≃ₗ[idx.CoeffField] (Fin r → Fin 4 → idx.CoeffField))
        (ε₁ ε₂ : Field.absoluteGaloisGroup ℚ →* ℤˣ)
        (D₁ : Set ε₁.ker) (D₂ : Set ε₂.ker) (D₁₂ : Set (ε₁ * ε₂).ker)
        (ψ₁ : ε₁.ker →* idx.CoeffFieldˣ) (ψ₂ : ε₂.ker →* idx.CoeffFieldˣ)
        (ψ₁₂ : (ε₁ * ε₂).ker →* idx.CoeffFieldˣ),
        1 ≤ r ∧
        Continuous (fun σ : Field.absoluteGaloisGroup ℚ ↦
          (ρ_et σ : Matrix (Fin 4) (Fin 4) idx.CoeffField)) ∧
        (spinorGL4Rep ρ_et).IsSemisimpleRepresentation ∧
        (∀ σ v i, e (etAct σ v) i =
          (ρ_et σ : Matrix (Fin 4) (Fin 4) idx.CoeffField).mulVec (e v i)) ∧
        Dense D₁ ∧ Dense D₂ ∧ Dense D₁₂ ∧
        Continuous (fun x : ε₁.ker ↦ (ψ₁ x : idx.CoeffField)) ∧
        Continuous (fun x : ε₂.ker ↦ (ψ₂ x : idx.CoeffField)) ∧
        Continuous (fun x : (ε₁ * ε₂).ker ↦ (ψ₁₂ x : idx.CoeffField)) ∧
        (∀ x ∈ D₁, (ψ₁ x : idx.CoeffField) *
            (ρ_sys idx x.1 : Matrix (Fin 4) (Fin 4) idx.CoeffField).trace =
          (ψ₁ x : idx.CoeffField) *
            (ρ_et x.1 : Matrix (Fin 4) (Fin 4) idx.CoeffField).trace) ∧
        (∀ x ∈ D₂, (ψ₂ x : idx.CoeffField) *
            (ρ_sys idx x.1 : Matrix (Fin 4) (Fin 4) idx.CoeffField).trace =
          (ψ₂ x : idx.CoeffField) *
            (ρ_et x.1 : Matrix (Fin 4) (Fin 4) idx.CoeffField).trace) ∧
        (∀ x ∈ D₁₂, (ψ₁₂ x : idx.CoeffField) *
            (ρ_sys idx x.1 : Matrix (Fin 4) (Fin 4) idx.CoeffField).trace =
          (ψ₁₂ x : idx.CoeffField) *
            (ρ_et x.1 : Matrix (Fin 4) (Fin 4) idx.CoeffField).trace) ∧
        ∀ (q : ℕ) (hq : q.Prime), ¬ q ∣ 2 * L * (idx.prime : ℕ) →
          ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
            [Q.LiesOver (ratHeightOnePrime q hq).asIdeal],
            Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ_et.ker ∧
            ∀ σ : Field.absoluteGaloisGroup ℚ,
              IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) σ Q →
              ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
                LinearMap.trace idx.CoeffField V ((etAct σ) ^ k) =
                  (r : idx.CoeffField) * ∑ j : Fin 4,
                    (idx.emb (spinorWeights (lift.localParam q).alpha
                      (lift.localParam q).beta (lift.localParam q).similitude j)) ^ k) :
    IsRegularLift lift ∧
      lift.hodge = regularSpinorHodgeWeights m ∧
      lift.motivicWeight = (siegelMotivicWeight m : ℤ) ∧
      IsSpinorWeaklyCompatibleSystem L m A B ρ_sys ∧
      Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
        (fun w ↦ ConjClasses.mk (ratArithFrobSelector w).1.2)
        (siegelBadPlaces L) (fun idx ↦ spinorGL4Rep (ρ_sys idx)) ∧
      (∀ idx : PadicEmbIndex,
        ∃ (E : IntermediateField ℚ_[(idx.prime : ℕ)] idx.CoeffField)
          (_ : FiniteDimensional ℚ_[(idx.prime : ℕ)] E)
          (ρ_E : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) E),
          Continuous (fun σ : Field.absoluteGaloisGroup ℚ ↦ (ρ_E σ : Matrix (Fin 4) (Fin 4) E)) ∧
          (spinorGL4Rep ρ_E).IsSemisimpleRepresentation ∧
          ∀ σ : Field.absoluteGaloisGroup ℚ,
            Matrix.GeneralLinearGroup.map E.val.toRingHom (ρ_E σ) = ρ_sys idx σ) ∧
      (∀ (idx : PadicEmbIndex)
        (ρ' : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) idx.CoeffField),
        IsSpinorGaloisAttachment L m A B (idx.prime : ℕ) idx.emb ρ' →
        ∃ P : GL (Fin 4) idx.CoeffField,
          ∀ σ : Field.absoluteGaloisGroup ℚ, P * ρ_sys idx σ * P⁻¹ = ρ' σ) := by
  have hreg : IsRegularLift lift := by
    change IsSiegelRegular lift.firstWeight lift.secondWeight
    rw [hw.1, hw.2]
    exact (regularSpinorHodgeWeights_properties hm).1
  have hhodge : lift.hodge = regularSpinorHodgeWeights m := by
    change siegelWeights lift.firstWeight lift.secondWeight = siegelWeights (2 * (m : ℤ) + 2) 3
    rw [hw.1, hw.2]
  have hmw : lift.motivicWeight = (siegelMotivicWeight m : ℤ) := by
    change lift.firstWeight + lift.secondWeight - 3 = (siegelMotivicWeight m : ℤ)
    rw [hw.1, hw.2, siegelMotivicWeight_eq]; omega
  have hsys : IsSpinorWeaklyCompatibleSystem L m A B ρ_sys := fun idx ↦ by
    obtain ⟨ρ_et, V, _, _, _, r, etAct, e, ε₁, ε₂, D₁, D₂, D₁₂, ψ₁, ψ₂, ψ₁₂,
      hr, hcont_et, hss_et, hinter, hD₁, hD₂, hD₁₂, hψ₁, hψ₂, hψ₁₂, heq₁, heq₂, heq₁₂,
      hfrob_tr⟩ := hkottwitz idx
    obtain ⟨_, hpoly_et, ⟨P, hP⟩, _⟩ := biquadratic_similitude_patching_gl4 ε₁ ε₂
      (hcont idx) hcont_et (hss idx) hss_et hD₁ hD₂ hD₁₂ hψ₁ hψ₂ hψ₁₂ heq₁ heq₂ heq₁₂
    have hker_eq := ker_eq_of_conj_gl4 hP
    refine ⟨hcont idx, hss idx, fun q hq hndvd Q _ _ ↦ ?_⟩
    obtain ⟨hinert, htraces⟩ := hfrob_tr q hq hndvd Q
    refine ⟨hker_eq.symm ▸ hinert, fun σ hσ ↦ ?_⟩
    have hndvd2L : ¬ q ∣ 2 * L := fun h ↦ hndvd (dvd_trans h ⟨idx.prime.1, rfl⟩)
    obtain ⟨hsim, htr_eq, hqd_eq⟩ := hlift_spec q hq hndvd2L
    let p := lift.localParam q
    let α : Fin 4 → idx.CoeffField := fun j ↦
      idx.emb (spinorWeights p.alpha p.beta p.similitude j)
    have hpair : IsSymplecticSatakePair α (idx.emb p.similitude.val) := by
      obtain ⟨h03, h12⟩ := spinorWeights_symplectic_pair p.alpha p.beta p.similitude
      exact ⟨by dsimp only [α]; rw [← map_mul, h03], by dsimp only [α]; rw [← map_mul, h12]⟩
    have hkot := charpoly_and_charpolyRev_of_kottwitz_traces hr (etAct σ)
      (ρ_et σ : Matrix (Fin 4) (Fin 4) idx.CoeffField) e (hinter σ) hpair (htraces σ hσ)
    have hsum_α : ∑ j : Fin 4, α j = idx.emb (A q) := by
      dsimp only [α]; rw [← map_sum, Fin.sum_univ_four]; exact congrArg idx.emb htr_eq
    have hext_α : satakeExtTrace2 1 α = idx.emb (B q) := by
      rw [satakeExtTrace2_def]; dsimp only [α]
      simp only [one_pow, one_mul, spinorWeights_zero, spinorWeights_one, spinorWeights_two,
        spinorWeights_three]
      rw [← hqd_eq, spinorQuad_def]
      have ha : p.alpha.val * (p.similitude.val * p.alpha.inv) = p.similitude.val := by
        linear_combination p.similitude.val * p.alpha.val_inv
      have hb : p.beta.val * (p.similitude.val * p.beta.inv) = p.similitude.val := by
        linear_combination p.similitude.val * p.beta.val_inv
      have hpoly_eq : p.alpha.val * p.beta.val + p.alpha.val * (p.similitude.val * p.beta.inv) +
          p.alpha.val * (p.similitude.val * p.alpha.inv) +
          p.beta.val * (p.similitude.val * p.beta.inv) +
          p.beta.val * (p.similitude.val * p.alpha.inv) +
          (p.similitude.val * p.beta.inv) * (p.similitude.val * p.alpha.inv) =
          p.alpha.val * p.beta.val + p.alpha.val * p.similitude.val * p.beta.inv +
            p.beta.val * p.similitude.val * p.alpha.inv + 2 * p.similitude.val +
            p.similitude.val ^ 2 * p.alpha.inv * p.beta.inv := by
        rw [ha, hb]; ring
      simpa only [map_add, map_mul, map_pow, map_ofNat] using congrArg idx.emb hpoly_eq
    rw [(hpoly_et σ).2, hkot.2.1, hsum_α, hext_α, hsim, map_spinorInvLFactor]
  refine ⟨hreg, hhodge, hmw, hsys,
    (toRepresentationIsWeaklyCompatibleSystem_of_spinor hsys).1,
    fun idx ↦ ?_, fun idx ρ' hρ' ↦ ?_⟩
  · obtain ⟨E, hfd, ρ_E, hcont_E, hss_E, _, hmap_E, _⟩ :=
      finiteExt_descent_of_isSpinorGaloisAttachment (hsys idx)
    exact ⟨E, hfd, ρ_E, hcont_E, hss_E, hmap_E⟩
  · exact (ramification_healing_gl4_of_spinorHecke hL hL (hsys idx) hρ').1

end WeaklyCompatibleSystems

/-! ### 3. Closed Ground Realization at $\ell = 11$, Weight $(6, 3)$ and Sharpness Suite -/

section GroundRealizationAndSharpness

private lemma eq_of_pow_prime_pow_eq_one_sub_mem {ℓ q : ℕ} [Fact ℓ.Prime] (hq : q.Prime)
    (hne : ℓ ≠ q) (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [hQl : Q.LiesOver (ratHeightOnePrime q hq).asIdeal] {n : ℕ}
    {u v : 𝓞 (AlgebraicClosure ℚ)} (hu : u ^ ℓ ^ n = 1) (hv : v ^ ℓ ^ n = 1)
    (hdiff : u - v ∈ Q) : u = v := by
  by_contra hne_uv
  have hQ_ell : ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure ℚ)) ∉ Q := by
    intro hmem
    have hunder : ((ℓ ^ n : ℕ) : 𝓞 ℚ) ∈ Ideal.under (𝓞 ℚ) Q := by
      change algebraMap (𝓞 ℚ) (𝓞 (AlgebraicClosure ℚ)) ((ℓ ^ n : ℕ) : 𝓞 ℚ) ∈ Q
      simpa only [map_natCast] using hmem
    rw [← hQl.over, ratHeightOnePrime_mem_iff hq (ℓ ^ n)] at hunder
    exact hne ((Nat.prime_dvd_prime_iff_eq hq Fact.out).mp (hq.dvd_of_dvd_pow hunder)).symm
  let w : 𝓞 (AlgebraicClosure ℚ) := ∑ i ∈ Finset.range (ℓ ^ n), u ^ i * v ^ (ℓ ^ n - 1 - i)
  have hprod : w * (u - v) = 0 := by
    rw [geom_sum₂_mul, hu, hv, sub_self]
  have hw0 : w = 0 := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne_uv)
  have hterm_congr : ∀ i ∈ Finset.range (ℓ ^ n),
      u ^ i * v ^ (ℓ ^ n - 1 - i) - v ^ (ℓ ^ n - 1) ∈ Q := fun i hi ↦ by
    have hle : i ≤ ℓ ^ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    have hfac : u ^ i * v ^ (ℓ ^ n - 1 - i) - v ^ (ℓ ^ n - 1) =
        (u ^ i - v ^ i) * v ^ (ℓ ^ n - 1 - i) := by
      rw [sub_mul, ← pow_add, Nat.add_sub_of_le hle]
    rw [hfac, ← geom_sum₂_mul u v i]
    exact Q.mul_mem_right _ (Q.mul_mem_left _ hdiff)
  have hsum_mem : w - ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure ℚ)) * v ^ (ℓ ^ n - 1) ∈ Q := by
    have hsum : w - ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure ℚ)) * v ^ (ℓ ^ n - 1) =
        ∑ i ∈ Finset.range (ℓ ^ n), (u ^ i * v ^ (ℓ ^ n - 1 - i) - v ^ (ℓ ^ n - 1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]; exact Q.sum_mem hterm_congr
  rw [hw0, zero_sub] at hsum_mem
  have hmul_mem : ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure ℚ)) * v ^ (ℓ ^ n - 1) ∈ Q := by
    simpa only [neg_neg] using Q.neg_mem hsum_mem
  have hv_mem : v ^ (ℓ ^ n - 1) ∉ Q := fun hvm ↦ by
    have h1 : (1 : 𝓞 (AlgebraicClosure ℚ)) ∈ Q := by
      have hpos : 1 ≤ ℓ ^ n := Nat.one_le_pow n ℓ (Fact.out : ℓ.Prime).pos
      rw [← hv, ← Nat.sub_add_cancel hpos, pow_succ]
      exact Q.mul_mem_right v hvm
    exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
  exact (Ideal.IsPrime.mem_or_mem inferInstance hmul_mem).elim hQ_ell hv_mem

/-- For every prime `q ≠ ℓ` and prime `Q ∣ q` of `𝓞 (AlgebraicClosure ℚ)`, the `ℓ`-adic cyclotomic
character of `G_ℚ` is unramified at `Q` and evaluates to `q` on every arithmetic Frobenius at `Q`.
-/
theorem localCyclotomicCharacter_rat_unramified_and_frob {ℓ q : ℕ} [Fact ℓ.Prime] (hq : q.Prime)
    (hne : ℓ ≠ q) (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [hQl : Q.LiesOver (ratHeightOnePrime q hq).asIdeal] :
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
        (TauCeti.localCyclotomicCharacter ℓ ℚ).ker ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ,
        IsArithFrobAt (M := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (𝓞 ℚ) σ Q →
        (TauCeti.localCyclotomicCharacter ℓ ℚ σ : ℤ_[ℓ]) = q := by
  have hint_root : ∀ (n : ℕ) (ζ : AlgebraicClosure ℚ), ζ ^ ℓ ^ n = 1 → IsIntegral ℤ ζ :=
    fun n ζ hζ ↦ ⟨X ^ ℓ ^ n - 1, Polynomial.monic_X_pow_sub_C 1
      (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero), by simp [hζ]⟩
  refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · let σ' : Field.absoluteGaloisGroup ℚ := σ
    change TauCeti.localCyclotomicCharacter ℓ ℚ σ' = 1
    rw [TauCeti.localCyclotomicCharacter_apply, TauCeti.cyclotomicCharacter_eq_one_iff]
    intro n ζ hζ
    let ζO : 𝓞 (AlgebraicClosure ℚ) := ⟨ζ, hint_root n ζ hζ⟩
    have hζO : ζO ^ ℓ ^ n = 1 := Subtype.ext (by change ζ ^ ℓ ^ n = 1; exact hζ)
    have hσζO : (σ • ζO) ^ ℓ ^ n = 1 :=
      Subtype.ext (by change (σ ζ) ^ ℓ ^ n = 1; rw [← map_pow, hζ, map_one])
    exact congrArg Subtype.val
      (eq_of_pow_prime_pow_eq_one_sub_mem hq hne Q hσζO hζO (hσ ζO))
  · let σ_alg : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
    rw [TauCeti.localCyclotomicCharacter_apply]
    refine TauCeti.coe_cyclotomicCharacter_eq_natCast ℓ fun n ζ hζ ↦ ?_
    let ζO : 𝓞 (AlgebraicClosure ℚ) := ⟨ζ, hint_root n ζ hζ⟩
    have hζO : ζO ^ ℓ ^ n = 1 := Subtype.ext (by change ζ ^ ℓ ^ n = 1; exact hζ)
    have hσζO : (σ_alg • ζO) ^ ℓ ^ n = 1 :=
      Subtype.ext (by change (σ_alg ζ) ^ ℓ ^ n = 1; rw [← map_pow, hζ, map_one])
    have hqζO : (ζO ^ q) ^ ℓ ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζO, one_pow]
    have hcard : Nat.card (𝓞 ℚ ⧸ Ideal.under (𝓞 ℚ) Q) = q := by
      rw [← hQl.over, natCard_quot_ratHeightOnePrime hq]
    have hdiff : σ_alg • ζO - ζO ^ q ∈ Q := hcard ▸ hσ ζO
    exact congrArg Subtype.val
      (eq_of_pow_prime_pow_eq_one_sub_mem hq hne Q hσζO hqζO hdiff)

/-- Canonical regular-weight `(2m + 2, 3)` cyclotomic symplectic Galois representation
`ρ_{m, ℓ} = diag(1, χ_ℓ, χ_ℓ^(2m + 1), χ_ℓ^(2m + 2)) : G_ℚ →* GL (Fin 4) (PadicAlgCl ℓ)`. -/
@[expose]
def cyclotomicSpinorRep (m ℓ : ℕ) [Fact ℓ.Prime] :
    Field.absoluteGaloisGroup ℚ →* GL (Fin 4) (PadicAlgCl ℓ) :=
  let χ := TauCeti.cyclotomicCharacterPow ℓ ℚ (PadicAlgCl ℓ)
  diagGL4Hom ![1, χ 1, χ (2 * (m : ℤ) + 1), χ (2 * (m : ℤ) + 2)]

/-- Linear spinor Hecke eigenvalue `A_m(q) = 1 + q + q^(2m + 1) + q^(2m + 2)` of the ground
cyclotomic symplectic representation at weight `(2m + 2, 3)`. -/
@[expose]
def groundSpinorA (m q : ℕ) : AlgebraicClosure ℚ :=
  1 + (q : AlgebraicClosure ℚ) + (q : AlgebraicClosure ℚ) ^ (2 * m + 1) +
    (q : AlgebraicClosure ℚ) ^ (2 * m + 2)

/-- Quadratic spinor Hecke eigenvalue `B_m(q)` of the ground cyclotomic symplectic representation
at weight `(2m + 2, 3)`. -/
@[expose]
def groundSpinorB (m q : ℕ) : AlgebraicClosure ℚ :=
  (q : AlgebraicClosure ℚ) + (q : AlgebraicClosure ℚ) ^ (2 * m + 1) +
    2 * (q : AlgebraicClosure ℚ) ^ (2 * m + 2) +
    (q : AlgebraicClosure ℚ) ^ (2 * m + 3) +
    (q : AlgebraicClosure ℚ) ^ (4 * m + 3)

/-- Ground `SpinorLift (AlgebraicClosure ℚ)` at regular Siegel weight `(2m + 2, 3)` realizing
`groundSpinorA m` and `groundSpinorB m` at every prime `q`. -/
@[expose]
def groundSpinorLift (m : ℕ) : SpinorLift (AlgebraicClosure ℚ) where
  firstWeight := 2 * (m : ℤ) + 2
  secondWeight := 3
  localParam q :=
    if hq : 0 < q then
      let qU : (AlgebraicClosure ℚ)ˣ := Units.mk0 (q : AlgebraicClosure ℚ)
        (Nat.cast_ne_zero.mpr hq.ne')
      ⟨1, qU, qU ^ (2 * m + 2)⟩
    else ⟨1, 1, 1⟩
  frobBase := Units.mk0 (2 : AlgebraicClosure ℚ) (by norm_num)
  frobTwist := 1

private lemma continuous_algebraMap_padicInt_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime] :
    Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
  have hco : (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) =
      (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ]) :=
    IsScalarTower.algebraMap_eq _ _ _
  rw [hco]
  have hq : Continuous (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) :=
    (AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
      (PadicAlgCl.norm_extends ℓ)).continuous
  exact hq.comp continuous_subtype_val

private lemma isSpinorGaloisAttachment_cyclotomicSpinorRep_two (idx : PadicEmbIndex) :
    IsSpinorGaloisAttachment 1 2 (groundSpinorA 2) (groundSpinorB 2) (idx.prime : ℕ) idx.emb
      (cyclotomicSpinorRep 2 (idx.prime : ℕ)) := by
  have hcont_pow : ∀ n : ℤ, Continuous (fun σ : Field.absoluteGaloisGroup ℚ ↦
      (TauCeti.cyclotomicCharacterPow (idx.prime : ℕ) ℚ idx.CoeffField n σ : idx.CoeffField)) :=
    fun n ↦ Units.continuous_val.comp (TauCeti.continuous_cyclotomicCharacterPow
      (idx.prime : ℕ) ℚ idx.CoeffField
      (continuous_algebraMap_padicInt_padicAlgCl (idx.prime : ℕ)) n)
  have hcont : Continuous fun σ : Field.absoluteGaloisGroup ℚ ↦
      (cyclotomicSpinorRep 2 (idx.prime : ℕ) σ : Matrix (Fin 4) (Fin 4) idx.CoeffField) := by
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simpa [cyclotomicSpinorRep] using
          (continuous_const : Continuous fun _ : Field.absoluteGaloisGroup ℚ ↦ (1 : idx.CoeffField))
      · simpa [cyclotomicSpinorRep] using hcont_pow 1
      · simpa [cyclotomicSpinorRep] using hcont_pow 5
      · simpa [cyclotomicSpinorRep] using hcont_pow 6
    · simpa [cyclotomicSpinorRep, hij] using
        (continuous_const : Continuous fun _ : Field.absoluteGaloisGroup ℚ ↦ (0 : idx.CoeffField))
  have hss : (spinorGL4Rep (cyclotomicSpinorRep 2 (idx.prime : ℕ))).IsSemisimpleRepresentation :=
    isSemisimple_diagGL4Hom _
  refine ⟨hcont, hss, fun q hq hndvd Q _ _ ↦ ?_⟩
  have hne : (idx.prime : ℕ) ≠ q := fun heq ↦ hndvd (by rw [heq]; exact ⟨2 * 1, by ring⟩)
  obtain ⟨hinert, hfrob⟩ := localCyclotomicCharacter_rat_unramified_and_frob hq hne Q
  refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · let σ' : Field.absoluteGaloisGroup ℚ := σ
    have h1 : TauCeti.localCyclotomicCharacter (idx.prime : ℕ) ℚ σ' = 1 := hinert hσ
    change cyclotomicSpinorRep 2 (idx.prime : ℕ) σ' = 1
    apply Units.ext; ext i j
    have hpow1 : ∀ n : ℤ,
        (TauCeti.cyclotomicCharacterPow (idx.prime : ℕ) ℚ idx.CoeffField n σ' : idx.CoeffField) =
          1 := fun n ↦ by
      rw [TauCeti.cyclotomicCharacterPow_def]
      change algebraMap ℤ_[(idx.prime : ℕ)] idx.CoeffField
        (((TauCeti.localCyclotomicCharacter (idx.prime : ℕ) ℚ σ' ^ n :
          ℤ_[(idx.prime : ℕ)]ˣ) : ℤ_[(idx.prime : ℕ)])) = 1
      rw [h1, _root_.one_zpow, Units.val_one, map_one]
    change (cyclotomicSpinorRep 2 (idx.prime : ℕ) σ' : Matrix (Fin 4) (Fin 4) idx.CoeffField) i j =
      (1 : Matrix (Fin 4) (Fin 4) idx.CoeffField) i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp [cyclotomicSpinorRep]
      · simpa [cyclotomicSpinorRep] using hpow1 1
      · simpa [cyclotomicSpinorRep] using hpow1 (2 * (2 : ℤ) + 1)
      · simpa [cyclotomicSpinorRep] using hpow1 (2 * (2 : ℤ) + 2)
    · simp [cyclotomicSpinorRep, hij]
  · have hχn : ∀ n : ℕ,
        (TauCeti.cyclotomicCharacterPow (idx.prime : ℕ) ℚ idx.CoeffField (n : ℤ) σ :
          idx.CoeffField) = (q : idx.CoeffField) ^ n := fun n ↦ by
      rw [TauCeti.cyclotomicCharacterPow_def]
      change algebraMap ℤ_[(idx.prime : ℕ)] idx.CoeffField
        (((TauCeti.localCyclotomicCharacter (idx.prime : ℕ) ℚ σ ^ (n : ℤ) :
          ℤ_[(idx.prime : ℕ)]ˣ) : ℤ_[(idx.prime : ℕ)])) = (q : idx.CoeffField) ^ n
      rw [zpow_natCast, Units.val_pow_eq_pow_val, hfrob σ hσ, map_pow, map_natCast]
    have h1 : (TauCeti.cyclotomicCharacterPow (idx.prime : ℕ) ℚ idx.CoeffField 1 σ :
        idx.CoeffField) = (q : idx.CoeffField) := by simpa using hχn 1
    have h5 : (TauCeti.cyclotomicCharacterPow (idx.prime : ℕ) ℚ idx.CoeffField
        (2 * (2 : ℤ) + 1) σ : idx.CoeffField) = (q : idx.CoeffField) ^ 5 := by
      have : (2 * (2 : ℤ) + 1) = (5 : ℕ) := by norm_num
      rw [this]; exact hχn 5
    have h6 : (TauCeti.cyclotomicCharacterPow (idx.prime : ℕ) ℚ idx.CoeffField
        (2 * (2 : ℤ) + 2) σ : idx.CoeffField) = (q : idx.CoeffField) ^ 6 := by
      have : (2 * (2 : ℤ) + 2) = (6 : ℕ) := by norm_num
      rw [this]; exact hχn 6
    have hdiag : (cyclotomicSpinorRep 2 (idx.prime : ℕ) σ :
        Matrix (Fin 4) (Fin 4) idx.CoeffField) =
        Matrix.diagonal ![1, (q : idx.CoeffField), (q : idx.CoeffField) ^ 5,
          (q : idx.CoeffField) ^ 6] := by
      ext i j
      by_cases hij : i = j
      · subst hij
        fin_cases i
        · simp [cyclotomicSpinorRep]
        · simpa [cyclotomicSpinorRep] using h1
        · simpa [cyclotomicSpinorRep] using h5
        · simpa [cyclotomicSpinorRep] using h6
      · simp [cyclotomicSpinorRep, hij]
    rw [hdiag, Matrix.charpolyRev_diagonal, Fin.prod_univ_four, map_spinorInvLFactor]
    simp only [groundSpinorA, groundSpinorB, siegelMotivicWeight_eq, map_add, map_mul, map_pow,
      map_one, map_natCast, map_ofNat, spinorInvLFactor_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Canonical `PadicEmbIndex` at $\ell = 11$. -/
@[expose]
def padicEmbIndexEleven : PadicEmbIndex :=
  PadicEmbIndex.ofPrime 11 (by decide)

/-- **Closed `0`-Hypothesis Ground Realization at $\ell = 11$, $m = 2$ (Weight $(6, 3)$)**:
verifies unconditionally that `cyclotomicSpinorRep 2` is an exact `GSp_4` symplectic similitude
family of weight `(6, 3)` with Hodge--Tate weights `(6, 5, 1, 0)` and motivic weight `6`, satisfies
`IsSpinorGaloisAttachment` at level `L = 1` and `ℓ = 11` (with `groundSpinorA 2 3 = 976` and
similitude `3^6 = 729`), descends to a finite extension of `ℚ_[11]`, and forms both a choice-free
`IsSpinorWeaklyCompatibleSystem` and a Serre `Representation.IsWeaklyCompatibleSystem` across all
primes `idx : PadicEmbIndex`. -/
theorem ground_symplectic_galois_lift_weight6_ell11 :
    IsRegularLift (groundSpinorLift 2) ∧
      (groundSpinorLift 2).hodge = ![6, 5, 1, 0] ∧
      (groundSpinorLift 2).motivicWeight = 6 ∧
      groundSpinorA 2 3 = 976 ∧
      (∀ σ : Field.absoluteGaloisGroup ℚ,
        IsSymplecticSimilitude4
          (cyclotomicSpinorRep 2 (padicEmbIndexEleven.prime : ℕ) σ :
            Matrix (Fin 4) (Fin 4) padicEmbIndexEleven.CoeffField)
          (TauCeti.cyclotomicCharacterPow (padicEmbIndexEleven.prime : ℕ) ℚ
            padicEmbIndexEleven.CoeffField 6 σ : padicEmbIndexEleven.CoeffField)) ∧
      IsSpinorGaloisAttachment 1 2 (groundSpinorA 2) (groundSpinorB 2)
        (padicEmbIndexEleven.prime : ℕ) padicEmbIndexEleven.emb
        (cyclotomicSpinorRep 2 (padicEmbIndexEleven.prime : ℕ)) ∧
      IsSpinorWeaklyCompatibleSystem 1 2 (groundSpinorA 2) (groundSpinorB 2)
        (fun idx ↦ cyclotomicSpinorRep 2 (idx.prime : ℕ)) ∧
      Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
        (fun w ↦ ConjClasses.mk (ratArithFrobSelector w).1.2)
        (siegelBadPlaces 1)
        (fun idx ↦ spinorGL4Rep (cyclotomicSpinorRep 2 (idx.prime : ℕ))) ∧
      ∃ (E : IntermediateField ℚ_[(padicEmbIndexEleven.prime : ℕ)] padicEmbIndexEleven.CoeffField)
        (_ : FiniteDimensional ℚ_[(padicEmbIndexEleven.prime : ℕ)] E)
        (ρ_E : Field.absoluteGaloisGroup ℚ →* GL (Fin 4) E),
        Continuous (fun σ : Field.absoluteGaloisGroup ℚ ↦ (ρ_E σ : Matrix (Fin 4) (Fin 4) E)) ∧
        (spinorGL4Rep ρ_E).IsSemisimpleRepresentation ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ,
          Matrix.GeneralLinearGroup.map E.val.toRingHom (ρ_E σ) =
            cyclotomicSpinorRep 2 (padicEmbIndexEleven.prime : ℕ) σ := by
  have hsymp : ∀ σ : Field.absoluteGaloisGroup ℚ,
      IsSymplecticSimilitude4
        (cyclotomicSpinorRep 2 (padicEmbIndexEleven.prime : ℕ) σ :
          Matrix (Fin 4) (Fin 4) padicEmbIndexEleven.CoeffField)
        (TauCeti.cyclotomicCharacterPow (padicEmbIndexEleven.prime : ℕ) ℚ
          padicEmbIndexEleven.CoeffField 6 σ : padicEmbIndexEleven.CoeffField) := fun σ ↦ by
    apply isSymplecticSimilitude4_diagGL4
    · simp only [Matrix.cons_val_zero, Matrix.cons_val, MonoidHom.one_apply, Units.val_one,
        one_mul]
      norm_num
    · simp only [Matrix.cons_val_one, Matrix.cons_val]
      rw [← Units.val_mul, ← MonoidHom.mul_apply, ← TauCeti.cyclotomicCharacterPow_add]
      norm_num
  have h11 := isSpinorGaloisAttachment_cyclotomicSpinorRep_two padicEmbIndexEleven
  obtain ⟨E, hfd, ρ_E, hcont_E, hss_E, _, hmap_E, _⟩ :=
    finiteExt_descent_of_isSpinorGaloisAttachment h11
  refine ⟨⟨le_rfl, by dsimp [groundSpinorLift]; norm_num⟩, ?_,
    rfl,
    by dsimp [groundSpinorA]; norm_num, hsymp, h11,
    isSpinorGaloisAttachment_cyclotomicSpinorRep_two,
    (toRepresentationIsWeaklyCompatibleSystem_of_spinor
      isSpinorGaloisAttachment_cyclotomicSpinorRep_two).1,
    E, hfd, ρ_E, hcont_E, hss_E, hmap_E⟩
  ext i
  fin_cases i <;> rfl

private def zmodTwoSign : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := rfl
  map_mul' a b := by
    change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then (1 : ℤˣ) else -1) =
      (if Multiplicative.toAdd a = 0 then 1 else -1) *
        (if Multiplicative.toAdd b = 0 then 1 else -1)
    revert a b
    decide

/-- **Consolidated Negative Sharpness Suite for `SymplecticGaloisLift`**: proves that each main
hypothesis in the regular-weight symplectic Galois lift theory is non-vacuous:
1. *Weight regularity sharpness*: irregular weight `m = 0` (`(2, 3)`) fails `IsSiegelRegular` and
   `IsStrictlyDesc (regularSpinorHodgeWeights 0)`.
2. *Semisimplicity sharpness in $\mathrm{GSp}_4(\overline{\mathbb{Q}}_\ell)$*: a non-trivial
   unipotent symplectic shear `ρ_unip : Multiplicative ℤ →* GL (Fin 4) (PadicAlgCl ℓ)` preserves
   `symplecticJ4` with similitude `1` and matches `charpoly` and `charpolyRev` of `1` everywhere,
   yet is not `GL_4`-conjugate to `1`.
3. *Biquadratic three-subgroup patching sharpness in $\mathrm{GSp}_4$*: two continuous semisimple
   symplectic `GL (Fin 4) (PadicAlgCl ℓ)` representations of `Multiplicative (ZMod 2) ×
   Multiplicative (ZMod 2)` agree identically in trace on `ker ε₁` and `ker ε₂`, yet disagree on
   `ker (ε₁ * ε₂)` and are non-isomorphic.
4. *Weak compatibility failure sharpness*: mixing `1` at `ℓ = 2` with `cyclotomicSpinorRep 2` at
   `ℓ ≠ 2` fails `Representation.IsWeaklyCompatibleSystem` over `AlgebraicClosure ℚ`.
5. *Zero-trace similitude ambiguity sharpness*: over `ℚ`, two `SpinorParam ℚ` parameters with
   `spinorTrace = 0` and distinct similitudes (`1 ≠ -1`) share the exact same `eulerPoly` yet lie in
   distinct `W(GSp_4)`-orbits. -/
theorem symplecticGaloisLift_sharpness_suite (ℓ : ℕ) [Fact ℓ.Prime] :
    (¬ IsSiegelRegular 2 3 ∧ ¬ IsStrictlyDesc (regularSpinorHodgeWeights 0)) ∧
    (∃ ρ : Multiplicative ℤ →* GL (Fin 4) (PadicAlgCl ℓ),
      (∀ g, IsSymplecticSimilitude4 (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) 1) ∧
      (∀ g, (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly =
          (1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly ∧
        (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev =
          (1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpolyRev) ∧
      ¬ ∃ P : GL (Fin 4) (PadicAlgCl ℓ), ∀ g, P * ρ g * P⁻¹ = 1) ∧
    (let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
      let _ : TopologicalSpace G := ⊥
      let _ : DiscreteTopology G := ⟨rfl⟩
      let _ : IsTopologicalGroup G := ⟨⟩
      ∃ (ε₁ ε₂ : G →* ℤˣ) (ρ₁ ρ₂ : G →* GL (Fin 4) (PadicAlgCl ℓ)),
        Continuous (fun g : G ↦ (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ))) ∧
        Continuous (fun g : G ↦ (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ))) ∧
        (spinorGL4Rep ρ₁).IsSemisimpleRepresentation ∧
        (spinorGL4Rep ρ₂).IsSemisimpleRepresentation ∧
        (∀ g ∈ ε₁.ker, (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
          (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace) ∧
        (∀ g ∈ ε₂.ker, (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace =
          (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace) ∧
        (∃ g ∈ (ε₁ * ε₂).ker, (ρ₁ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace ≠
          (ρ₂ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace) ∧
        IsEmpty ((spinorGL4Rep ρ₁).Equiv (spinorGL4Rep ρ₂))) ∧
    (¬ Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
        (fun w ↦ ConjClasses.mk (ratArithFrobSelector w).1.2)
        (siegelBadPlaces 1)
        (fun idx : PadicEmbIndex ↦
          if (idx.prime : ℕ) = 2 then spinorGL4Rep 1
          else spinorGL4Rep (cyclotomicSpinorRep 2 (idx.prime : ℕ)))) ∧
    (∃ p₁ p₂ : SpinorParam ℚ,
      spinorTrace p₁.alpha p₁.beta p₁.similitude = 0 ∧
      p₁.eulerPoly = p₂.eulerPoly ∧
      p₁.similitude ≠ p₂.similitude ∧
      ¬ SpinorWeylOrbit p₁ p₂) := by
  refine ⟨⟨fun h ↦ by linarith [h.2], fun h ↦ by
    have h1 := (regularSpinorHodgeWeights_apply 0).2.1
    have h2 := (regularSpinorHodgeWeights_apply 0).2.2.1
    have hlt := h.2.1
    simp only [Nat.cast_zero, mul_zero, zero_add] at h1
    omega⟩, ?_, ?_, ?_, ?_⟩
  · let sh : ℤ → Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ) := fun k ↦
      Matrix.of ![![1, 0, 0, (k : PadicAlgCl ℓ)], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    have hmul : ∀ a b : ℤ, sh a * sh b = sh (a + b) := fun a b ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sh, Matrix.mul_apply, Fin.sum_univ_four, add_comm]
    have hone : sh 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sh]
    let ρ : Multiplicative ℤ →* GL (Fin 4) (PadicAlgCl ℓ) :=
      { toFun g := ⟨sh (Multiplicative.toAdd g), sh (-Multiplicative.toAdd g),
          by rw [hmul, add_neg_cancel, hone], by rw [hmul, neg_add_cancel, hone]⟩
        map_one' := Units.ext hone
        map_mul' a b := Units.ext (hmul _ _).symm }
    have hsymp : ∀ g, IsSymplecticSimilitude4 (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) 1 :=
      fun g ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [ρ, sh, symplecticJ4_def, Matrix.mul_apply, Fin.sum_univ_four]
    refine ⟨ρ, hsymp, fun g ↦ ?_, ?_⟩
    · have htr : (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace = 4 := by
        simp [ρ, sh, Matrix.trace, Fin.sum_univ_four]; norm_num
      have hext : exteriorTrace2 (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)) = 6 := by
        simp [ρ, sh, exteriorTrace2_def]; norm_num
      have hcp : (ρ g : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly =
          (1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).charpoly := by
        rw [charpoly_of_isSymplecticSimilitude4 (hsymp g),
          charpoly_of_isSymplecticSimilitude4 (isSymplecticSimilitude4_one (PadicAlgCl ℓ)),
          htr, hext, exteriorTrace2_one]
        have htr1 : (1 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace = 4 := by
          simp [Matrix.trace_one]
        rw [htr1]
      exact ⟨hcp, by rw [charpolyRev_eq_reflect_charpoly_fin4,
        charpolyRev_eq_reflect_charpoly_fin4, hcp]⟩
    · rintro ⟨P, hP⟩
      have hρ1 : ρ (Multiplicative.ofAdd 1) = 1 := mul_left_cancel (by
        calc P * ρ (Multiplicative.ofAdd 1) = P * ρ (Multiplicative.ofAdd 1) * P⁻¹ * P := by
              rw [inv_mul_cancel_right]
          _ = 1 * P := by rw [hP (Multiplicative.ofAdd 1)]
          _ = P * 1 := by rw [one_mul, mul_one])
      have hent := congrArg (fun u : GL (Fin 4) (PadicAlgCl ℓ) ↦ u.val 0 3) hρ1
      simp [ρ, sh] at hent
  · let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : IsTopologicalGroup G := ⟨⟩
    let ε₁ : G →* ℤˣ := zmodTwoSign.comp (MonoidHom.fst _ _)
    let ε₂ : G →* ℤˣ := zmodTwoSign.comp (MonoidHom.snd _ _)
    let χ₁ : G →* (PadicAlgCl ℓ)ˣ :=
      (Units.map (Int.castRingHom (PadicAlgCl ℓ)).toMonoidHom).comp ε₁
    let χ₂ : G →* (PadicAlgCl ℓ)ˣ :=
      (Units.map (Int.castRingHom (PadicAlgCl ℓ)).toMonoidHom).comp ε₂
    let ρ₁ : G →* GL (Fin 4) (PadicAlgCl ℓ) := diagGL4Hom ![1, 1, χ₁ * χ₂, χ₁ * χ₂]
    let ρ₂ : G →* GL (Fin 4) (PadicAlgCl ℓ) := diagGL4Hom ![χ₁, χ₁, χ₂, χ₂]
    let g11 : G := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
    have hg11_mem : g11 ∈ (ε₁ * ε₂).ker := by
      change zmodTwoSign (Multiplicative.ofAdd 1) * zmodTwoSign (Multiplicative.ofAdd 1) = 1
      decide
    have hne11 : (ρ₁ g11 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace ≠
        (ρ₂ g11 : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ)).trace := by
      have he1 : ε₁ g11 = -1 := by decide
      have he2 : ε₂ g11 = -1 := by decide
      simp only [ρ₁, ρ₂, coe_diagGL4Hom, Matrix.trace_diagonal, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MonoidHom.one_apply,
        Units.val_one, MonoidHom.mul_apply, χ₁, χ₂, MonoidHom.comp_apply, he1, he2]
      norm_num
    refine ⟨ε₁, ε₂, ρ₁, ρ₂, continuous_of_discreteTopology, continuous_of_discreteTopology,
      isSemisimple_diagGL4Hom _, isSemisimple_diagGL4Hom _, ?_, ?_,
      ⟨g11, hg11_mem, hne11⟩, ⟨fun e ↦ hne11 ?_⟩⟩
    · intro g hg
      have hg1 : ε₁ g = 1 := hg
      simp only [ρ₁, ρ₂, coe_diagGL4Hom, Matrix.trace_diagonal, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MonoidHom.one_apply,
        MonoidHom.mul_apply, χ₁, MonoidHom.comp_apply, hg1, map_one, one_mul, Units.val_one]
    · intro g hg
      have hg2 : ε₂ g = 1 := hg
      simp only [ρ₁, ρ₂, coe_diagGL4Hom, Matrix.trace_diagonal, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MonoidHom.one_apply,
        MonoidHom.mul_apply, χ₂, MonoidHom.comp_apply, hg2, map_one, mul_one, Units.val_one]
      ring
    · have hch := congrFun (Representation.char_iso e) g11
      simpa only [character_spinorGL4Rep] using hch
  · intro hcompat
    rw [Representation.isWeaklyCompatibleSystem_def] at hcompat
    let w3 : HeightOneSpectrum (𝓞 ℚ) := ratHeightOnePrime 3 Nat.prime_three
    obtain ⟨Q3, hQ3⟩ := hcompat w3
    let idx2 := PadicEmbIndex.ofPrime 2 Nat.prime_two
    have hnot2 : w3 ∉ siegelBadPlaces 1 idx2 := by
      rintro (h2 | h2)
      · have h := (ratHeightOnePrime_mem_iff Nat.prime_three 2).mp (by simpa using h2); omega
      · have h := (ratHeightOnePrime_mem_iff Nat.prime_three 2).mp (by simpa [idx2] using h2)
        omega
    have hnot11 : w3 ∉ siegelBadPlaces 1 padicEmbIndexEleven := by
      rintro (h2 | h11)
      · have h := (ratHeightOnePrime_mem_iff Nat.prime_three 2).mp (by simpa using h2); omega
      · have h := (ratHeightOnePrime_mem_iff Nat.prime_three 11).mp
          (by simpa [padicEmbIndexEleven] using h11)
        omega
    have heq2 := hQ3 idx2 hnot2
    have heq11 := hQ3 padicEmbIndexEleven hnot11
    have htr2 : -Q3.coeff 1 = 4 := by
      have h2_eq : (idx2.prime : ℕ) = 2 := rfl
      simp only [h2_eq, ↓reduceIte] at heq2
      have hc := congrArg (fun P : idx2.CoeffField[X] ↦ P.coeff 1) heq2
      rw [Polynomial.coeff_map, conjEulerPoly_spinorGL4Rep_mk, MonoidHom.one_apply, Units.val_one,
        Matrix.coeff_charpolyRev_eq_neg_trace, Matrix.trace_one, Fintype.card_fin] at hc
      apply (algebraMap (AlgebraicClosure ℚ) idx2.CoeffField).injective
      rw [map_neg, hc, neg_neg, map_ofNat, Nat.cast_ofNat]
    have htr11 : -Q3.coeff 1 = groundSpinorA 2 3 := by
      have h11_ne : (padicEmbIndexEleven.prime : ℕ) ≠ 2 := by simp [padicEmbIndexEleven]
      simp only [h11_ne, ↓reduceIte] at heq11
      have hc := congrArg (fun P : padicEmbIndexEleven.CoeffField[X] ↦ P.coeff 1) heq11
      rw [Polynomial.coeff_map, conjEulerPoly_spinorGL4Rep_mk,
        Matrix.coeff_charpolyRev_eq_neg_trace] at hc
      have h11_att := isSpinorGaloisAttachment_cyclotomicSpinorRep_two padicEmbIndexEleven
      obtain ⟨hQp, hQl, hQf⟩ := (ratArithFrobSelector w3).2
      have _ := hQp
      have _ := hQl
      have htr_val := (charpoly_of_isSpinorGaloisAttachment h11_att Nat.prime_three
        (by simp [padicEmbIndexEleven]) (ratArithFrobSelector w3).1.1 hQf).2.1
      apply (algebraMap (AlgebraicClosure ℚ) padicEmbIndexEleven.CoeffField).injective
      rw [map_neg, hc, neg_neg]
      exact htr_val
    have h4eq : (4 : AlgebraicClosure ℚ) = 976 :=
      htr2.symm.trans (htr11.trans (ground_symplectic_galois_lift_weight6_ell11).2.2.2.1)
    norm_num at h4eq
  · let p₁ : SpinorParam ℚ := ⟨1, -1, 1⟩
    let p₂ : SpinorParam ℚ := ⟨1, 1, -1⟩
    refine ⟨p₁, p₂, by simp [p₁, spinorTrace_def], ?_, ?_, fun horb ↦ ?_⟩
    · simp only [p₁, p₂, spinorParam_eulerPoly_def, Units.val_one, Units.val_neg,
        Units.inv_eq_val_inv, inv_one, inv_neg, mul_one, one_mul, map_neg, map_one]
      ring
    · intro h
      have hv := congrArg Units.val h
      norm_num [p₁, p₂] at hv
    · have hv := congrArg Units.val horb.1
      norm_num [p₁, p₂] at hv

end GroundRealizationAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticGaloisLift

end
