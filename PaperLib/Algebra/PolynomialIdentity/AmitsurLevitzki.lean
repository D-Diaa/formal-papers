module

public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import PaperLib.Algebra.PolynomialIdentity.StandardIdentity
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Newton Trace Nilpotence, Rosset Exterior Supertraces, and the Amitsur--Levitzki Theorem

This module proves the general Amitsur--Levitzki theorem asserting that `Matrix (Fin n) (Fin n) R`
(and more generally `Matrix ι ι R` for any finite type `ι` of cardinality `n`) over any commutative
ring `R` satisfies the standard alternating polynomial identity `S_{2n} = 0`, following Shmuel
Rosset's exterior-algebra proof via Newton's identities and supertrace vanishing under standard
Lean axioms:

1. **Diagonalizability from separability and Newton trace nilpotence**: any matrix over an
   algebraically closed field with separable characteristic polynomial is conjugate to a diagonal
   matrix with distinct diagonal entries
   (`PaperLib.Matrix.exists_conj_diagonal_of_separable_charpoly`). Applying this to the universal
   generic matrix yields Newton's identities (`PaperLib.Matrix.newton_identity_charpoly_coeff` and
   `PaperLib.Matrix.newton_identity_charpoly_coeff_of_fintype`) over every commutative ring `C`,
   and hence `B.charpoly = Polynomial.X ^ n` and `B ^ n = 0` whenever `C` is `ℤ`-torsion-free and
   `(B ^ r).trace = 0` for `1 ≤ r ≤ n`.
2. **Even exterior subalgebra and Rosset's supertrace identities**: the even subalgebra
   `PaperLib.ExteriorAlgebra.evenSubalgebra R M` is a commutative central `R`-subalgebra of
   `ExteriorAlgebra R M`. For `A = PaperLib.Matrix.rossetMatrix X` (`X : Fin (2 * n) → Matrix
   (Fin n) (Fin n) R`), `A ^ (2 * n)` isolates `Algebra.standardIdentity (2 * n) X` against the
   top wedge product, `B = PaperLib.Matrix.rossetSqMatrix X` lies in matrices over the commutative
   even subalgebra, and `2 • (B ^ r).trace = 0` for every `r ≥ 1`.
3. **Amitsur--Levitzki theorem, embeddable algebras, and sharpness**: specializing from generic
   matrices over `ℤ` establishes `S_{2n} = 0` and `S_m = 0` (`m ≥ 2 * n`) on `Matrix (Fin n)
   (Fin n) R` and `Matrix ι ι R`, PI inheritance for any `R`-algebra embedding into matrices over a
   commutative `R`-algebra (including endomorphisms of finite-rank free modules), exact minimal
   degree `2 * n` over nontrivial commutative rings, and a concrete `3 × 3` example over `ℤ`.

## Main declarations

- `PaperLib.Matrix.exists_conj_diagonal_of_separable_charpoly`,
  `PaperLib.Matrix.separable_charpoly_mvPolynomialX`: diagonalizability of matrices with separable
  characteristic polynomial over algebraically closed fields and separability of the generic matrix
  characteristic polynomial.
- `PaperLib.Matrix.newton_identity_charpoly_coeff`,
  `PaperLib.Matrix.newton_identity_charpoly_coeff_of_fintype`,
  `PaperLib.Matrix.charpoly_eq_X_pow_of_trace_pow_eq_zero`,
  `PaperLib.Matrix.pow_eq_zero_of_trace_pow_eq_zero`,
  `PaperLib.Matrix.charpoly_eq_X_pow_of_trace_pow_eq_zero_of_fintype`,
  `PaperLib.Matrix.pow_eq_zero_of_trace_pow_eq_zero_of_fintype`: Newton identities and trace
  nilpotence over `ℤ`-torsion-free commutative rings.
- `PaperLib.ExteriorAlgebra.evenSubalgebra`, `PaperLib.ExteriorAlgebra.evenSubalgebra_le_center`,
  `PaperLib.Matrix.rossetMatrix`, `PaperLib.Matrix.rossetMatrix_pow_two_mul`,
  `PaperLib.Matrix.rossetSqMatrix`, `PaperLib.Matrix.two_nsmul_trace_rossetSqMatrix_pow`: Rosset's
  exterior-matrix power and supertrace identities.
- `PaperLib.Matrix.standardIdentity_two_mul`, `PaperLib.Matrix.satisfiesPoly_standardPoly_two_mul`,
  `PaperLib.Matrix.standardIdentity_eq_zero_of_two_mul_le`,
  `PaperLib.Matrix.standardIdentity_two_mul_of_fintype`,
  `PaperLib.Matrix.standardIdentity_eq_zero_of_two_mul_card_le`,
  `PaperLib.Matrix.satisfiesPoly_standardPoly_of_two_mul_card_le`,
  `PaperLib.FreeAlgebra.hasUnitWordCoeff_standardPoly`,
  `PaperLib.Algebra.standardIdentity_two_mul_of_injective_matrix`,
  `PaperLib.Algebra.satisfiesPoly_standardPoly_two_mul_of_injective_matrix`,
  `PaperLib.Algebra.isPI_of_injective_matrix`, `PaperLib.Matrix.instIsPI`,
  `PaperLib.Matrix.instIsPIOfFintype`, `PaperLib.Module.End.standardIdentity_two_mul_of_free`,
  `PaperLib.Module.End.isPI_of_free`,
  `PaperLib.Matrix.forall_standardIdentity_eq_zero_iff_two_mul_le`,
  `PaperLib.Matrix.satisfiesPoly_standardPoly_iff_two_mul_le`,
  `PaperLib.Matrix.isLeast_standardPoly_degree`.

## References

- A. S. Amitsur and J. Levitzki, *Minimal Identities for Algebras*, Proc. Amer. Math. Soc. 1
  (1950), 449--463, DOI: `10.1090/s0002-9939-1950-0036751-9`.
- S. Rosset, *A new proof of the Amitsur-Levitzki identity*, Israel J. Math. 23 (1976), 187--188,
  DOI: `10.1007/bf02756797`.
- L. H. Rowen, *Polynomial Identities in Ring Theory*, Academic Press, New York (1980),
  DOI: `10.1016/s0079-8169(08)x6032-5`.
- V. Drensky, *Free Algebras and PI-Algebras*, Springer-Verlag, Singapore (2000).
- A. Giambruno and M. Zaicev, *Polynomial Identities and Asymptotic Methods*, AMS (2005),
  DOI: `10.1090/surv/122`.
-/

public section

namespace PaperLib

/-! ### 1. Diagonalizability from Separability and Newton Trace Nilpotence -/

namespace Matrix

section Diagonalizable

open _root_.Matrix

/-- Any `n × n` matrix over an algebraically closed field whose characteristic polynomial is
separable is conjugate via `Matrix.GeneralLinearGroup (Fin n) K` to a diagonal matrix with
pairwise distinct diagonal entries. -/
theorem exists_conj_diagonal_of_separable_charpoly {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hsep : A.charpoly.Separable) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin n) K) (d : Fin n → K),
      Function.Injective d ∧ P.1 * A * P⁻¹.1 = Matrix.diagonal d := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, Fin.elim0, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hsplit : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
    have hnodup : A.charpoly.roots.Nodup := Polynomial.nodup_roots hsep
    have hcard : A.charpoly.roots.toFinset.card = n := by
      rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    let e : Fin n ≃ A.charpoly.roots.toFinset :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let d : Fin n → K := fun i ↦ (e i).1
    have hd_inj : Function.Injective d := fun i j hij ↦ e.injective (Subtype.ext hij)
    have hd_root : ∀ i : Fin n, A.charpoly.IsRoot (d i) := fun i ↦ by
      have hmem : d i ∈ A.charpoly.roots := Multiset.mem_toFinset.mp (e i).2
      exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hmem
    have hd_eig : ∀ i : Fin n, ∃ v : Fin n → K, Module.End.HasEigenvector A.toLin' (d i) v := by
      intro i
      have hspec : d i ∈ spectrum K A.toLin' := by
        rw [Matrix.spectrum_toLin', Matrix.mem_spectrum_iff_isRoot_charpoly]
        exact hd_root i
      have hval : Module.End.HasEigenvalue A.toLin' (d i) :=
        Module.End.hasEigenvalue_iff_mem_spectrum.mpr hspec
      exact hval.exists_hasEigenvector
    choose v hv using hd_eig
    have hv_lin : LinearIndependent K v :=
      Module.End.eigenvectors_linearIndependent' A.toLin' d hd_inj v hv
    let b : Module.Basis (Fin n) K (Fin n → K) :=
      basisOfLinearIndependentOfCardEqFinrank hv_lin (by simp)
    have hb_apply : ∀ i : Fin n, b i = v i := fun i ↦ by simp [b]
    let Q : Matrix (Fin n) (Fin n) K := Matrix.of fun r c ↦ v c r
    have hQ_toLin : Q.toLin' = b.equivFun.symm.toLinearMap := by
      apply (Pi.basisFun K (Fin n)).ext
      intro i
      ext r
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply,
        Pi.basisFun_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply]
      rw [Finset.sum_eq_single i]
      · simp [hb_apply]
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hQ_unit : IsUnit Q := by
      have hu : IsUnit (Matrix.toLinAlgEquiv' (R := K) (n := Fin n) Q) := by
        change IsUnit Q.toLin'
        rw [hQ_toLin]
        exact isUnit_iff_exists.mpr ⟨b.equivFun.toLinearMap,
          LinearMap.ext fun x ↦ b.equivFun.symm_apply_apply x,
          LinearMap.ext fun x ↦ b.equivFun.apply_symm_apply x⟩
      simpa using (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).symm.toRingHom.isUnit_map hu
    let P : Matrix.GeneralLinearGroup (Fin n) K := hQ_unit.unit⁻¹
    refine ⟨P, d, hd_inj, ?_⟩
    have hAQ : A * Q = Q * Matrix.diagonal d := by
      ext r c
      have hmul : (A *ᵥ v c) r = (d c • v c) r := congrFun (hv c).apply_eq_smul r
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Q, Matrix.of_apply]
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using hmul
    have hP_inv : P⁻¹.1 = Q := by
      change (hQ_unit.unit : Matrix (Fin n) (Fin n) K) = Q
      exact hQ_unit.unit_spec
    have hPQ : P.1 * Q = 1 := by
      rw [← hP_inv]
      exact Units.mul_inv P
    rw [hP_inv, mul_assoc, hAQ, ← mul_assoc, hPQ, one_mul]

private lemma natDegree_derivative_eq_sub_one {F : Type*} [CommRing F] [CharZero F] {n : ℕ}
    (hn : n ≠ 0) {g : Polynomial F} (hg : g.Monic) (hdeg : g.natDegree = n) :
    g.derivative.natDegree = n - 1 := by
  refine le_antisymm (le_trans (Polynomial.natDegree_derivative_le g) (by rw [hdeg])) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
    ← hdeg, hg.coeff_natDegree, one_mul, hdeg, ← Nat.cast_add_one,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  exact Nat.cast_ne_zero.mpr hn

private lemma separable_map_of_resultant_ne_zero {P F L : Type*} [CommRing P] [Field F] [Field L]
    [CharZero F] [CharZero L] {n : ℕ} (hn : n ≠ 0) {f : Polynomial P} (hmonic : f.Monic)
    (ev : P →+* F) (hdeg_ev : (f.map ev).natDegree = n) (hsep_ev : (f.map ev).Separable)
    (φ : P →+* L) (hφ : Function.Injective φ) (hdeg_φ : (f.map φ).natDegree = n) :
    (f.map φ).Separable := by
  have hdeg_deriv_ev : (f.map ev).derivative.natDegree = n - 1 :=
    natDegree_derivative_eq_sub_one hn (hmonic.map ev) hdeg_ev
  have hres_ne : Polynomial.resultant f f.derivative n (n - 1) ≠ 0 := by
    intro hzero
    have hmap0 : Polynomial.resultant (f.map ev) (f.map ev).derivative = 0 := by
      change Polynomial.resultant (f.map ev) (f.map ev).derivative
        (f.map ev).natDegree (f.map ev).derivative.natDegree = 0
      rw [hdeg_ev, hdeg_deriv_ev, Polynomial.derivative_map, Polynomial.resultant_map_map,
        hzero, map_zero]
    exact (Polynomial.resultant_eq_zero_iff.mp hmap0).2 ((Polynomial.separable_def _).mp hsep_ev)
  have hdeg_deriv_φ : (f.map φ).derivative.natDegree = n - 1 :=
    natDegree_derivative_eq_sub_one hn (hmonic.map φ) hdeg_φ
  rw [Polynomial.separable_def]
  by_contra hnotcop
  have hres0 : Polynomial.resultant (f.map φ) (f.map φ).derivative = 0 :=
    Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (hmonic.map φ).ne_zero, hnotcop⟩
  change Polynomial.resultant (f.map φ) (f.map φ).derivative
    (f.map φ).natDegree (f.map φ).derivative.natDegree = 0 at hres0
  rw [hdeg_φ, hdeg_deriv_φ, Polynomial.derivative_map, Polynomial.resultant_map_map] at hres0
  exact hres_ne (hφ (hres0.trans (map_zero φ).symm))

/-- The characteristic polynomial of the universal `n × n` generic matrix over `ℤ`, mapped into any
field `L` via an injective ring homomorphism `MvPolynomial (Fin n × Fin n) ℤ →+* L`, is
separable. -/
theorem separable_charpoly_mvPolynomialX {n : ℕ} {L : Type*} [Field L]
    (φ : MvPolynomial (Fin n × Fin n) ℤ →+* L) (hφ : Function.Injective φ) :
    ((Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).map φ).charpoly.Separable := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · have hdeg : ((Matrix.mvPolynomialX (Fin 0) (Fin 0) ℤ).map φ).charpoly = 1 := by
      rw [Matrix.charpoly, Matrix.det_isEmpty]
    rw [hdeg]
    exact Polynomial.separable_one
  · let P := MvPolynomial (Fin n × Fin n) ℤ
    let U : Matrix (Fin n) (Fin n) P := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
    have hcharZeroL : CharZero L := by
      refine ⟨fun a b hab ↦ ?_⟩
      have hcast : φ (a : P) = φ (b : P) := by simpa using hab
      exact Nat.cast_injective (hφ hcast)
    obtain ⟨ev, hev⟩ : ∃ ev : P →+* ℚ,
        ∀ p : Fin n × Fin n, ev (MvPolynomial.X p) = if p.1 = p.2 then (p.1 : ℚ) else 0 :=
      ⟨MvPolynomial.eval₂Hom (Int.castRingHom ℚ)
        (fun p : Fin n × Fin n ↦ if p.1 = p.2 then (p.1 : ℚ) else 0),
        fun p ↦ MvPolynomial.eval₂Hom_X' _ _ p⟩
    have hU_ev : U.map ev = Matrix.diagonal (fun i : Fin n ↦ (i : ℚ)) := by
      ext i j
      simp only [Matrix.map_apply, U, Matrix.mvPolynomialX, Matrix.of_apply, Matrix.diagonal_apply]
      exact hev (i, j)
    have hf_ev : U.charpoly.map ev = ∏ i : Fin n, (Polynomial.X - Polynomial.C (i : ℚ)) := by
      rw [← Matrix.charpoly_map, hU_ev, Matrix.charpoly_diagonal]
    have hsep_ev : (U.charpoly.map ev).Separable := by
      rw [hf_ev]
      refine Polynomial.separable_prod' (fun i _ j _ hij ↦ ?_)
        (fun i _ ↦ Polynomial.separable_X_sub_C)
      apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      refine IsUnit.mk0 _ (sub_ne_zero.mpr ?_)
      exact fun hEq ↦ hij (Fin.ext (Nat.cast_injective hEq))
    have hdeg_ev : (U.charpoly.map ev).natDegree = n := by
      rw [hf_ev, Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C _)]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    have hdeg_φ : (U.charpoly.map φ).natDegree = n := by
      rw [← Matrix.charpoly_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Matrix.charpoly_map]
    exact separable_map_of_resultant_ne_zero hn U.charpoly_monic ev hdeg_ev hsep_ev φ hφ hdeg_φ

end Diagonalizable

section NewtonIdentities

open _root_.Matrix

private lemma newton_identity_diagonal {C : Type*} [CommRing C] {n : ℕ} (d : Fin n → C)
    {k : ℕ} (hk : k ≤ n) :
    (k : ℤ) • (Matrix.diagonal d).charpoly.coeff (n - k) +
      ∑ r ∈ Finset.Icc 1 k,
        (Matrix.diagonal d).charpoly.coeff (n - (k - r)) * ((Matrix.diagonal d) ^ r).trace = 0 := by
  classical
  have hcoeff : ∀ m ≤ n, (Matrix.diagonal d).charpoly.coeff (n - m) =
      (-1 : C) ^ m * MvPolynomial.aeval d (MvPolynomial.esymm (Fin n) ℤ m) := fun m hm ↦ by
    rw [Matrix.charpoly_diagonal]
    have hsub : (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))) =
        (∏ i : Fin n, (Polynomial.X + Polynomial.C (-d i))) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [map_neg, sub_eq_add_neg]
    rw [hsub, Finset.prod, Multiset.prod_X_add_C_coeff' Finset.univ.val (fun i ↦ -d i) (by simp)]
    simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hm]
    have hmapneg : Multiset.map (fun i : Fin n ↦ -d i) Finset.univ.val =
        Multiset.map Neg.neg (Multiset.map d Finset.univ.val) := by
      rw [Multiset.map_map]; rfl
    rw [hmapneg, Multiset.esymm_neg, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have htr : ∀ r : ℕ, ((Matrix.diagonal d) ^ r).trace =
      MvPolynomial.aeval d (MvPolynomial.psum (Fin n) ℤ r) := fun r ↦ by
    rw [Matrix.diagonal_pow, Matrix.trace_diagonal, MvPolynomial.psum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hnewton := congrArg (MvPolynomial.aeval d) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℤ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hnewton
  have hmul := congrArg ((-1 : C) ^ k * ·) hnewton
  simp only [← mul_assoc] at hmul
  have hsign : (-1 : C) ^ k * (-1 : C) ^ (k + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [mul_comm ((-1 : C) ^ k) (k : C), mul_assoc (k : C), hsign, neg_one_mul] at hmul
  rw [hcoeff k hk, zsmul_eq_mul, Int.cast_natCast, hmul]
  rw [neg_add_eq_zero]
  have hanti : ∑ a ∈ Finset.antidiagonal k with a.1 < k,
      (-1 : C) ^ a.1 * MvPolynomial.aeval d (MvPolynomial.esymm (Fin n) ℤ a.1) *
        MvPolynomial.aeval d (MvPolynomial.psum (Fin n) ℤ a.2) =
      ∑ r ∈ Finset.Icc 1 k,
        (Matrix.diagonal d).charpoly.coeff (n - (k - r)) * ((Matrix.diagonal d) ^ r).trace := by
    refine Finset.sum_bij (fun a _ ↦ a.2) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_)
      (fun r hr ↦ ?_) (fun a ha ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha₁ ha₂
      exact Prod.ext (by omega) hEq
    · rw [Finset.mem_Icc] at hr
      refine ⟨(k - r, r), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      omega
    · rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      have ha1 : k - a.2 = a.1 := by omega
      rw [ha1, hcoeff a.1 (by omega), htr a.2]
  exact hanti

/-- **Newton's identities for matrices**: for any `n × n` matrix `B` over any commutative ring `C`
and any `k ≤ n`, the characteristic polynomial coefficients and power traces satisfy
`k • B.charpoly.coeff (n - k) + ∑ r ∈ Icc 1 k, B.charpoly.coeff (n - (k - r)) * (B ^ r).trace = 0`
(where `Icc = Finset.Icc`). -/
theorem newton_identity_charpoly_coeff {C : Type*} [CommRing C] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) C) {k : ℕ} (hk : k ≤ n) :
    (k : ℤ) • B.charpoly.coeff (n - k) +
      ∑ r ∈ Finset.Icc 1 k, B.charpoly.coeff (n - (k - r)) * (B ^ r).trace = 0 := by
  classical
  let P := MvPolynomial (Fin n × Fin n) ℤ
  let U : Matrix (Fin n) (Fin n) P := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
  let L := AlgebraicClosure (FractionRing P)
  let φ : P →+* L := (algebraMap (FractionRing P) L).comp (algebraMap P (FractionRing P))
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing P) L).injective.comp (IsFractionRing.injective P (FractionRing P))
  have hU_newton :
      (k : ℤ) • U.charpoly.coeff (n - k) +
        ∑ r ∈ Finset.Icc 1 k, U.charpoly.coeff (n - (k - r)) * (U ^ r).trace = 0 := by
    apply hφ
    rw [map_zero, map_add, map_zsmul, map_sum]
    have hsep := separable_charpoly_mvPolynomialX (n := n) φ hφ
    obtain ⟨Q, d, _, hQ⟩ := exists_conj_diagonal_of_separable_charpoly (U.map φ) hsep
    have hcp : (U.map φ).charpoly = (Matrix.diagonal d).charpoly := by
      rw [← hQ, Matrix.charpoly_mul_comm, ← mul_assoc]
      have hQQ : Q⁻¹.1 * Q.1 = 1 := Units.inv_mul Q
      rw [hQQ, one_mul]
    have htr : ∀ r : ℕ, ((U.map φ) ^ r).trace = ((Matrix.diagonal d) ^ r).trace := fun r ↦ by
      have hpow : (Matrix.diagonal d) ^ r = Q.1 * (U.map φ) ^ r * Q⁻¹.1 := by
        rw [← hQ]
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ, pow_succ, ih]
          have hinv : Q⁻¹.1 * Q.1 = 1 := Units.inv_mul Q
          calc Q.1 * U.map φ ^ r * Q⁻¹.1 * (Q.1 * U.map φ * Q⁻¹.1)
              = Q.1 * U.map φ ^ r * ((Q⁻¹.1 * Q.1) * U.map φ) * Q⁻¹.1 := by simp only [mul_assoc]
            _ = Q.1 * (U.map φ ^ r * U.map φ) * Q⁻¹.1 := by
              rw [hinv, one_mul]; simp only [mul_assoc]
      rw [hpow, Matrix.trace_mul_cycle, Units.inv_mul Q, one_mul]
    have hcoeff_map : ∀ i : ℕ, φ (U.charpoly.coeff i) = (Matrix.diagonal d).charpoly.coeff i := by
      intro i
      rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, hcp]
    have htr_map : ∀ r : ℕ, φ ((U ^ r).trace) = ((Matrix.diagonal d) ^ r).trace := by
      intro r
      rw [← htr r, ← Matrix.map_pow U φ r]
      simp [Matrix.trace, map_sum]
    simp_rw [map_mul, hcoeff_map, htr_map]
    exact newton_identity_diagonal d hk
  let ev : P →+* C := MvPolynomial.eval₂Hom (Int.castRingHom C) (fun p ↦ B p.1 p.2)
  have hU_ev : U.map ev = B := by
    ext i j
    simp only [Matrix.map_apply, U, Matrix.mvPolynomialX, Matrix.of_apply]
    dsimp only [ev]
    rw [MvPolynomial.eval₂Hom_X']
  have hev := congrArg ev hU_newton
  rw [map_zero, map_add, map_zsmul, map_sum] at hev
  have hcoeff_ev : ∀ i : ℕ, ev (U.charpoly.coeff i) = B.charpoly.coeff i := fun i ↦ by
    rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, hU_ev]
  have htr_ev : ∀ r : ℕ, ev ((U ^ r).trace) = (B ^ r).trace := fun r ↦ by
    rw [← hU_ev, ← Matrix.map_pow U ev r]
    simp [Matrix.trace, map_sum]
  simpa only [map_mul, hcoeff_ev, htr_ev] using hev

/-- **Newton's identities for matrices over arbitrary finite index types**: for any matrix
`B : Matrix ι ι C` over a commutative ring `C` and any `k ≤ Fintype.card ι`,
`k • B.charpoly.coeff (Fintype.card ι - k) +`
`∑ r ∈ Icc 1 k, B.charpoly.coeff (Fintype.card ι - (k - r)) * (B ^ r).trace = 0`
(where `Icc = Finset.Icc`). -/
theorem newton_identity_charpoly_coeff_of_fintype {C ι : Type*} [CommRing C] [Fintype ι]
    [DecidableEq ι] (B : Matrix ι ι C) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (k : ℤ) • B.charpoly.coeff (Fintype.card ι - k) +
      ∑ r ∈ Finset.Icc 1 k,
        B.charpoly.coeff (Fintype.card ι - (k - r)) * (B ^ r).trace = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) C :=
    Matrix.reindexAlgEquiv C C e B
  have hcp : B'.charpoly = B.charpoly := Matrix.charpoly_reindex e B
  have htr : ∀ r : ℕ, (B' ^ r).trace = (B ^ r).trace := fun r ↦ by
    have hpow : B' ^ r = Matrix.reindexAlgEquiv C C e (B ^ r) := (map_pow _ B r).symm
    rw [hpow, Matrix.coe_reindexAlgEquiv]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun i ↦ (B ^ r) i i)
  have h := newton_identity_charpoly_coeff B' hk
  rw [hcp] at h
  simp_rw [htr] at h
  exact h

/-- **Newton trace nilpotence (characteristic polynomial)**: if `C` is a `ℤ`-torsion-free
commutative ring and `B : Matrix (Fin n) (Fin n) C` satisfies `(B ^ r).trace = 0` for every
`1 ≤ r ≤ n`, then `B.charpoly = Polynomial.X ^ n`. -/
theorem charpoly_eq_X_pow_of_trace_pow_eq_zero {C : Type*} [CommRing C]
    [Module.IsTorsionFree ℤ C] {n : ℕ} (B : Matrix (Fin n) (Fin n) C)
    (htr : ∀ r : ℕ, 1 ≤ r → r ≤ n → (B ^ r).trace = 0) :
    B.charpoly = Polynomial.X ^ n := by
  nontriviality C
  ext i
  rcases lt_trichotomy i n with hi | hEq | hi
  · have hnewton := newton_identity_charpoly_coeff B (k := n - i) (by omega)
    have hsum0 : ∑ r ∈ Finset.Icc 1 (n - i),
        B.charpoly.coeff (n - (n - i - r)) * (B ^ r).trace = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [htr r hr.1 (by omega), mul_zero]
    rw [hsum0, add_zero, Nat.sub_sub_self (by omega)] at hnewton
    have hne : ((n - i : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoeff0 : B.charpoly.coeff i = 0 := (smul_eq_zero_iff_right hne).mp hnewton
    rw [hcoeff0, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
  · have hnd : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hlead : B.charpoly.coeff n = B.charpoly.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hnd]
    rw [hEq, Polynomial.coeff_X_pow_self, hlead, B.charpoly_monic.leadingCoeff]
  · rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hi)

/-- **Newton trace nilpotence (power vanishing)**: if `C` is a `ℤ`-torsion-free commutative ring
and `B : Matrix (Fin n) (Fin n) C` satisfies `(B ^ r).trace = 0` for every `1 ≤ r ≤ n`, then
`B ^ n = 0`. -/
theorem pow_eq_zero_of_trace_pow_eq_zero {C : Type*} [CommRing C]
    [Module.IsTorsionFree ℤ C] {n : ℕ} (B : Matrix (Fin n) (Fin n) C)
    (htr : ∀ r : ℕ, 1 ≤ r → r ≤ n → (B ^ r).trace = 0) :
    B ^ n = 0 := by
  have h := B.aeval_self_charpoly
  rw [charpoly_eq_X_pow_of_trace_pow_eq_zero B htr, map_pow, Polynomial.aeval_X] at h
  exact h

/-- **Newton trace nilpotence over arbitrary finite index types (characteristic polynomial)**: if
`C` is a `ℤ`-torsion-free commutative ring and `B : Matrix ι ι C` satisfies `(B ^ r).trace = 0`
for all `1 ≤ r ≤ Fintype.card ι`, then `B.charpoly = Polynomial.X ^ Fintype.card ι`. -/
theorem charpoly_eq_X_pow_of_trace_pow_eq_zero_of_fintype {C ι : Type*} [CommRing C]
    [Module.IsTorsionFree ℤ C] [Fintype ι] [DecidableEq ι] (B : Matrix ι ι C)
    (htr : ∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card ι → (B ^ r).trace = 0) :
    B.charpoly = Polynomial.X ^ Fintype.card ι := by
  nontriviality C
  ext i
  rcases lt_trichotomy i (Fintype.card ι) with hi | hEq | hi
  · have hnewton :=
      newton_identity_charpoly_coeff_of_fintype B (k := Fintype.card ι - i) (by omega)
    have hsum0 : ∑ r ∈ Finset.Icc 1 (Fintype.card ι - i),
        B.charpoly.coeff (Fintype.card ι - (Fintype.card ι - i - r)) * (B ^ r).trace = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [htr r hr.1 (by omega), mul_zero]
    rw [hsum0, add_zero, Nat.sub_sub_self (by omega)] at hnewton
    have hne : ((Fintype.card ι - i : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoeff0 : B.charpoly.coeff i = 0 := (smul_eq_zero_iff_right hne).mp hnewton
    rw [hcoeff0, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
  · have hnd : B.charpoly.natDegree = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim B
    have hlead : B.charpoly.coeff (Fintype.card ι) = B.charpoly.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hnd]
    rw [hEq, Polynomial.coeff_X_pow_self, hlead, B.charpoly_monic.leadingCoeff]
  · rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Matrix.charpoly_natDegree_eq_dim]; exact hi)

/-- **Newton trace nilpotence over arbitrary finite index types (power vanishing)**: if `C` is a
`ℤ`-torsion-free commutative ring and `B : Matrix ι ι C` satisfies `(B ^ r).trace = 0` for all
`1 ≤ r ≤ Fintype.card ι`, then `B ^ Fintype.card ι = 0`. -/
theorem pow_eq_zero_of_trace_pow_eq_zero_of_fintype {C ι : Type*} [CommRing C]
    [Module.IsTorsionFree ℤ C] [Fintype ι] [DecidableEq ι] (B : Matrix ι ι C)
    (htr : ∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card ι → (B ^ r).trace = 0) :
    B ^ Fintype.card ι = 0 := by
  have h := B.aeval_self_charpoly
  rw [charpoly_eq_X_pow_of_trace_pow_eq_zero_of_fintype B htr, map_pow, Polynomial.aeval_X] at h
  exact h

end NewtonIdentities

end Matrix

/-! ### 2. Even Exterior Subalgebra and Rosset's Supertrace Identities -/

namespace ExteriorAlgebra

section EvenSubalgebra

open _root_.ExteriorAlgebra

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The commutative even `R`-subalgebra of `ExteriorAlgebra R M`, generated over `R` by all
degree-two products `ι R m₁ * ι R m₂`. -/
@[expose] def evenSubalgebra : Subalgebra R (ExteriorAlgebra R M) :=
  Algebra.adjoin R {x : ExteriorAlgebra R M | ∃ m₁ m₂ : M, x = ι R m₁ * ι R m₂}

/-- Definitional expansion of `PaperLib.ExteriorAlgebra.evenSubalgebra`. -/
theorem evenSubalgebra_def :
    evenSubalgebra R M =
      Algebra.adjoin R {x : ExteriorAlgebra R M | ∃ m₁ m₂ : M, x = ι R m₁ * ι R m₂} := rfl

/-- Every degree-two generator product `ι R m₁ * ι R m₂` belongs to `evenSubalgebra R M`. -/
@[simp]
theorem ι_mul_ι_mem_evenSubalgebra (m₁ m₂ : M) :
    ι R m₁ * ι R m₂ ∈ evenSubalgebra R M :=
  Algebra.subset_adjoin ⟨m₁, m₂, rfl⟩

/-- The even exterior subalgebra is contained in `Subalgebra.center R (ExteriorAlgebra R M)`. -/
theorem evenSubalgebra_le_center :
    evenSubalgebra R M ≤ Subalgebra.center R (ExteriorAlgebra R M) :=
  Algebra.adjoin_le fun _ ⟨m₁, m₂, h⟩ ↦ h ▸ ι_mul_ι_mem_center m₁ m₂

/-- The even exterior subalgebra `PaperLib.ExteriorAlgebra.evenSubalgebra R M` is a commutative
ring. -/
instance instCommRingEvenSubalgebra : CommRing (evenSubalgebra R M) :=
  { (evenSubalgebra R M).toRing with
    mul_comm := fun a b ↦ Subtype.ext
      (Subalgebra.mem_center_iff.mp (evenSubalgebra_le_center R M b.2) a.1) }

end EvenSubalgebra

end ExteriorAlgebra

namespace Matrix

section Rosset

open _root_.Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Rosset's exterior-coefficient matrix $A = \sum_{k=0}^{2n-1} X_k \otimes e_k$ in
`Matrix (Fin n) (Fin n) (ExteriorAlgebra R (Fin (2 * n) → R))`. -/
@[expose] def rossetMatrix (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (ExteriorAlgebra R (Fin (2 * n) → R)) :=
  Matrix.of fun i j ↦ ∑ k : Fin (2 * n), X k i j • ExteriorAlgebra.ι R (Pi.single k (1 : R))

/-- Definitional expansion of `PaperLib.Matrix.rossetMatrix`. -/
theorem rossetMatrix_def (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    rossetMatrix X =
      Matrix.of fun i j ↦ ∑ k : Fin (2 * n),
        X k i j • ExteriorAlgebra.ι R (Pi.single k (1 : R)) := rfl

/-- Entrywise formula for `PaperLib.Matrix.rossetMatrix`. -/
@[simp, grind =]
theorem rossetMatrix_apply (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    rossetMatrix X i j =
      ∑ k : Fin (2 * n), X k i j • ExteriorAlgebra.ι R (Pi.single k (1 : R)) := rfl

private lemma rossetMatrix_pow_apply (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    ∀ (m : ℕ) (i j : Fin n),
      ((rossetMatrix X) ^ m) i j =
        ∑ φ : Fin m → Fin (2 * n),
          ((List.ofFn fun t : Fin m ↦ X (φ t)).prod i j) •
            (List.ofFn fun t : Fin m ↦
              ExteriorAlgebra.ι R (Pi.single (M := fun _ : Fin (2 * n) ↦ R) (φ t) (1 : R))).prod
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply, Fintype.sum_unique, List.ofFn_zero, List.prod_nil]
    by_cases hij : i = j <;> simp [hij]
  | m + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [rossetMatrix_apply, rossetMatrix_pow_apply X m, Finset.sum_mul, Finset.mul_sum,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    have hswap : ∀ k : Fin (2 * n),
        ∑ q : Fin n, ∑ ψ : Fin m → Fin (2 * n),
          (X k i q * (List.ofFn fun t : Fin m ↦ X (ψ t)).prod q j) •
            (ExteriorAlgebra.ι R (Pi.single (M := fun _ : Fin (2 * n) ↦ R) k (1 : R)) *
              (List.ofFn fun t : Fin m ↦
                ExteriorAlgebra.ι R
                  (Pi.single (M := fun _ : Fin (2 * n) ↦ R) (ψ t) (1 : R))).prod) =
        ∑ ψ : Fin m → Fin (2 * n),
          ((X k * (List.ofFn fun t : Fin m ↦ X (ψ t)).prod) i j) •
            (ExteriorAlgebra.ι R (Pi.single (M := fun _ : Fin (2 * n) ↦ R) k (1 : R)) *
              (List.ofFn fun t : Fin m ↦
                ExteriorAlgebra.ι R
                  (Pi.single (M := fun _ : Fin (2 * n) ↦ R) (ψ t) (1 : R))).prod) := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [← Finset.sum_smul, Matrix.mul_apply]
    simp_rw [hswap]
    rw [← Fintype.sum_prod_type',
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin (2 * n)))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]

/-- **Rosset's top exterior power identity**: in `Matrix (Fin n) (Fin n) (ExteriorAlgebra R
(Fin (2 * n) → R))`, every `(i, j)`-entry of `(rossetMatrix X) ^ (2 * n)` equals the `(i, j)`-entry
of `Algebra.standardIdentity (2 * n) X` scaling the top exterior wedge $e_0 \wedge \cdots \wedge
e_{2n-1}$. -/
theorem rossetMatrix_pow_two_mul (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    ((rossetMatrix X) ^ (2 * n)) i j =
      (Algebra.standardIdentity (2 * n) X i j) •
        (List.ofFn fun k : Fin (2 * n) ↦ ExteriorAlgebra.ι R (Pi.single k (1 : R))).prod := by
  classical
  rw [rossetMatrix_pow_apply]
  have hzero : ∀ φ : Fin (2 * n) → Fin (2 * n), ¬ Function.Injective φ →
      ((List.ofFn fun t : Fin (2 * n) ↦ X (φ t)).prod i j) •
        (List.ofFn fun t : Fin (2 * n) ↦
          ExteriorAlgebra.ι R
            (Pi.single (M := fun _ : Fin (2 * n) ↦ R) (φ t) (1 : R))).prod = 0 := by
    intro φ hnot
    rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨t₁, t₂, hEq, hne⟩ := hnot
    have hprod0 : (List.ofFn fun t : Fin (2 * n) ↦
        ExteriorAlgebra.ι R
          (Pi.single (M := fun _ : Fin (2 * n) ↦ R) (φ t) (1 : R))).prod = 0 := by
      rw [← ExteriorAlgebra.ιMulti_apply]
      exact AlternatingMap.map_eq_zero_of_eq _ _ (by rw [hEq]) hne
    rw [hprod0, smul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun φ ↦ Function.Injective φ) fun φ _ hne ↦ by
    by_contra hnot; exact hne (hzero φ hnot)]
  rw [Algebra.standardIdentity_def, Matrix.sum_apply, Finset.sum_smul]
  refine Finset.sum_bij (fun φ hφ ↦ Equiv.ofBijective φ
      (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hφ).2))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun φ₁ _ φ₂ _ hEq ↦ funext fun t ↦ congrArg (fun σ : Equiv.Perm (Fin (2 * n)) ↦ σ t) hEq)
    (fun σ _ ↦ ⟨⇑σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩, by ext t; rfl⟩)
    (fun φ hφ ↦ ?_)
  let σ : Equiv.Perm (Fin (2 * n)) :=
    Equiv.ofBijective φ (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hφ).2)
  have hσ : (⇑σ : Fin (2 * n) → Fin (2 * n)) = φ := rfl
  have hwedge : (List.ofFn fun t : Fin (2 * n) ↦
      ExteriorAlgebra.ι R (Pi.single (M := fun _ : Fin (2 * n) ↦ R) (φ t) (1 : R))).prod =
      Equiv.Perm.sign σ •
        (List.ofFn fun k : Fin (2 * n) ↦ ExteriorAlgebra.ι R (Pi.single k (1 : R))).prod := by
    rw [← ExteriorAlgebra.ιMulti_apply, ← ExteriorAlgebra.ιMulti_apply]
    simpa [hσ, Function.comp_def] using
      AlternatingMap.map_perm (ExteriorAlgebra.ιMulti R (2 * n))
        (fun k : Fin (2 * n) ↦ Pi.single k (1 : R)) σ
  rw [hwedge, Matrix.smul_apply, smul_comm, smul_assoc]
  rfl

/-- Every entry of `(rossetMatrix X) ^ 2` lies in the commutative even subalgebra
`PaperLib.ExteriorAlgebra.evenSubalgebra R (Fin (2 * n) → R)`. -/
theorem rossetMatrix_sq_mem_evenSubalgebra (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    ((rossetMatrix X) ^ 2) i j ∈ ExteriorAlgebra.evenSubalgebra R (Fin (2 * n) → R) := by
  rw [sq, Matrix.mul_apply]
  refine Subalgebra.sum_mem _ fun q _ ↦ ?_
  rw [rossetMatrix_apply, rossetMatrix_apply, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun k₂ _ ↦ ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  exact Subalgebra.smul_mem _ (ExteriorAlgebra.ι_mul_ι_mem_evenSubalgebra R _ _ _) _

/-- The square `B = A ^ 2` of Rosset's matrix viewed over the commutative even exterior subalgebra
`PaperLib.ExteriorAlgebra.evenSubalgebra R (Fin (2 * n) → R)`. -/
@[expose] def rossetSqMatrix (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (ExteriorAlgebra.evenSubalgebra R (Fin (2 * n) → R)) :=
  Matrix.of fun i j ↦ ⟨((rossetMatrix X) ^ 2) i j, rossetMatrix_sq_mem_evenSubalgebra X i j⟩

/-- Definitional expansion of `PaperLib.Matrix.rossetSqMatrix`. -/
theorem rossetSqMatrix_def (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    rossetSqMatrix X =
      Matrix.of fun i j ↦ ⟨((rossetMatrix X) ^ 2) i j, rossetMatrix_sq_mem_evenSubalgebra X i j⟩ :=
  rfl

/-- Entrywise formula for `PaperLib.Matrix.rossetSqMatrix`. -/
@[simp, grind =]
theorem rossetSqMatrix_apply (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (rossetSqMatrix X i j : ExteriorAlgebra R (Fin (2 * n) → R)) = ((rossetMatrix X) ^ 2) i j :=
  rfl

/-- Mapping `PaperLib.Matrix.rossetSqMatrix X` into `ExteriorAlgebra R (Fin (2 * n) → R)` recovers
`(rossetMatrix X) ^ 2`. -/
@[simp]
theorem map_val_rossetSqMatrix (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    (rossetSqMatrix X).map Subtype.val = (rossetMatrix X) ^ 2 := by
  ext i j; rfl

/-- Mapping `(rossetSqMatrix X) ^ m` into `ExteriorAlgebra R (Fin (2 * n) → R)` recovers
`(rossetMatrix X) ^ (2 * m)`. -/
@[simp]
theorem map_val_rossetSqMatrix_pow (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R) (m : ℕ) :
    ((rossetSqMatrix X) ^ m).map Subtype.val = (rossetMatrix X) ^ (2 * m) := by
  let f := (ExteriorAlgebra.evenSubalgebra R (Fin (2 * n) → R)).val.toRingHom
  change ((rossetSqMatrix X) ^ m).map f = _
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply,
    show (rossetSqMatrix X).map f = (rossetMatrix X) ^ 2 from map_val_rossetSqMatrix X, ← pow_mul]

private lemma ι_mul_list_prod_ι {M : Type*} [AddCommGroup M] [Module R M] (m : M) :
    ∀ l : List M,
      ExteriorAlgebra.ι R m * (l.map (ExteriorAlgebra.ι R)).prod =
        (-1 : ℤ) ^ l.length • ((l.map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R m)
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hswap : ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R a =
        -(ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R m) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m a)
    calc
      ExteriorAlgebra.ι R m * (ExteriorAlgebra.ι R a * (as.map (ExteriorAlgebra.ι R)).prod)
          = (ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R a) *
              (as.map (ExteriorAlgebra.ι R)).prod := (mul_assoc _ _ _).symm
      _ = -(ExteriorAlgebra.ι R a * (ExteriorAlgebra.ι R m *
              (as.map (ExteriorAlgebra.ι R)).prod)) := by rw [hswap, neg_mul, mul_assoc]
      _ = -(ExteriorAlgebra.ι R a * ((-1 : ℤ) ^ as.length •
              ((as.map (ExteriorAlgebra.ι R)).prod * ExteriorAlgebra.ι R m))) := by
            rw [ι_mul_list_prod_ι m as]
      _ = (-1 : ℤ) ^ (as.length + 1) •
            (ExteriorAlgebra.ι R a * (as.map (ExteriorAlgebra.ι R)).prod *
              ExteriorAlgebra.ι R m) := by
            rw [mul_smul_comm, ← neg_smul, pow_succ, mul_neg_one, mul_assoc]

private lemma rossetMatrix_mul_pow_odd_comm (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R)
    (r : ℕ) (i j : Fin n) :
    rossetMatrix X i j * ((rossetMatrix X) ^ (2 * r + 1)) j i =
      -(((rossetMatrix X) ^ (2 * r + 1)) j i * rossetMatrix X i j) := by
  rw [rossetMatrix_apply, rossetMatrix_pow_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, smul_smul, mul_comm (X k i j)]
  have hlist : (List.ofFn fun t : Fin (2 * r + 1) ↦
      ExteriorAlgebra.ι R (Pi.single (M := fun _ : Fin (2 * n) ↦ R) (φ t) (1 : R))).prod =
      ((List.ofFn fun t : Fin (2 * r + 1) ↦
        Pi.single (M := fun _ : Fin (2 * n) ↦ R) (φ t) (1 : R)).map
        (ExteriorAlgebra.ι R)).prod := by
    rw [List.map_ofFn]; rfl
  rw [hlist, ι_mul_list_prod_ι]
  have hodd : (-1 : ℤ) ^ (List.ofFn fun t : Fin (2 * r + 1) ↦
      Pi.single (M := fun _ : Fin (2 * n) ↦ R) (φ t) (1 : R)).length = -1 := by
    simp [Odd.neg_one_pow ⟨r, rfl⟩]
  rw [hodd, neg_one_zsmul, smul_neg]

/-- **Rosset's supertrace identity**: for every `r ≥ 1`, `2 • ((rossetSqMatrix X) ^ r).trace = 0`
in `PaperLib.ExteriorAlgebra.evenSubalgebra R (Fin (2 * n) → R)`. -/
theorem two_nsmul_trace_rossetSqMatrix_pow (X : Fin (2 * n) → Matrix (Fin n) (Fin n) R)
    {r : ℕ} (hr : 1 ≤ r) :
    2 • ((rossetSqMatrix X) ^ r).trace = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hval : ((2 • ((rossetSqMatrix X) ^ (1 + m)).trace :
      ExteriorAlgebra.evenSubalgebra R (Fin (2 * n) → R)) :
        ExteriorAlgebra R (Fin (2 * n) → R)) = 0 := by
    have htr_map : (((rossetSqMatrix X) ^ (1 + m)).trace :
        ExteriorAlgebra R (Fin (2 * n) → R)) = ((rossetMatrix X) ^ (2 * (1 + m))).trace := by
      have hmat := map_val_rossetSqMatrix_pow X (1 + m)
      simp only [Matrix.trace, Matrix.diag, ← hmat, Matrix.map_apply]
      exact map_sum (ExteriorAlgebra.evenSubalgebra R (Fin (2 * n) → R)).val _ _
    rw [AddSubmonoidClass.coe_nsmul, htr_map]
    have hexp : 2 * (1 + m) = (2 * m + 1) + 1 := by omega
    rw [hexp]
    have htr1 : ((rossetMatrix X) ^ ((2 * m + 1) + 1)).trace =
        ∑ i : Fin n, ∑ j : Fin n, rossetMatrix X i j * ((rossetMatrix X) ^ (2 * m + 1)) j i := by
      simp only [pow_succ', Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have htr2 : ((rossetMatrix X) ^ ((2 * m + 1) + 1)).trace =
        ∑ j : Fin n, ∑ i : Fin n, ((rossetMatrix X) ^ (2 * m + 1)) j i * rossetMatrix X i j := by
      simp only [pow_succ, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hneg : ((rossetMatrix X) ^ ((2 * m + 1) + 1)).trace =
        -((rossetMatrix X) ^ ((2 * m + 1) + 1)).trace := by
      calc ((rossetMatrix X) ^ ((2 * m + 1) + 1)).trace
          = ∑ i : Fin n, ∑ j : Fin n,
              rossetMatrix X i j * ((rossetMatrix X) ^ (2 * m + 1)) j i := htr1
        _ = ∑ j : Fin n, ∑ i : Fin n,
              rossetMatrix X i j * ((rossetMatrix X) ^ (2 * m + 1)) j i := Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i : Fin n,
              -(((rossetMatrix X) ^ (2 * m + 1)) j i * rossetMatrix X i j) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
              rossetMatrix_mul_pow_odd_comm X m i j
        _ = -(∑ j : Fin n, ∑ i : Fin n,
              ((rossetMatrix X) ^ (2 * m + 1)) j i * rossetMatrix X i j) := by
            simp only [Finset.sum_neg_distrib]
        _ = -((rossetMatrix X) ^ ((2 * m + 1) + 1)).trace := by rw [← htr2]
    rw [two_nsmul]
    conv_rhs => rw [← add_neg_cancel ((rossetMatrix X) ^ ((2 * m + 1) + 1)).trace]
    rw [← hneg]
  exact Subtype.ext hval

end Rosset

end Matrix

/-! ### 3. The Amitsur--Levitzki Theorem, Embeddable Algebras, and Exact Minimal Degree -/

namespace FreeAlgebra

section StandardPoly

open _root_.FreeAlgebra

/-- The degree-`d` universal standard polynomial `FreeAlgebra.standardPoly R d` always has a unit
word coefficient (namely `1` on the identity word `0, 1, ..., d - 1`). -/
theorem hasUnitWordCoeff_standardPoly (R : Type*) [CommRing R] (d : ℕ) :
    (standardPoly R d).HasUnitWordCoeff := by
  classical
  refine ⟨FreeMonoid.ofList (List.ofFn id), ?_⟩
  rw [standardPoly_def, wordCoeff_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      wordCoeff (Equiv.Perm.sign σ • (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι R (σ i)).prod)
        (FreeMonoid.ofList (List.ofFn id)) = if σ = 1 then (1 : R) else 0 := fun σ ↦ by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R, wordCoeff_smul]
    have hlist : (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι R (σ i)) =
        (List.ofFn fun i : Fin d ↦ σ i).map (FreeAlgebra.ι R) := by
      rw [List.map_ofFn]; rfl
    rw [hlist, wordCoeff_list_prod_map_ι, FreeMonoid.toList_ofList]
    have heq : (List.ofFn (id : Fin d → Fin d) = List.ofFn fun i : Fin d ↦ σ i) ↔ σ = 1 := by
      constructor
      · intro h
        refine Equiv.ext fun i ↦ ?_
        have hi := congrArg (fun l : List (Fin d) ↦ l[i.1]?) h
        simpa using hi.symm
      · rintro rfl; rfl
    by_cases hσ : σ = 1
    · subst hσ
      have hrefl : List.ofFn (id : Fin d → Fin d) =
          List.ofFn fun i : Fin d ↦ (1 : Equiv.Perm (Fin d)) i := rfl
      simp [hrefl]
    · simp [heq, hσ]
  simp_rw [hterm]
  simp

end StandardPoly

end FreeAlgebra

namespace Matrix

section AmitsurLevitzki

open _root_.Matrix

private lemma standardIdentity_two_mul_generic (n : ℕ) :
    let P := MvPolynomial (Fin (2 * n) × Fin n × Fin n) ℤ
    let U : Fin (2 * n) → Matrix (Fin n) (Fin n) P :=
      fun k ↦ Matrix.of fun i j ↦ MvPolynomial.X (k, i, j)
    Algebra.standardIdentity (2 * n) U = 0 := by
  classical
  intro P U
  let E := ExteriorAlgebra P (Fin (2 * n) → P)
  let C := ExteriorAlgebra.evenSubalgebra P (Fin (2 * n) → P)
  have hP_tf : Module.IsTorsionFree ℤ P := inferInstance
  let bE : Module.Basis (Finset (Fin (2 * n))) P E :=
    (Pi.basisFun P (Fin (2 * n))).ExteriorAlgebra
  have hFinsupp_tf : Module.IsTorsionFree ℤ (Finset (Fin (2 * n)) →₀ P) :=
    Function.Injective.moduleIsTorsionFree (fun f ↦ (f : Finset (Fin (2 * n)) → P))
      DFunLike.coe_injective fun _ _ ↦ rfl
  have hE_tf : Module.IsTorsionFree ℤ E :=
    Function.Injective.moduleIsTorsionFree bE.repr bE.repr.injective fun r x ↦ by
      rw [← Int.cast_smul_eq_zsmul P, ← Int.cast_smul_eq_zsmul P, map_smul]
  have hC_tf : Module.IsTorsionFree ℤ C :=
    Function.Injective.moduleIsTorsionFree Subtype.val Subtype.val_injective fun _ _ ↦ rfl
  let B : Matrix (Fin n) (Fin n) C := rossetSqMatrix U
  have htr : ∀ r : ℕ, 1 ≤ r → r ≤ n → (B ^ r).trace = 0 := fun r hr₁ _ ↦ by
    have h2 : (2 : ℤ) • (B ^ r).trace = 0 := by
      simpa [two_nsmul, two_zsmul] using two_nsmul_trace_rossetSqMatrix_pow U hr₁
    exact (smul_eq_zero_iff_right (by decide : (2 : ℤ) ≠ 0)).mp h2
  have hBn : B ^ n = 0 := pow_eq_zero_of_trace_pow_eq_zero B htr
  have hA2n : (rossetMatrix U) ^ (2 * n) = 0 := by
    rw [← map_val_rossetSqMatrix_pow U n, hBn, Matrix.map_zero _ rfl]
  refine Matrix.ext fun i j ↦ ?_
  have hij : ((rossetMatrix U) ^ (2 * n)) i j = 0 := by rw [hA2n]; rfl
  rw [rossetMatrix_pow_two_mul] at hij
  let detFamily : ∀ k, (Fin (2 * n) → P) [⋀^Fin k]→ₗ[P] P := fun k ↦
    if hk : k = 2 * n then hk ▸ (Pi.basisFun P (Fin (2 * n))).det else 0
  have hdet := congrArg (ExteriorAlgebra.liftAlternating (R := P) detFamily) hij
  rw [map_zero, map_smul, ← ExteriorAlgebra.ιMulti_apply,
    ExteriorAlgebra.liftAlternating_apply_ιMulti] at hdet
  have hdet_eval : detFamily (2 * n) (fun k : Fin (2 * n) ↦ Pi.single k (1 : P)) = 1 := by
    simp only [detFamily, ↓reduceDIte]
    have hbasis : (fun k : Fin (2 * n) ↦ Pi.single k (1 : P)) =
        ⇑(Pi.basisFun P (Fin (2 * n))) := by
      ext k l; simp [Pi.basisFun_apply]
    rw [hbasis, Module.Basis.det_self]
  rw [hdet_eval, smul_eq_mul, mul_one] at hdet
  exact hdet

/-- **Amitsur--Levitzki theorem**: for every commutative ring `R` and every `n : ℕ`, the matrix
algebra `Matrix (Fin n) (Fin n) R` satisfies the standard alternating identity `S_{2n} = 0`. -/
@[simp]
theorem standardIdentity_two_mul (R : Type*) [CommRing R] (n : ℕ)
    (M : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    Algebra.standardIdentity (2 * n) M = 0 := by
  let P := MvPolynomial (Fin (2 * n) × Fin n × Fin n) ℤ
  let U : Fin (2 * n) → Matrix (Fin n) (Fin n) P :=
    fun k ↦ Matrix.of fun i j ↦ MvPolynomial.X (k, i, j)
  let ev : P →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun t ↦ M t.1 t.2.1 t.2.2)
  have hmap : ev.mapMatrix ∘ U = M := by
    ext k i j
    simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, U, Matrix.of_apply]
    dsimp only [ev]
    rw [MvPolynomial.eval₂Hom_X']
  have h := congrArg ev.mapMatrix (standardIdentity_two_mul_generic n)
  rw [map_zero, RingHom.map_standardIdentity, hmap] at h
  exact h

/-- `Matrix (Fin n) (Fin n) R` satisfies the universal standard polynomial
`FreeAlgebra.standardPoly R (2 * n)` over any commutative ring `R`. -/
theorem satisfiesPoly_standardPoly_two_mul (R : Type*) [CommRing R] (n : ℕ) :
    Algebra.SatisfiesPoly R (Matrix (Fin n) (Fin n) R) (FreeAlgebra.standardPoly R (2 * n)) :=
  fun M ↦ by rw [FreeAlgebra.lift_standardPoly, standardIdentity_two_mul]

/-- Upward monotonicity of Amitsur--Levitzki: `Matrix (Fin n) (Fin n) R` satisfies `S_m = 0` for
every `m ≥ 2 * n`. -/
theorem standardIdentity_eq_zero_of_two_mul_le (R : Type*) [CommRing R] {n m : ℕ}
    (hm : 2 * n ≤ m) (M : Fin m → Matrix (Fin n) (Fin n) R) :
    Algebra.standardIdentity m M = 0 :=
  Algebra.standardIdentity_eq_zero_of_le hm (standardIdentity_two_mul R n) M

/-- **Amitsur--Levitzki theorem for arbitrary finite index types**: for any finite type `ι` with
decidable equality and any commutative ring `R`, `Matrix ι ι R` satisfies `S_{2 * card ι} = 0`. -/
@[simp]
theorem standardIdentity_two_mul_of_fintype (R : Type*) {ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M : Fin (2 * Fintype.card ι) → Matrix ι ι R) :
    Algebra.standardIdentity (2 * Fintype.card ι) M = 0 := by
  let e := Matrix.reindexAlgEquiv R R (Fintype.equivFin ι)
  apply e.injective
  rw [map_zero]
  change e.toAlgHom (Algebra.standardIdentity (2 * Fintype.card ι) M) = 0
  rw [AlgHom.map_standardIdentity]
  exact standardIdentity_two_mul R (Fintype.card ι) (e.toAlgHom ∘ M)

/-- Upward monotonicity of Amitsur--Levitzki for arbitrary finite index types `ι`: `Matrix ι ι R`
satisfies `S_m = 0` whenever `2 * Fintype.card ι ≤ m`. -/
theorem standardIdentity_eq_zero_of_two_mul_card_le (R : Type*) {ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 2 * Fintype.card ι ≤ m)
    (M : Fin m → Matrix ι ι R) :
    Algebra.standardIdentity m M = 0 :=
  Algebra.standardIdentity_eq_zero_of_le hm (standardIdentity_two_mul_of_fintype R) M

/-- `Matrix ι ι R` satisfies the universal standard polynomial `FreeAlgebra.standardPoly R m`
whenever `2 * Fintype.card ι ≤ m`. -/
theorem satisfiesPoly_standardPoly_of_two_mul_card_le (R : Type*) {ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 2 * Fintype.card ι ≤ m) :
    Algebra.SatisfiesPoly R (Matrix ι ι R) (FreeAlgebra.standardPoly R m) :=
  fun M ↦ by rw [FreeAlgebra.lift_standardPoly, standardIdentity_eq_zero_of_two_mul_card_le R hm]

/-- Every matrix algebra `Matrix (Fin n) (Fin n) R` over a commutative ring `R` is a PI-algebra. -/
instance instIsPI (R : Type*) [CommRing R] (n : ℕ) :
    Algebra.IsPI R (Matrix (Fin n) (Fin n) R) :=
  Algebra.IsPI.of_satisfiesPoly_fin (FreeAlgebra.hasUnitWordCoeff_standardPoly R (2 * n))
    (satisfiesPoly_standardPoly_two_mul R n)

/-- Every matrix algebra `Matrix ι ι R` over a commutative ring `R` and finite type `ι` is a
PI-algebra. -/
instance instIsPIOfFintype (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι] :
    Algebra.IsPI R (Matrix ι ι R) :=
  Algebra.IsPI.of_satisfiesPoly_fin
    (FreeAlgebra.hasUnitWordCoeff_standardPoly R (2 * Fintype.card ι))
    (satisfiesPoly_standardPoly_of_two_mul_card_le R le_rfl)

end AmitsurLevitzki

end Matrix

namespace Algebra

section Embeddable

open _root_.Algebra

variable {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring A] [Algebra R A]

/-- Any `R`-algebra admitting an injective `R`-algebra homomorphism into `Matrix (Fin n) (Fin n) S`
for a commutative `R`-algebra `S` satisfies the standard alternating identity `S_{2n} = 0`. -/
theorem standardIdentity_two_mul_of_injective_matrix {n : ℕ}
    (φ : A →ₐ[R] Matrix (Fin n) (Fin n) S) (hφ : Function.Injective φ)
    (x : Fin (2 * n) → A) :
    standardIdentity (2 * n) x = 0 := by
  apply hφ
  rw [map_zero, AlgHom.map_standardIdentity]
  exact Matrix.standardIdentity_two_mul S n (φ ∘ x)

/-- Any `R`-algebra admitting an injective `R`-algebra homomorphism into `Matrix (Fin n) (Fin n) S`
for a commutative `R`-algebra `S` satisfies `FreeAlgebra.standardPoly R (2 * n)`. -/
theorem satisfiesPoly_standardPoly_two_mul_of_injective_matrix {n : ℕ}
    (φ : A →ₐ[R] Matrix (Fin n) (Fin n) S) (hφ : Function.Injective φ) :
    SatisfiesPoly R A (FreeAlgebra.standardPoly R (2 * n)) :=
  fun x ↦ by
    rw [FreeAlgebra.lift_standardPoly]
    exact standardIdentity_two_mul_of_injective_matrix φ hφ x

/-- Any `R`-algebra admitting an injective `R`-algebra homomorphism into `Matrix (Fin n) (Fin n) S`
for a commutative `R`-algebra `S` is a PI-algebra over `R`. -/
theorem isPI_of_injective_matrix {n : ℕ}
    (φ : A →ₐ[R] Matrix (Fin n) (Fin n) S) (hφ : Function.Injective φ) :
    IsPI R A :=
  IsPI.of_satisfiesPoly_fin (FreeAlgebra.hasUnitWordCoeff_standardPoly R (2 * n))
    (satisfiesPoly_standardPoly_two_mul_of_injective_matrix φ hφ)

end Embeddable

end Algebra

namespace Module.End

section FreeEnd

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- The endomorphism algebra `Module.End R M` of any finite free `R`-module `M` of rank `n`
satisfies the standard alternating identity `S_{2n} = 0`. -/
theorem standardIdentity_two_mul_of_free
    (x : Fin (2 * Module.finrank R M) → Module.End R M) :
    Algebra.standardIdentity (2 * Module.finrank R M) x = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (Module.End R M) := Module.subsingleton R _
    exact Subsingleton.elim _ _
  · let e : Module.End R M ≃ₐ[R] Matrix (Fin (Module.finrank R M)) (Fin (Module.finrank R M)) R :=
      LinearMap.toMatrixAlgEquiv (Module.finBasis R M)
    exact Algebra.standardIdentity_two_mul_of_injective_matrix e.toAlgHom e.injective x

/-- The endomorphism algebra `Module.End R M` of any finite free `R`-module `M` is a PI-algebra
over `R`. -/
theorem isPI_of_free : Algebra.IsPI R (Module.End R M) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (Module.End R M) := Module.subsingleton R _
    exact inferInstance
  · let e : Module.End R M ≃ₐ[R] Matrix (Fin (Module.finrank R M)) (Fin (Module.finrank R M)) R :=
      LinearMap.toMatrixAlgEquiv (Module.finBasis R M)
    exact Algebra.isPI_of_injective_matrix e.toAlgHom e.injective

end FreeEnd

end Module.End

namespace Matrix

section Sharpness

open _root_.Matrix

/-- **Exact degree threshold for standard identities on matrices**: over a nontrivial commutative
ring `R`, `Matrix (Fin n) (Fin n) R` satisfies `S_d = 0` (`1 ≤ d`) if and only if `2 * n ≤ d`. -/
theorem forall_standardIdentity_eq_zero_iff_two_mul_le (R : Type*) [CommRing R] [Nontrivial R]
    {n d : ℕ} (hd : 1 ≤ d) :
    (∀ M : Fin d → Matrix (Fin n) (Fin n) R, Algebra.standardIdentity d M = 0) ↔ 2 * n ≤ d := by
  refine ⟨fun h ↦ ?_, fun hle ↦ standardIdentity_eq_zero_of_two_mul_le R hle⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM⟩ := exists_standardIdentity_ne_zero_of_lt_two_mul R hd hlt
  exact hM (h M)

/-- Over a nontrivial commutative ring `R`, `Matrix (Fin n) (Fin n) R` satisfies
`FreeAlgebra.standardPoly R d` (`1 ≤ d`) if and only if `2 * n ≤ d`. -/
theorem satisfiesPoly_standardPoly_iff_two_mul_le (R : Type*) [CommRing R] [Nontrivial R]
    {n d : ℕ} (hd : 1 ≤ d) :
    Algebra.SatisfiesPoly R (Matrix (Fin n) (Fin n) R) (FreeAlgebra.standardPoly R d) ↔
      2 * n ≤ d := by
  simpa [Algebra.satisfiesPoly_iff, FreeAlgebra.lift_standardPoly] using
    forall_standardIdentity_eq_zero_iff_two_mul_le R (n := n) hd

/-- **Exact minimal standard-identity degree**: over a nontrivial commutative ring `R` and for any
`n ≥ 1`, `2 * n` is the least positive integer `d` such that `Matrix (Fin n) (Fin n) R` satisfies
`FreeAlgebra.standardPoly R d`. -/
theorem isLeast_standardPoly_degree (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    IsLeast
      {d : ℕ | 1 ≤ d ∧
        Algebra.SatisfiesPoly R (Matrix (Fin n) (Fin n) R) (FreeAlgebra.standardPoly R d)}
      (2 * n) := by
  refine ⟨⟨by omega, satisfiesPoly_standardPoly_two_mul R n⟩, ?_⟩
  rintro d ⟨hd₁, hsat⟩
  exact (satisfiesPoly_standardPoly_iff_two_mul_le R hd₁).mp hsat

end Sharpness

end Matrix

/-! ### 4. Concrete Example -/

section Examples

-- Concrete `[Nontrivial]` witness in size `3 × 3` over `ℤ`: `Matrix (Fin 3) (Fin 3) ℤ` satisfies
-- the degree-`6` standard identity `S_6 = 0` and fails the degree-`5` standard identity `S_5 = 0`.
example :
    Algebra.SatisfiesPoly ℤ (Matrix (Fin 3) (Fin 3) ℤ) (FreeAlgebra.standardPoly ℤ 6) ∧
      ¬ Algebra.SatisfiesPoly ℤ (Matrix (Fin 3) (Fin 3) ℤ) (FreeAlgebra.standardPoly ℤ 5) :=
  ⟨Matrix.satisfiesPoly_standardPoly_two_mul ℤ 3,
   fun h ↦ by
     have hle :=
       (Matrix.satisfiesPoly_standardPoly_iff_two_mul_le ℤ (n := 3) (d := 5) (by decide)).mp h
     omega⟩

end Examples

end PaperLib
