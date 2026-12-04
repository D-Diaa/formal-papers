module

public import PaperLib.Algebra.Field.Centralizer
public import PaperLib.FieldTheory.IsRealClosed.ArtinSchreier
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Algebra.Quaternion.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular

import PaperLib.Algebra.DivisionRing.FrobeniusReal
import PaperLib.Algebra.PolynomialIdentity.AmitsurLevitzki
import PaperLib.Algebra.PolynomialIdentity.Kaplansky
import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.CentralSimple.Degree
import TauCeti.Algebra.CentralSimple.MaximalSubfield.Separable

/-!
# The Gerstenhaber–Yang Theorem, Niven–Jacobson Squares, and Matrix Square Factorizations

This module proves three structural theorems on division rings and linear groups over real closed
and algebraically closed fields:

1. **The Gerstenhaber–Yang theorem (1960)** (`DivisionRing.gerstenhaber_yang`,
   `DivisionRing.gerstenhaber_yang_center`, `DivisionRing.gerstenhaber_yang_algebra`):
   every division ring $D$ finite-dimensional over a (not necessarily central) real closed subfield
   $R$ is finite-dimensional over its center $Z = Z(D)$ (via Amitsur–Levitzki and Kaplansky's
   PI-theorem) and is isomorphic as a ring to $R$, to $\overline{R}$, or to the Hamilton
   quaternions $\mathbb{H}[Z]$ over a real closed field $Z$ with $\overline{Z} \cong
   \overline{R}$. When $R$ is central in $D$, this generalizes Frobenius's theorem to arbitrary
   real closed base fields: $D$ is $R$-algebra isomorphic to $R$, $\overline{R}$, or
   $\mathbb{H}[R]$.
2. **The Niven–Jacobson square theorem** (`Quaternion.exists_sq_eq_of_isRealClosed`):
   over any real closed field $R$, $\mathbb{H}[R]$ is a division ring in which every element is a
   square ($q = x^2$).
3. **Square and square-product factorizations in $\mathrm{GL}_n$ and $\mathrm{SL}_n$**
   (`Matrix.exists_sq_eq_of_isUpperTriangular`,
   `Matrix.GeneralLinearGroup.exists_sq_eq_of_isAlgClosed`,
   `Matrix.SpecialLinearGroup.exists_sq_mul_sq_of_isAlgClosed`,
   `Matrix.SpecialLinearGroup.exists_sq_mul_sq_of_isRealClosed`):
   triangular matrices with invertible square-root sums (in particular, unitriangular matrices
   where $2$ is a unit) have triangular square roots; over an algebraically closed field $F$ with
   $2 \ne 0$, every matrix in $\mathrm{GL}_n(F)$ is a single square via Jordan normal form; and
   over any real closed field $R$, Sourour-type unitriangular factorization implies that every
   matrix in $\mathrm{SL}_n(R)$ (and every commutator in $\mathrm{GL}_n(R)$) is a product of two
   squares in $\mathrm{GL}_n(R)$.

## Main declarations

* `DivisionRing.centerAlgebra`, `DivisionRing.exists_algEquiv_real_or_quaternion_of_isRealClosed`,
  `DivisionRing.gerstenhaber_yang_center`, `DivisionRing.gerstenhaber_yang`,
  `DivisionRing.gerstenhaber_yang_algebra`: Frobenius classification over real closed fields and
  the Gerstenhaber–Yang theorem for non-central real closed subfields.
* `Quaternion.exists_sq_eq_of_isRealClosed`: universal square extraction on $\mathbb{H}[R]$
  for any real closed field $R$.
* `Matrix.exists_sq_eq_of_isUpperTriangular`, `Matrix.exists_sq_eq_of_isLowerTriangular`,
  `Matrix.exists_sq_eq_of_unitriangular`,
  `Matrix.GeneralLinearGroup.exists_sq_eq_of_isAlgClosed`,
  `Matrix.SpecialLinearGroup.exists_sq_mul_sq_of_isAlgClosed`,
  `Matrix.GeneralLinearGroup.exists_sq_mul_sq_of_mem_commutator_of_isAlgClosed`,
  `Matrix.SpecialLinearGroup.exists_sq_mul_sq_of_isRealClosed`,
  `Matrix.GeneralLinearGroup.exists_sq_mul_sq_of_mem_commutator_of_isRealClosed`: triangular
  square extraction, single-square extraction in $\mathrm{GL}_n$ over algebraically closed fields,
  and $\mathrm{SL}_n \subseteq (\mathrm{GL}_n)^2 \cdot (\mathrm{GL}_n)^2$.
* `DivisionRing.hamilton_quaternion_real_witness`,
  `Matrix.SpecialLinearGroup.neg_diag_fin_two_real_witness`: concrete non-vacuity and sharpness
  witnesses.
-/

public section

open scoped MatrixGroups Quaternion

universe u v

/-! ### 1. Gerstenhaber–Yang Theorem and Frobenius Classification over Real Closed Fields -/

namespace DivisionRing

/-- Canonical `Algebra` structure of a division ring `D` over its center `Subfield.center D`. -/
@[expose, instance_reducible]
def centerAlgebra (D : Type*) [DivisionRing D] : Algebra (Subfield.center D) D where
  algebraMap := (Subfield.center D).subtype
  commutes' z x := (Subfield.mem_center_iff.mp z.2 x).symm
  smul_def' _ _ := rfl

section RealClosedFrobenius

private lemma isAlgClosed_of_ringEquiv {k k' : Type*} [Field k] [Field k']
    (e : k ≃+* k') [IsAlgClosed k] : IsAlgClosed k' := by
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  have hpe : Polynomial.degree (p.map e.symm.toRingHom) ≠ 0 := by
    rw [Polynomial.degree_map]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hp)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (k := k) (p.map e.symm.toRingHom) hpe
  refine ⟨e x, ?_⟩
  rw [Polynomial.IsRoot] at hx
  have hev : e.symm (Polynomial.eval (e x) p) =
      Polynomial.eval x (Polynomial.map e.symm.toRingHom p) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective e.symm.injective, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Polynomial.coeff_map]
  exact e.symm.injective (hev.trans (hx.trans (map_zero _).symm))

private lemma finrank_eq_one_or_nonempty_algEquiv_algebraicClosure {R K : Type*} [Field R]
    [IsRealClosed R] [Field K] [Algebra R K] [FiniteDimensional R K] :
    Module.finrank R K = 1 ∨ Nonempty (K ≃ₐ[R] AlgebraicClosure R) := by
  have : Algebra.IsAlgebraic R K := Algebra.IsAlgebraic.of_finite R K
  let ψ : K →ₐ[R] AlgebraicClosure R := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure R) := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower R K (AlgebraicClosure R) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ (ψ.commutes r).symm)
  have _ : FiniteDimensional R (AlgebraicClosure R) :=
    IsRealClosed.finiteDimensional_of_isAlgClosed (R := R) (C := AlgebraicClosure R)
  have hmul := Module.finrank_mul_finrank R K (AlgebraicClosure R)
  rw [IsRealClosed.finrank_of_isAlgClosed (R := R) (C := AlgebraicClosure R)] at hmul
  rcases (Nat.dvd_prime Nat.prime_two).mp ⟨_, hmul.symm⟩ with h1 | h2
  · exact Or.inl h1
  · have hKA1 : Module.finrank K (AlgebraicClosure R) = 1 := by rw [h2] at hmul; omega
    exact Or.inr ⟨AlgEquiv.ofBijective ψ
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hKA1)⟩

private lemma finrank_eq_one_or_two_of_isRealClosed {R K : Type*} [Field R] [IsRealClosed R]
    [Field K] [Algebra R K] [FiniteDimensional R K] :
    Module.finrank R K = 1 ∨ Module.finrank R K = 2 := by
  rcases finrank_eq_one_or_nonempty_algEquiv_algebraicClosure (R := R) (K := K) with h1 | ⟨⟨e⟩⟩
  · exact Or.inl h1
  · exact Or.inr (e.toLinearEquiv.finrank_eq.trans
      (IsRealClosed.finrank_of_isAlgClosed (R := R) (C := AlgebraicClosure R)))

private lemma exists_mul_self_eq_algebraMap_add_smul_of_isRealClosed {R D : Type*} [Field R]
    [IsRealClosed R] [Ring D] [IsDomain D] [Algebra R D] (hfin : FiniteDimensional R D) (y : D) :
    ∃ a b : R, y * y = algebraMap R D a + b • y := by
  set S := Algebra.adjoin R ({y} : Set D)
  have hy : y ∈ S := Algebra.self_mem_adjoin_singleton R y
  let _ : Field S := (IsField.of_isDomain_of_finite R S).toField
  let yS : S := ⟨y, hy⟩
  have hint : IsIntegral R yS := Algebra.IsIntegral.isIntegral yS
  have hdeg_le : (minpoly R yS).natDegree ≤ 2 := by
    have hfinS : Module.finrank R S = 1 ∨ Module.finrank R S = 2 :=
      finrank_eq_one_or_two_of_isRealClosed
    let E := IntermediateField.adjoin R ({yS} : Set S)
    have heq : Module.finrank R E = (minpoly R yS).natDegree :=
      IntermediateField.adjoin.finrank hint
    have hleE : Module.finrank R E ≤ Module.finrank R S :=
      Submodule.finrank_le E.toSubalgebra.toSubmodule
    omega
  have hmon : (minpoly R yS).Monic := minpoly.monic hint
  have hpos : 0 < (minpoly R yS).natDegree := minpoly.natDegree_pos hint
  have hae : Polynomial.aeval yS (minpoly R yS) = 0 := minpoly.aeval R yS
  rcases Nat.lt_or_eq_of_le hdeg_le with hlt | heq
  · have hdeg1 : (minpoly R yS).natDegree = 1 := by omega
    have hp : minpoly R yS = Polynomial.X + Polynomial.C ((minpoly R yS).coeff 0) := by
      ext n
      rcases lt_trichotomy n 1 with hn | rfl | hn
      · interval_cases n; simp
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero,
          ← hdeg1, hmon.coeff_natDegree]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (minpoly R yS).natDegree < n),
          Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one hn.ne',
          Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
    rw [hp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hae
    have hy' : y = algebraMap R D (-((minpoly R yS).coeff 0)) := by
      simpa [yS, map_neg] using congrArg Subtype.val hae
    exact ⟨-((minpoly R yS).coeff 0) * -((minpoly R yS).coeff 0), 0,
      by rw [hy', zero_smul, add_zero, map_mul]⟩
  · have h2 : minpoly R yS =
        Polynomial.X ^ 2 + Polynomial.C ((minpoly R yS).coeff 1) * Polynomial.X +
          Polynomial.C ((minpoly R yS).coeff 0) := by
      ext n
      rcases lt_trichotomy n 2 with hn | rfl | hn
      · interval_cases n <;> simp [Polynomial.coeff_X_pow]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte,
          Polynomial.coeff_C_mul_X, OfNat.ofNat_ne_one, add_zero, Polynomial.coeff_C_succ]
        rw [← heq, hmon.coeff_natDegree]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (minpoly R yS).natDegree < n),
          Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          ite_eq_right hn.ne', zero_add, Polynomial.coeff_C_mul_X, ite_eq_right (by omega),
          zero_add, Polynomial.coeff_C_of_ne_zero (by omega)]
    rw [h2, map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C] at hae
    have hy2 : y * y + (minpoly R yS).coeff 1 • y +
        algebraMap R D ((minpoly R yS).coeff 0) = 0 := by
      simpa [yS, sq, Algebra.smul_def] using congrArg Subtype.val hae
    refine ⟨-((minpoly R yS).coeff 0), -((minpoly R yS).coeff 1), ?_⟩
    have hcalc : y * y = -(algebraMap R D ((minpoly R yS).coeff 0)) -
        ((minpoly R yS).coeff 1) • y := eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left hy2)
    rw [hcalc, map_neg, neg_smul, sub_eq_add_neg]

private lemma exists_smul_mul_self_eq_neg_one_of_isRealClosed {R D : Type*} [Field R]
    [IsRealClosed R] [Ring D] [IsDomain D] [Algebra R D] {u : D} {r : R}
    (hu : u * u = algebraMap R D r) (hbot : u ∉ (⊥ : Subalgebra R D)) :
    ∃ c : R, (c • u) * (c • u) = -1 := by
  have hnot : ¬ IsSquare r := by
    rintro ⟨s, rfl⟩
    have hcomm : Commute u (algebraMap R D s) := (Algebra.commutes _ _).symm
    have hsq : u * u = algebraMap R D s * algebraMap R D s := by rw [hu, map_mul]
    rcases hcomm.mul_self_eq_mul_self_iff.mp hsq with h0 | h0
    · exact hbot (h0 ▸ Subalgebra.algebraMap_mem _ _)
    · exact hbot (h0 ▸ neg_mem (Subalgebra.algebraMap_mem _ _))
  obtain ⟨s, hs⟩ := IsRealClosed.isSquare_neg_of_not_isSquare hnot
  have hs0 : s ≠ 0 := fun h0 ↦ hnot ((neg_eq_zero.mp (by rw [h0, mul_zero] at hs; exact hs)) ▸
    IsSquare.zero)
  have hscal : s⁻¹ * s⁻¹ * r = -1 := by rw [neg_eq_iff_eq_neg.mp hs]; field_simp [hs0]
  exact ⟨s⁻¹, by rw [smul_mul_smul_comm, hu, Algebra.smul_def, ← map_mul, hscal, map_neg, map_one]⟩

private lemma exists_mul_self_eq_neg_one_of_isRealClosed {R D : Type*} [Field R] [IsRealClosed R]
    [Ring D] [IsDomain D] [Algebra R D] (hfin : FiniteDimensional R D)
    (h : Module.finrank R D ≠ 1) :
    ∃ i : D, i * i = -1 := by
  obtain ⟨y, hy⟩ : ∃ y : D, y ∉ (⊥ : Subalgebra R D) := by
    by_contra hc
    exact h (Subalgebra.bot_eq_top_iff_finrank_eq_one.mp
      (top_le_iff.mp fun x _ ↦ by by_contra hx; exact hc ⟨x, hx⟩))
  obtain ⟨a, b, hab⟩ := exists_mul_self_eq_algebraMap_add_smul_of_isRealClosed hfin y
  let u : D := y - algebraMap R D (b / 2)
  let r : R := a + b / 2 * (b / 2)
  have hcy : algebraMap R D (b / 2) * y = (b / 2) • y := (Algebra.smul_def _ _).symm
  have hyc : y * algebraMap R D (b / 2) = (b / 2) • y := by rw [← Algebra.commutes, hcy]
  have hu : u * u = algebraMap R D r := by
    calc u * u
        = y * y - y * algebraMap R D (b / 2) - algebraMap R D (b / 2) * y
            + algebraMap R D (b / 2) * algebraMap R D (b / 2) := by dsimp [u]; noncomm_ring
      _ = algebraMap R D a + b • y - (b / 2) • y - (b / 2) • y
            + algebraMap R D (b / 2 * (b / 2)) := by rw [hab, hyc, hcy, map_mul]
      _ = algebraMap R D r := by dsimp [r]; rw [map_add]; module
  have hune : u ∉ (⊥ : Subalgebra R D) := fun hmem ↦ by
    have hyu : y = u + algebraMap R D (b / 2) := by dsimp [u]; abel
    exact hy (hyu ▸ add_mem hmem (Subalgebra.algebraMap_mem _ _))
  obtain ⟨c, hc⟩ := exists_smul_mul_self_eq_neg_one_of_isRealClosed hu hune
  exact ⟨c • u, hc⟩

private lemma exists_mul_self_eq_neg_one_and_mul_eq_neg_mul_of_isRealClosed {R D : Type*} [Field R]
    [IsRealClosed R] [Ring D] [IsDomain D] [Algebra R D] (hfin : FiniteDimensional R D)
    {i x : D} (hi : i * i = -1) (hx : x * i ≠ i * x) :
    ∃ j : D, j * j = -1 ∧ i * j = -(j * i) := by
  have : CharZero D := Algebra.charZero_of_charZero R D
  let j : D := x + i * x * i
  have hij : i * j = i * x - x * i := by
    have hstep : i * (i * x * i) = -(x * i) := by
      rw [← mul_assoc, ← mul_assoc, hi, neg_one_mul, neg_mul]
    dsimp [j]; rw [mul_add, hstep, ← sub_eq_add_neg]
  have hji : j * i = x * i - i * x := by
    have hstep : i * x * i * i = -(i * x) := by rw [mul_assoc, hi, mul_neg_one]
    dsimp [j]; rw [add_mul, hstep, ← sub_eq_add_neg]
  have hanti : i * j = -(j * i) := by rw [hij, hji]; abel
  have hjii : j * i = -(i * j) := by rw [hij, hji]; abel
  have hijne : i * j ≠ 0 := by rw [hij]; exact sub_ne_zero.mpr (Ne.symm hx)
  have hcomm : i * (j * j) = j * j * i :=
    calc i * (j * j) = i * j * j := (mul_assoc _ _ _).symm
      _ = -(j * i) * j := by rw [hanti]
      _ = -(j * -(j * i)) := by rw [neg_mul, mul_assoc, hanti]
      _ = j * j * i := by rw [mul_neg, neg_neg, ← mul_assoc]
  obtain ⟨a, b, hab⟩ := exists_mul_self_eq_algebraMap_add_smul_of_isRealClosed hfin j
  have hb : b = 0 := by
    have h1 : i * (j * j) = algebraMap R D a * i + b • (i * j) := by
      rw [hab, mul_add, mul_smul_comm, ← Algebra.commutes]
    have h2 : j * j * i = algebraMap R D a * i - b • (i * j) := by
      rw [hab, add_mul, smul_mul_assoc, hjii, smul_neg, ← sub_eq_add_neg]
    rw [h1, h2, sub_eq_add_neg] at hcomm
    exact (smul_eq_zero.mp (CharZero.eq_neg_self_iff.mp
      (add_left_cancel hcomm))).resolve_right hijne
  rw [hb, zero_smul, add_zero] at hab
  have hjnotbot : j ∉ (⊥ : Subalgebra R D) := fun hmem ↦ by
    obtain ⟨t, ht⟩ := Algebra.mem_bot.mp hmem
    have hcomm' : i * j = j * i := by rw [← ht]; exact (Algebra.commutes t i).symm
    exact hijne (CharZero.eq_neg_self_iff.mp (hanti.trans (by rw [hcomm'])))
  obtain ⟨c, hc⟩ := exists_smul_mul_self_eq_neg_one_of_isRealClosed hab hjnotbot
  exact ⟨c • j, hc, by rw [mul_smul_comm, smul_mul_assoc, hanti, smul_neg]⟩

/-- **Frobenius's theorem over any real closed field**: every finite-dimensional central division
algebra `D` over a real closed field `R` is `R`-algebra isomorphic either to `R` or to `ℍ[R]`. -/
theorem exists_algEquiv_real_or_quaternion_of_isRealClosed (R D : Type*) [Field R] [IsRealClosed R]
    [DivisionRing D] [Algebra R D] [Algebra.IsCentral R D] [FiniteDimensional R D] :
    Nonempty (D ≃ₐ[R] R) ∨ Nonempty (D ≃ₐ[R] ℍ[R]) := by
  obtain ⟨L, hL, _, hdeg⟩ :=
    TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg R D
  let _ : Field L := hL.toField
  have hdeg_le : TauCeti.Algebra.deg R D ≤ 2 := by
    rw [← hdeg]
    rcases finrank_eq_one_or_two_of_isRealClosed (R := R) (K := L) with h1 | h2 <;> omega
  have hdeg_pos : 0 < TauCeti.Algebra.deg R D := TauCeti.Algebra.deg_pos R D
  have hsq : TauCeti.Algebra.deg R D ^ 2 = Module.finrank R D := TauCeti.Algebra.deg_sq R D
  rcases (by omega : TauCeti.Algebra.deg R D = 1 ∨ TauCeti.Algebra.deg R D = 2) with hd | hd
  · left
    rw [hd] at hsq
    have hbot : (⊥ : Subalgebra R D) = ⊤ := Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr (by omega)
    exact ⟨Subalgebra.topEquiv.symm.trans
      ((Subalgebra.equivOfEq _ _ hbot.symm).trans (Algebra.botEquiv R D))⟩
  · right
    rw [hd] at hsq
    have h4 : Module.finrank R D = 4 := by omega
    obtain ⟨i, hi⟩ :=
      exists_mul_self_eq_neg_one_of_isRealClosed (R := R) (D := D) inferInstance (by omega)
    have hinotbot : i ∉ (⊥ : Subalgebra R D) := fun hmem ↦ by
      obtain ⟨t, ht⟩ := Algebra.mem_bot.mp hmem
      have ht2 : algebraMap R D (t * t) = algebraMap R D (-1) := by
        rw [map_mul, ht, hi, map_neg, map_one]
      exact IsRealClosed.not_isSquare_neg_one ⟨t, (algebraMap R D).injective ht2.symm⟩
    obtain ⟨x, hx⟩ : ∃ x : D, x * i ≠ i * x := by
      by_contra hc
      have hmem : i ∈ Subalgebra.center R D :=
        Subalgebra.mem_center_iff.mpr fun c ↦ by by_contra hcc; exact hc ⟨c, hcc⟩
      exact hinotbot ((Algebra.IsCentral.center_eq_bot (K := R) (D := D)) ▸ hmem)
    obtain ⟨j, hj, hanti⟩ :=
      exists_mul_self_eq_neg_one_and_mul_eq_neg_mul_of_isRealClosed (R := R) (D := D)
        inferInstance hi hx
    have hanti' : j * i = -(i * j) := by rw [hanti]; abel
    let q : QuaternionAlgebra.Basis D (-1 : R) 0 (-1) :=
      { i := i, j := j, k := i * j
        i_mul_i := by rw [hi]; simp
        j_mul_j := by rw [hj]; simp
        i_mul_j := rfl
        j_mul_i := by rw [hanti']; simp }
    have f : ℍ[R] →ₐ[R] D := q.liftHom
    let _ := IsRealClosed.linearOrder R
    have _ := IsRealClosed.isStrictOrderedRing R
    have hinj : Function.Injective f := f.toRingHom.injective
    have hfr : Module.finrank R ℍ[R] = Module.finrank R D := by rw [Quaternion.finrank_eq_four, h4]
    have hsurj : Function.Surjective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hfr).mp hinj
    exact ⟨(AlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

end RealClosedFrobenius

section GerstenhaberYang

@[instance_reducible]
private def fieldCenter (D : Type*) [DivisionRing D] : Field (Subfield.center D) :=
  { __ := (Subfield.center D).toDivisionRing
    mul_comm := fun a b ↦ Subtype.ext (Subfield.mem_center_iff.mp a.2 b.1).symm }

private lemma isCentral_center (D : Type*) [DivisionRing D] :
    @Algebra.IsCentral (Subfield.center D) _ D _ (centerAlgebra D) := by
  let _ := centerAlgebra D
  exact ⟨fun x hx ↦ Algebra.mem_bot.mpr
    ⟨⟨x, Subfield.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hx)⟩, rfl⟩⟩

private lemma moduleFinite_compHom_algebraMap (F D : Type*) [Field F] [DivisionRing D]
    [Algebra F D] [h : FiniteDimensional F D] :
    @Module.Finite F D _ _ (Module.compHom D (algebraMap F D)) := by
  convert h; ext; exact (Algebra.smul_def _ _).symm

private lemma finiteDimensional_of_injective_ringHom {F L D : Type*} [Field F] [Field L]
    [Algebra F L] [DivisionRing D] (ι : F →+* D)
    (hfin : @Module.Finite F D _ _ (Module.compHom D ι))
    (j : L →+* D) (hj : Function.Injective j) (halg : ∀ r, j (algebraMap F L r) = ι r) :
    FiniteDimensional F L := by
  let _ : Module F D := Module.compHom D ι
  let jlin : L →ₗ[F] D :=
    { toFun := j, map_add' := j.map_add
      map_smul' := fun r x ↦ by
        change j (r • x) = ι r * j x; rw [Algebra.smul_def, map_mul, halg] }
  exact Module.Finite.equiv (LinearEquiv.ofInjective jlin hj).symm

private lemma finiteDimensional_center_of_moduleFinite {R D : Type*} [Field R] [DivisionRing D]
    (ι : R →+* D) (hfin : @Module.Finite R D _ _ (Module.compHom D ι)) :
    @FiniteDimensional (Subfield.center D) D _ _ (centerAlgebra D).toModule := by
  classical
  let _ : Module R D := Module.compHom D ι
  let m : ℕ := Module.finrank R D
  let b : Module.Basis (Fin m) R D := Module.finBasis R D
  let ρ : Dᵐᵒᵖ →+* Module.End R D :=
    { toFun := fun x ↦
        { toFun := fun y ↦ y * MulOpposite.unop x
          map_add' := fun _ _ ↦ add_mul _ _ _
          map_smul' := fun r y ↦ by
            change (ι r * y) * MulOpposite.unop x = ι r * (y * MulOpposite.unop x); rw [mul_assoc] }
      map_one' := by ext y; simp
      map_mul' := fun x₁ x₂ ↦ by ext y; simp [mul_assoc]
      map_zero' := by ext y; simp
      map_add' := fun x₁ x₂ ↦ by ext y; simp [mul_add] }
  have hρ_inj : Function.Injective ρ := fun x₁ x₂ h ↦ MulOpposite.unop_injective <| by
    simpa [ρ] using congrArg (fun f : Module.End R D ↦ f 1) h
  let φ : Dᵐᵒᵖ →+* Matrix (Fin m) (Fin m) R := (LinearMap.toMatrixAlgEquiv b).toRingHom.comp ρ
  have hφ_inj : Function.Injective φ := (LinearMap.toMatrixAlgEquiv b).injective.comp hρ_inj
  let Z := Subfield.center D
  let _ : Algebra Z D := centerAlgebra D
  have _ : Algebra.IsCentral Z D := isCentral_center D
  let f : FreeAlgebra Z (Fin (2 * m)) := FreeAlgebra.standardPoly Z (2 * m)
  have hf_ne : f ≠ 0 := (PaperLib.FreeAlgebra.hasUnitWordCoeff_standardPoly Z (2 * m)).ne_zero
  have hsat : Algebra.SatisfiesPoly Z D f := fun v ↦ by
    rw [FreeAlgebra.lift_standardPoly]
    have hOp0 : Algebra.standardIdentity (2 * m) (MulOpposite.op ∘ v) = 0 := hφ_inj <| by
      rw [map_zero, RingHom.map_standardIdentity]
      exact PaperLib.Matrix.standardIdentity_two_mul R m _
    have hUnop := Algebra.unop_standardIdentity_op (2 * m) v
    rw [hOp0, MulOpposite.unop_zero] at hUnop
    let k : ℕ := (2 * m) * (2 * m - 1) / 2
    have hmul := congrArg (((-1 : ℤ) ^ k) • ·) hUnop.symm
    have hsq : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    simpa [smul_smul, hsq] using hmul
  exact (DivisionRing.finiteDimensional_center_of_satisfiesPoly (K := Z) (D := D)
    hf_ne le_rfl hsat).1

private lemma commutes_closure_range_union_center {R D : Type*} [Field R] [DivisionRing D]
    (ι : R →+* D) :
    let K := Subfield.closure (Set.range ι ∪ (Subfield.center D : Set D))
    ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
  intro K
  let S : Set D := Set.range ι ∪ (Subfield.center D : Set D)
  have hS_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro x (⟨r₁, rfl⟩ | hxZ) y (⟨r₂, rfl⟩ | hyZ)
    · rw [← map_mul, mul_comm, map_mul]
    · exact Subfield.mem_center_iff.mp hyZ (ι r₁)
    · exact (Subfield.mem_center_iff.mp hxZ (ι r₂)).symm
    · exact (Subfield.mem_center_iff.mp hxZ y).symm
  have hK_le_centS : K ≤ Subfield.centralizer S := Subfield.closure_le.mpr fun x hx ↦
    Subfield.mem_centralizer_iff.mpr fun y hy ↦ (hS_comm x hx y hy).symm
  have hK_le_centK : K ≤ Subfield.centralizer (K : Set D) := Subfield.closure_le.mpr fun x hx ↦
    Subfield.mem_centralizer_iff.mpr fun y hy ↦
      (Subfield.mem_centralizer_iff.mp (hK_le_centS hy) x hx).symm
  exact fun a ha b hb ↦ (Subfield.mem_centralizer_iff.mp (hK_le_centK ha) b hb).symm

/-- **Gerstenhaber–Yang theorem (center-algebra form)**: if a division ring `D` is
finite-dimensional over a (not necessarily central) real closed subfield `R`, then either `D ≃+* R`
(commutative), or `D ≃+* AlgebraicClosure R` (commutative), or `Z := Subfield.center D` is real
closed, `D ≃ₐ[Z] ℍ[Z]`, and `AlgebraicClosure Z ≃+* AlgebraicClosure R`. -/
theorem gerstenhaber_yang_center {R : Type u} {D : Type v} [Field R] [IsRealClosed R]
    [DivisionRing D] (ι : R →+* D)
    (hfin : @Module.Finite R D _ _ (Module.compHom D ι)) :
    Nonempty (D ≃+* R) ∨
      Nonempty (D ≃+* AlgebraicClosure R) ∨
      (IsRealClosed (Subfield.center D) ∧
        Nonempty (@AlgEquiv (Subfield.center D) D ℍ[Subfield.center D]
          _ _ _ (centerAlgebra D) _) ∧
        Nonempty (AlgebraicClosure (Subfield.center D) ≃+* AlgebraicClosure R)) := by
  let Z := Subfield.center D
  let _ : Algebra Z D := centerAlgebra D
  have _ : FiniteDimensional Z D := finiteDimensional_center_of_moduleFinite ι hfin
  have _ : Algebra.IsCentral Z D := isCentral_center D
  let K : Subfield D := Subfield.closure (Set.range ι ∪ (Z : Set D))
  have hK_comm := commutes_closure_range_union_center ι
  let _ : Field K :=
    { __ := K.toDivisionRing, mul_comm := fun a b ↦ Subtype.ext (hK_comm a a.2 b b.2) }
  have hRK_mem : ∀ r : R, ι r ∈ K := fun r ↦ Subfield.subset_closure (Or.inl ⟨r, rfl⟩)
  have hZK_mem : ∀ z : Z, (algebraMap Z D) z ∈ K :=
    fun z ↦ Subfield.subset_closure (Or.inr z.2)
  let _ : Algebra R K := (ι.codRestrict K hRK_mem).toAlgebra
  have _ : FiniteDimensional R K :=
    finiteDimensional_of_injective_ringHom ι hfin K.subtype Subtype.val_injective (fun _ ↦ rfl)
  let _ : Algebra Z K := ((algebraMap Z D).codRestrict K hZK_mem).toAlgebra
  have _ : FiniteDimensional Z K :=
    finiteDimensional_of_injective_ringHom (algebraMap Z D) (moduleFinite_compHom_algebraMap Z D)
      K.subtype Subtype.val_injective (fun _ ↦ rfl)
  rcases finrank_eq_one_or_nonempty_algEquiv_algebraicClosure (R := R) (K := K) with h1 | ⟨⟨eKC⟩⟩
  · let eKR : K ≃+* R :=
      (RingEquiv.ofBijective _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1)).symm
    have _ : IsRealClosed K := eKR.symm.isRealClosed
    have hZK1 : Module.finrank Z K = 1 :=
      IsRealClosed.finrank_eq_one_of_finiteDimensional (E := Z) (F := K)
    let eZK : Z ≃+* K :=
      RingEquiv.ofBijective _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hZK1)
    have hZ_rc : IsRealClosed Z := eZK.symm.isRealClosed
    rcases exists_algEquiv_real_or_quaternion_of_isRealClosed Z D with ⟨⟨eDZ⟩⟩ | ⟨⟨eDH⟩⟩
    · exact Or.inl ⟨eDZ.toRingEquiv.trans (eZK.trans eKR)⟩
    · refine Or.inr (Or.inr ⟨hZ_rc, ⟨eDH⟩, ?_⟩)
      let eZR : Z ≃+* R := eZK.trans eKR
      let _ : Algebra Z (AlgebraicClosure R) :=
        ((algebraMap R (AlgebraicClosure R)).comp eZR.toRingHom).toAlgebra
      have _ : Algebra.IsAlgebraic Z (AlgebraicClosure R) := ⟨fun x ↦ by
        obtain ⟨p, hp0, hpx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).isIntegral
        refine ⟨p.map eZR.symm.toRingHom, (hp0.map _).ne_zero, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : ((algebraMap Z (AlgebraicClosure R)).comp eZR.symm.toRingHom) =
            algebraMap R (AlgebraicClosure R) := by
          ext r; change algebraMap R (AlgebraicClosure R) (eZR (eZR.symm r)) = _; simp
        rwa [hcomp]⟩
      have _ : IsAlgClosure Z (AlgebraicClosure R) :=
        { isAlgClosed := AlgebraicClosure.isAlgClosed R, isAlgebraic := inferInstance }
      exact ⟨(IsAlgClosure.equiv Z (AlgebraicClosure Z) (AlgebraicClosure R)).toRingEquiv⟩
  · have hK_ac : IsAlgClosed K := isAlgClosed_of_ringEquiv eKC.symm.toRingEquiv
    have hZ_cases : IsAlgClosed Z ∨ IsRealClosed Z := by
      rcases IsAlgClosed.finrank_eq_one_or_two (R := Z) (C := K) with h1 | h2
      · exact Or.inl (isAlgClosed_of_ringEquiv
          (RingEquiv.ofBijective _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1)).symm)
      · exact Or.inr (IsAlgClosed.isRealClosed_of_finrank_ne_one (R := Z) (C := K) (by omega))
    rcases hZ_cases with hZ_ac | hZ_rc
    · obtain ⟨eDZ⟩ := DivisionRing.exists_algEquiv_of_isAlgClosed Z D
      have hZK1 : Module.finrank Z K = 1 := by
        by_contra hne
        exact (IsAlgClosed.isRealClosed_of_finrank_ne_one (R := Z) (C := K) hne).not_isAlgClosed
          hZ_ac
      let eZK : Z ≃+* K :=
        RingEquiv.ofBijective _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hZK1)
      exact Or.inr (Or.inl ⟨eDZ.toRingEquiv.trans (eZK.trans eKC.toRingEquiv)⟩)
    · rcases exists_algEquiv_real_or_quaternion_of_isRealClosed Z D with ⟨⟨eDZ⟩⟩ | ⟨⟨eDH⟩⟩
      · exfalso
        have hK_le_Z : ∀ x : K, (x : D) ∈ Z := fun x ↦ by
          have hx : (x : D) = algebraMap Z D (eDZ (x : D)) :=
            eDZ.injective (by rw [AlgEquiv.commutes]; simp)
          exact hx ▸ (eDZ (x : D)).2
        have hbijZK : Function.Bijective (algebraMap Z K) :=
          ⟨(algebraMap Z K).injective, fun x ↦ ⟨⟨x.1, hK_le_Z x⟩, Subtype.ext rfl⟩⟩
        exact hZ_rc.not_isAlgClosed (isAlgClosed_of_ringEquiv (RingEquiv.ofBijective _ hbijZK).symm)
      · have _ : IsAlgClosure Z K :=
          { isAlgClosed := hK_ac, isAlgebraic := Algebra.IsAlgebraic.of_finite Z K }
        let eZK_ac : AlgebraicClosure Z ≃ₐ[Z] K := IsAlgClosure.equiv Z (AlgebraicClosure Z) K
        exact Or.inr (Or.inr ⟨hZ_rc, ⟨eDH⟩, ⟨eZK_ac.toRingEquiv.trans eKC.toRingEquiv⟩⟩)

/-- **Gerstenhaber–Yang theorem (ring form)**: every division ring `D` finite-dimensional over a
(not necessarily central) real closed subfield `R` is isomorphic as a ring to `R`, to
`AlgebraicClosure R`, or to `ℍ[Z]` for some real closed field `Z` with
`AlgebraicClosure Z ≃+* AlgebraicClosure R`. -/
theorem gerstenhaber_yang {R : Type u} {D : Type v} [Field R] [IsRealClosed R]
    [DivisionRing D] (ι : R →+* D)
    (hfin : @Module.Finite R D _ _ (Module.compHom D ι)) :
    Nonempty (D ≃+* R) ∨
      Nonempty (D ≃+* AlgebraicClosure R) ∨
      ∃ (Z : Type v) (_ : Field Z) (_ : IsRealClosed Z),
        Nonempty (D ≃+* ℍ[Z]) ∧
        Nonempty (AlgebraicClosure Z ≃+* AlgebraicClosure R) := by
  let _ : Algebra (Subfield.center D) D := centerAlgebra D
  rcases gerstenhaber_yang_center ι hfin with hR | hAC | ⟨hZ, ⟨eDH⟩, hZac⟩
  · exact Or.inl hR
  · exact Or.inr (Or.inl hAC)
  · exact Or.inr (Or.inr ⟨Subfield.center D, fieldCenter D, hZ, ⟨eDH.toRingEquiv⟩, hZac⟩)

/-- **Gerstenhaber–Yang theorem (central `R`-algebra form)**: every division ring `D`
finite-dimensional over a central real closed subfield `R` is `R`-algebra isomorphic to `R`, to
`AlgebraicClosure R`, or to `ℍ[R]`. -/
theorem gerstenhaber_yang_algebra (R D : Type*) [Field R] [IsRealClosed R]
    [DivisionRing D] [Algebra R D] (hfin : FiniteDimensional R D) :
    Nonempty (D ≃ₐ[R] R) ∨
      Nonempty (D ≃ₐ[R] AlgebraicClosure R) ∨
      Nonempty (D ≃ₐ[R] ℍ[R]) := by
  let Z := Subfield.center D
  let _ : Field Z := fieldCenter D
  let _ : Algebra Z D := centerAlgebra D
  have _ : FiniteDimensional Z D :=
    finiteDimensional_center_of_moduleFinite (algebraMap R D) (moduleFinite_compHom_algebraMap R D)
  have hRZ_mem : ∀ r : R, algebraMap R D r ∈ Z :=
    fun r ↦ Subfield.mem_center_iff.mpr fun y ↦ (Algebra.commutes r y).symm
  let _ : Algebra R Z := ((algebraMap R D).codRestrict Z hRZ_mem).toAlgebra
  have _ : IsScalarTower R Z D := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional R Z :=
    finiteDimensional_of_injective_ringHom (algebraMap R D) (moduleFinite_compHom_algebraMap R D)
      Z.subtype Subtype.val_injective (fun _ ↦ rfl)
  have _ : Algebra.IsCentral Z D := isCentral_center D
  rcases finrank_eq_one_or_nonempty_algEquiv_algebraicClosure (R := R) (K := Z) with h1 | ⟨⟨eZac⟩⟩
  · have hbij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1
    have _ : Algebra.IsCentral R D := ⟨fun x hx ↦ by
      obtain ⟨r, hr⟩ := hbij.2 ⟨x, Subfield.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hx)⟩
      exact Algebra.mem_bot.mpr ⟨r, congrArg Subtype.val hr⟩⟩
    rcases exists_algEquiv_real_or_quaternion_of_isRealClosed R D with hR | hH
    · exact Or.inl hR
    · exact Or.inr (Or.inr hH)
  · have _ : IsAlgClosed Z := isAlgClosed_of_ringEquiv eZac.symm.toRingEquiv
    obtain ⟨eDZ⟩ := DivisionRing.exists_algEquiv_of_isAlgClosed Z D
    exact Or.inr (Or.inl ⟨{ eDZ.toRingEquiv.trans eZac.toRingEquiv with
      commutes' := fun r ↦ by
        change eZac (eDZ (algebraMap Z D (algebraMap R Z r))) = algebraMap R (AlgebraicClosure R) r
        simp [AlgEquiv.commutes] }⟩)

end GerstenhaberYang

end DivisionRing

/-! ### 2. Niven–Jacobson Square Theorem on Quaternions over Real Closed Fields -/

namespace Quaternion

section IsRealClosed

private lemma exists_nonneg_sq_eq_of_nonneg {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {x : R} (hx : 0 ≤ x) :
    ∃ r : R, 0 ≤ r ∧ r ^ 2 = x := by
  obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.mp hx
  rcases le_total 0 s with hs_nn | hs_np
  · exact ⟨s, hs_nn, by rw [sq, hs]⟩
  · exact ⟨-s, neg_nonneg.mpr hs_np, by rw [sq, neg_mul_neg, hs]⟩

/-- **Niven–Jacobson square theorem**: over any real closed field `R`, every quaternion `q : ℍ[R]`
is a square (`∃ x : ℍ[R], x ^ 2 = q`). -/
theorem exists_sq_eq_of_isRealClosed {R : Type*} [Field R] [IsRealClosed R] (q : ℍ[R]) :
    ∃ x : ℍ[R], x ^ 2 = q := by
  let _ := IsRealClosed.linearOrder R
  have _ := IsRealClosed.isStrictOrderedRing R
  by_cases him : q.im = 0
  · have himI : q.imI = 0 := congrArg QuaternionAlgebra.imI him
    have himJ : q.imJ = 0 := congrArg QuaternionAlgebra.imJ him
    have himK : q.imK = 0 := congrArg QuaternionAlgebra.imK him
    rcases le_total 0 q.re with hnn | hnp
    · obtain ⟨a, _, ha⟩ := exists_nonneg_sq_eq_of_nonneg hnn
      refine ⟨(a : ℍ[R]), ?_⟩
      rw [sq]; ext
      · rw [QuaternionAlgebra.re_mul]; simp [← sq, ha]
      · simp [himI]
      · simp [himJ]
      · simp [himK]
    · obtain ⟨a, _, ha⟩ := exists_nonneg_sq_eq_of_nonneg (neg_nonneg.mpr hnp)
      refine ⟨⟨0, a, 0, 0⟩, ?_⟩
      rw [sq]; ext
      · rw [QuaternionAlgebra.re_mul]
        simp only [zero_mul, add_zero, neg_mul, one_mul, mul_zero, sub_zero]
        rw [zero_add, ← sq, ha, neg_neg]
      · simp [himI]
      · simp [himJ]
      · simp [himK]
  · let u : ℍ[R] := q.im
    have hn2_pos : 0 < Quaternion.normSq u :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr him).symm
    obtain ⟨s, hs_nonneg, hs_sq⟩ :=
      exists_nonneg_sq_eq_of_nonneg (add_nonneg (sq_nonneg q.re) hn2_pos.le)
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg fun h0 ↦ by
      nlinarith [hs_sq, h0, sq_nonneg q.re]
    have hq_plus_s_pos : 0 < q.re + s := by
      have habs : |q.re| < s := by nlinarith [hs_sq, abs_nonneg q.re, sq_abs q.re]
      linarith [neg_abs_le q.re]
    obtain ⟨a, ha_nonneg, ha_sq⟩ :=
      exists_nonneg_sq_eq_of_nonneg (div_nonneg hq_plus_s_pos.le (by norm_num : (0 : R) ≤ 2))
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg fun h0 ↦ by nlinarith [ha_sq, h0]
    let b : R := (2 * a)⁻¹
    refine ⟨(a : ℍ[R]) + b • u, ?_⟩
    have hre_eq : a ^ 2 - b ^ 2 * Quaternion.normSq u = q.re := by
      have hqs0 : q.re + s ≠ 0 := hq_plus_s_pos.ne'
      have h2 : b ^ 2 = (4 * a ^ 2)⁻¹ := by dsimp [b]; ring
      rw [h2, ha_sq]; field_simp [hqs0]; linarith [hs_sq]
    have h2ab : 2 * a * b = 1 := by dsimp [b]; field_simp [ha_pos.ne']
    have hunorm : Quaternion.normSq u = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
      simp [u, Quaternion.normSq_def', sq]
    rw [hunorm] at hre_eq
    have hxa : (a : ℍ[R]) + b • u = ⟨a, b * q.imI, b * q.imJ, b * q.imK⟩ := by ext <;> simp [u]
    rw [hxa, sq]; ext
    · simp only [QuaternionAlgebra.re_mul]; linear_combination hre_eq
    · simp only [QuaternionAlgebra.imI_mul]; linear_combination q.imI * h2ab
    · simp only [QuaternionAlgebra.imJ_mul]; linear_combination q.imJ * h2ab
    · simp only [QuaternionAlgebra.imK_mul]; linear_combination q.imK * h2ab

end IsRealClosed

end Quaternion

/-! ### 3. Triangular Matrix Square Roots and Square Factorizations in $\mathrm{SL}_n$ -/

namespace Matrix

section TriangularSquares

private lemma exists_upperTriangular_sq_eq_of_isUpperTriangular {R : Type*} [CommRing R] :
    ∀ {n : ℕ} {U : Matrix (Fin n) (Fin n) R} {d : Fin n → R}, U.IsUpperTriangular →
      (∀ i, d i ^ 2 = U i i) → (∀ i j, i < j → IsUnit (d i + d j)) →
      ∃ T : Matrix (Fin n) (Fin n) R,
        T.IsUpperTriangular ∧ (∀ i, T i i = d i) ∧ T ^ 2 = U
  | 0, _, _, _, _, _ =>
    ⟨0, fun i _ _ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  | m + 1, U, d, hU, hd, hsum => by
    let U' : Matrix (Fin m) (Fin m) R := U.submatrix Fin.succ Fin.succ
    have hU' : U'.IsUpperTriangular := hU.submatrix_of_strictMono Fin.strictMono_succ
    obtain ⟨T', hT'_tri, hT'_diag, hT'_sq⟩ :=
      exists_upperTriangular_sq_eq_of_isUpperTriangular hU' (fun i ↦ hd i.succ)
        (fun i j hij ↦ hsum i.succ j.succ (Fin.strictMono_succ hij))
    let v : Fin m → R := fun i ↦ U 0 i.succ
    let M : Matrix (Fin m) (Fin m) R := d 0 • (1 : Matrix (Fin m) (Fin m) R) + T'
    have hM_tri : M.IsUpperTriangular := fun i j hij ↦ by
      have hne : i ≠ j := ne_of_gt hij
      simp [M, hne, hT'_tri hij]
    have hM_det : IsUnit M.det := by
      rw [hM_tri.det_eq_prod_diag Function.injective_id]
      refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ ?_
      change IsUnit (d 0 * (1 : Matrix (Fin m) (Fin m) R) i i + T' i i)
      rw [Matrix.one_apply_eq, mul_one, hT'_diag i]
      exact hsum 0 i.succ (Fin.succ_pos i)
    obtain ⟨uM, huM⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hM_det
    let y : Fin m → R := v ᵥ* (↑uM⁻¹ : Matrix (Fin m) (Fin m) R)
    have hMy : y ᵥ* M = v := by
      rw [Matrix.vecMul_vecMul, ← huM, Units.inv_mul, Matrix.vecMul_one]
    have hMy' : d 0 • y + y ᵥ* T' = v := by
      simpa [M, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one] using hMy
    let T : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun i j ↦ Fin.cases (Fin.cases (d 0) y j) (fun i' ↦ Fin.cases 0 (T' i') j) i
    refine ⟨T, fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
    · refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero j)) (fun i' ↦ ?_) i hij
      refine Fin.cases (fun _ ↦ rfl) (fun j' hlt ↦ ?_) j
      exact hT'_tri (Fin.succ_lt_succ_iff.mp hlt)
    · exact Fin.cases rfl (fun i' ↦ hT'_diag i') i
    · ext i j
      rw [sq, Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [T, ← sq, hd 0]
      · simpa [T, v, Matrix.vecMul, dotProduct] using congr_fun hMy' j'
      · simp only [T, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
        exact (hU (Fin.succ_pos i')).symm
      · have hsq' := congr_fun (congr_fun hT'_sq i') j'
        rw [sq, Matrix.mul_apply] at hsq'
        simpa [T, U'] using hsq'

/-- **Square root of an upper-triangular matrix**: over any commutative ring `R`, if
`U : Matrix n n R` is upper triangular with `d : n → R` satisfying `(d i) ^ 2 = U i i` and
`IsUnit (d i + d j)` whenever `i < j`, then there exists an upper-triangular matrix `T` with
diagonal `d` and `T ^ 2 = U`. -/
theorem exists_sq_eq_of_isUpperTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {R : Type*} [CommRing R] {U : Matrix n n R} (hU : U.IsUpperTriangular)
    {d : n → R} (hd : ∀ i, d i ^ 2 = U i i) (hsum : ∀ i j, i < j → IsUnit (d i + d j)) :
    ∃ T : Matrix n n R, T.IsUpperTriangular ∧ (∀ i, T i i = d i) ∧ T ^ 2 = U := by
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  let U0 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) R := U.submatrix e e
  have hU0 : U0.IsUpperTriangular := fun i j hij ↦ hU (e.lt_iff_lt.mpr hij)
  obtain ⟨T0, hT0_tri, hT0_diag, hT0_sq⟩ :=
    exists_upperTriangular_sq_eq_of_isUpperTriangular hU0 (d := fun i ↦ d (e i))
      (fun i ↦ hd (e i)) (fun i j hij ↦ hsum (e i) (e j) (e.lt_iff_lt.mpr hij))
  refine ⟨T0.reindex e.toEquiv e.toEquiv,
    fun i j hij ↦ by simpa [Matrix.reindex_apply] using hT0_tri (e.symm.lt_iff_lt.mpr hij),
    fun i ↦ by simpa [Matrix.reindex_apply] using hT0_diag (e.symm i), ?_⟩
  have hmul : (T0.reindex e.toEquiv e.toEquiv) ^ 2 = U0.reindex e.toEquiv e.toEquiv := by
    change (Matrix.reindexRingEquiv R e.toEquiv T0) ^ 2 = Matrix.reindexRingEquiv R e.toEquiv U0
    rw [← map_pow, hT0_sq]
  rw [hmul]
  ext i j
  simp [U0]

/-- **Square root of a lower-triangular matrix**: over any commutative ring `R`, if
`L : Matrix n n R` is lower triangular with `d : n → R` satisfying `(d i) ^ 2 = L i i` and
`IsUnit (d i + d j)` whenever `i < j`, then there exists a lower-triangular matrix `S` with
diagonal `d` and `S ^ 2 = L`. -/
theorem exists_sq_eq_of_isLowerTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {R : Type*} [CommRing R] {L : Matrix n n R} (hL : L.IsLowerTriangular)
    {d : n → R} (hd : ∀ i, d i ^ 2 = L i i) (hsum : ∀ i j, i < j → IsUnit (d i + d j)) :
    ∃ S : Matrix n n R, S.IsLowerTriangular ∧ (∀ i, S i i = d i) ∧ S ^ 2 = L := by
  obtain ⟨T, hT_tri, hT_diag, hT_sq⟩ :=
    exists_sq_eq_of_isUpperTriangular (U := Lᵀ) (fun i j hij ↦ hL hij) hd hsum
  refine ⟨Tᵀ, fun i j hij ↦ hT_tri hij, fun i ↦ hT_diag i, ?_⟩
  rw [sq, ← Matrix.transpose_mul, ← sq, hT_sq, Matrix.transpose_transpose]

/-- Every upper-unitriangular matrix over a commutative ring in which `2` is a unit has an
upper-unitriangular square root. -/
theorem exists_sq_eq_of_unitriangular {n : Type*} [Fintype n] [LinearOrder n]
    {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) {U : Matrix n n R}
    (hU : U.IsUpperUnitriangular) :
    ∃ T : Matrix n n R, T.IsUpperUnitriangular ∧ T ^ 2 = U := by
  obtain ⟨T, hT_tri, hT_diag, hT_sq⟩ :=
    exists_sq_eq_of_isUpperTriangular hU.isUpperTriangular (d := fun _ ↦ (1 : R))
      (fun i ↦ by rw [one_pow, hU.apply_diag i])
      (fun _ _ _ ↦ by simpa only [one_add_one_eq_two] using h2)
  refine ⟨T, ?_, hT_sq⟩
  rw [Matrix.isUpperUnitriangular_def]
  exact ⟨hT_tri, hT_diag⟩

end TriangularSquares

end Matrix

namespace Matrix.GeneralLinearGroup

section AlgClosedSquares

private lemma exists_gl_sq_eq_of_matrix_sq {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {T M : Matrix n n K} (hT : T ^ 2 = M) (hM : IsUnit M.det) :
    ∃ X : GL n K, ((X ^ 2 : GL n K) : Matrix n n K) = M := by
  have hsq : T.det * T.det = M.det := by rw [← Matrix.det_mul, ← sq, hT]
  refine ⟨Matrix.GeneralLinearGroup.mk'' T (isUnit_of_mul_isUnit_left (hsq ▸ hM)), ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact hT

private lemma exists_sq_eq_of_isSimilar {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {A : GL n K} {M : Matrix n n K} (hsim : Matrix.IsSimilar (A : Matrix n n K) M)
    {X : GL n K} (hX : ((X ^ 2 : GL n K) : Matrix n n K) = M) :
    ∃ Y : GL n K, A = Y ^ 2 := by
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
  have hAB : A = P⁻¹ * X ^ 2 * P := Units.ext <| by
    change (A : Matrix n n K) = P.inv * ((X ^ 2 : GL n K) : Matrix n n K) * P.val
    rw [hX, ← hP]; simp [Matrix.mul_assoc]
  refine ⟨P⁻¹ * X * P, ?_⟩
  rw [hAB]
  simp only [sq, mul_assoc, mul_inv_cancel_left]

/-- Over any algebraically closed field `F` with `(2 : F) ≠ 0`, every invertible matrix
`A : GL n F` is a square in `GL n F`. -/
theorem exists_sq_eq_of_isAlgClosed {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] [IsAlgClosed F] (h2 : (2 : F) ≠ 0) (A : GL n F) :
    ∃ X : GL n F, A = X ^ 2 := by
  let m := Fintype.card n
  let Φ : GL n F ≃* GL (Fin m) F :=
    Units.mapEquiv (Matrix.reindexRingEquiv F (Fintype.equivFin n)).toMulEquiv
  let B : GL (Fin m) F := Φ A
  let M : Matrix (Fin m) (Fin m) F := B
  obtain ⟨_, r, μ, hsum, _, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix M
  let J : Matrix (Fin m) (Fin m) F := Matrix.jordanNormalMatrix r μ hsum
  have hJ_tri : J.IsUpperTriangular := Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum
  have hJ_det : IsUnit J.det := hsim.det_eq ▸ (Matrix.isUnit_iff_isUnit_det M).mp B.isUnit
  have hJ_diag_ne : ∀ i : Fin m, J i i ≠ 0 := by
    have hprod_ne : (∏ i : Fin m, J i i) ≠ 0 := by
      rw [← hJ_tri.det_eq_prod_diag Function.injective_id]; exact hJ_det.ne_zero
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
  have hex_sqrt : ∀ c : F, ∃ s : F, s ^ 2 = c := fun c ↦ by
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial F).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C two_pos]; norm_num
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C c) hdeg
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hs
    exact ⟨s, hs⟩
  let sqrtVal : F → F := fun c ↦ Classical.choose (hex_sqrt c)
  have hsqrtVal : ∀ c : F, (sqrtVal c) ^ 2 = c := fun c ↦ Classical.choose_spec (hex_sqrt c)
  let d : Fin m → F := fun i ↦ sqrtVal (J i i)
  have hd_sq : ∀ i : Fin m, (d i) ^ 2 = J i i := fun i ↦ hsqrtVal (J i i)
  have hd_sum : ∀ i j : Fin m, i < j → IsUnit (d i + d j) := fun i j _ ↦ by
    refine IsUnit.mk0 (d i + d j) fun h0 ↦ ?_
    have hdj : d j = -d i := eq_neg_of_add_eq_zero_right h0
    have hJij : J j j = J i i := by rw [← hd_sq j, ← hd_sq i, hdj, neg_sq]
    have hdij : d j = d i := by dsimp [d]; rw [hJij]
    rw [hdij, ← two_mul] at h0
    have hdi0 : d i = 0 := (mul_eq_zero.mp h0).resolve_left h2
    exact hJ_diag_ne i (by rw [← hd_sq i, hdi0, zero_pow two_ne_zero])
  obtain ⟨T, _, _, hT_sq⟩ := Matrix.exists_sq_eq_of_isUpperTriangular hJ_tri hd_sq hd_sum
  obtain ⟨XJ, hXJ⟩ := exists_gl_sq_eq_of_matrix_sq hT_sq hJ_det
  obtain ⟨Y, hY⟩ := exists_sq_eq_of_isSimilar hsim hXJ
  exact ⟨Φ.symm Y, Φ.injective (by simp [B, hY])⟩

/-- Over any algebraically closed field `F` with `(2 : F) ≠ 0`, every element of the commutator
subgroup of `GL n F` is a product of two squares in `GL n F`. -/
theorem exists_sq_mul_sq_of_mem_commutator_of_isAlgClosed {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] [IsAlgClosed F] (h2 : (2 : F) ≠ 0) {A : GL n F}
    (_hA : A ∈ commutator (GL n F)) :
    ∃ X Y : GL n F, A = X ^ 2 * Y ^ 2 := by
  obtain ⟨X, hX⟩ := exists_sq_eq_of_isAlgClosed h2 A
  exact ⟨X, 1, by simp [hX]⟩

end AlgClosedSquares

end Matrix.GeneralLinearGroup

namespace Matrix.SpecialLinearGroup

section SquareFactorizations

/-- Over any algebraically closed field `F` with `(2 : F) ≠ 0`, every matrix in
`SpecialLinearGroup n F` is a product of two squares in `GL n F`. -/
theorem exists_sq_mul_sq_of_isAlgClosed {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] [IsAlgClosed F] (h2 : (2 : F) ≠ 0) (A : SpecialLinearGroup n F) :
    ∃ X Y : GL n F, (A : GL n F) = X ^ 2 * Y ^ 2 := by
  obtain ⟨X, hX⟩ := Matrix.GeneralLinearGroup.exists_sq_eq_of_isAlgClosed h2 (A : GL n F)
  exact ⟨X, 1, by simp [hX]⟩

private lemma exists_sq_mul_sq_of_isSimilar {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {A : GL n K} {M : Matrix n n K} (hsim : Matrix.IsSimilar (A : Matrix n n K) M)
    {X Y : GL n K} (hXY : ((X ^ 2 * Y ^ 2 : GL n K) : Matrix n n K) = M) :
    ∃ X' Y' : GL n K, A = X' ^ 2 * Y' ^ 2 := by
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
  have hAB : A = P⁻¹ * (X ^ 2 * Y ^ 2) * P := Units.ext <| by
    change (A : Matrix n n K) = P.inv * ((X ^ 2 * Y ^ 2 : GL n K) : Matrix n n K) * P.val
    rw [hXY, ← hP]; simp [Matrix.mul_assoc]
  refine ⟨P⁻¹ * X * P, P⁻¹ * Y * P, ?_⟩
  rw [hAB]
  simp only [sq, mul_assoc, mul_inv_cancel_left]

private lemma isSimilar_reindex_equiv {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommRing R] (e : ι ≃ κ) {A B : Matrix ι ι R}
    (h : Matrix.IsSimilar A B) :
    Matrix.IsSimilar (Matrix.reindex e e A) (Matrix.reindex e e B) := by
  obtain ⟨P, rfl⟩ := Matrix.isSimilar_iff.mp h
  let Φ := (Matrix.reindexRingEquiv R e).toMulEquiv
  refine Matrix.isSimilar_iff.mpr ⟨Units.mapEquiv Φ P, ?_⟩
  change Φ P.val * Φ A * Φ P.inv = Φ (P.val * A * P.inv)
  rw [map_mul, map_mul]

private lemma exists_linearIndependent_pair_mulVec_of_not_scalar {m : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin m) (Fin m) F} (hnot : ¬ ∃ c : F, M = Matrix.scalar (Fin m) c) :
    ∃ v : Fin m → F, LinearIndependent F ![v, M *ᵥ v] := by
  classical
  by_contra hdep
  push Not at hdep
  have heig : ∀ u : Fin m → F, u ≠ 0 → ∃ c : F, M *ᵥ u = c • u := fun u hu ↦ by
    have hnl := hdep u
    rw [Fintype.linearIndependent_iff] at hnl
    push Not at hnl
    obtain ⟨g, hg0, i, hgi⟩ := hnl
    rw [Fin.sum_univ_two] at hg0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg0
    have hg1 : g 1 ≠ 0 := fun h10 ↦ by
      rw [h10, zero_smul, add_zero] at hg0
      have hg00 : g 0 = 0 := (smul_eq_zero.mp hg0).resolve_right hu
      fin_cases i
      · exact hgi hg00
      · exact hgi h10
    refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
    have hw : g 1 • (M *ᵥ u) = -(g 0 • u) := eq_neg_of_add_eq_zero_right hg0
    calc M *ᵥ u = (g 1)⁻¹ • (g 1 • (M *ᵥ u)) := by rw [inv_smul_smul₀ hg1]
      _ = (g 1)⁻¹ • (-(g 0 • u)) := by rw [hw]
      _ = (-(g 1)⁻¹ * g 0) • u := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact hnot ⟨0, by ext i j; exact Fin.elim0 i⟩
  · let i₀ : Fin m := ⟨0, hm⟩
    have hsingle_ne : ∀ j : Fin m, (Pi.single j (1 : F) : Fin m → F) ≠ 0 := fun j h0 ↦ by
      have h1 : (1 : F) = 0 := by simpa using congr_fun h0 j
      exact one_ne_zero h1
    choose d hd using fun j : Fin m ↦ heig (Pi.single j 1) (hsingle_ne j)
    have hMij : ∀ i j : Fin m, M i j = if i = j then d j else 0 := fun i j ↦ by
      simpa [Matrix.mulVec_single, Pi.single_apply, eq_comm] using congr_fun (hd j) i
    have hd_const : ∀ j : Fin m, d j = d i₀ := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; rfl
      · let u : Fin m → F := Pi.single i₀ 1 + Pi.single j 1
        have hu_ne : u ≠ 0 := fun h0 ↦ by
          simpa [u, Pi.single_eq_of_ne' hj] using congr_fun h0 i₀
        obtain ⟨c, hc⟩ := heig u hu_ne
        have hmu : M *ᵥ u = d i₀ • Pi.single i₀ 1 + d j • Pi.single j 1 := by
          dsimp [u]; rw [Matrix.mulVec_add, hd i₀, hd j]
        rw [hmu] at hc
        have hc0 : d i₀ = c := by simpa [u, Pi.single_eq_of_ne' hj] using congr_fun hc i₀
        have hcj : d j = c := by simpa [u, Pi.single_eq_of_ne hj] using congr_fun hc j
        exact hcj.trans hc0.symm
    refine hnot ⟨d i₀, ?_⟩
    ext i j
    rw [hMij i j]
    split_ifs with hij
    · subst hij; simp [hd_const i]
    · simp [Matrix.diagonal_apply_ne _ hij]

private lemma exists_basis_fin_succ_succ_of_linearIndependent {k : ℕ} {F : Type*} [Field F]
    {e₀ e₁ : Fin (k + 2) → F} (hli : LinearIndependent F ![e₀, e₁]) :
    ∃ b : Module.Basis (Fin (k + 2)) F (Fin (k + 2) → F), b 0 = e₀ ∧ b 1 = e₁ := by
  let S : Submodule F (Fin (k + 2) → F) := Submodule.span F (Set.range ![e₀, e₁])
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  have hfinS : Module.finrank F S = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfinT : Module.finrank F T = k := by
    have h := Submodule.finrank_add_eq_of_isCompl hST
    rw [hfinS, Module.finrank_fin_fun] at h; omega
  let bS : Module.Basis (Fin 2) F S := Module.Basis.span hli
  let bT : Module.Basis (Fin k) F T := Module.finBasisOfFinrankEq F T hfinT
  let σ : Fin 2 ⊕ Fin k ≃ Fin (k + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 k))
  let b : Module.Basis (Fin (k + 2)) F (Fin (k + 2) → F) :=
    ((bS.prod bT).map (Submodule.prodEquivOfIsCompl S T hST)).reindex σ
  have hsymm0 : σ.symm 0 = Sum.inl 0 := σ.symm_apply_eq.mpr (by ext; simp [σ])
  have hsymm1 : σ.symm 1 = Sum.inl 1 := σ.symm_apply_eq.mpr (by ext; simp [σ])
  have hb0 : (bS 0 : Fin (k + 2) → F) = e₀ := Module.Basis.coe_span_apply hli 0
  have hb1 : (bS 1 : Fin (k + 2) → F) = e₁ := Module.Basis.coe_span_apply hli 1
  exact ⟨b, by simp [b, hsymm0, hb0], by simp [b, hsymm1, hb1]⟩

private lemma isUpperUnitriangular_fromBlocks_one_reindex {m : ℕ} {R : Type*} [Ring R]
    (r : Matrix (Fin 1) (Fin m) R) {H' : Matrix (Fin m) (Fin m) R}
    (hH' : H'.IsUpperUnitriangular) :
    let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
    (Matrix.reindex e e
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) r 0 H')).IsUpperUnitriangular := by
  intro e
  have hesymm0 : e.symm 0 = Sum.inl 0 := e.symm_apply_eq.mpr (by ext; simp [e])
  have hesymms : ∀ i : Fin m, e.symm i.succ = Sum.inr i :=
    fun i ↦ e.symm_apply_eq.mpr (by ext; simp [e])
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rcases h : e.symm i with a | k₁ <;> rcases h' : e.symm j with b | k₂
    · fin_cases a; fin_cases b
      exact absurd (e.symm.injective (h.trans h'.symm)) hij.ne'
    · fin_cases a
      have hi0 : i = 0 := e.symm.injective (h.trans hesymm0.symm)
      have hjs : j = k₂.succ := e.symm.injective (h'.trans (hesymms k₂).symm)
      subst hi0 hjs; exact absurd hij (Fin.succ_pos k₂).not_gt
    · fin_cases b; simp [Matrix.reindex_apply, h, h']
    · have his : i = k₁.succ := e.symm.injective (h.trans (hesymms k₁).symm)
      have hjs : j = k₂.succ := e.symm.injective (h'.trans (hesymms k₂).symm)
      simpa [Matrix.reindex_apply, h, h'] using
        hH'.isUpperTriangular (Fin.succ_lt_succ_iff.mp (hjs ▸ his ▸ hij))
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [Matrix.reindex_apply, hesymm0]
    · simp [Matrix.reindex_apply, hesymms j, hH'.apply_diag j]

private lemma basis_conj_matrix_col_zero {m : ℕ} [NeZero m] {F : Type*} [Field F]
    (b : Module.Basis (Fin m) F (Fin m → F)) (M : Matrix (Fin m) (Fin m) F) :
    let M₁ : Matrix (Fin m) (Fin m) F :=
      LinearMap.toMatrixAlgEquiv' (b.equivFun.conj M.mulVecLin)
    Matrix.IsSimilar M M₁ ∧ (∀ i : Fin m, M₁ i 0 = b.equivFun (M *ᵥ b 0) i) := by
  intro M₁
  have hconj : M₁.mulVecLin = b.equivFun.conj M.mulVecLin :=
    Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' (b.equivFun.conj M.mulVecLin)
  refine ⟨Matrix.IsSimilar.linearEquiv_conj.mpr ⟨b.equivFun, hconj.symm⟩, fun i ↦ ?_⟩
  have hb0 : b.equivFun (b 0) = Pi.single 0 1 := by
    ext j; simp [Pi.single_apply, eq_comm]
  have hsymm0 : b.equivFun.symm (Pi.single 0 1) = b 0 := b.equivFun.symm_apply_eq.mpr hb0.symm
  have hcol : (M₁ *ᵥ Pi.single 0 1) i = M₁ i 0 := by simp [Matrix.mulVec_single]
  rw [← hcol]
  change (M₁.mulVecLin (Pi.single 0 1)) i = _
  rw [hconj]
  simp [LinearEquiv.conj_apply, hsymm0]

private lemma exists_isSimilar_mul_unitriangular_of_det_eq_one_of_not_scalar {F : Type*} [Field F] :
    ∀ (m : ℕ) {M : Matrix (Fin m) (Fin m) F}, M.det = 1 →
      (¬ ∃ c : F, M = Matrix.scalar (Fin m) c) →
      ∃ L U : Matrix (Fin m) (Fin m) F,
        Lᵀ.IsUpperUnitriangular ∧ U.IsUpperUnitriangular ∧ Matrix.IsSimilar M (L * U)
  | 0, _, _, hnot => absurd ⟨0, by ext i j; exact Fin.elim0 i⟩ hnot
  | 1, M, _, hnot => absurd ⟨M 0 0, by ext i j; fin_cases i; fin_cases j; simp⟩ hnot
  | 2, M, hdet, hnot => by
    obtain ⟨v, hli⟩ := exists_linearIndependent_pair_mulVec_of_not_scalar hnot
    let b : Module.Basis (Fin 2) F (Fin 2 → F) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hb0 : b 0 = v := by simp [b]
    have hb1 : b 1 = M *ᵥ v := by simp [b]
    obtain ⟨hsimMC, hcol0⟩ := basis_conj_matrix_col_zero b M
    set C : Matrix (Fin 2) (Fin 2) F :=
      LinearMap.toMatrixAlgEquiv' (b.equivFun.conj M.mulVecLin)
    have hbe1 : b.equivFun (M *ᵥ b 0) = Pi.single 1 1 := by
      rw [hb0, ← hb1]; ext j; simp [Pi.single_apply, eq_comm]
    have hC00 : C 0 0 = 0 := by rw [hcol0 0, hbe1]; simp
    have hC10 : C 1 0 = 1 := by rw [hcol0 1, hbe1]; simp
    have hCdet : C.det = 1 := hsimMC.det_eq.symm.trans hdet
    have hC01 : C 0 1 = -1 := by
      rw [Matrix.det_fin_two, hC00, hC10, zero_mul, mul_one, zero_sub,
        neg_eq_iff_eq_neg] at hCdet
      exact hCdet
    let t : F := C 1 1
    have hC_eq : C = Matrix.of ![![0, -1], ![1, t]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hC00, hC01, hC10, t]
    let L : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, 0], ![1, 1]]
    let U : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, t - 2], ![0, 1]]
    have hLt : Lᵀ.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢,
        fun i ↦ by fin_cases i <;> simp [L]⟩
    have hUt : U.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [U] at hij ⊢,
        fun i ↦ by fin_cases i <;> simp [U]⟩
    let Pval : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, 1], ![0, 1]]
    let Pinv : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, -1], ![0, 1]]
    have hvi : Pval * Pinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
    have hiv : Pinv * Pval = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Pval, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
    have hsimCLU : Matrix.IsSimilar C (L * U) := by
      refine Matrix.isSimilar_iff.mpr ⟨⟨Pval, Pinv, hvi, hiv⟩, ?_⟩
      rw [hC_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Pval, Pinv, L, U, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    exact ⟨L, U, hLt, hUt, hsimMC.trans hsimCLU⟩
  | k' + 3, M, hdet, hnot => by
    classical
    obtain ⟨v, hli0⟩ := exists_linearIndependent_pair_mulVec_of_not_scalar hnot
    have hli : LinearIndependent F ![v, M *ᵥ v - v] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg' : (g 0 - g 1) • v + g 1 • (M *ᵥ v) = 0 := by
        calc (g 0 - g 1) • v + g 1 • (M *ᵥ v) = g 0 • v + g 1 • (M *ᵥ v - v) := by module
          _ = 0 := hg
      have h01 := Fintype.linearIndependent_iff.mp hli0 ![g 0 - g 1, g 1]
        (by simpa [Fin.sum_univ_two] using hg')
      have hg1 : g 1 = 0 := by simpa using h01 1
      have hg0 : g 0 - g 1 = 0 := by simpa using h01 0
      intro i; fin_cases i
      · exact sub_eq_zero.mp (hg1 ▸ hg0)
      · exact hg1
    obtain ⟨b, hb0, hb1⟩ :=
      exists_basis_fin_succ_succ_of_linearIndependent (k := k' + 1) hli
    obtain ⟨hsimM1, hcol0⟩ := basis_conj_matrix_col_zero b M
    set M₁ : Matrix (Fin (k' + 3)) (Fin (k' + 3)) F :=
      LinearMap.toMatrixAlgEquiv' (b.equivFun.conj M.mulVecLin)
    have hbe01 : b.equivFun (M *ᵥ b 0) = Pi.single 0 1 + Pi.single 1 1 := by
      have hsum_v : M *ᵥ b 0 = b 0 + b 1 := by rw [hb0, hb1]; abel
      rw [hsum_v, map_add]
      congr 1 <;> (ext j; simp [Pi.single_apply, eq_comm])
    have hM1_00 : M₁ 0 0 = 1 := by rw [hcol0 0, hbe01]; simp
    let u : Fin (k' + 2) → F := Pi.single 0 1
    have hM1_succ0 : ∀ i : Fin (k' + 2), M₁ i.succ 0 = u i := fun i ↦ by
      rw [hcol0 i.succ, hbe01]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [u]
      · have h1 : j.succ.succ ≠ (1 : Fin (k' + 3)) :=
          fun h ↦ Fin.succ_ne_zero j (Fin.succ_inj.mp h)
        simp [u, Pi.single_eq_of_ne h1]
    let e : Fin 1 ⊕ Fin (k' + 2) ≃ Fin (k' + 3) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (k' + 2)))
    have he0 : e (Sum.inl 0) = 0 := by ext; simp [e]
    have hes : ∀ i : Fin (k' + 2), e (Sum.inr i) = i.succ := fun i ↦ by ext; simp [e]
    let cu : Matrix (Fin (k' + 2)) (Fin 1) F := Matrix.of fun i _ ↦ u i
    let rw0 : Matrix (Fin 1) (Fin (k' + 2)) F := Matrix.of fun _ j ↦ M₁ 0 j.succ
    let B0 : Matrix (Fin (k' + 2)) (Fin (k' + 2)) F := M₁.submatrix Fin.succ Fin.succ
    have hM1_blk : Matrix.reindex e.symm e.symm M₁ = Matrix.fromBlocks 1 rw0 cu B0 := by
      ext (a | i) (b | j)
      · fin_cases a; fin_cases b; simp [he0, hM1_00]
      · fin_cases a; simp [rw0, he0, hes]
      · fin_cases b; simp [cu, he0, hes, hM1_succ0 i]
      · simp [B0, hes]
    have hdet_M1 : M₁.det = 1 := hsimM1.det_eq.symm.trans hdet
    have hdet_schur : ∀ (rw : Matrix (Fin 1) (Fin (k' + 2)) F)
        (B : Matrix (Fin (k' + 2)) (Fin (k' + 2)) F),
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) rw cu B).det = (B - cu * rw).det := by
      intro rw B
      have hfac : Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) rw cu B =
          Matrix.fromBlocks 1 0 cu 1 * Matrix.fromBlocks 1 rw 0 (B - cu * rw) := by
        rw [Matrix.fromBlocks_multiply]; simp
      rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
      simp [Matrix.det_one]
    have hex_nonscalar : ∃ (rw1 : Matrix (Fin 1) (Fin (k' + 2)) F)
        (B1 : Matrix (Fin (k' + 2)) (Fin (k' + 2)) F),
        Matrix.IsSimilar (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) F) rw0 cu B0)
          (Matrix.fromBlocks 1 rw1 cu B1) ∧
        ¬ ∃ c : F, B1 - cu * rw1 = Matrix.scalar (Fin (k' + 2)) c := by
      by_cases hsc : ∃ c : F, B0 - cu * rw0 = Matrix.scalar (Fin (k' + 2)) c
      · obtain ⟨c, hc⟩ := hsc
        have hc_det : (B0 - cu * rw0).det = 1 := by
          rw [← hdet_schur, ← hM1_blk, Matrix.det_reindex_self, hdet_M1]
        have hc_ne : c ≠ 0 := fun hc0 ↦ by
          rw [hc, hc0, map_zero, Matrix.det_zero] at hc_det
          exact zero_ne_one hc_det
        let rr : Matrix (Fin 1) (Fin (k' + 2)) F :=
          Matrix.of fun _ j ↦ (Pi.single 1 (1 : F) : Fin (k' + 2) → F) j
        have hrrcu : rr * cu = 0 := by
          ext a b; fin_cases a; fin_cases b
          simp [rr, cu, u, Matrix.mul_apply, Pi.single_apply]
        let Sval : Matrix (Fin 1 ⊕ Fin (k' + 2)) (Fin 1 ⊕ Fin (k' + 2)) F :=
          Matrix.fromBlocks 1 rr 0 1
        let Sinv : Matrix (Fin 1 ⊕ Fin (k' + 2)) (Fin 1 ⊕ Fin (k' + 2)) F :=
          Matrix.fromBlocks 1 (-rr) 0 1
        have hSvi : Sval * Sinv = 1 := by
          dsimp [Sval, Sinv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
        have hSiv : Sinv * Sval = 1 := by
          dsimp [Sval, Sinv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
        let rw1 : Matrix (Fin 1) (Fin (k' + 2)) F := rw0 - rr * B0 + rr
        let B1 : Matrix (Fin (k' + 2)) (Fin (k' + 2)) F := cu * rr + B0
        have hconjS : Sinv * Matrix.fromBlocks 1 rw0 cu B0 * Sval =
            Matrix.fromBlocks 1 rw1 cu B1 := by
          dsimp [Sval, Sinv, rw1, B1]
          rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          have hneg : -rr * cu = 0 := by rw [Matrix.neg_mul, hrrcu, neg_zero]
          simp only [hneg, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
            Matrix.neg_mul, add_zero, zero_add]
          congr 1; abel
        refine ⟨rw1, B1, Matrix.isSimilar_iff.mpr ⟨⟨Sinv, Sval, hSiv, hSvi⟩, hconjS⟩, ?_⟩
        rintro ⟨s, hs⟩
        have hC1_eq : B1 - cu * rw1 = (B0 - cu * rw0) + cu * (rr * B0) := by
          dsimp [B1, rw1]; rw [Matrix.mul_add, Matrix.mul_sub]; abel
        have h01_ne : (0 : Fin (k' + 2)) ≠ 1 :=
          fun h ↦ Fin.succ_ne_zero (0 : Fin (k' + 1)) h.symm
        have hB0_11 : B0 1 1 = c := by
          have hsub := congr_fun (congr_fun hc 1) 1
          have hcu1 : (cu * rw0) 1 1 = 0 := by
            simp [cu, u, Matrix.mul_apply, Pi.single_apply, h01_ne.symm]
          simpa [hcu1] using hsub
        have hC1_01 : (B1 - cu * rw1) 0 1 = c := by
          have hcur01 : (cu * (rr * B0)) 0 1 = B0 1 1 := by
            simp [cu, rr, u, Matrix.mul_apply, Finset.univ_unique, Pi.single_apply]
          rw [hC1_eq, hc]; simp [hcur01, hB0_11]
        have hs01 : (B1 - cu * rw1) 0 1 = 0 := hs ▸ Matrix.diagonal_apply_ne (fun _ ↦ s) h01_ne
        exact hc_ne (hC1_01.symm.trans hs01)
      · exact ⟨rw0, B0, Matrix.IsSimilar.refl _, hsc⟩
    obtain ⟨rw1, B1, hsim_blk1, hnot_C1⟩ := hex_nonscalar
    have hdet_C1 : (B1 - cu * rw1).det = 1 := by
      rw [← hdet_schur, ← hsim_blk1.det_eq, ← hM1_blk, Matrix.det_reindex_self, hdet_M1]
    obtain ⟨L', U', hL't, hU't, hsimC1⟩ :=
      exists_isSimilar_mul_unitriangular_of_det_eq_one_of_not_scalar (k' + 2) hdet_C1 hnot_C1
    obtain ⟨Q, hQ⟩ := Matrix.isSimilar_iff.mp hsimC1
    let Qval : Matrix (Fin 1 ⊕ Fin (k' + 2)) (Fin 1 ⊕ Fin (k' + 2)) F :=
      Matrix.fromBlocks 1 0 0 Q.val
    let Qinv : Matrix (Fin 1 ⊕ Fin (k' + 2)) (Fin 1 ⊕ Fin (k' + 2)) F :=
      Matrix.fromBlocks 1 0 0 Q.inv
    have hQvi : Qval * Qinv = 1 := by
      dsimp [Qval, Qinv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
    have hQiv : Qinv * Qval = 1 := by
      dsimp [Qval, Qinv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
    let Lblk : Matrix (Fin 1 ⊕ Fin (k' + 2)) (Fin 1 ⊕ Fin (k' + 2)) F :=
      Matrix.fromBlocks 1 0 (Q.val * cu) L'
    let Ublk : Matrix (Fin 1 ⊕ Fin (k' + 2)) (Fin 1 ⊕ Fin (k' + 2)) F :=
      Matrix.fromBlocks 1 (rw1 * Q.inv) 0 U'
    have hconjQ : Qval * Matrix.fromBlocks 1 rw1 cu B1 * Qinv = Lblk * Ublk := by
      dsimp [Qval, Qinv, Lblk, Ublk]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have hB1_split : Q.val * B1 * Q.inv = Q.val * cu * (rw1 * Q.inv) + L' * U' := by
        have hB1_eq : B1 = cu * rw1 + (B1 - cu * rw1) := by abel
        calc Q.val * B1 * Q.inv
            = Q.val * (cu * rw1 + (B1 - cu * rw1)) * Q.inv := by rw [← hB1_eq]
          _ = Q.val * cu * (rw1 * Q.inv) + Q.val * (B1 - cu * rw1) * Q.inv := by
              simp only [mul_add, add_mul, Matrix.mul_assoc]
          _ = Q.val * cu * (rw1 * Q.inv) + L' * U' := by rw [hQ]
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
        add_zero, zero_add]
      congr 1
    have hsim_blk : Matrix.IsSimilar (Matrix.reindex e.symm e.symm M₁) (Lblk * Ublk) := by
      rw [hM1_blk]
      exact hsim_blk1.trans (Matrix.isSimilar_iff.mpr ⟨⟨Qval, Qinv, hQvi, hQiv⟩, hconjQ⟩)
    let L : Matrix (Fin (k' + 3)) (Fin (k' + 3)) F := Matrix.reindex e e Lblk
    let U : Matrix (Fin (k' + 3)) (Fin (k' + 3)) F := Matrix.reindex e e Ublk
    have hsim_M1_LU : Matrix.IsSimilar M₁ (L * U) := by
      have h := isSimilar_reindex_equiv e hsim_blk
      have hreM1 : Matrix.reindex e e (Matrix.reindex e.symm e.symm M₁) = M₁ := by ext i j; simp
      have hreLU : Matrix.reindex e e (Lblk * Ublk) = L * U :=
        map_mul (Matrix.reindexRingEquiv F e) Lblk Ublk
      rwa [hreM1, hreLU] at h
    have hLt : Lᵀ.IsUpperUnitriangular := by
      have hLtr : Lᵀ = Matrix.reindex e e (Matrix.fromBlocks 1 (Q.val * cu)ᵀ 0 L'ᵀ) := by
        change Matrix.reindex e e Lblkᵀ = _; dsimp [Lblk]
        rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero]
      rw [hLtr]; exact isUpperUnitriangular_fromBlocks_one_reindex (Q.val * cu)ᵀ hL't
    have hUt : U.IsUpperUnitriangular :=
      isUpperUnitriangular_fromBlocks_one_reindex (rw1 * Q.inv) hU't
    exact ⟨L, U, hLt, hUt, hsimM1.trans hsim_M1_LU⟩

private lemma eq_one_or_neg_one_and_even_of_pow_eq_one {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} (hm : 0 < m) {c : R} (hc : c ^ m = 1) :
    c = 1 ∨ (c = -1 ∧ Even m) := by
  have hc2m : (c ^ 2) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow]
  have hc2 : c ^ 2 = 1 := by
    rcases lt_trichotomy (c ^ 2) 1 with hlt | heq | hgt
    · exact absurd hc2m (pow_lt_one₀ (sq_nonneg c) hlt hm.ne').ne
    · exact heq
    · exact absurd hc2m (one_lt_pow₀ hgt hm.ne').ne'
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, ?_⟩
    by_contra hne
    rw [(Nat.not_even_iff_odd.mp hne).neg_one_pow] at hc
    linarith

/-- Over any real closed field `R`, every matrix in `SpecialLinearGroup n R` is a product of two
squares in `GL n R`. -/
theorem exists_sq_mul_sq_of_isRealClosed {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Field R] [IsRealClosed R] (A : SpecialLinearGroup n R) :
    ∃ X Y : GL n R, (A : GL n R) = X ^ 2 * Y ^ 2 := by
  let _ := IsRealClosed.linearOrder R
  have _ := IsRealClosed.isStrictOrderedRing R
  let m := Fintype.card n
  let e : n ≃ Fin m := Fintype.equivFin n
  let Φ : GL n R ≃* GL (Fin m) R := Units.mapEquiv (Matrix.reindexRingEquiv R e).toMulEquiv
  let B : GL (Fin m) R := Φ (A : GL n R)
  let M : Matrix (Fin m) (Fin m) R := B
  have hM_det : M.det = 1 := by
    change (Matrix.reindex e e (A : Matrix n n R)).det = 1
    rw [Matrix.det_reindex_self, A.prop]
  suffices hB : ∃ X Y : GL (Fin m) R, B = X ^ 2 * Y ^ 2 by
    obtain ⟨X, Y, hXY⟩ := hB
    exact ⟨Φ.symm X, Φ.symm Y, Φ.injective (by simp [B, hXY])⟩
  by_cases hsc : ∃ c : R, M = Matrix.scalar (Fin m) c
  · obtain ⟨c, hc⟩ := hsc
    rcases eq_or_ne m 0 with hm0 | hm0
    · refine ⟨1, 1, Units.ext ?_⟩
      ext i j; exact (Fin.cast hm0 i).elim0
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      have hcm : c ^ m = 1 := by
        have hd := hM_det; rw [hc] at hd; simpa [Matrix.det_diagonal] using hd
      rcases eq_one_or_neg_one_and_even_of_pow_eq_one hm hcm with rfl | ⟨rfl, k, hmk⟩
      · exact ⟨1, 1, Units.ext (by simpa [M] using hc)⟩
      · let σ : Fin k ⊕ Fin k ≃ Fin m := finSumFinEquiv.trans (finCongr hmk.symm)
        let Jblk : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := Matrix.fromBlocks 0 (-1) 1 0
        let J : Matrix (Fin m) (Fin m) R := Matrix.reindex σ σ Jblk
        have hJ_sq : J ^ 2 = M := by
          rw [hc]
          have hblk : Jblk * Jblk = -1 := by
            dsimp [Jblk]; rw [Matrix.fromBlocks_multiply]
            ext (i₁ | i₂) (j₁ | j₂) <;> simp [Matrix.one_apply]
          have hmul : J ^ 2 = Matrix.reindex σ σ (Jblk * Jblk) := by
            change (Matrix.reindexRingEquiv R σ Jblk) ^ 2 =
              Matrix.reindexRingEquiv R σ (Jblk * Jblk)
            rw [← map_pow, sq]
          rw [hmul, hblk]
          ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply, apply_ite]
        obtain ⟨XJ, hXJ⟩ :=
          Matrix.GeneralLinearGroup.exists_gl_sq_eq_of_matrix_sq hJ_sq (hM_det.symm ▸ isUnit_one)
        exact ⟨XJ, 1, Units.ext (by simpa [M] using hXJ.symm)⟩
  · obtain ⟨L, U, hLt, hUt, hsim⟩ :=
      exists_isSimilar_mul_unitriangular_of_det_eq_one_of_not_scalar m hM_det hsc
    have h2 : IsUnit (2 : R) := IsUnit.mk0 2 two_ne_zero
    obtain ⟨S, _, hS_sq⟩ := Matrix.exists_sq_eq_of_unitriangular h2 hLt
    obtain ⟨T, _, hT_sq⟩ := Matrix.exists_sq_eq_of_unitriangular h2 hUt
    have hSt_sq : Sᵀ ^ 2 = L := by
      rw [sq, ← Matrix.transpose_mul, ← sq, hS_sq, Matrix.transpose_transpose]
    have hL_det : IsUnit L.det := by rw [← Matrix.det_transpose, hLt.det_eq_one]; exact isUnit_one
    have hU_det : IsUnit U.det := by rw [hUt.det_eq_one]; exact isUnit_one
    obtain ⟨XL, hXL⟩ := Matrix.GeneralLinearGroup.exists_gl_sq_eq_of_matrix_sq hSt_sq hL_det
    obtain ⟨XU, hXU⟩ := Matrix.GeneralLinearGroup.exists_gl_sq_eq_of_matrix_sq hT_sq hU_det
    have hXLU : ((XL ^ 2 * XU ^ 2 : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) = L * U := by
      change ((XL ^ 2 : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) *
        ((XU ^ 2 : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) = L * U
      rw [hXL, hXU]
    exact exists_sq_mul_sq_of_isSimilar hsim hXLU

end SquareFactorizations

end Matrix.SpecialLinearGroup

namespace Matrix.GeneralLinearGroup

/-- Over any real closed field `R`, every element of the commutator subgroup of `GL n R` is a
product of two squares in `GL n R`. -/
theorem exists_sq_mul_sq_of_mem_commutator_of_isRealClosed {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Field R] [IsRealClosed R] {A : GL n R} (hA : A ∈ commutator (GL n R)) :
    ∃ X Y : GL n R, A = X ^ 2 * Y ^ 2 := by
  have hdet : A.det = 1 := by
    have hle : commutator (GL n R) ≤ (Matrix.GeneralLinearGroup.det).ker := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, commutatorElement_def]
      simp [map_mul, map_inv]
    exact MonoidHom.mem_ker.mp (hle hA)
  let Asl : Matrix.SpecialLinearGroup n R := ⟨(A : Matrix n n R), Units.ext_iff.mp hdet⟩
  have hAsl : (Asl : GL n R) = A := Units.ext rfl
  rw [← hAsl]
  exact Matrix.SpecialLinearGroup.exists_sq_mul_sq_of_isRealClosed Asl

end Matrix.GeneralLinearGroup

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

namespace DivisionRing

/-- Non-vacuity witness for the Gerstenhaber–Yang and Frobenius theorems: `ℍ[ℝ]` is a
4-dimensional noncommutative central division algebra over `ℝ`, and every element of `ℍ[ℝ]` is
a square. -/
theorem hamilton_quaternion_real_witness :
    Module.finrank ℝ ℍ[ℝ] = 4 ∧
      (∀ q : ℍ[ℝ], ∃ x : ℍ[ℝ], x ^ 2 = q) ∧
      (∃ a b : ℍ[ℝ], a * b ≠ b * a) := by
  refine ⟨Quaternion.finrank_eq_four, Quaternion.exists_sq_eq_of_isRealClosed,
    ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h ↦ ?_⟩⟩
  have hk : (1 : ℝ) = -1 := by simpa using congrArg QuaternionAlgebra.imK h
  linarith

end DivisionRing

namespace Matrix.SpecialLinearGroup

/-- Non-vacuity and sharpness witness for square factorizations in `SpecialLinearGroup`: the
matrix `diag(-2, -1/2)` in `SL₂(ℝ)` is a product of two squares in `GL₂(ℝ)` (as guaranteed over
any real closed field), yet is not a single square in `GL₂(ℝ)` (showing that algebraic closure
cannot be weakened to real closure in single-square extraction). -/
theorem neg_diag_fin_two_real_witness :
    let D : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
      ⟨Matrix.diagonal ![-2, -1 / 2], by simp [Matrix.det_diagonal]; norm_num⟩
    (∃ X Y : GL (Fin 2) ℝ, (D : GL (Fin 2) ℝ) = X ^ 2 * Y ^ 2) ∧
      ¬ (∃ X : GL (Fin 2) ℝ, (D : GL (Fin 2) ℝ) = X ^ 2) := by
  intro D
  refine ⟨exists_sq_mul_sq_of_isRealClosed D, ?_⟩
  rintro ⟨X, hX⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := X
  have hMM : M * M = Matrix.diagonal ![-2, -1 / 2] := by
    simpa [M, Units.val_pow_eq_pow_val, sq] using (congrArg Units.val hX).symm
  have hcomm : M * Matrix.diagonal ![-2, -1 / 2] = Matrix.diagonal ![-2, -1 / 2] * M := by
    rw [← hMM, Matrix.mul_assoc]
  have h01 := congr_fun (congr_fun hcomm 0) 1
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.isValue, Matrix.cons_val_one,
    Matrix.cons_val_zero] at h01
  have hM01 : M 0 1 = 0 := by linarith
  have h00 := congr_fun (congr_fun hMM 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hM01, zero_mul, add_zero,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  nlinarith [sq_nonneg (M 0 0)]

end Matrix.SpecialLinearGroup
