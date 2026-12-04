module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.CrossedProduct.Basic

/-!
# Cocycle-Twisted Polynomial Automorphisms and Generic Function Fields

For a field extension `E / K` and a 1-cochain `g : (E ≃ₐ[K] E) → GL_n(E)` satisfying a
2-cocycle relation `scalar_n(c(σ, τ)) * g(σ) * σ(g(τ)) = g(σ * τ)` with `g(1) = 1`, this module
constructs the cocycle-twisted `E`-semilinear ring automorphisms on `S = E[X_0, ..., X_{n-1}]` and
the resulting genuine `Gal(E / K)`-Galois action on the degree-zero rational function subfield
`E(ℙ^{n-1}) ⊆ Frac(S)`, yielding the invariant function field `L = E(ℙ^{n-1})^{Gal(E / K)}`.

## Main declarations

* `TwistedMvPolynomial.twistedPolyRingHom`, `TwistedMvPolynomial.twistedPolyEquiv`:
  `σ`-semilinear endomorphisms and automorphisms of `MvPolynomial (Fin n) E` sending
  `C a ↦ C (σ a)` and `X i ↦ ∑ j, C (M j i) * X j`.
* `TwistedMvPolynomial.isHomogeneous_twistedPolyEquiv`,
  `TwistedMvPolynomial.twistedPolyEquiv_mul_of_cocycle`: homogeneity preservation and the
  cocycle-twisted composition law `ρ_σ (ρ_τ p) = C (((z⁻¹ : Eˣ) : E) ^ m) * ρ_{στ} p` on
  degree-`m` homogeneous polynomials.
* `TwistedMvPolynomial.degZeroSubfield`, `TwistedMvPolynomial.degZeroBaseHom`: the subfield of
  degree-zero homogeneous fractions `p / q` in `FractionRing (MvPolynomial ι E)` and its canonical
  embedding of `E`.
* `TwistedMvPolynomial.twistedFracRingEquiv`, `TwistedMvPolynomial.twistedDegZeroEquiv`,
  `TwistedMvPolynomial.mulSemiringActionDegZero`,
  `TwistedMvPolynomial.faithfulSMul_degZeroSubfield`: lift of `twistedPolyEquiv` to `FractionRing`
  and the resulting faithful `MulSemiringAction (E ≃ₐ[K] E)` on `degZeroSubfield (Fin n) E`.
* `TwistedMvPolynomial.invariantField`, `TwistedMvPolynomial.invariantBaseHom`,
  `TwistedMvPolynomial.isGaloisGroup_invariantField`: the fixed subfield `L ⊆ degZeroSubfield`,
  embedding of `K`, and Galois group identification `IsGaloisGroup (E ≃ₐ[K] E) L degZeroSubfield`.
* `TwistedMvPolynomial.algebraMap_X_notMem_degZeroSubfield`,
  `TwistedMvPolynomial.invariantField_complex_quaternion_witness`: strictness and nontrivial
  real-quaternion twisted conic witnesses.
-/

public section

namespace TwistedMvPolynomial

universe u v

/-! ### 1. Cocycle-twisted ring endomorphisms and automorphisms of `MvPolynomial` -/

section TwistedPoly

private lemma aeval_C_mul_X_of_isHomogeneous {σ E : Type*} [CommRing E] (u : E)
    {p : MvPolynomial σ E} {m : ℕ} (hp : p.IsHomogeneous m) :
    MvPolynomial.aeval (fun i : σ ↦ MvPolynomial.C u * MvPolynomial.X i) p =
      MvPolynomial.C (u ^ m) * p := by
  classical
  let φ := MvPolynomial.aeval (R := E) (fun i : σ ↦ MvPolynomial.C u * MvPolynomial.X i)
  have hmon : ∀ d ∈ p.support,
      φ (MvPolynomial.monomial d (p.coeff d)) =
        MvPolynomial.C (u ^ m) * MvPolynomial.monomial d (p.coeff d) := by
    intro d hd
    have hdeg : ∑ i ∈ d.support, d i = m := (hp.degree_eq_sum_deg_support hd).symm
    have hLHS : φ (MvPolynomial.monomial d (p.coeff d)) =
        MvPolynomial.C (p.coeff d) *
          ∏ i ∈ d.support, (MvPolynomial.C u * MvPolynomial.X i) ^ d i := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow]
      simp [φ]
    have hprod : ∏ i ∈ d.support, (MvPolynomial.C u * MvPolynomial.X i) ^ d i =
        MvPolynomial.C (u ^ (∑ i ∈ d.support, d i)) *
          ∏ i ∈ d.support, MvPolynomial.X i ^ d i := by
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
    have hmon_eq : MvPolynomial.C (p.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i =
        MvPolynomial.monomial d (p.coeff d) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hLHS, hprod, hdeg, ← mul_assoc, mul_comm (MvPolynomial.C (p.coeff d)), mul_assoc,
      hmon_eq]
  conv_lhs => rw [p.as_sum, map_sum]
  rw [Finset.sum_congr rfl hmon, ← Finset.mul_sum, ← p.as_sum]

/-- Given a ring hom `σ : E →+* E` and a matrix `M : Matrix (Fin n) (Fin n) E`, the
`σ`-semilinear ring endomorphism of `MvPolynomial (Fin n) E` sending `C a ↦ C (σ a)` and
`X i ↦ ∑ j, C (M j i) * X j`. -/
noncomputable def twistedPolyRingHom {E : Type v} [CommSemiring E] {n : ℕ}
    (σ : E →+* E) (M : Matrix (Fin n) (Fin n) E) :
    MvPolynomial (Fin n) E →+* MvPolynomial (Fin n) E :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ)
    (fun i : Fin n ↦ ∑ j : Fin n, MvPolynomial.C (M j i) * MvPolynomial.X j)

/-- Action of `twistedPolyRingHom` on constant polynomials `C a`. -/
@[simp, grind =]
theorem twistedPolyRingHom_C {E : Type v} [CommSemiring E] {n : ℕ}
    (σ : E →+* E) (M : Matrix (Fin n) (Fin n) E) (a : E) :
    twistedPolyRingHom σ M (MvPolynomial.C a) = MvPolynomial.C (σ a) := by
  simp [twistedPolyRingHom]

/-- Action of `twistedPolyRingHom` on variables `X i`. -/
@[simp, grind =]
theorem twistedPolyRingHom_X {E : Type v} [CommSemiring E] {n : ℕ}
    (σ : E →+* E) (M : Matrix (Fin n) (Fin n) E) (i : Fin n) :
    twistedPolyRingHom σ M (MvPolynomial.X i) =
      ∑ j : Fin n, MvPolynomial.C (M j i) * MvPolynomial.X j := by
  simp [twistedPolyRingHom]

/-- Composition law for `twistedPolyRingHom`:
`Φ_{σ, M} ∘ Φ_{τ, P} = Φ_{σ ∘ τ, M * P.map σ}`. -/
theorem twistedPolyRingHom_comp {E : Type v} [CommSemiring E] {n : ℕ}
    (σ τ : E →+* E) (M P : Matrix (Fin n) (Fin n) E) :
    (twistedPolyRingHom σ M).comp (twistedPolyRingHom τ P) =
      twistedPolyRingHom (σ.comp τ) (M * P.map σ) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp
  · intro i
    simp only [RingHom.comp_apply, twistedPolyRingHom_X, map_sum, map_mul, twistedPolyRingHom_C]
    calc
      ∑ k : Fin n,
          MvPolynomial.C (σ (P k i)) * ∑ j : Fin n, MvPolynomial.C (M j k) * MvPolynomial.X j
          = ∑ k : Fin n, ∑ j : Fin n,
              MvPolynomial.C (M j k * σ (P k i)) * MvPolynomial.X j := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_assoc, mul_comm (MvPolynomial.C (σ (P k i))), ← map_mul]
      _ = ∑ j : Fin n,
            MvPolynomial.C (∑ k : Fin n, M j k * σ (P k i)) * MvPolynomial.X j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [map_sum, Finset.sum_mul]
      _ = ∑ j : Fin n, MvPolynomial.C ((M * P.map σ) j i) * MvPolynomial.X j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.mul_apply]

/-- Identity case of `twistedPolyRingHom`: `Φ_{id, 1} = id`. -/
@[simp]
theorem twistedPolyRingHom_id_one {E : Type v} [CommSemiring E] {n : ℕ} :
    twistedPolyRingHom (RingHom.id E) (1 : Matrix (Fin n) (Fin n) E) =
      RingHom.id (MvPolynomial (Fin n) E) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp
  · intro i
    simp only [twistedPolyRingHom_X, RingHom.id_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp

/-- `twistedPolyRingHom σ M` preserves homogeneity of every degree `m : ℕ`. -/
theorem isHomogeneous_twistedPolyRingHom {E : Type v} [CommSemiring E] {n : ℕ}
    (σ : E →+* E) (M : Matrix (Fin n) (Fin n) E) {p : MvPolynomial (Fin n) E} {m : ℕ}
    (hp : p.IsHomogeneous m) :
    (twistedPolyRingHom σ M p).IsHomogeneous m := by
  have h := hp.eval₂ (MvPolynomial.C.comp σ)
    (fun i : Fin n ↦ ∑ j : Fin n, MvPolynomial.C (M j i) * MvPolynomial.X j)
    (fun r ↦ MvPolynomial.isHomogeneous_C (Fin n) (σ r))
    (fun i ↦ MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ ↦
      MvPolynomial.isHomogeneous_C_mul_X (M j i) j)
  simpa [twistedPolyRingHom, one_mul] using h

/-- Scalar-matrix scaling formula on degree-`m` homogeneous polynomials:
`twistedPolyRingHom ρ (u • M) p = C (u ^ m) * twistedPolyRingHom ρ M p`. -/
theorem twistedPolyRingHom_smul_of_isHomogeneous {E : Type v} [CommRing E] {n : ℕ}
    (ρ : E →+* E) (u : E) (M : Matrix (Fin n) (Fin n) E)
    {p : MvPolynomial (Fin n) E} {m : ℕ} (hp : p.IsHomogeneous m) :
    twistedPolyRingHom ρ (u • M) p = MvPolynomial.C (u ^ m) * twistedPolyRingHom ρ M p := by
  let ψ := MvPolynomial.aeval (R := E) (fun i : Fin n ↦ MvPolynomial.C u * MvPolynomial.X i)
  have hcomp : twistedPolyRingHom ρ (u • M) = ψ.toRingHom.comp (twistedPolyRingHom ρ M) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ψ]
    · intro i
      simp only [twistedPolyRingHom_X, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, ψ, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm (MvPolynomial.C (M j i)) (MvPolynomial.C u), ← map_mul]
  rw [hcomp, RingHom.comp_apply]
  exact aeval_C_mul_X_of_isHomogeneous u (isHomogeneous_twistedPolyRingHom ρ M hp)

/-- Given a ring automorphism `σ : E ≃+* E` and an invertible matrix `u : GL (Fin n) E`, the
cocycle-twisted ring automorphism of `MvPolynomial (Fin n) E` sending `C a ↦ C (σ a)` and
`X i ↦ ∑ j, C (u j i) * X j`. -/
noncomputable def twistedPolyEquiv {E : Type v} [CommRing E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) :
    MvPolynomial (Fin n) E ≃+* MvPolynomial (Fin n) E where
  toFun := twistedPolyRingHom (σ : E →+* E) (u : Matrix (Fin n) (Fin n) E)
  invFun := twistedPolyRingHom (σ.symm : E →+* E)
    (((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E).map
      (σ.symm : E →+* E))
  left_inv p := by
    rw [← RingHom.comp_apply, twistedPolyRingHom_comp]
    have hσ : (σ.symm : E →+* E).comp (σ : E →+* E) = RingHom.id E :=
      RingHom.ext fun x ↦ by simp
    have hM : ((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E).map
        (σ.symm : E →+* E) *
        ((u : Matrix (Fin n) (Fin n) E).map (σ.symm : E →+* E)) = 1 := by
      rw [← Matrix.map_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hσ, hM, twistedPolyRingHom_id_one, RingHom.id_apply]
  right_inv p := by
    rw [← RingHom.comp_apply, twistedPolyRingHom_comp]
    have hσ : (σ : E →+* E).comp (σ.symm : E →+* E) = RingHom.id E :=
      RingHom.ext fun x ↦ by simp
    have hM : (u : Matrix (Fin n) (Fin n) E) *
        ((((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E).map
          (σ.symm : E →+* E)).map (σ : E →+* E)) = 1 := by
      have hmap : ((((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E).map
          (σ.symm : E →+* E)).map (σ : E →+* E)) =
          ((u⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
        ext i j; simp
      rw [hmap, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one]
    rw [hσ, hM, twistedPolyRingHom_id_one, RingHom.id_apply]
  map_mul' a b := map_mul _ a b
  map_add' a b := map_add _ a b

/-- Underlying ring homomorphism of `twistedPolyEquiv`. -/
theorem twistedPolyEquiv_toRingHom {E : Type v} [CommRing E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) :
    (twistedPolyEquiv σ u).toRingHom =
      twistedPolyRingHom (σ : E →+* E) (u : Matrix (Fin n) (Fin n) E) := by
  apply RingHom.ext
  intro p
  rfl

/-- Evaluation of `twistedPolyEquiv σ u` on `p`. -/
@[simp, grind =]
theorem twistedPolyEquiv_apply {E : Type v} [CommRing E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) (p : MvPolynomial (Fin n) E) :
    twistedPolyEquiv σ u p =
      twistedPolyRingHom (σ : E →+* E) (u : Matrix (Fin n) (Fin n) E) p := by rfl

/-- Action of `twistedPolyEquiv σ u` on constant polynomials `C a`. -/
theorem twistedPolyEquiv_C {E : Type v} [CommRing E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) (a : E) :
    twistedPolyEquiv σ u (MvPolynomial.C a) = MvPolynomial.C (σ a) := by
  simp

/-- Action of `twistedPolyEquiv σ u` on variables `X i`. -/
theorem twistedPolyEquiv_X {E : Type v} [CommRing E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) (i : Fin n) :
    twistedPolyEquiv σ u (MvPolynomial.X i) =
      ∑ j : Fin n, MvPolynomial.C (u j i) * MvPolynomial.X j := by
  simp

/-- `twistedPolyEquiv` preserves homogeneity of every degree `m : ℕ`. -/
theorem isHomogeneous_twistedPolyEquiv {E : Type v} [CommRing E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E)
    {p : MvPolynomial (Fin n) E} {m : ℕ} (hp : p.IsHomogeneous m) :
    (twistedPolyEquiv σ u p).IsHomogeneous m := by
  simpa [twistedPolyEquiv_apply] using
    isHomogeneous_twistedPolyRingHom (σ : E →+* E) (u : Matrix (Fin n) (Fin n) E) hp

private lemma isHomogeneous_twistedPolyEquiv_symm {E : Type v} [CommRing E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E)
    {p : MvPolynomial (Fin n) E} {m : ℕ} (hp : p.IsHomogeneous m) :
    ((twistedPolyEquiv σ u).symm p).IsHomogeneous m :=
  isHomogeneous_twistedPolyRingHom _ _ hp

/-- Identity case of `twistedPolyEquiv`:
`twistedPolyEquiv (RingEquiv.refl E) 1 = RingEquiv.refl`. -/
@[simp]
theorem twistedPolyEquiv_refl_one {E : Type v} [CommRing E] {n : ℕ} :
    twistedPolyEquiv (RingEquiv.refl E) (1 : Matrix.GeneralLinearGroup (Fin n) E) =
      RingEquiv.refl (MvPolynomial (Fin n) E) := by
  ext p
  simp

/-- Cocycle-twisted composition law for `twistedPolyEquiv` on degree-`m` homogeneous polynomials:
if `scalar (Fin n) z * (u * map σ v) = w`, then
`twistedPolyEquiv σ u (twistedPolyEquiv τ v p) =`
`C (((z⁻¹ : Eˣ) : E) ^ m) * twistedPolyEquiv (τ.trans σ) w p`. -/
theorem twistedPolyEquiv_mul_of_cocycle {E : Type v} [CommRing E] {n : ℕ}
    {σ τ : E ≃+* E} {u v w : Matrix.GeneralLinearGroup (Fin n) E} {z : Eˣ}
    (hcov : Matrix.GeneralLinearGroup.scalar (Fin n) z *
      (u * Matrix.GeneralLinearGroup.map (σ : E →+* E) v) = w)
    {p : MvPolynomial (Fin n) E} {m : ℕ} (hp : p.IsHomogeneous m) :
    twistedPolyEquiv σ u (twistedPolyEquiv τ v p) =
      MvPolynomial.C (((z⁻¹ : Eˣ) : E) ^ m) * twistedPolyEquiv (τ.trans σ) w p := by
  have hmat : (u : Matrix (Fin n) (Fin n) E) *
      (v : Matrix (Fin n) (Fin n) E).map (σ : E →+* E) =
      ((z⁻¹ : Eˣ) : E) • (w : Matrix (Fin n) (Fin n) E) := by
    have hGL : u * Matrix.GeneralLinearGroup.map (σ : E →+* E) v =
        Matrix.GeneralLinearGroup.scalar (Fin n) z⁻¹ * w := by
      rw [← hcov, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have hcoe := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) E ↦
      (g : Matrix (Fin n) (Fin n) E)) hGL
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_scalar] at hcoe
    have hsc : Matrix.scalar (Fin n) ((z⁻¹ : Eˣ) : E) * (w : Matrix (Fin n) (Fin n) E) =
        ((z⁻¹ : Eˣ) : E) • (w : Matrix (Fin n) (Fin n) E) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_mul]
    have hmap : ((Matrix.GeneralLinearGroup.map (σ : E →+* E) v :
        Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) =
        (v : Matrix (Fin n) (Fin n) E).map (σ : E →+* E) := rfl
    rw [hsc, hmap] at hcoe
    exact hcoe
  have hcomp : twistedPolyEquiv σ u (twistedPolyEquiv τ v p) =
      twistedPolyRingHom ((τ.trans σ : E ≃+* E) : E →+* E)
        (((z⁻¹ : Eˣ) : E) • (w : Matrix (Fin n) (Fin n) E)) p := by
    rw [twistedPolyEquiv_apply, twistedPolyEquiv_apply, ← RingHom.comp_apply,
      twistedPolyRingHom_comp]
    have hring : (σ : E →+* E).comp (τ : E →+* E) = ((τ.trans σ : E ≃+* E) : E →+* E) := by
      ext x; simp
    rw [hmat, hring]
  rw [hcomp, twistedPolyRingHom_smul_of_isHomogeneous _ _ _ hp, twistedPolyEquiv_apply]

end TwistedPoly

/-! ### 2. Degree-zero fraction subfield and faithful Galois action -/

section DegZero

/-- The subfield of degree-zero homogeneous fractions `p / q` (`p, q ∈ MvPolynomial ι E`
homogeneous of the same degree `d`, `q ≠ 0`) inside `FractionRing (MvPolynomial ι E)`. -/
noncomputable def degZeroSubfield (ι E : Type*) [Field E] :
    Subfield (FractionRing (MvPolynomial ι E)) where
  carrier := {z | ∃ (d : ℕ) (p q : MvPolynomial ι E),
    p.IsHomogeneous d ∧ q.IsHomogeneous d ∧ q ≠ 0 ∧
      z = algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) p /
        algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) q}
  zero_mem' := ⟨0, 0, 1, MvPolynomial.isHomogeneous_zero ι E 0, MvPolynomial.isHomogeneous_one ι E,
    one_ne_zero, by simp⟩
  one_mem' := ⟨0, 1, 1, MvPolynomial.isHomogeneous_one ι E, MvPolynomial.isHomogeneous_one ι E,
    one_ne_zero, by simp⟩
  neg_mem' := by
    rintro z ⟨d, p, q, hp, hq, hq0, rfl⟩
    exact ⟨d, -p, q, hp.neg, hq, hq0, by simp [neg_div]⟩
  inv_mem' := by
    rintro z ⟨d, p, q, hp, hq, hq0, rfl⟩
    by_cases hp0 : p = 0
    · subst hp0
      refine ⟨0, 0, 1, MvPolynomial.isHomogeneous_zero ι E 0, MvPolynomial.isHomogeneous_one ι E,
        one_ne_zero, by simp⟩
    · exact ⟨d, q, p, hq, hp, hp0, by simp [inv_div]⟩
  add_mem' := by
    rintro z₁ z₂ ⟨d₁, p₁, q₁, hp₁, hq₁, hq₁0, rfl⟩ ⟨d₂, p₂, q₂, hp₂, hq₂, hq₂0, rfl⟩
    refine ⟨d₁ + d₂, p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_, hq₁.mul hq₂, mul_ne_zero hq₁0 hq₂0, ?_⟩
    · exact (hp₁.mul hq₂).add (by rw [add_comm d₁ d₂]; exact hp₂.mul hq₁)
    · have h1 : algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) q₁ ≠ 0 :=
        mt IsFractionRing.to_map_eq_zero_iff.mp hq₁0
      have h2 : algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) q₂ ≠ 0 :=
        mt IsFractionRing.to_map_eq_zero_iff.mp hq₂0
      simp only [map_add, map_mul]
      field_simp [h1, h2]
  mul_mem' := by
    rintro z₁ z₂ ⟨d₁, p₁, q₁, hp₁, hq₁, hq₁0, rfl⟩ ⟨d₂, p₂, q₂, hp₂, hq₂, hq₂0, rfl⟩
    refine ⟨d₁ + d₂, p₁ * p₂, q₁ * q₂, hp₁.mul hp₂, hq₁.mul hq₂, mul_ne_zero hq₁0 hq₂0, ?_⟩
    simp only [map_mul]
    ring

/-- Membership characterization for `degZeroSubfield`. -/
@[simp, grind =]
theorem mem_degZeroSubfield_iff {ι E : Type*} [Field E]
    (z : FractionRing (MvPolynomial ι E)) :
    z ∈ degZeroSubfield ι E ↔
      ∃ (d : ℕ) (p q : MvPolynomial ι E),
        p.IsHomogeneous d ∧ q.IsHomogeneous d ∧ q ≠ 0 ∧
          z = algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) p /
            algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) q := by rfl

/-- Any ratio `p / q` of nonzero-denominator homogeneous polynomials of the same degree `d` lies
in `degZeroSubfield ι E`. -/
theorem div_mem_degZeroSubfield {ι E : Type*} [Field E] {d : ℕ}
    {p q : MvPolynomial ι E} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) (hq0 : q ≠ 0) :
    algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) p /
        algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) q ∈
      degZeroSubfield ι E :=
  ⟨d, p, q, hp, hq, hq0, rfl⟩

/-- Constant scalars `algebraMap _ _ (C a)` lie in `degZeroSubfield ι E`. -/
theorem algebraMap_C_mem_degZeroSubfield {ι E : Type*} [Field E] (a : E) :
    algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) (MvPolynomial.C a) ∈
      degZeroSubfield ι E :=
  ⟨0, MvPolynomial.C a, 1, MvPolynomial.isHomogeneous_C ι a, MvPolynomial.isHomogeneous_one ι E,
    one_ne_zero, by simp⟩

/-- Coordinate ratios `X i / X j` lie in `degZeroSubfield ι E`. -/
theorem X_div_X_mem_degZeroSubfield {ι E : Type*} [Field E] (i j : ι) :
    algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) (MvPolynomial.X i) /
        algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) (MvPolynomial.X j) ∈
      degZeroSubfield ι E :=
  div_mem_degZeroSubfield (MvPolynomial.isHomogeneous_X E i) (MvPolynomial.isHomogeneous_X E j)
    (MvPolynomial.X_ne_zero j)

/-- Canonical field embedding `E →+* degZeroSubfield ι E` sending `a ↦ C a`. -/
noncomputable def degZeroBaseHom (ι E : Type*) [Field E] :
    E →+* degZeroSubfield ι E where
  toFun a := ⟨algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) (MvPolynomial.C a),
    algebraMap_C_mem_degZeroSubfield a⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- Coercion of `degZeroBaseHom ι E a` into `FractionRing (MvPolynomial ι E)`. -/
@[simp, grind =]
theorem coe_degZeroBaseHom_apply {ι E : Type*} [Field E] (a : E) :
    (degZeroBaseHom ι E a : FractionRing (MvPolynomial ι E)) =
      algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) (MvPolynomial.C a) := by
  rfl

/-- Lift of `twistedPolyEquiv σ u` to a ring automorphism of
`FractionRing (MvPolynomial (Fin n) E)`. -/
noncomputable def twistedFracRingEquiv {E : Type v} [Field E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) :
    FractionRing (MvPolynomial (Fin n) E) ≃+* FractionRing (MvPolynomial (Fin n) E) :=
  IsFractionRing.ringEquivOfRingEquiv (twistedPolyEquiv σ u)

/-- Action of `twistedFracRingEquiv` on elements of `MvPolynomial (Fin n) E`. -/
@[simp, grind =]
theorem twistedFracRingEquiv_algebraMap {E : Type v} [Field E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) (p : MvPolynomial (Fin n) E) :
    twistedFracRingEquiv σ u (algebraMap (MvPolynomial (Fin n) E) _ p) =
      algebraMap (MvPolynomial (Fin n) E) _ (twistedPolyEquiv σ u p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

/-- Action of `twistedFracRingEquiv` on quotients `a / b`. -/
theorem twistedFracRingEquiv_div {E : Type v} [Field E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E)
    (a b : FractionRing (MvPolynomial (Fin n) E)) :
    twistedFracRingEquiv σ u (a / b) =
      twistedFracRingEquiv σ u a / twistedFracRingEquiv σ u b :=
  map_div₀ _ a b

/-- `twistedFracRingEquiv` preserves `degZeroSubfield (Fin n) E`. -/
theorem twistedFracRingEquiv_mem_degZeroSubfield {E : Type v} [Field E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E)
    {z : FractionRing (MvPolynomial (Fin n) E)} (hz : z ∈ degZeroSubfield (Fin n) E) :
    twistedFracRingEquiv σ u z ∈ degZeroSubfield (Fin n) E := by
  rcases hz with ⟨d, p, q, hp, hq, hq0, rfl⟩
  rw [twistedFracRingEquiv_div, twistedFracRingEquiv_algebraMap, twistedFracRingEquiv_algebraMap]
  exact ⟨d, twistedPolyEquiv σ u p, twistedPolyEquiv σ u q,
    isHomogeneous_twistedPolyEquiv σ u hp, isHomogeneous_twistedPolyEquiv σ u hq,
    mt (map_eq_zero_iff (twistedPolyEquiv σ u) (twistedPolyEquiv σ u).injective).mp hq0, rfl⟩

/-- Induced ring automorphism of `degZeroSubfield (Fin n) E` given by `twistedFracRingEquiv σ u`. -/
noncomputable def twistedDegZeroEquiv {E : Type v} [Field E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) :
    degZeroSubfield (Fin n) E ≃+* degZeroSubfield (Fin n) E where
  toFun z := ⟨twistedFracRingEquiv σ u z.1, twistedFracRingEquiv_mem_degZeroSubfield σ u z.2⟩
  invFun z := ⟨(twistedFracRingEquiv σ u).symm z.1, by
    rw [twistedFracRingEquiv, IsFractionRing.ringEquivOfRingEquiv_symm]
    rcases z.2 with ⟨d, p, q, hp, hq, hq0, hzeq⟩
    rw [hzeq, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact ⟨d, (twistedPolyEquiv σ u).symm p, (twistedPolyEquiv σ u).symm q,
      isHomogeneous_twistedPolyEquiv_symm σ u hp, isHomogeneous_twistedPolyEquiv_symm σ u hq,
      mt (map_eq_zero_iff (twistedPolyEquiv σ u).symm
        (twistedPolyEquiv σ u).symm.injective).mp hq0, rfl⟩⟩
  left_inv z := Subtype.ext ((twistedFracRingEquiv σ u).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((twistedFracRingEquiv σ u).apply_symm_apply z.1)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

/-- Coercion of `twistedDegZeroEquiv` to `FractionRing`. -/
@[simp, grind =]
theorem coe_twistedDegZeroEquiv_apply {E : Type v} [Field E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) (z : degZeroSubfield (Fin n) E) :
    (twistedDegZeroEquiv σ u z : FractionRing (MvPolynomial (Fin n) E)) =
      twistedFracRingEquiv σ u z.1 := by rfl

/-- Action of `twistedDegZeroEquiv` on the constant subfield `E`. -/
@[simp, grind =]
theorem twistedDegZeroEquiv_degZeroBaseHom {E : Type v} [Field E] {n : ℕ}
    (σ : E ≃+* E) (u : Matrix.GeneralLinearGroup (Fin n) E) (a : E) :
    twistedDegZeroEquiv σ u (degZeroBaseHom (Fin n) E a) = degZeroBaseHom (Fin n) E (σ a) := by
  apply Subtype.ext
  simp

/-- Identity case of `twistedDegZeroEquiv`: `twistedDegZeroEquiv (RingEquiv.refl E) 1 = refl`. -/
@[simp]
theorem twistedDegZeroEquiv_refl_one {E : Type v} [Field E] {n : ℕ} :
    twistedDegZeroEquiv (RingEquiv.refl E) (1 : Matrix.GeneralLinearGroup (Fin n) E) =
      RingEquiv.refl (degZeroSubfield (Fin n) E) := by
  ext z
  simp only [coe_twistedDegZeroEquiv_apply, RingEquiv.refl_apply]
  suffices h : twistedFracRingEquiv (RingEquiv.refl E) 1 = RingEquiv.refl _ by
    exact DFunLike.congr_fun h z.1
  apply RingEquiv.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin n) E)
  intro p
  simp

/-- Projective cocycle cancellation on `degZeroSubfield`: scalar factors `((z⁻¹)^d)` cancel between
numerator and denominator, so `twistedDegZeroEquiv` composes strictly under cocycle relations. -/
theorem twistedDegZeroEquiv_comp_of_cocycle {E : Type v} [Field E] {n : ℕ}
    {σ τ : E ≃+* E} {u v w : Matrix.GeneralLinearGroup (Fin n) E} {z : Eˣ}
    (hcov : Matrix.GeneralLinearGroup.scalar (Fin n) z *
      (u * Matrix.GeneralLinearGroup.map (σ : E →+* E) v) = w)
    (x : degZeroSubfield (Fin n) E) :
    twistedDegZeroEquiv σ u (twistedDegZeroEquiv τ v x) = twistedDegZeroEquiv (τ.trans σ) w x := by
  apply Subtype.ext
  rcases x with ⟨x0, d, p, q, hp, hq, hq0, rfl⟩
  simp only [coe_twistedDegZeroEquiv_apply, twistedFracRingEquiv_div,
    twistedFracRingEquiv_algebraMap]
  rw [twistedPolyEquiv_mul_of_cocycle hcov hp, twistedPolyEquiv_mul_of_cocycle hcov hq]
  simp only [map_mul]
  have hz0 : algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
      (MvPolynomial.C (((z⁻¹ : Eˣ) : E) ^ d)) ≠ 0 := by
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff, MvPolynomial.C_eq_zero]
    exact pow_ne_zero d z⁻¹.ne_zero
  rw [mul_div_mul_left _ _ hz0]

/-- Given a 1-cochain `g : (E ≃ₐ[K] E) → GL (Fin n) E` satisfying `g 1 = 1` and the cocycle
relation with `c : TauCeti.TwoCocycle K E`, the genuine `MulSemiringAction` of `E ≃ₐ[K] E` on
`degZeroSubfield (Fin n) E`. -/
@[instance_reducible]
noncomputable def mulSemiringActionDegZero {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (c : TauCeti.TwoCocycle K E)
    (hg1 : g 1 = 1)
    (hc : ∀ σ τ : E ≃ₐ[K] E,
      Matrix.GeneralLinearGroup.scalar (Fin n) (c.toFun σ τ) *
        (g σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g τ)) = g (σ * τ)) :
    MulSemiringAction (E ≃ₐ[K] E) (degZeroSubfield (Fin n) E) :=
  let inst : MulSemiringAction (E ≃ₐ[K] E) (degZeroSubfield (Fin n) E) :=
    { smul σ z := twistedDegZeroEquiv σ.toRingEquiv (g σ) z
      one_smul z := by
        have h1 : (1 : E ≃ₐ[K] E).toRingEquiv = RingEquiv.refl E := by
          ext x; rfl
        change twistedDegZeroEquiv (1 : E ≃ₐ[K] E).toRingEquiv (g 1) z = z
        rw [hg1, h1, twistedDegZeroEquiv_refl_one, RingEquiv.refl_apply]
      mul_smul σ τ z := by
        have htrans : (τ.toRingEquiv.trans σ.toRingEquiv) = (σ * τ).toRingEquiv := by
          ext x; rfl
        have hσ : (σ.toRingEquiv : E →+* E) = (σ : E →+* E) := rfl
        have hcov : Matrix.GeneralLinearGroup.scalar (Fin n) (c.toFun σ τ) *
            (g σ * Matrix.GeneralLinearGroup.map (σ.toRingEquiv : E →+* E) (g τ)) = g (σ * τ) := by
          rw [hσ]
          exact hc σ τ
        have h := twistedDegZeroEquiv_comp_of_cocycle
          (σ := σ.toRingEquiv) (τ := τ.toRingEquiv) hcov z
        rw [htrans] at h
        exact h.symm
      smul_add σ x y := map_add _ x y
      smul_zero σ := map_zero _
      smul_one σ := map_one _
      smul_mul σ x y := map_mul _ x y }
  inst

/-- The `MulSemiringAction` `mulSemiringActionDegZero` is faithful, because `E` embeds
equivariantly into `degZeroSubfield (Fin n) E`. -/
theorem faithfulSMul_degZeroSubfield {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (c : TauCeti.TwoCocycle K E)
    (hg1 : g 1 = 1)
    (hc : ∀ σ τ : E ≃ₐ[K] E,
      Matrix.GeneralLinearGroup.scalar (Fin n) (c.toFun σ τ) *
        (g σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g τ)) = g (σ * τ)) :
    let _ := mulSemiringActionDegZero g c hg1 hc
    FaithfulSMul (E ≃ₐ[K] E) (degZeroSubfield (Fin n) E) := by
  let _ := mulSemiringActionDegZero g c hg1 hc
  refine ⟨fun {σ₁ σ₂} h ↦ ?_⟩
  ext a
  have ha := h (degZeroBaseHom (Fin n) E a)
  change twistedDegZeroEquiv σ₁.toRingEquiv (g σ₁) (degZeroBaseHom (Fin n) E a) =
    twistedDegZeroEquiv σ₂.toRingEquiv (g σ₂) (degZeroBaseHom (Fin n) E a) at ha
  rw [twistedDegZeroEquiv_degZeroBaseHom, twistedDegZeroEquiv_degZeroBaseHom] at ha
  have hcoe := congrArg (fun z : degZeroSubfield (Fin n) E ↦
    (z : FractionRing (MvPolynomial (Fin n) E))) ha
  simp only [coe_degZeroBaseHom_apply] at hcoe
  exact MvPolynomial.C_injective _ _ (IsFractionRing.injective _ _ hcoe)

end DegZero

/-! ### 3. Invariant function field and Galois descent identification -/

section InvariantField

/-- The invariant function subfield `L = E(ℙ^{n-1})^G ⊆ degZeroSubfield (Fin n) E` consisting
of all degree-zero fractions fixed by every `twistedDegZeroEquiv σ.toRingEquiv (g σ)`. -/
noncomputable def invariantField {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) :
    Subfield (degZeroSubfield (Fin n) E) where
  carrier := {z | ∀ σ : E ≃ₐ[K] E, twistedDegZeroEquiv σ.toRingEquiv (g σ) z = z}
  zero_mem' σ := map_zero _
  one_mem' σ := map_one _
  add_mem' {a b} ha hb σ := by rw [map_add, ha σ, hb σ]
  neg_mem' {a} ha σ := by rw [map_neg, ha σ]
  mul_mem' {a b} ha hb σ := by rw [map_mul, ha σ, hb σ]
  inv_mem' {a} ha σ := by rw [map_inv₀, ha σ]

/-- Membership characterization for `invariantField`. -/
@[simp, grind =]
theorem mem_invariantField_iff {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (z : degZeroSubfield (Fin n) E) :
    z ∈ invariantField g ↔
      ∀ σ : E ≃ₐ[K] E, twistedDegZeroEquiv σ.toRingEquiv (g σ) z = z := by rfl

/-- Constant elements coming from `K` lie in `invariantField g`. -/
theorem degZeroBaseHom_mem_invariantField {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) (k : K) :
    degZeroBaseHom (Fin n) E (algebraMap K E k) ∈ invariantField g := by
  intro σ
  rw [twistedDegZeroEquiv_degZeroBaseHom]
  simp

/-- Canonical field embedding `K →+* invariantField g`. -/
noncomputable def invariantBaseHom {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) :
    K →+* invariantField g where
  toFun k := ⟨degZeroBaseHom (Fin n) E (algebraMap K E k), degZeroBaseHom_mem_invariantField g k⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

/-- Coercion of `invariantBaseHom g k` to `degZeroSubfield (Fin n) E`. -/
@[simp, grind =]
theorem coe_invariantBaseHom_apply {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E) (k : K) :
    (invariantBaseHom g k : degZeroSubfield (Fin n) E) =
      degZeroBaseHom (Fin n) E (algebraMap K E k) := by rfl

/-- Under `mulSemiringActionDegZero`, `invariantField g` coincides with Mathlib's
`FixedPoints.subfield (E ≃ₐ[K] E) (degZeroSubfield (Fin n) E)`. -/
theorem invariantField_eq_fixedPoints {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (c : TauCeti.TwoCocycle K E)
    (hg1 : g 1 = 1)
    (hc : ∀ σ τ : E ≃ₐ[K] E,
      Matrix.GeneralLinearGroup.scalar (Fin n) (c.toFun σ τ) *
        (g σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g τ)) = g (σ * τ)) :
    let _ := mulSemiringActionDegZero g c hg1 hc
    invariantField g = FixedPoints.subfield (E ≃ₐ[K] E) (degZeroSubfield (Fin n) E) := by
  let _ := mulSemiringActionDegZero g c hg1 hc
  ext z
  rfl

/-- `E ≃ₐ[K] E` is a Galois group for `degZeroSubfield (Fin n) E` over `invariantField g`. -/
theorem isGaloisGroup_invariantField {K : Type u} {E : Type v} [Field K] [Field E]
    [Algebra K E] {n : ℕ}
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (c : TauCeti.TwoCocycle K E)
    (hg1 : g 1 = 1)
    (hc : ∀ σ τ : E ≃ₐ[K] E,
      Matrix.GeneralLinearGroup.scalar (Fin n) (c.toFun σ τ) *
        (g σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g τ)) = g (σ * τ)) :
    let _ := mulSemiringActionDegZero g c hg1 hc
    IsGaloisGroup (E ≃ₐ[K] E) (invariantField g) (degZeroSubfield (Fin n) E) := by
  let _ := mulSemiringActionDegZero g c hg1 hc
  refine IsGaloisGroup.mk (faithfulSMul_degZeroSubfield g c hg1 hc) ⟨fun σ x y ↦ ?_⟩
    ⟨fun b hb ↦ ?_⟩
  · have hx : σ • (x : degZeroSubfield (Fin n) E) = (x : degZeroSubfield (Fin n) E) := x.2 σ
    change σ • ((x : degZeroSubfield (Fin n) E) * y) =
      (x : degZeroSubfield (Fin n) E) * (σ • y)
    rw [smul_mul', hx]
  · exact ⟨⟨b, fun σ ↦ hb σ⟩, rfl⟩

end InvariantField

/-! ### 4. Witnesses -/

section Witnesses

/-- Negative witness showing `degZeroSubfield ι E` is a strict subfield of
`FractionRing (MvPolynomial ι E)`: for any `i : ι`, `algebraMap _ _ (X i)` is not a degree-zero
homogeneous fraction. -/
theorem algebraMap_X_notMem_degZeroSubfield {ι E : Type*} [Field E] (i : ι) :
    algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) (MvPolynomial.X i) ∉
      degZeroSubfield ι E := by
  rintro ⟨d, p, q, hp, hq, hq0, heq⟩
  have hqF : algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) q ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp hq0
  have hmulF : algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E))
      (MvPolynomial.X i * q) =
      algebraMap (MvPolynomial ι E) (FractionRing (MvPolynomial ι E)) p := by
    rw [map_mul, heq, div_mul_cancel₀ _ hqF]
  have hmul : MvPolynomial.X i * q = p := IsFractionRing.injective _ _ hmulF
  have hdeg : (MvPolynomial.X i * q).IsHomogeneous (1 + d) :=
    (MvPolynomial.isHomogeneous_X E i).mul hq
  have hne : MvPolynomial.X i * q ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i) hq0
  rw [hmul] at hdeg hne
  have heqd : 1 + d = d := hdeg.inj_right hp hne
  omega

/-- Positive and negative real-quaternion (`ℂ / ℝ`, `n = 2`) twisted function field witness:
with conjugation matrix `J = !![0, 1; -1, 0]` (`J * J = -1`), the degree-zero rational function
`z = (C I * X 0 * X 1) / (X 0 ^ 2 + X 1 ^ 2)` lies in `invariantField g` while
`X 0 / X 1 ∉ invariantField g`. -/
theorem invariantField_complex_quaternion_witness :
    let _ := Classical.decEq (ℂ ≃ₐ[ℝ] ℂ)
    let J : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℂ), 1; -1, 0] (by norm_num)
    let g : (ℂ ≃ₐ[ℝ] ℂ) → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
      fun σ ↦ if σ = 1 then 1 else J
    (⟨(algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ))
        (MvPolynomial.C Complex.I * MvPolynomial.X 0 * MvPolynomial.X 1)) /
      (algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ))
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)),
      div_mem_degZeroSubfield
        (((MvPolynomial.isHomogeneous_C (Fin 2) Complex.I).mul
            (MvPolynomial.isHomogeneous_X ℂ 0)).mul
          (MvPolynomial.isHomogeneous_X ℂ 1))
        (((MvPolynomial.isHomogeneous_X ℂ 0).pow 2).add
          ((MvPolynomial.isHomogeneous_X ℂ 1).pow 2))
        (by
          intro h0
          have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦
            p.coeff (Finsupp.single 0 2)) h0
          have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 2 := by
            intro h
            have h0' := DFunLike.congr_fun h 0
            simp at h0'
          simp [MvPolynomial.coeff_X_pow, hne] at hcoeff)⟩ :
      degZeroSubfield (Fin 2) ℂ) ∈ invariantField g ∧
    (⟨algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ))
        (MvPolynomial.X 0) /
      algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ))
        (MvPolynomial.X 1),
      X_div_X_mem_degZeroSubfield 0 1⟩ : degZeroSubfield (Fin 2) ℂ) ∉ invariantField g := by
  classical
  dsimp only
  set J : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℂ), 1; -1, 0] (by norm_num)
  let g : (ℂ ≃ₐ[ℝ] ℂ) → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    fun σ ↦ if σ = 1 then 1 else J
  have hre_im : ∀ (τ : ℂ ≃ₐ[ℝ] ℂ) (x : ℂ),
      τ x = (x.re : ℂ) + (x.im : ℂ) * τ Complex.I := by
    intro τ x
    have hx : algebraMap ℝ ℂ x.re + algebraMap ℝ ℂ x.im * Complex.I = x := by
      simp [Complex.coe_algebraMap, Complex.re_add_im]
    calc
      τ x = τ (algebraMap ℝ ℂ x.re + algebraMap ℝ ℂ x.im * Complex.I) := congrArg τ hx.symm
      _ = algebraMap ℝ ℂ x.re + algebraMap ℝ ℂ x.im * τ Complex.I := by
        rw [map_add, map_mul, τ.commutes, τ.commutes]
      _ = (x.re : ℂ) + (x.im : ℂ) * τ Complex.I := by
        simp [Complex.coe_algebraMap]
  have hgal_cases : ∀ σ : ℂ ≃ₐ[ℝ] ℂ, σ = 1 ∨ σ = Complex.conjAe := by
    intro σ
    have hI : (σ Complex.I) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hpm : σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := by
      have hfac : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
        linear_combination hI - Complex.I_sq
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · left; linear_combination hsub
      · right; linear_combination hadd
    rcases hpm with hpos | hneg
    · left
      ext x
      rw [hre_im σ x, hpos, Complex.re_add_im, AlgEquiv.one_apply]
    · right
      ext x
      have hc : Complex.conjAe Complex.I = -Complex.I := by
        change (starRingEnd ℂ) Complex.I = -Complex.I
        exact Complex.conj_I
      rw [hre_im σ x, hre_im Complex.conjAe x, hneg, hc]
  have hconj_ne : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := by
    intro h
    have hI : Complex.conjAe Complex.I = (1 : ℂ ≃ₐ[ℝ] ℂ) Complex.I :=
      DFunLike.congr_fun h Complex.I
    have hI' : -Complex.I = Complex.I := by
      change (starRingEnd ℂ) Complex.I = Complex.I at hI
      simpa [Complex.conj_I] using hI
    have hI0 : (2 : ℂ) * Complex.I = 2 * 0 := by linear_combination -hI'
    exact Complex.I_ne_zero (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hI0)
  have hJ0 : twistedPolyEquiv (Complex.conjAe.toRingEquiv) J (MvPolynomial.X 0) =
      -MvPolynomial.X 1 := by
    rw [twistedPolyEquiv_X, Fin.sum_univ_two]
    simp [J]
  have hJ1 : twistedPolyEquiv (Complex.conjAe.toRingEquiv) J (MvPolynomial.X 1) =
      MvPolynomial.X 0 := by
    rw [twistedPolyEquiv_X, Fin.sum_univ_two]
    simp [J]
  refine ⟨fun σ ↦ ?_, fun hmem ↦ ?_⟩
  · rcases hgal_cases σ with rfl | rfl
    · have h1 : (1 : ℂ ≃ₐ[ℝ] ℂ).toRingEquiv = RingEquiv.refl ℂ := by ext x; rfl
      have hg1 : g 1 = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      change twistedDegZeroEquiv (1 : ℂ ≃ₐ[ℝ] ℂ).toRingEquiv (g 1) _ = _
      rw [h1, hg1, twistedDegZeroEquiv_refl_one, RingEquiv.refl_apply]
    · apply Subtype.ext
      have hg : g Complex.conjAe = J := ite_eq_right_iff.mpr fun h ↦ absurd h hconj_ne
      change (twistedDegZeroEquiv Complex.conjAe.toRingEquiv (g Complex.conjAe) _ :
        FractionRing (MvPolynomial (Fin 2) ℂ)) = _
      rw [hg]
      simp only [coe_twistedDegZeroEquiv_apply, twistedFracRingEquiv_div,
        twistedFracRingEquiv_algebraMap, map_add, map_mul, map_pow, twistedPolyEquiv_C, hJ0, hJ1]
      have hconjI : Complex.conjAe.toRingEquiv Complex.I = -Complex.I := by
        change (starRingEnd ℂ) Complex.I = -Complex.I
        exact Complex.conj_I
      rw [hconjI]
      congr 1
      · simp only [map_neg]
        ring
      · simp only [map_neg]
        ring
  · have hg : g Complex.conjAe = J := ite_eq_right_iff.mpr fun h ↦ absurd h hconj_ne
    have hstep := congrArg (fun z : degZeroSubfield (Fin 2) ℂ ↦
      (z : FractionRing (MvPolynomial (Fin 2) ℂ))) (hmem Complex.conjAe)
    change twistedFracRingEquiv Complex.conjAe.toRingEquiv (g Complex.conjAe)
      (algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ))
        (MvPolynomial.X 0) /
      algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ))
        (MvPolynomial.X 1)) = _ at hstep
    rw [hg, twistedFracRingEquiv_div, twistedFracRingEquiv_algebraMap,
      twistedFracRingEquiv_algebraMap, hJ0, hJ1, map_neg] at hstep
    let F := FractionRing (MvPolynomial (Fin 2) ℂ)
    let ι := algebraMap (MvPolynomial (Fin 2) ℂ) F
    have hX0 : ι (MvPolynomial.X (0 : Fin 2)) ≠ 0 :=
      mt IsFractionRing.to_map_eq_zero_iff.mp (MvPolynomial.X_ne_zero 0)
    have hX1 : ι (MvPolynomial.X (1 : Fin 2)) ≠ 0 :=
      mt IsFractionRing.to_map_eq_zero_iff.mp (MvPolynomial.X_ne_zero 1)
    have hmul : (-(ι (MvPolynomial.X 1))) * ι (MvPolynomial.X 1) =
        ι (MvPolynomial.X 0) * ι (MvPolynomial.X 0) := by
      calc
        (-(ι (MvPolynomial.X 1))) * ι (MvPolynomial.X 1) =
            ((-(ι (MvPolynomial.X 1))) / ι (MvPolynomial.X 0)) *
              (ι (MvPolynomial.X 0) * ι (MvPolynomial.X 1)) := by
          field_simp [hX0]
        _ = (ι (MvPolynomial.X 0) / ι (MvPolynomial.X 1)) *
              (ι (MvPolynomial.X 0) * ι (MvPolynomial.X 1)) := by
          rw [hstep]
        _ = ι (MvPolynomial.X 0) * ι (MvPolynomial.X 0) := by
          field_simp [hX1]
    have hcrossF : ι (-(MvPolynomial.X 1 ^ 2)) = ι (MvPolynomial.X 0 ^ 2) := by
      simpa only [ι, map_neg, map_pow, map_mul, sq, neg_mul] using hmul
    have hcross : -(MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ 2 =
        MvPolynomial.X 0 ^ 2 := IsFractionRing.injective _ _ hcrossF
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦
      p.coeff (Finsupp.single 0 2)) hcross
    have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 2 := by
      intro h
      have h0' := DFunLike.congr_fun h 0
      simp at h0'
    simp [MvPolynomial.coeff_X_pow, hne] at hcoeff

end Witnesses

end TwistedMvPolynomial
