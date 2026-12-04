module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneDiskRigidity
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneRentschler

/-!
# Sathaye's Polynomial Ring Criterion Over a DVR

This module proves Sathaye's Theorem (Invent. Math. 74, 1983) over a discrete valuation ring `V`
with fraction field `K` and characteristic-zero residue field `κ`:

If `B` is a flat, finite-type `V`-algebra whose generic fiber `K ⊗[V] B` is isomorphic over `K` to
`K[X_0, X_1]` and whose closed fiber `κ ⊗[V] B` is isomorphic over `κ` to `κ[X_0, X_1]`, then
`B ≃ₐ[V] V[X_0, X_1]`.
-/

namespace Polynomial.PlaneFibration

open scoped Polynomial TensorProduct

section Helpers

/-- Canonical `R`-algebra equivalence `R[X_0, X_1] ≃ₐ[R] R[X][Y]` sending `X 0 ↦ C X` and
`X 1 ↦ X`. -/
private noncomputable def mvFinTwoEquivIterPoly (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X] :=
  let fwd : MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  let bwd : R[X][X] →ₐ[R] MvPolynomial (Fin 2) R :=
    ((Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R)).restrictScalars
      R).comp (Polynomial.mapAlgHom (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) :
        MvPolynomial (Fin 2) R)))
  have hbwd_X : bwd Polynomial.X = MvPolynomial.X 1 := by
    simp [bwd]
  have hbwd_C : ∀ a : R[X], bwd (Polynomial.C a) =
      Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) a := by
    intro a; simp [bwd]
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply AlgHom.ext
      intro P
      change fwd (bwd P) = P
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          hbwd_X, hbwd_C]
        have hX : fwd (MvPolynomial.X 1) = Polynomial.X := by simp [fwd]
        have hC : fwd (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) a) = Polynomial.C a := by
          induction a using Polynomial.induction_on' with
          | add p q hp hq => simp only [map_add, hp, hq]
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, map_mul, map_pow, fwd.commutes]
            have h0 : fwd (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by simp [fwd]
            rw [h0, map_mul, map_pow]; rfl
        rw [hX, hC])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change bwd (fwd (MvPolynomial.X 0)) = MvPolynomial.X 0
        have h0 : fwd (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by simp [fwd]
        rw [h0, hbwd_C, Polynomial.aeval_X]
      · change bwd (fwd (MvPolynomial.X 1)) = MvPolynomial.X 1
        have h1 : fwd (MvPolynomial.X 1) = Polynomial.X := by simp [fwd]
        rw [h1, hbwd_X])

private lemma mvFinTwoEquivIterPoly_X_zero (R : Type*) [CommRing R] :
    mvFinTwoEquivIterPoly R (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [mvFinTwoEquivIterPoly]

private lemma mvFinTwoEquivIterPoly_X_one (R : Type*) [CommRing R] :
    mvFinTwoEquivIterPoly R (MvPolynomial.X 1) = Polynomial.X := by
  simp [mvFinTwoEquivIterPoly]

private lemma mvFinTwoEquivIterPoly_C (R : Type*) [CommRing R] (r : R) :
    mvFinTwoEquivIterPoly R (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

/-- Local 2×2 Jacobian determinant on `MvPolynomial (Fin 2) F`. -/
private noncomputable def jac {F : Type*} [CommRing F]
    (f g : MvPolynomial (Fin 2) F) : MvPolynomial (Fin 2) F :=
  MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 g -
    MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 g

private lemma jac_comp {F : Type*} [CommRing F]
    (σ : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F)
    (f g : MvPolynomial (Fin 2) F) :
    jac (σ f) (σ g) = σ (jac f g) * jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) := by
  rw [jac, jac, jac, MvPolynomial.pderiv_algHom, MvPolynomial.pderiv_algHom,
    MvPolynomial.pderiv_algHom, MvPolynomial.pderiv_algHom]
  simp only [Fin.sum_univ_two, map_sub, map_mul]
  ring

private lemma exists_jac_eq_C_ne_zero {F : Type*} [Field F]
    (σ : MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F) :
    ∃ u : F, u ≠ 0 ∧ jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) = MvPolynomial.C u := by
  have h1 : jac (σ.symm (σ (MvPolynomial.X 0))) (σ.symm (σ (MvPolynomial.X 1))) = 1 := by
    simp [jac]
  have hcomp := jac_comp σ.symm.toAlgHom (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1))
  simp only [AlgEquiv.coe_toAlgHom] at hcomp
  rw [h1] at hcomp
  have hisu_symm : IsUnit (σ.symm (jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)))) :=
    IsUnit.of_mul_eq_one _ hcomp.symm
  have hisu_iter : IsUnit ((mvFinTwoEquivIterPoly F)
      (σ.symm (jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1))))) :=
    hisu_symm.map (mvFinTwoEquivIterPoly F).toRingHom
  obtain ⟨q, hqu, hqeq⟩ := Polynomial.isUnit_iff.mp hisu_iter
  obtain ⟨u, hu, hueq⟩ := Polynomial.isUnit_iff.mp hqu
  have hsymm : σ.symm (jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1))) = MvPolynomial.C u := by
    apply (mvFinTwoEquivIterPoly F).injective
    rw [← hqeq, ← hueq, mvFinTwoEquivIterPoly_C]
  refine ⟨u, hu.ne_zero, ?_⟩
  apply σ.symm.injective
  rw [hsymm, ← MvPolynomial.algebraMap_eq, σ.symm.commutes]

/-- Scaling automorphism `X 0 ↦ C a * X 0`, `X 1 ↦ C b * X 1` of `MvPolynomial (Fin 2) F`. -/
private noncomputable def scaleAut {F : Type*} [CommRing F] (a b : Fˣ) :
    MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.C (a : F) * MvPolynomial.X 0,
      MvPolynomial.C (b : F) * MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.C (↑a⁻¹ : F) * MvPolynomial.X 0,
      MvPolynomial.C (↑b⁻¹ : F) * MvPolynomial.X 1])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [← mul_assoc, ← MvPolynomial.C_mul]
      · simp [← mul_assoc, ← MvPolynomial.C_mul])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [← mul_assoc, ← MvPolynomial.C_mul]
      · simp [← mul_assoc, ← MvPolynomial.C_mul])

/-- Elementary shear-and-scale automorphism `X 0 ↦ C u * (X 0 - H(X 1))`, `X 1 ↦ X 1`. -/
private noncomputable def shiftScaleAut {F : Type*} [CommRing F] (u : Fˣ) (H : F[X]) :
    MvPolynomial (Fin 2) F ≃ₐ[F] MvPolynomial (Fin 2) F :=
  let fwd : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
    MvPolynomial.aeval ![MvPolynomial.C (u : F) *
      (MvPolynomial.X 0 - Polynomial.aeval (MvPolynomial.X 1) H), MvPolynomial.X 1]
  let bwd : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F :=
    MvPolynomial.aeval ![MvPolynomial.C (↑u⁻¹ : F) * MvPolynomial.X 0 +
      Polynomial.aeval (MvPolynomial.X 1) H, MvPolynomial.X 1]
  have hfwd_H : fwd (Polynomial.aeval (MvPolynomial.X 1) H) =
      Polynomial.aeval (MvPolynomial.X 1) H := by
    rw [← Polynomial.aeval_algHom_apply]; simp [fwd]
  have hbwd_H : bwd (Polynomial.aeval (MvPolynomial.X 1) H) =
      Polynomial.aeval (MvPolynomial.X 1) H := by
    rw [← Polynomial.aeval_algHom_apply]; simp [bwd]
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change fwd (bwd (MvPolynomial.X 0)) = MvPolynomial.X 0
        have hb0 : bwd (MvPolynomial.X 0) = MvPolynomial.C (↑u⁻¹ : F) * MvPolynomial.X 0 +
            Polynomial.aeval (MvPolynomial.X 1) H := by simp [bwd]
        have hf0 : fwd (MvPolynomial.X 0) = MvPolynomial.C (u : F) *
            (MvPolynomial.X 0 - Polynomial.aeval (MvPolynomial.X 1) H) := by simp [fwd]
        rw [hb0, map_add, map_mul, ← MvPolynomial.algebraMap_eq, fwd.commutes,
          MvPolynomial.algebraMap_eq, hf0, hfwd_H, ← mul_assoc, ← MvPolynomial.C_mul,
          Units.inv_mul, MvPolynomial.C_1, one_mul, sub_add_cancel]
      · simp [fwd, bwd])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change bwd (fwd (MvPolynomial.X 0)) = MvPolynomial.X 0
        have hf0 : fwd (MvPolynomial.X 0) = MvPolynomial.C (u : F) *
            (MvPolynomial.X 0 - Polynomial.aeval (MvPolynomial.X 1) H) := by simp [fwd]
        have hb0 : bwd (MvPolynomial.X 0) = MvPolynomial.C (↑u⁻¹ : F) * MvPolynomial.X 0 +
            Polynomial.aeval (MvPolynomial.X 1) H := by simp [bwd]
        rw [hf0, map_mul, map_sub, ← MvPolynomial.algebraMap_eq, bwd.commutes,
          MvPolynomial.algebraMap_eq, hb0, hbwd_H, add_sub_cancel_right, ← mul_assoc,
          ← MvPolynomial.C_mul, Units.mul_inv, MvPolynomial.C_1, one_mul]
      · simp [fwd, bwd])

private lemma shiftScaleAut_X_zero {F : Type*} [CommRing F] (u : Fˣ) (H : F[X]) :
    shiftScaleAut u H (MvPolynomial.X 0) =
      MvPolynomial.C (u : F) * (MvPolynomial.X 0 - Polynomial.aeval (MvPolynomial.X 1) H) := by
  simp [shiftScaleAut]

private lemma shiftScaleAut_X_one {F : Type*} [CommRing F] (u : Fˣ) (H : F[X]) :
    shiftScaleAut u H (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [shiftScaleAut]

private lemma pderiv_zero_aeval_X_one {F : Type*} [CommRing F] (H : F[X]) :
    MvPolynomial.pderiv (0 : Fin 2)
      (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) H) = 0 := by
  induction H using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (by decide)]
    simp

private lemma jac_shiftScaleAut {F : Type*} [CommRing F] (u : Fˣ) (H : F[X]) :
    jac (shiftScaleAut u H (MvPolynomial.X 0)) (shiftScaleAut u H (MvPolynomial.X 1)) =
      MvPolynomial.C (u : F) := by
  rw [jac, shiftScaleAut_X_zero, shiftScaleAut_X_one, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide), mul_one, mul_zero, sub_zero,
    MvPolynomial.pderiv_C_mul, map_sub, MvPolynomial.pderiv_X_self, pderiv_zero_aeval_X_one,
    sub_zero, mul_one]

/-- Over a domain `D`, composition with a nonconstant polynomial `q ∈ D[X]` is injective. -/
private lemma polynomial_comp_injective {D : Type*} [CommRing D] [IsDomain D] {q : D[X]}
    (hq : 0 < q.natDegree) : Function.Injective (fun p : D[X] ↦ p.comp q) := by
  intro p₁ p₂ h
  dsimp only at h
  have hsub : (p₁ - p₂).comp q = 0 := by rw [Polynomial.sub_comp, h, sub_self]
  by_contra hne
  have hsub_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : ((p₁ - p₂).comp q).natDegree = (p₁ - p₂).natDegree * q.natDegree :=
    Polynomial.natDegree_comp
  rw [hsub, Polynomial.natDegree_zero] at hdeg
  have hd0 : (p₁ - p₂).natDegree = 0 := by
    rcases mul_eq_zero.mp hdeg.symm with h0 | h0
    · exact h0
    · omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
  rw [hC, Polynomial.C_comp] at hsub
  exact hsub_ne (by rw [hC, hsub])

/-- Over a field `κ`, if `f ∈ κ[X_0, X_1]` is nonconstant, then `p ↦ aeval f p` is injective on
`κ[X]`. -/
private lemma aeval_poly_injective_of_not_C {κ : Type*} [Field κ]
    {f : MvPolynomial (Fin 2) κ} (hf : ∀ c : κ, f ≠ MvPolynomial.C c) :
    Function.Injective (Polynomial.aeval f : κ[X] →ₐ[κ] MvPolynomial (Fin 2) κ) := by
  let e := mvFinTwoEquivIterPoly κ
  set F : κ[X][X] := e f
  have hcomp_eq : ∀ p : κ[X], e (Polynomial.aeval f p) = (p.map Polynomial.C).comp F := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, Polynomial.map_add, Polynomial.add_comp, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, MvPolynomial.algebraMap_eq, map_mul, map_pow,
        mvFinTwoEquivIterPoly_C, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
  intro p₁ p₂ h
  have he := congr_arg e h
  rw [hcomp_eq, hcomp_eq] at he
  by_cases hF : 0 < F.natDegree
  · exact Polynomial.map_injective Polynomial.C Polynomial.C_injective
      (polynomial_comp_injective hF he)
  · set f₀ : κ[X] := F.coeff 0
    have hFC : F = Polynomial.C f₀ :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hF)
    have hf₀_pos : 0 < f₀.natDegree := by
      by_contra h0
      have hf₀C : f₀ = Polynomial.C (f₀.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
      apply hf (f₀.coeff 0)
      apply e.injective
      change F = e (MvPolynomial.C (f₀.coeff 0))
      rw [mvFinTwoEquivIterPoly_C, hFC]
      exact congr_arg Polynomial.C hf₀C
    have hCcomp : ∀ p : κ[X], (p.map Polynomial.C).comp (Polynomial.C f₀) =
        Polynomial.C (p.comp f₀) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [Polynomial.map_add, Polynomial.add_comp, ha, hb, Polynomial.add_comp, map_add]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow]
    rw [hFC, hCcomp, hCcomp] at he
    exact polynomial_comp_injective hf₀_pos (Polynomial.C_injective he)

/-- Over a characteristic-zero field `κ`, if a `κ`-derivation `D` satisfies `D f = 0`, `D g = 1`,
and `f` is nonconstant, then `aeval ![f, g]` is injective on `κ[X_0, X_1]`. -/
private lemma aeval_injective_of_deriv_zero_one {κ : Type*} [Field κ] [CharZero κ]
    (D : Derivation κ (MvPolynomial (Fin 2) κ) (MvPolynomial (Fin 2) κ))
    {f g : MvPolynomial (Fin 2) κ} (hDf : D f = 0) (hDg : D g = 1)
    (hf : ∀ c : κ, f ≠ MvPolynomial.C c) :
    Function.Injective (MvPolynomial.aeval ![f, g] :
      MvPolynomial (Fin 2) κ →ₐ[κ] MvPolynomial (Fin 2) κ) := by
  let e := mvFinTwoEquivIterPoly κ
  let ev : κ[X][X] →+* MvPolynomial (Fin 2) κ :=
    Polynomial.eval₂RingHom (Polynomial.aeval f).toRingHom g
  have hev_eq : ∀ P : MvPolynomial (Fin 2) κ,
      MvPolynomial.aeval ![f, g] P = ev (e P) := by
    intro P
    have hhom : (MvPolynomial.aeval ![f, g] :
        MvPolynomial (Fin 2) κ →ₐ[κ] MvPolynomial (Fin 2) κ).toRingHom =
        ev.comp e.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change MvPolynomial.aeval ![f, g] (MvPolynomial.C c) = ev (e (MvPolynomial.C c))
        rw [MvPolynomial.aeval_C, mvFinTwoEquivIterPoly_C]
        simp [ev, MvPolynomial.algebraMap_eq]
      · intro i
        fin_cases i
        · simp [ev, e, mvFinTwoEquivIterPoly_X_zero]
        · simp [ev, e, mvFinTwoEquivIterPoly_X_one]
    exact RingHom.congr_fun hhom P
  have hD_aeval_f : ∀ p : κ[X], D (Polynomial.aeval f p) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, D.leibniz, D.map_algebraMap, smul_zero, add_zero, D.leibniz_pow]
      simp [hDf]
  have hD_ev : ∀ Q : κ[X][X], D (ev Q) = ev Q.derivative := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, Polynomial.derivative_add, map_add, ha, hb]
    | monomial n p =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hevC : ev (Polynomial.C p) = Polynomial.aeval f p := by simp [ev]
      have hevX : ev Polynomial.X = g := by simp [ev]
      rw [hevC, hevX, D.leibniz, hD_aeval_f, smul_zero, add_zero, D.leibniz_pow, hDg,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X_pow, map_mul, map_mul, hevC, map_pow, hevX, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one, map_natCast]
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    by_contra hQne
    suffices h : ∀ d : ℕ, ∀ Q : κ[X][X], Q.natDegree = d → Q ≠ 0 → ev Q = 0 → False from
      h Q.natDegree Q rfl hQne hQ
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro Q hd hQ0 hev0
      by_cases hd0 : d = 0
      · have hQC : Q = Polynomial.C (Q.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hd0)
        rw [hQC] at hev0 hQ0
        have hpeq : Polynomial.aeval f (Q.coeff 0) = 0 := by simpa [ev] using hev0
        have hq0 : Q.coeff 0 = 0 :=
          aeval_poly_injective_of_not_C hf (hpeq.trans (map_zero _).symm)
        exact hQ0 (by rw [hq0, map_zero])
      · have hdpos : 0 < Q.natDegree := by omega
        have hderiv_ne : Q.derivative ≠ 0 := by
          intro h0
          have hcoeff := congr_arg (fun r : κ[X][X] ↦ r.coeff (Q.natDegree - 1)) h0
          rw [Polynomial.coeff_zero, Polynomial.coeff_derivative,
            Nat.sub_add_cancel hdpos] at hcoeff
          have hsub : ((Q.natDegree - 1 : ℕ) : κ[X]) + 1 = (Q.natDegree : κ[X]) := by
            exact_mod_cast Nat.sub_add_cancel hdpos
          rw [hsub] at hcoeff
          have hcast_ne : ((Q.natDegree : ℕ) : κ[X]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
          exact mul_ne_zero hlc hcast_ne hcoeff
        have hderiv_lt : Q.derivative.natDegree < d := by
          rw [← hd]
          exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le Q) (Nat.sub_lt hdpos Nat.one_pos)
        exact ih _ hderiv_lt Q.derivative rfl hderiv_ne (by rw [← hD_ev, hev0, map_zero])
  intro P₁ P₂ h
  exact e.injective (hev_inj (by rw [← hev_eq, ← hev_eq, h]))

/-- Lifting a polynomial `h ∈ κ[X]` along a surjective ring hom `res : V →+* κ`. -/
private lemma exists_poly_map_eq {V κ : Type*} [CommRing V] [CommRing κ]
    {res : V →+* κ} (hres : Function.Surjective res) (h : κ[X]) :
    ∃ H : V[X], H.map res = h := by
  induction h using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨A, rfl⟩ := ha; obtain ⟨B, rfl⟩ := hb
    exact ⟨A + B, Polynomial.map_add res⟩
  | monomial n c =>
    obtain ⟨v, rfl⟩ := hres c
    exact ⟨Polynomial.monomial n v, Polynomial.map_monomial res⟩

/-- Clearing denominators in `K` by a power of the uniformizer `π` of a DVR `V`. -/
private lemma exists_pow_mul_eq_algebraMap {V K : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    {π : V} (hπ : Irreducible π) (x : K) :
    ∃ (m : ℕ) (v : V), algebraMap V K (π ^ m) * x = algebraMap V K v := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V) x
  obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) hπ
  refine ⟨m, a * (u⁻¹ : Vˣ), ?_⟩
  have hu0 : algebraMap V K (u : V) ≠ 0 :=
    fun h ↦ u.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
  have hπm0 : algebraMap V K (π ^ m) ≠ 0 :=
    fun h ↦ pow_ne_zero m hπ.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
  rw [map_mul, map_mul, mul_div_assoc', div_eq_iff (mul_ne_zero hu0 hπm0)]
  have hu_inv : algebraMap V K (↑u⁻¹ : V) * algebraMap V K (u : V) = 1 := by
    rw [← map_mul]; simp
  calc algebraMap V K (π ^ m) * algebraMap V K a
      = algebraMap V K a * (algebraMap V K (↑u⁻¹ : V) * algebraMap V K (u : V)) *
          algebraMap V K (π ^ m) := by rw [hu_inv, mul_one, mul_comm]
    _ = algebraMap V K a * algebraMap V K (↑u⁻¹ : V) *
          (algebraMap V K (u : V) * algebraMap V K (π ^ m)) := by ring

/-- Clearing denominators of a bivariate polynomial `Q ∈ K[X_0, X_1]` by a power of `π`. -/
private lemma exists_pow_mul_mvPoly_eq_map {V K : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    {π : V} (hπ : Irreducible π) (Q : MvPolynomial (Fin 2) K) :
    ∃ (m : ℕ) (P : MvPolynomial (Fin 2) V),
      MvPolynomial.C (algebraMap V K (π ^ m)) * Q = MvPolynomial.map (algebraMap V K) P := by
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m₁, P₁, hP₁⟩ := hp
    obtain ⟨m₂, P₂, hP₂⟩ := hq
    refine ⟨m₁ + m₂, MvPolynomial.C (π ^ m₂) * P₁ + MvPolynomial.C (π ^ m₁) * P₂, ?_⟩
    rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, ← hP₁, ← hP₂, mul_add]
    have hpow : (MvPolynomial.C (algebraMap V K (π ^ (m₁ + m₂))) : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (algebraMap V K (π ^ m₂)) * MvPolynomial.C (algebraMap V K (π ^ m₁)) := by
      rw [← MvPolynomial.C_mul, ← map_mul, ← pow_add, add_comm]
    rw [hpow]; ring
  | monomial d c =>
    obtain ⟨m, v, hv⟩ := exists_pow_mul_eq_algebraMap hπ c
    refine ⟨m, MvPolynomial.monomial d v, ?_⟩
    rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial, hv]

/-- Invert a degree-1 polynomial `p ∈ κ[X]`: produces `lin ∈ κ[X]` with `lin.comp p = X`. -/
private lemma exists_comp_eq_X_of_natDegree_eq_one {κ : Type*} [Field κ] {p : κ[X]}
    (hp : p.natDegree = 1) : ∃ lin : κ[X], lin.comp p = Polynomial.X := by
  set a := p.coeff 1
  set b := p.coeff 0
  have hp_lin : p = Polynomial.C a * Polynomial.X + Polynomial.C b :=
    Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hp))
  have ha_ne0 : a ≠ 0 := by
    have hlc : p.leadingCoeff = a := by rw [Polynomial.leadingCoeff, hp]
    rw [← hlc]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hp; omega)
  refine ⟨Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b), ?_⟩
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp, hp_lin, add_sub_cancel_right, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ ha_ne0, Polynomial.C_1, one_mul]

end Helpers

section SubalgebraLemmas

/-- Every scalar `C c ∈ A` belongs to `V` whenever `A` has a residue map vanishing on `π`. -/
private lemma mem_range_algebraMap_of_C_mem
    {V K κ R' : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field κ] [CommRing R'] [Nontrivial R'] [Algebra κ R']
    {π : V} (hπ : Irreducible π) {res : V →+* κ} (hker : RingHom.ker res = Ideal.span {π})
    {A : Subalgebra V (MvPolynomial (Fin 2) K)}
    (ρ : A →+* R') (hρ_alg : ∀ v : V, ρ (algebraMap V A v) = algebraMap κ R' (res v))
    {c : K} (hc : MvPolynomial.C c ∈ A) :
    ∃ v : V, algebraMap V K v = c := by
  by_cases hc0 : c = 0
  · exact ⟨0, by simp [hc0]⟩
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := V) c
  have ha0 : a ≠ 0 := fun h0 ↦ hc0 (by rw [← hab, h0, map_zero, zero_div])
  obtain ⟨ma, ua, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  obtain ⟨mb, ub, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) hπ
  have hub0 : algebraMap V K (ub : V) ≠ 0 :=
    fun h ↦ ub.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
  have hπ0 : algebraMap V K π ≠ 0 :=
    fun h ↦ hπ.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
  have hub_inv : algebraMap V K (↑ub⁻¹ : V) * algebraMap V K (ub : V) = 1 := by
    rw [← map_mul]; simp
  by_cases hle : mb ≤ ma
  · refine ⟨(ua * ub⁻¹ : Vˣ) * π ^ (ma - mb), ?_⟩
    rw [← hab]
    simp only [map_mul, map_pow, Units.val_mul]
    rw [eq_div_iff (mul_ne_zero hub0 (pow_ne_zero mb hπ0))]
    have hpow : (algebraMap V K π) ^ (ma - mb) * (algebraMap V K π) ^ mb =
        (algebraMap V K π) ^ ma := by rw [← pow_add, Nat.sub_add_cancel hle]
    calc algebraMap V K (ua : V) * algebraMap V K (↑ub⁻¹ : V) * (algebraMap V K π) ^ (ma - mb) *
            (algebraMap V K (ub : V) * (algebraMap V K π) ^ mb)
        = algebraMap V K (ua : V) * (algebraMap V K (↑ub⁻¹ : V) * algebraMap V K (ub : V)) *
            ((algebraMap V K π) ^ (ma - mb) * (algebraMap V K π) ^ mb) := by ring
      _ = algebraMap V K (ua : V) * (algebraMap V K π) ^ ma := by rw [hub_inv, hpow, mul_one]
  · exfalso
    have hlt : ma < mb := Nat.lt_of_not_le hle
    have hmul : algebraMap V K (π ^ (mb - ma)) * c = algebraMap V K ((ua * ub⁻¹ : Vˣ) : V) := by
      rw [← hab, mul_div_assoc']
      simp only [map_mul, map_pow, Units.val_mul]
      rw [div_eq_iff (mul_ne_zero hub0 (pow_ne_zero mb hπ0))]
      have hpow : (algebraMap V K π) ^ (mb - ma) * (algebraMap V K π) ^ ma =
          (algebraMap V K π) ^ mb := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
      calc (algebraMap V K π) ^ (mb - ma) * (algebraMap V K (ua : V) * (algebraMap V K π) ^ ma)
          = algebraMap V K (ua : V) * (algebraMap V K (↑ub⁻¹ : V) * algebraMap V K (ub : V)) *
              ((algebraMap V K π) ^ (mb - ma) * (algebraMap V K π) ^ ma) := by
                rw [hub_inv, mul_one]; ring
        _ = algebraMap V K (ua : V) * algebraMap V K (↑ub⁻¹ : V) *
              (algebraMap V K (ub : V) * (algebraMap V K π) ^ mb) := by rw [hpow]; ring
    have hEqA : algebraMap V A (π ^ (mb - ma)) * ⟨MvPolynomial.C c, hc⟩ =
        algebraMap V A ((ua * ub⁻¹ : Vˣ) : V) := Subtype.ext (by
      change MvPolynomial.C (algebraMap V K (π ^ (mb - ma))) * MvPolynomial.C c =
        MvPolynomial.C (algebraMap V K ((ua * ub⁻¹ : Vˣ) : V))
      rw [← MvPolynomial.C_mul, hmul])
    have hρEq := congr_arg ρ hEqA
    rw [map_mul, hρ_alg, hρ_alg, map_pow] at hρEq
    have hresπ : res π = 0 := by rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
    rw [hresπ, zero_pow (by omega), map_zero, zero_mul] at hρEq
    exact (((ua * ub⁻¹).isUnit.map res).map (algebraMap κ R')).ne_zero hρEq.symm

/-- For any `K`-derivation `D` on `K[X_0, X_1]`, some power `π^N` clears denominators for `D` on
any finite-type `V`-subalgebra `A ⊆ K[X_0, X_1]` spanning `K[X_0, X_1]`. -/
private lemma exists_pow_mul_deriv_mem
    {V K : Type*} [CommRing V] [Field K] [Algebra V K] {π : V}
    (A : Subalgebra V (MvPolynomial (Fin 2) K)) [Algebra.FiniteType V A]
    (hspan : ∀ P : MvPolynomial (Fin 2) K,
      ∃ m : ℕ, MvPolynomial.C (algebraMap V K (π ^ m)) * P ∈ A)
    (D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) :
    ∃ N : ℕ, ∀ a ∈ A, MvPolynomial.C (algebraMap V K (π ^ N)) * D a ∈ A := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType V A›.out
  let kFn : A → ℕ := fun a ↦ Classical.choose (hspan (D a.1))
  have hkFn : ∀ a : A, MvPolynomial.C (algebraMap V K (π ^ kFn a)) * D a.1 ∈ A :=
    fun a ↦ Classical.choose_spec (hspan (D a.1))
  let N : ℕ := s.sup kFn
  refine ⟨N, ?_⟩
  let S : Subalgebra V A :=
    { carrier := {a : A | MvPolynomial.C (algebraMap V K (π ^ N)) * D a.1 ∈ A}
      mul_mem' := fun {a b} ha hb ↦ by
        change MvPolynomial.C (algebraMap V K (π ^ N)) * D (a.1 * b.1) ∈ A
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
        have h1 : MvPolynomial.C (algebraMap V K (π ^ N)) * (a.1 * D b.1) =
            a.1 * (MvPolynomial.C (algebraMap V K (π ^ N)) * D b.1) := by ring
        have h2 : MvPolynomial.C (algebraMap V K (π ^ N)) * (b.1 * D a.1) =
            b.1 * (MvPolynomial.C (algebraMap V K (π ^ N)) * D a.1) := by ring
        rw [h1, h2]
        exact add_mem (mul_mem a.2 hb) (mul_mem b.2 ha)
      one_mem' := by
        change MvPolynomial.C (algebraMap V K (π ^ N)) * D 1 ∈ A
        simp [D.map_one_eq_zero]
      add_mem' := fun {a b} ha hb ↦ by
        change MvPolynomial.C (algebraMap V K (π ^ N)) * D (a.1 + b.1) ∈ A
        rw [map_add, mul_add]; exact add_mem ha hb
      zero_mem' := by
        change MvPolynomial.C (algebraMap V K (π ^ N)) * D 0 ∈ A; simp
      algebraMap_mem' := fun v ↦ by
        change MvPolynomial.C (algebraMap V K (π ^ N)) * D (MvPolynomial.C (algebraMap V K v)) ∈ A
        rw [← MvPolynomial.algebraMap_eq, D.map_algebraMap, mul_zero]; exact zero_mem A }
  have hs_le : Algebra.adjoin V (s : Set A) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro a ha
    have hpow : π ^ N = π ^ (N - kFn a) * π ^ kFn a := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup ha)]
    change MvPolynomial.C (algebraMap V K (π ^ N)) * D a.1 ∈ A
    rw [hpow, map_mul, map_mul, mul_assoc]
    exact mul_mem (A.algebraMap_mem _) (hkFn a)
  rw [hs] at hs_le
  exact fun a ha ↦ hs_le (show (⟨a, ha⟩ : A) ∈ (⊤ : Subalgebra V A) from trivial)

/-- If `π^{N₀}` clears `pderiv 0` and `pderiv 1` on `A`, then `π^{2 N₀} * jac f g ∈ A`
for `f, g ∈ A`. -/
private lemma C_pow_mul_jac_mem
    {V K : Type*} [CommRing V] [Field K] [Algebra V K] {π : V}
    {A : Subalgebra V (MvPolynomial (Fin 2) K)} {N₀ : ℕ}
    (hN₀ : ∀ a ∈ A, ∀ j : Fin 2, MvPolynomial.C (algebraMap V K (π ^ N₀)) *
      MvPolynomial.pderiv j a ∈ A)
    {f g : MvPolynomial (Fin 2) K} (hf : f ∈ A) (hg : g ∈ A)
    {c : K} (hJ : jac f g = MvPolynomial.C c) :
    MvPolynomial.C (algebraMap V K (π ^ (2 * N₀)) * c) ∈ A := by
  have hEq : (MvPolynomial.C (algebraMap V K (π ^ (2 * N₀)) * c) : MvPolynomial (Fin 2) K) =
      (MvPolynomial.C (algebraMap V K (π ^ N₀)) * MvPolynomial.pderiv 0 f) *
      (MvPolynomial.C (algebraMap V K (π ^ N₀)) * MvPolynomial.pderiv 1 g) -
      (MvPolynomial.C (algebraMap V K (π ^ N₀)) * MvPolynomial.pderiv 1 f) *
      (MvPolynomial.C (algebraMap V K (π ^ N₀)) * MvPolynomial.pderiv 0 g) := by
    rw [MvPolynomial.C_mul, ← hJ, jac]
    have hpow : (MvPolynomial.C (algebraMap V K (π ^ (2 * N₀))) : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (algebraMap V K (π ^ N₀)) * MvPolynomial.C (algebraMap V K (π ^ N₀)) := by
      rw [← MvPolynomial.C_mul, ← map_mul, ← pow_add, two_mul]
    rw [hpow]; ring
  rw [hEq]
  exact sub_mem (mul_mem (hN₀ f hf 0) (hN₀ g hg 1)) (mul_mem (hN₀ f hf 1) (hN₀ g hg 0))

/-- Descend a scaled locally nilpotent `K`-derivation `π^{m₀} δ` on `A` along `ρ : A →+* κ[X, Y]`
to a locally nilpotent `κ`-derivation `Dbar` on `κ[X, Y]`. -/
private lemma exists_descended_derivation
    {V K κ : Type*} [CommRing V] [Field K] [Algebra V K] [Field κ]
    {π : V} {res : V →+* κ} (hres_surj : Function.Surjective res)
    (hker : RingHom.ker res = Ideal.span {π})
    {A : Subalgebra V (MvPolynomial (Fin 2) K)}
    (ρ : A →+* MvPolynomial (Fin 2) κ) (hρ_surj : Function.Surjective ρ)
    (hρ_alg : ∀ v : V, ρ (algebraMap V A v) = MvPolynomial.C (res v))
    (hρ_ker : RingHom.ker ρ = Ideal.span {algebraMap V A π})
    (δ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
    (hδ_ln : δ.IsLocallyNilpotent) (m₀ : ℕ)
    (hm₀ : ∀ a ∈ A, MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a ∈ A) :
    ∃ Dbar : Derivation κ (MvPolynomial (Fin 2) κ) (MvPolynomial (Fin 2) κ),
      Dbar.IsLocallyNilpotent ∧
      ∀ a : A, Dbar (ρ a) = ρ ⟨MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a.1, hm₀ a.1 a.2⟩ := by
  classical
  let DA : Derivation V A A :=
    { toFun := fun a ↦ ⟨MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a.1, hm₀ a.1 a.2⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun v a ↦ Subtype.ext (by
        change MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ (v • a.1) =
          v • (MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a.1)
        have hv : v • a.1 = algebraMap V K v • a.1 := (algebraMap_smul K v a.1).symm
        have hv2 : v • (MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a.1) =
            algebraMap V K v • (MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a.1) :=
          (algebraMap_smul K v _).symm
        rw [hv, hv2, δ.map_smul, Algebra.smul_def, Algebra.smul_def]
        ring)
      map_one_eq_zero' := Subtype.ext (by simp [δ.map_one_eq_zero])
      leibniz' := fun a b ↦ Subtype.ext (by
        change MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ (a.1 * b.1) =
          a.1 * (MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ b.1) +
          b.1 * (MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a.1)
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul]; ring) }
  have hDA_iter : ∀ (k : ℕ) (a : A),
      ((⇑DA)^[k] a : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (algebraMap V K (π ^ (k * m₀))) * (⇑δ)^[k] a.1 := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ihk =>
      intro a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ ((⇑DA)^[k] a).1 = _
      rw [ihk a]
      have hmul_smul : MvPolynomial.C (algebraMap V K (π ^ (k * m₀))) * (⇑δ)^[k] a.1 =
          algebraMap V K (π ^ (k * m₀)) • (⇑δ)^[k] a.1 := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [hmul_smul, δ.map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
        ← mul_assoc, ← MvPolynomial.C_mul, ← map_mul, ← pow_add, Nat.succ_mul, add_comm]
  have hDA_ker : ∀ a b : A, ρ a = ρ b → ρ (DA a) = ρ (DA b) := by
    intro a b hab
    have hmem : a - b ∈ Ideal.span {algebraMap V A π} := by
      rw [← hρ_ker, RingHom.mem_ker, map_sub, hab, sub_self]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hsub : DA a - DA b = algebraMap V A π * DA q := by
      rw [← map_sub, hq, ← Algebra.smul_def, DA.map_smul, Algebra.smul_def]
    have hρ0 : ρ (DA a - DA b) = 0 := by
      rw [hsub, map_mul, hρ_alg]
      have hresπ : res π = 0 := by rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
      rw [hresπ, map_zero, zero_mul]
    exact sub_eq_zero.mp (by rwa [map_sub] at hρ0)
  let Dbar : Derivation κ (MvPolynomial (Fin 2) κ) (MvPolynomial (Fin 2) κ) :=
    { toFun := fun p ↦ ρ (DA (Classical.choose (hρ_surj p)))
      map_add' := fun p q ↦ by
        set a := Classical.choose (hρ_surj p)
        set b := Classical.choose (hρ_surj q)
        have ha : ρ a = p := Classical.choose_spec (hρ_surj p)
        have hb : ρ b = q := Classical.choose_spec (hρ_surj q)
        have hab : ρ (Classical.choose (hρ_surj (p + q))) = ρ (a + b) := by
          rw [Classical.choose_spec (hρ_surj (p + q)), map_add, ha, hb]
        rw [hDA_ker _ _ hab, map_add, map_add]
      map_smul' := fun r p ↦ by
        obtain ⟨v, rfl⟩ := hres_surj r
        set a := Classical.choose (hρ_surj p)
        have ha : ρ a = p := Classical.choose_spec (hρ_surj p)
        have hsm : ρ (Classical.choose (hρ_surj (res v • p))) = ρ (v • a) := by
          rw [Classical.choose_spec (hρ_surj _), Algebra.smul_def, MvPolynomial.algebraMap_eq,
            Algebra.smul_def, map_mul, hρ_alg, ha]
        rw [hDA_ker _ _ hsm, DA.map_smul, Algebra.smul_def, map_mul, hρ_alg, RingHom.id_apply,
          Algebra.smul_def, MvPolynomial.algebraMap_eq]
      map_one_eq_zero' := by
        change ρ (DA (Classical.choose (hρ_surj 1))) = 0
        have h1 : ρ (Classical.choose (hρ_surj 1)) = ρ 1 := by
          rw [Classical.choose_spec (hρ_surj 1), map_one]
        rw [hDA_ker _ _ h1, DA.map_one_eq_zero, map_zero]
      leibniz' := fun p q ↦ by
        set a := Classical.choose (hρ_surj p)
        set b := Classical.choose (hρ_surj q)
        have ha : ρ a = p := Classical.choose_spec (hρ_surj p)
        have hb : ρ b = q := Classical.choose_spec (hρ_surj q)
        change ρ (DA (Classical.choose (hρ_surj (p * q)))) = p • ρ (DA b) + q • ρ (DA a)
        have hmul : ρ (Classical.choose (hρ_surj (p * q))) = ρ (a * b) := by
          rw [Classical.choose_spec (hρ_surj (p * q)), map_mul, ha, hb]
        rw [hDA_ker _ _ hmul, DA.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          ha, hb, smul_eq_mul, smul_eq_mul] }
  have hDbar_rho : ∀ a : A, Dbar (ρ a) = ρ (DA a) := fun a ↦
    hDA_ker _ _ (Classical.choose_spec (hρ_surj (ρ a)))
  have hDbar_iter : ∀ (k : ℕ) (a : A), (⇑Dbar)^[k] (ρ a) = ρ ((⇑DA)^[k] a) := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ihk =>
      intro a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, hDbar_rho]
  refine ⟨Dbar, ?_, hDbar_rho⟩
  rw [Derivation.isLocallyNilpotent_iff]
  intro p
  obtain ⟨a, rfl⟩ := hρ_surj p
  obtain ⟨k, hk⟩ := hδ_ln a.1
  refine ⟨k, ?_⟩
  rw [hDbar_iter]
  have h0 : (⇑DA)^[k] a = 0 := Subtype.ext (by rw [hDA_iter, hk, mul_zero]; rfl)
  rw [h0, map_zero]

end SubalgebraLemmas

section DvrInduction

variable {V K κ : Type*}
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K] [Algebra V K] [IsFractionRing V K]
  [Field κ] [CharZero κ]

omit [CharZero κ] in
/-- Step 3 (Equality Criterion): if `f, g ∈ A` generate `K[X_0, X_1]` via `σ` and their special
fiber images `ρ f, ρ g` are algebraically independent over `κ`, then `A ≃ₐ[V] V[X_0, X_1]`. -/
private lemma algEquiv_of_aeval_rho_injective
    {π : V} (hπ : Irreducible π)
    {res : V →+* κ} (hker : RingHom.ker res = Ideal.span {π})
    {A : Subalgebra V (MvPolynomial (Fin 2) K)}
    (ρ : A →+* MvPolynomial (Fin 2) κ)
    (hρ_alg : ∀ v : V, ρ (algebraMap V A v) = MvPolynomial.C (res v))
    (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (hf : σ (MvPolynomial.X 0) ∈ A) (hg : σ (MvPolynomial.X 1) ∈ A)
    (hinj : Function.Injective (MvPolynomial.aeval ![ρ ⟨σ (MvPolynomial.X 0), hf⟩,
      ρ ⟨σ (MvPolynomial.X 1), hg⟩] :
        MvPolynomial (Fin 2) κ →ₐ[κ] MvPolynomial (Fin 2) κ)) :
    Nonempty (A ≃ₐ[V] MvPolynomial (Fin 2) V) := by
  classical
  let φ : MvPolynomial (Fin 2) V →ₐ[V] A :=
    MvPolynomial.aeval ![⟨σ (MvPolynomial.X 0), hf⟩, ⟨σ (MvPolynomial.X 1), hg⟩]
  have hval_φ : ∀ P : MvPolynomial (Fin 2) V,
      (φ P : MvPolynomial (Fin 2) K) = σ (MvPolynomial.map (algebraMap V K) P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C v =>
      rw [MvPolynomial.map_C]
      simp only [φ, MvPolynomial.aeval_C]
      change (algebraMap V A v : MvPolynomial (Fin 2) K) =
        σ (MvPolynomial.C (algebraMap V K v))
      rw [← MvPolynomial.algebraMap_eq, σ.commutes]; rfl
    | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
    | mul_X p i hp =>
      fin_cases i <;> simp only [map_mul, Subalgebra.coe_mul, hp, MvPolynomial.map_X] <;>
        exact congr_arg _ (by simp [φ])
  have hφ_inj : Function.Injective φ := fun P₁ P₂ h ↦
    MvPolynomial.map_injective (algebraMap V K) (IsFractionRing.injective V K)
      (σ.injective (by rw [← hval_φ, ← hval_φ, h]))
  have hρ_φ : ∀ P : MvPolynomial (Fin 2) V,
      ρ (φ P) = MvPolynomial.aeval ![ρ ⟨σ (MvPolynomial.X 0), hf⟩,
        ρ ⟨σ (MvPolynomial.X 1), hg⟩] (MvPolynomial.map res P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C v => simp [φ, hρ_alg, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [φ, hp]
  have hφ_surj : Function.Surjective φ := by
    intro a
    obtain ⟨m_ex, P_ex, hP_ex⟩ := exists_pow_mul_mvPoly_eq_map hπ (σ.symm a.1)
    have hex : ∃ m : ℕ, ∃ P : MvPolynomial (Fin 2) V,
        φ P = algebraMap V A (π ^ m) * a := by
      refine ⟨m_ex, P_ex, Subtype.ext ?_⟩
      rw [hval_φ, ← hP_ex, map_mul, ← MvPolynomial.algebraMap_eq, σ.commutes,
        σ.apply_symm_apply]
      rfl
    set m := Nat.find hex
    obtain ⟨P, hP⟩ := Nat.find_spec hex
    change φ P = algebraMap V A (π ^ m) * a at hP
    by_cases hm0 : m = 0
    · rw [hm0, pow_zero, map_one, one_mul] at hP
      exact ⟨P, hP⟩
    · exfalso
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [hm'] at hP
      have hρ0 : ρ (φ P) = 0 := by
        rw [hP, map_mul, hρ_alg, map_pow]
        have hresπ : res π = 0 := by rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
        rw [hresπ, zero_pow (Nat.succ_ne_zero m'), map_zero, zero_mul]
      rw [hρ_φ] at hρ0
      have hmap0 : MvPolynomial.map res P = 0 := hinj (hρ0.trans (map_zero _).symm)
      have hdvd : ∀ d, ∃ c : V, P.coeff d = π * c := fun d ↦ by
        have hc : res (P.coeff d) = 0 := by
          simpa [MvPolynomial.coeff_map] using
            congr_arg (fun q : MvPolynomial (Fin 2) κ ↦ q.coeff d) hmap0
        exact Ideal.mem_span_singleton.mp (by rwa [← hker, RingHom.mem_ker])
      let P' : MvPolynomial (Fin 2) V :=
        ∑ d ∈ P.support, MvPolynomial.monomial d (Classical.choose (hdvd d))
      have hP_eq : P = MvPolynomial.C π * P' := by
        ext d
        rw [MvPolynomial.coeff_C_mul]
        simp only [P', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
        by_cases hd : d ∈ P.support
        · simp only [hd, ↓reduceIte]; exact Classical.choose_spec (hdvd d)
        · simp only [hd, ↓reduceIte, mul_zero]; exact MvPolynomial.notMem_support_iff.mp hd
      have hmul : algebraMap V A π * φ P' =
          algebraMap V A π * (algebraMap V A (π ^ m') * a) := by
        calc algebraMap V A π * φ P'
            = φ (MvPolynomial.C π * P') := by rw [map_mul, MvPolynomial.aeval_C]
          _ = φ P := by rw [← hP_eq]
          _ = algebraMap V A (π ^ (m' + 1)) * a := hP
          _ = algebraMap V A π * (algebraMap V A (π ^ m') * a) := by
                rw [pow_succ', map_mul, mul_assoc]
      have hπA_ne0 : algebraMap V A π ≠ 0 := fun h0 ↦ by
        have hK0 : algebraMap V K π = 0 := by
          simpa using congr_arg (fun q : MvPolynomial (Fin 2) K ↦ q.coeff 0)
            (congr_arg Subtype.val h0)
        exact hπ.ne_zero (IsFractionRing.injective V K (hK0.trans (map_zero _).symm))
      exact Nat.find_min hex (show m' < m by omega) ⟨P', mul_left_cancel₀ hπA_ne0 hmul⟩
  exact ⟨(AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩

omit [CharZero κ] in
/-- Move A: dividing `σ(X 0) - H(σ(X 1))` by `π` drops the Jacobian exponent by 1. -/
private lemma shift_div_pi_lowers_exponent
    {π : V} (hπ : Irreducible π)
    {res : V →+* κ} (hker : RingHom.ker res = Ideal.span {π})
    {A : Subalgebra V (MvPolynomial (Fin 2) K)}
    {R' : Type*} [CommRing R'] [Nontrivial R'] [Algebra κ R']
    (ρ : A →+* R') (hρ_alg : ∀ v : V, ρ (algebraMap V A v) = algebraMap κ R' (res v))
    {N₀ : ℕ}
    (hN₀ : ∀ a ∈ A, ∀ j : Fin 2, MvPolynomial.C (algebraMap V K (π ^ N₀)) *
      MvPolynomial.pderiv j a ∈ A)
    (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (hg : σ (MvPolynomial.X 1) ∈ A)
    {c : K} {u : Vˣ} {n : ℕ}
    (hc0 : c ≠ 0) (hJ : jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) = MvPolynomial.C c)
    (hn : algebraMap V K (π ^ (2 * N₀)) * c = algebraMap V K ((u : V) * π ^ n))
    (H : V[X]) (f' : MvPolynomial (Fin 2) K) (hf' : f' ∈ A)
    (hdiv : σ (MvPolynomial.X 0) - Polynomial.aeval (σ (MvPolynomial.X 1))
      (H.map (algebraMap V K)) = MvPolynomial.C (algebraMap V K π) * f') :
    ∃ (σ' : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K),
      σ' (MvPolynomial.X 0) ∈ A ∧ σ' (MvPolynomial.X 1) ∈ A ∧
        ∃ (c' : K) (u' : Vˣ) (n' : ℕ), n' < n ∧ c' ≠ 0 ∧
          jac (σ' (MvPolynomial.X 0)) (σ' (MvPolynomial.X 1)) = MvPolynomial.C c' ∧
          algebraMap V K (π ^ (2 * N₀)) * c' = algebraMap V K ((u' : V) * π ^ n') := by
  have hπK_ne0 : algebraMap V K π ≠ 0 :=
    fun h ↦ hπ.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
  let uπ : Kˣ := Units.mk0 (algebraMap V K π)⁻¹ (inv_ne_zero hπK_ne0)
  let τ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    shiftScaleAut uπ (H.map (algebraMap V K))
  let σ' := τ.trans σ
  have hσ'0 : σ' (MvPolynomial.X 0) = f' := by
    change σ (τ (MvPolynomial.X 0)) = f'
    rw [shiftScaleAut_X_zero, map_mul, map_sub, ← MvPolynomial.algebraMap_eq, σ.commutes,
      ← Polynomial.aeval_algHom_apply]
    change MvPolynomial.C (algebraMap V K π)⁻¹ *
      (σ (MvPolynomial.X 0) - Polynomial.aeval (σ (MvPolynomial.X 1))
        (H.map (algebraMap V K))) = f'
    rw [hdiv, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hπK_ne0, MvPolynomial.C_1, one_mul]
  have hσ'1 : σ' (MvPolynomial.X 1) = σ (MvPolynomial.X 1) := by
    change σ (τ (MvPolynomial.X 1)) = _; rw [shiftScaleAut_X_one]
  set c' : K := (algebraMap V K π)⁻¹ * c
  have hc'0 : c' ≠ 0 := mul_ne_zero (inv_ne_zero hπK_ne0) hc0
  have hJ' : jac (σ' (MvPolynomial.X 0)) (σ' (MvPolynomial.X 1)) = MvPolynomial.C c' := by
    change jac (σ.toAlgHom (τ (MvPolynomial.X 0))) (σ.toAlgHom (τ (MvPolynomial.X 1))) = _
    rw [jac_comp σ.toAlgHom, jac_shiftScaleAut]
    change σ (MvPolynomial.C (uπ : K)) * jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) = _
    rw [hJ, ← MvPolynomial.algebraMap_eq, σ.commutes, MvPolynomial.algebraMap_eq,
      ← MvPolynomial.C_mul]
    rfl
  have hC_mem := C_pow_mul_jac_mem hN₀ (hσ'0 ▸ hf') (hσ'1 ▸ hg) hJ'
  obtain ⟨v', hv'⟩ := mem_range_algebraMap_of_C_mem hπ hker ρ hρ_alg hC_mem
  have hv'_mul : v' * π = (u : V) * π ^ n := by
    apply IsFractionRing.injective V K
    rw [map_mul, hv']
    calc algebraMap V K (π ^ (2 * N₀)) * ((algebraMap V K π)⁻¹ * c) * algebraMap V K π
        = algebraMap V K (π ^ (2 * N₀)) * c * ((algebraMap V K π)⁻¹ * algebraMap V K π) := by ring
      _ = algebraMap V K ((u : V) * π ^ n) := by rw [inv_mul_cancel₀ hπK_ne0, mul_one, hn]
  have hn_pos : 0 < n := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, pow_zero, mul_one] at hv'_mul
    exact hπ.not_isUnit (isUnit_of_mul_isUnit_right (hv'_mul.symm ▸ u.isUnit))
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)
  have hv'_eq : v' = (u : V) * π ^ n' :=
    mul_right_cancel₀ hπ.ne_zero (by rw [hv'_mul, pow_succ, mul_assoc])
  exact ⟨σ', hσ'0 ▸ hf', hσ'1 ▸ hg, c', u, n', Nat.lt_succ_self n', hc'0, hJ',
    by rw [← hv', hv'_eq]⟩

omit [IsDomain V] [IsDiscreteValuationRing V] [IsFractionRing V K] [CharZero κ] in
/-- Shear move reducing `fb.natDegree` when `gb.natDegree ∣ fb.natDegree` and `0 < gb.natDegree`,
leaving the Jacobian unchanged. -/
private lemma shear_reduces_natDegree_of_dvd
    {res : V →+* κ} (hres_surj : Function.Surjective res)
    {A : Subalgebra V (MvPolynomial (Fin 2) K)}
    (ρ' : A →+* κ[X][X])
    (hρ'_alg : ∀ v : V, ρ' (algebraMap V A v) = Polynomial.C (Polynomial.C (res v)))
    (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (hf : σ (MvPolynomial.X 0) ∈ A) (hg : σ (MvPolynomial.X 1) ∈ A)
    {fb gb : κ[X]} (hρf : ρ' ⟨σ (MvPolynomial.X 0), hf⟩ = Polynomial.C fb)
    (hρg : ρ' ⟨σ (MvPolynomial.X 1), hg⟩ = Polynomial.C gb)
    (hfpos : 0 < fb.natDegree) (hgpos : 0 < gb.natDegree)
    (hdvd : gb.natDegree ∣ fb.natDegree) :
    ∃ (σ₁ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
      (hf₁ : σ₁ (MvPolynomial.X 0) ∈ A) (hg₁ : σ₁ (MvPolynomial.X 1) ∈ A)
      (fb₁ gb₁ : κ[X]),
      jac (σ₁ (MvPolynomial.X 0)) (σ₁ (MvPolynomial.X 1)) =
        jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) ∧
      ρ' ⟨σ₁ (MvPolynomial.X 0), hf₁⟩ = Polynomial.C fb₁ ∧
      ρ' ⟨σ₁ (MvPolynomial.X 1), hg₁⟩ = Polynomial.C gb₁ ∧
      fb₁.natDegree + gb₁.natDegree < fb.natDegree + gb.natDegree := by
  obtain ⟨q, hq⟩ := hdvd
  have hglc : gb.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hgpos; omega)
  let c : κ := fb.leadingCoeff / (gb.leadingCoeff ^ q)
  obtain ⟨v, hv⟩ := hres_surj c
  let H : K[X] := Polynomial.C (algebraMap V K v) * Polynomial.X ^ q
  let τ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K := shiftScaleAut 1 H
  let σ₁ := τ.trans σ
  have hσ₁0 : σ₁ (MvPolynomial.X 0) =
      σ (MvPolynomial.X 0) - MvPolynomial.C (algebraMap V K v) * (σ (MvPolynomial.X 1)) ^ q := by
    change σ (τ (MvPolynomial.X 0)) = _
    rw [shiftScaleAut_X_zero]
    simp only [Units.val_one, MvPolynomial.C_1, one_mul, map_sub, ← Polynomial.aeval_algHom_apply]
    simp [H, MvPolynomial.algebraMap_eq]
  have hσ₁1 : σ₁ (MvPolynomial.X 1) = σ (MvPolynomial.X 1) := by
    change σ (τ (MvPolynomial.X 1)) = _; rw [shiftScaleAut_X_one]
  have hf₁ : σ₁ (MvPolynomial.X 0) ∈ A := by
    rw [hσ₁0]; exact sub_mem hf (mul_mem (A.algebraMap_mem v) (pow_mem hg q))
  have hg₁ : σ₁ (MvPolynomial.X 1) ∈ A := hσ₁1 ▸ hg
  have hJ₁ : jac (σ₁ (MvPolynomial.X 0)) (σ₁ (MvPolynomial.X 1)) =
      jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) := by
    change jac (σ.toAlgHom (τ (MvPolynomial.X 0))) (σ.toAlgHom (τ (MvPolynomial.X 1))) = _
    rw [jac_comp σ.toAlgHom, jac_shiftScaleAut]
    simp
  set fb₁ : κ[X] := fb - Polynomial.C c * gb ^ q
  have hρf₁ : ρ' ⟨σ₁ (MvPolynomial.X 0), hf₁⟩ = Polynomial.C fb₁ := by
    have hEq : (⟨σ₁ (MvPolynomial.X 0), hf₁⟩ : A) =
        ⟨σ (MvPolynomial.X 0), hf⟩ - algebraMap V A v * ⟨σ (MvPolynomial.X 1), hg⟩ ^ q :=
      Subtype.ext hσ₁0
    rw [hEq, map_sub, map_mul, map_pow, hρf, hρg, hρ'_alg, hv]
    simp [fb₁]
  have hρg₁ : ρ' ⟨σ₁ (MvPolynomial.X 1), hg₁⟩ = Polynomial.C gb := by
    rw [show (⟨σ₁ (MvPolynomial.X 1), hg₁⟩ : A) = ⟨σ (MvPolynomial.X 1), hg⟩ from
      Subtype.ext hσ₁1]; exact hρg
  have hfb₁_lt : fb₁.natDegree < fb.natDegree := by
    by_cases h0 : fb₁ = 0
    · rw [h0, Polynomial.natDegree_zero]; exact hfpos
    · refine Nat.lt_of_not_ge fun hge ↦ Polynomial.leadingCoeff_ne_zero.mpr h0 ?_
      rw [← Polynomial.coeff_natDegree]
      change (fb - Polynomial.C c * gb ^ q).coeff fb₁.natDegree = 0
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hdeg_gq : (gb ^ q).natDegree = fb.natDegree := by
          rw [Polynomial.natDegree_pow, mul_comm, hq]
        have hlc_gq : (gb ^ q).coeff fb.natDegree = gb.leadingCoeff ^ q := by
          rw [← hdeg_gq, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow]
        rw [← heq, Polynomial.coeff_natDegree, hlc_gq]
        simp only [c, div_mul_cancel₀ _ (pow_ne_zero q hglc), sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [Polynomial.natDegree_pow, mul_comm, ← hq]; exact hgt), mul_zero, sub_zero]
  exact ⟨σ₁, hf₁, hg₁, fb₁, gb, hJ₁, hρf₁, hρg₁, by omega⟩

/-- Inner strong induction (Step 6): if `ρ'(f) = C fb` and `ρ'(g) = C gb`, then there exists `σ'`
with strictly smaller Jacobian exponent `n' < n`. -/
private lemma exists_lower_jac_of_rho_C
    {π : V} (hπ : Irreducible π)
    {res : V →+* κ} (hres_surj : Function.Surjective res)
    (hker : RingHom.ker res = Ideal.span {π})
    (A : Subalgebra V (MvPolynomial (Fin 2) K)) [Algebra.FiniteType V A]
    (ρ' : A →+* κ[X][X])
    (hρ'_surj : Function.Surjective ρ')
    (hρ'_alg : ∀ v : V, ρ' (algebraMap V A v) = Polynomial.C (Polynomial.C (res v)))
    (hρ'_ker : RingHom.ker ρ' = Ideal.span {algebraMap V A π})
    {N₀ : ℕ}
    (hN₀ : ∀ a ∈ A, ∀ j : Fin 2, MvPolynomial.C (algebraMap V K (π ^ N₀)) *
      MvPolynomial.pderiv j a ∈ A)
    {n : ℕ} :
    ∀ (d : ℕ) (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
      (hf : σ (MvPolynomial.X 0) ∈ A) (hg : σ (MvPolynomial.X 1) ∈ A)
      (c : K) (u : Vˣ),
      c ≠ 0 →
      jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) = MvPolynomial.C c →
      algebraMap V K (π ^ (2 * N₀)) * c = algebraMap V K ((u : V) * π ^ n) →
      ∀ (fb gb : κ[X]),
        ρ' ⟨σ (MvPolynomial.X 0), hf⟩ = Polynomial.C fb →
        ρ' ⟨σ (MvPolynomial.X 1), hg⟩ = Polynomial.C gb →
        fb.natDegree + gb.natDegree = d →
        ∃ (σ' : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K),
          σ' (MvPolynomial.X 0) ∈ A ∧ σ' (MvPolynomial.X 1) ∈ A ∧
            ∃ (c' : K) (u' : Vˣ) (n' : ℕ), n' < n ∧ c' ≠ 0 ∧
              jac (σ' (MvPolynomial.X 0)) (σ' (MvPolynomial.X 1)) = MvPolynomial.C c' ∧
              algebraMap V K (π ^ (2 * N₀)) * c' = algebraMap V K ((u' : V) * π ^ n') := by
  classical
  have hstep_comp :
      ∀ (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
        (hf : σ (MvPolynomial.X 0) ∈ A) (hg : σ (MvPolynomial.X 1) ∈ A)
        (c : K) (u : Vˣ), c ≠ 0 →
        jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) = MvPolynomial.C c →
        algebraMap V K (π ^ (2 * N₀)) * c = algebraMap V K ((u : V) * π ^ n) →
        ∀ (fb gb h : κ[X]),
          ρ' ⟨σ (MvPolynomial.X 0), hf⟩ = Polynomial.C fb →
          ρ' ⟨σ (MvPolynomial.X 1), hg⟩ = Polynomial.C gb →
          h.comp gb = fb →
          ∃ (σ' : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K),
            σ' (MvPolynomial.X 0) ∈ A ∧ σ' (MvPolynomial.X 1) ∈ A ∧
              ∃ (c' : K) (u' : Vˣ) (n' : ℕ), n' < n ∧ c' ≠ 0 ∧
                jac (σ' (MvPolynomial.X 0)) (σ' (MvPolynomial.X 1)) = MvPolynomial.C c' ∧
                algebraMap V K (π ^ (2 * N₀)) * c' = algebraMap V K ((u' : V) * π ^ n') := by
    intro σ hf hg c u hc0 hJ hn fb gb h hρf hρg hcomp
    obtain ⟨H, hH⟩ := exists_poly_map_eq hres_surj h
    let gA : A := ⟨σ (MvPolynomial.X 1), hg⟩
    let elem : A := ⟨σ (MvPolynomial.X 0), hf⟩ - Polynomial.aeval gA H
    have hρ_aeval : ∀ P : V[X], ρ' (Polynomial.aeval gA P) =
        Polynomial.C ((P.map res).comp gb) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [map_add, map_add, ha, hb, Polynomial.map_add, Polynomial.add_comp, map_add]
      | monomial k v =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, map_mul, map_pow, hρ'_alg, hρg, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow]
    have hmem : elem ∈ Ideal.span {algebraMap V A π} := by
      rw [← hρ'_ker, RingHom.mem_ker]
      change ρ' (⟨σ (MvPolynomial.X 0), hf⟩ - Polynomial.aeval gA H) = 0
      rw [map_sub, hρf, hρ_aeval, hH, hcomp, sub_self]
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.mp hmem
    have hval_aeval : ∀ P : V[X], (Polynomial.aeval gA P : MvPolynomial (Fin 2) K) =
        Polynomial.aeval (σ (MvPolynomial.X 1)) (P.map (algebraMap V K)) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, Subalgebra.coe_add, Polynomial.map_add, ha, hb]
      | monomial k v =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        rfl
    have hdiv : σ (MvPolynomial.X 0) - Polynomial.aeval (σ (MvPolynomial.X 1))
        (H.map (algebraMap V K)) = MvPolynomial.C (algebraMap V K π) * a'.1 := by
      have hv := congr_arg Subtype.val ha'
      change σ (MvPolynomial.X 0) - (Polynomial.aeval gA H : MvPolynomial (Fin 2) K) =
        MvPolynomial.C (algebraMap V K π) * a'.1 at hv
      rwa [hval_aeval H] at hv
    exact shift_div_pi_lowers_exponent hπ hker ρ' hρ'_alg hN₀ σ hg hc0 hJ hn H a'.1 a'.2 hdiv
  have hswap : ∀ (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
      (c : K) (u : Vˣ), c ≠ 0 →
      jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) = MvPolynomial.C c →
      algebraMap V K (π ^ (2 * N₀)) * c = algebraMap V K ((u : V) * π ^ n) →
      let σs := (MvPolynomial.swapAut (0 : Fin 2) 1).trans σ
      σs (MvPolynomial.X 0) = σ (MvPolynomial.X 1) ∧
      σs (MvPolynomial.X 1) = σ (MvPolynomial.X 0) ∧
      (-c) ≠ 0 ∧
      jac (σs (MvPolynomial.X 0)) (σs (MvPolynomial.X 1)) = MvPolynomial.C (-c) ∧
      algebraMap V K (π ^ (2 * N₀)) * (-c) = algebraMap V K (((-u : Vˣ) : V) * π ^ n) := by
    intro σ c u hc0 hJ hn
    have hs0 : ((MvPolynomial.swapAut (0 : Fin 2) 1).trans σ) (MvPolynomial.X 0) =
        σ (MvPolynomial.X 1) := by
      change σ (MvPolynomial.swapAut 0 1 (MvPolynomial.X 0)) = _; rw [MvPolynomial.swapAut_X_left]
    have hs1 : ((MvPolynomial.swapAut (0 : Fin 2) 1).trans σ) (MvPolynomial.X 1) =
        σ (MvPolynomial.X 0) := by
      change σ (MvPolynomial.swapAut 0 1 (MvPolynomial.X 1)) = _; rw [MvPolynomial.swapAut_X_right]
    refine ⟨hs0, hs1, neg_ne_zero.mpr hc0, ?_, by rw [mul_neg, hn, Units.val_neg, neg_mul, map_neg]⟩
    rw [hs0, hs1, jac, map_neg, ← hJ, jac]; ring
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro σ hf hg c u hc0 hJ hn fb gb hρf hρg hd
    by_cases hf0 : fb.natDegree = 0
    · exact hstep_comp σ hf hg c u hc0 hJ hn fb gb (Polynomial.C (fb.coeff 0)) hρf hρg
        (by rw [Polynomial.C_comp]; exact (Polynomial.eq_C_of_natDegree_eq_zero hf0).symm)
    by_cases hg0 : gb.natDegree = 0
    · obtain ⟨hs0, hs1, hnc0, hJs, hns⟩ := hswap σ c u hc0 hJ hn
      let σs := (MvPolynomial.swapAut (0 : Fin 2) 1).trans σ
      exact hstep_comp σs (hs0 ▸ hg) (hs1 ▸ hf) (-c) (-u) hnc0 hJs hns gb fb
        (Polynomial.C (gb.coeff 0))
        (by rw [show (⟨σs (MvPolynomial.X 0), hs0 ▸ hg⟩ : A) = ⟨σ (MvPolynomial.X 1), hg⟩ from
              Subtype.ext hs0]; exact hρg)
        (by rw [show (⟨σs (MvPolynomial.X 1), hs1 ▸ hf⟩ : A) = ⟨σ (MvPolynomial.X 0), hf⟩ from
              Subtype.ext hs1]; exact hρf)
        (by rw [Polynomial.C_comp]; exact (Polynomial.eq_C_of_natDegree_eq_zero hg0).symm)
    by_cases hg1 : gb.natDegree = 1
    · obtain ⟨lin, hlin⟩ := exists_comp_eq_X_of_natDegree_eq_one hg1
      exact hstep_comp σ hf hg c u hc0 hJ hn fb gb (fb.comp lin) hρf hρg
        (by rw [Polynomial.comp_assoc, hlin, Polynomial.comp_X])
    by_cases hf1 : fb.natDegree = 1
    · obtain ⟨hs0, hs1, hnc0, hJs, hns⟩ := hswap σ c u hc0 hJ hn
      obtain ⟨lin, hlin⟩ := exists_comp_eq_X_of_natDegree_eq_one hf1
      let σs := (MvPolynomial.swapAut (0 : Fin 2) 1).trans σ
      exact hstep_comp σs (hs0 ▸ hg) (hs1 ▸ hf) (-c) (-u) hnc0 hJs hns gb fb (gb.comp lin)
        (by rw [show (⟨σs (MvPolynomial.X 0), hs0 ▸ hg⟩ : A) = ⟨σ (MvPolynomial.X 1), hg⟩ from
              Subtype.ext hs0]; exact hρg)
        (by rw [show (⟨σs (MvPolynomial.X 1), hs1 ▸ hf⟩ : A) = ⟨σ (MvPolynomial.X 0), hf⟩ from
              Subtype.ext hs1]; exact hρf)
        (by rw [Polynomial.comp_assoc, hlin, Polynomial.comp_X])
    -- Case `deg fb ≥ 2` and `deg gb ≥ 2`: apply Sathaye DVR Degree-Divisibility Rigidity
    have hfpos : 0 < fb.natDegree := Nat.pos_of_ne_zero hf0
    have hgpos : 0 < gb.natDegree := Nat.pos_of_ne_zero hg0
    let ψ : MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X] := σ.symm.trans (mvFinTwoEquivIterPoly K)
    let A' : Subalgebra V K[X][X] := A.map (ψ.toAlgHom.restrictScalars V)
    let eA : A ≃ₐ[V] A' :=
      AlgEquiv.ofBijective
        (((ψ.toAlgHom.restrictScalars V).comp A.val).codRestrict A' fun a ↦ ⟨a.1, a.2, rfl⟩)
        ⟨fun a₁ a₂ h ↦ Subtype.ext (ψ.injective (congr_arg Subtype.val h)),
         fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩⟩
    have hX' : Polynomial.C Polynomial.X ∈ A' := ⟨σ (MvPolynomial.X 0), hf, by
      change mvFinTwoEquivIterPoly K (σ.symm (σ (MvPolynomial.X 0))) = Polynomial.C Polynomial.X
      rw [σ.symm_apply_apply, mvFinTwoEquivIterPoly_X_zero]⟩
    have hY' : Polynomial.X ∈ A' := ⟨σ (MvPolynomial.X 1), hg, by
      change mvFinTwoEquivIterPoly K (σ.symm (σ (MvPolynomial.X 1))) = Polynomial.X
      rw [σ.symm_apply_apply, mvFinTwoEquivIterPoly_X_one]⟩
    have hft' : Algebra.FiniteType V A' := Algebra.FiniteType.equiv ‹Algebra.FiniteType V A› eA
    obtain ⟨N, hderiv⟩ := exists_pow_mul_derivative_mem_of_finiteType hπ A' hX' hY'
    let ρD : A' →+* κ[X][X] := ρ'.comp eA.symm.toRingHom
    have hρD_ker : RingHom.ker ρD = Ideal.span {algebraMap V A' π} := by
      ext x
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      change ρ' (eA.symm x) = 0 ↔ _
      rw [← RingHom.mem_ker, hρ'_ker, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨eA a, eA.symm.injective ?_⟩
        rw [map_mul, eA.symm.commutes, eA.symm_apply_apply, ha]
      · rintro ⟨b, rfl⟩
        exact ⟨eA.symm b, by rw [map_mul, eA.symm.commutes]⟩
    have hρDX : ρD ⟨Polynomial.C Polynomial.X, hX'⟩ = Polynomial.C fb := by
      have hEq : (⟨Polynomial.C Polynomial.X, hX'⟩ : A') = eA ⟨σ (MvPolynomial.X 0), hf⟩ :=
        Subtype.ext (by
          change Polynomial.C Polynomial.X = mvFinTwoEquivIterPoly K (σ.symm (σ (MvPolynomial.X 0)))
          rw [σ.symm_apply_apply, mvFinTwoEquivIterPoly_X_zero])
      rw [hEq]; change ρ' (eA.symm (eA _)) = _; rw [eA.symm_apply_apply, hρf]
    have hρDY : ρD ⟨Polynomial.X, hY'⟩ = Polynomial.C gb := by
      have hEq : (⟨Polynomial.X, hY'⟩ : A') = eA ⟨σ (MvPolynomial.X 1), hg⟩ :=
        Subtype.ext (by
          change Polynomial.X = mvFinTwoEquivIterPoly K (σ.symm (σ (MvPolynomial.X 1)))
          rw [σ.symm_apply_apply, mvFinTwoEquivIterPoly_X_one])
      rw [hEq]; change ρ' (eA.symm (eA _)) = _; rw [eA.symm_apply_apply, hρg]
    let D : DvrPlaneRing V K κ :=
      { π := π, hπ := hπ, res := res, hres_surj := hres_surj, hker := hker,
        A := A', hX := hX', hY := hY', ρ := ρD,
        hρ_surj := hρ'_surj.comp eA.symm.surjective,
        hρ_alg := fun v ↦ by
          change ρ' (eA.symm (algebraMap V A' v)) = _
          rw [eA.symm.commutes, hρ'_alg],
        hρ_ker := hρD_ker, f := fb, g := gb, hf := hfpos, hg := hgpos,
        hρX := hρDX, hρY := hρDY, N := N, hderiv := hderiv }
    rcases dvd_or_dvd_of_dvr_plane_subalgebra D with hfg | hgf
    · obtain ⟨hs0, hs1, hnc0, hJs, hns⟩ := hswap σ c u hc0 hJ hn
      let σs := (MvPolynomial.swapAut (0 : Fin 2) 1).trans σ
      have hfs : σs (MvPolynomial.X 0) ∈ A := hs0 ▸ hg
      have hgs : σs (MvPolynomial.X 1) ∈ A := hs1 ▸ hf
      have hρfs : ρ' ⟨σs (MvPolynomial.X 0), hfs⟩ = Polynomial.C gb := by
        rw [show (⟨σs (MvPolynomial.X 0), hfs⟩ : A) = ⟨σ (MvPolynomial.X 1), hg⟩ from
          Subtype.ext hs0]; exact hρg
      have hρgs : ρ' ⟨σs (MvPolynomial.X 1), hgs⟩ = Polynomial.C fb := by
        rw [show (⟨σs (MvPolynomial.X 1), hgs⟩ : A) = ⟨σ (MvPolynomial.X 0), hf⟩ from
          Subtype.ext hs1]; exact hρf
      obtain ⟨σ₁, hf₁, hg₁, fb₁, gb₁, hJ₁, hρf₁, hρg₁, hlt⟩ :=
        shear_reduces_natDegree_of_dvd hres_surj ρ' hρ'_alg σs hfs hgs hρfs hρgs hgpos hfpos hfg
      exact ih (fb₁.natDegree + gb₁.natDegree) (by omega) σ₁ hf₁ hg₁ (-c) (-u) hnc0
        (hJ₁.trans hJs) hns fb₁ gb₁ hρf₁ hρg₁ rfl
    · obtain ⟨σ₁, hf₁, hg₁, fb₁, gb₁, hJ₁, hρf₁, hρg₁, hlt⟩ :=
        shear_reduces_natDegree_of_dvd hres_surj ρ' hρ'_alg σ hf hg hρf hρg hfpos hgpos hgf
      exact ih (fb₁.natDegree + gb₁.natDegree) (by omega) σ₁ hf₁ hg₁ c u hc0
        (hJ₁.trans hJ) hn fb₁ gb₁ hρf₁ hρg₁ rfl

/-- Outer strong induction (Step 4): every finite-type `V`-subalgebra `A ⊆ K[X_0, X_1]` spanning
`K[X_0, X_1]` with special fiber `κ[X_0, X_1]` is isomorphic over `V` to `V[X_0, X_1]`. -/
private lemma nonempty_algEquiv_of_subalgebra
    {π : V} (hπ : Irreducible π)
    {res : V →+* κ} (hres_surj : Function.Surjective res)
    (hker : RingHom.ker res = Ideal.span {π})
    (A : Subalgebra V (MvPolynomial (Fin 2) K)) [Algebra.FiniteType V A]
    (hspan : ∀ P : MvPolynomial (Fin 2) K,
      ∃ m : ℕ, MvPolynomial.C (algebraMap V K (π ^ m)) * P ∈ A)
    (ρ : A →+* MvPolynomial (Fin 2) κ)
    (hρ_surj : Function.Surjective ρ)
    (hρ_alg : ∀ v : V, ρ (algebraMap V A v) = MvPolynomial.C (res v))
    (hρ_ker : RingHom.ker ρ = Ideal.span {algebraMap V A π}) :
    Nonempty (A ≃ₐ[V] MvPolynomial (Fin 2) V) := by
  classical
  obtain ⟨N₁, hN₁⟩ := exists_pow_mul_deriv_mem A hspan (MvPolynomial.pderiv (0 : Fin 2))
  obtain ⟨N₂, hN₂⟩ := exists_pow_mul_deriv_mem A hspan (MvPolynomial.pderiv (1 : Fin 2))
  let N₀ : ℕ := max N₁ N₂
  have hN₀ : ∀ a ∈ A, ∀ j : Fin 2, MvPolynomial.C (algebraMap V K (π ^ N₀)) *
      MvPolynomial.pderiv j a ∈ A := by
    intro a ha j
    fin_cases j
    · have hpow : π ^ N₀ = π ^ (N₀ - N₁) * π ^ N₁ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left N₁ N₂)]
      rw [hpow, map_mul, map_mul, mul_assoc]
      exact mul_mem (A.algebraMap_mem _) (hN₁ a ha)
    · have hpow : π ^ N₀ = π ^ (N₀ - N₂) * π ^ N₂ := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right N₁ N₂)]
      rw [hpow, map_mul, map_mul, mul_assoc]
      exact mul_mem (A.algebraMap_mem _) (hN₂ a ha)
  obtain ⟨m₀, hm₀⟩ := hspan (MvPolynomial.X 0)
  obtain ⟨m₁, hm₁⟩ := hspan (MvPolynomial.X 1)
  have hπK_ne0 : algebraMap V K π ≠ 0 :=
    fun h ↦ hπ.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
  let σ₀ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    scaleAut (Units.mk0 (algebraMap V K (π ^ m₀)) (by rw [map_pow]; exact pow_ne_zero m₀ hπK_ne0))
      (Units.mk0 (algebraMap V K (π ^ m₁)) (by rw [map_pow]; exact pow_ne_zero m₁ hπK_ne0))
  have hσ₀0 : σ₀ (MvPolynomial.X 0) ∈ A := by simpa [σ₀, scaleAut] using hm₀
  have hσ₀1 : σ₀ (MvPolynomial.X 1) ∈ A := by simpa [σ₀, scaleAut] using hm₁
  suffices hmain : ∀ n : ℕ,
      ∀ (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K),
        σ (MvPolynomial.X 0) ∈ A → σ (MvPolynomial.X 1) ∈ A →
        ∀ (c : K) (u : Vˣ), c ≠ 0 →
          jac (σ (MvPolynomial.X 0)) (σ (MvPolynomial.X 1)) = MvPolynomial.C c →
          algebraMap V K (π ^ (2 * N₀)) * c = algebraMap V K ((u : V) * π ^ n) →
          Nonempty (A ≃ₐ[V] MvPolynomial (Fin 2) V) by
    obtain ⟨c₀, hc₀0, hJ₀⟩ := exists_jac_eq_C_ne_zero σ₀
    obtain ⟨v₀, hv₀⟩ := mem_range_algebraMap_of_C_mem hπ hker ρ hρ_alg
      (C_pow_mul_jac_mem hN₀ hσ₀0 hσ₀1 hJ₀)
    have hv₀0 : v₀ ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hv₀
      exact mul_ne_zero (by rw [map_pow]; exact pow_ne_zero _ hπK_ne0) hc₀0 hv₀.symm
    obtain ⟨n₀, u₀, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hv₀0 hπ
    exact hmain n₀ σ₀ hσ₀0 hσ₀1 c₀ u₀ hc₀0 hJ₀ hv₀.symm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ hf hg c u hc0 hJ hn
    let δ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
      (MvPolynomial.pderiv (1 : Fin 2)).conjAlgEquiv σ
    have hδ_ln : δ.IsLocallyNilpotent :=
      (Derivation.isLocallyNilpotent_conjAlgEquiv_iff _ σ).mpr
        (Derivation.isLocallyNilpotent_pderiv K 1)
    have hδf : δ (σ (MvPolynomial.X 0)) = 0 := by
      simp [δ, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hδg : δ (σ (MvPolynomial.X 1)) = 1 := by simp [δ]
    have hδ_clear : ∃ m : ℕ, ∀ a ∈ A, MvPolynomial.C (algebraMap V K (π ^ m)) * δ a ∈ A :=
      exists_pow_mul_deriv_mem A hspan δ
    set m₀ : ℕ := Nat.find hδ_clear
    have hm₀_spec : ∀ a ∈ A, MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a ∈ A :=
      Nat.find_spec hδ_clear
    obtain ⟨Dbar, hDbar_ln, hDbar_rho⟩ :=
      exists_descended_derivation hres_surj hker ρ hρ_surj hρ_alg hρ_ker δ hδ_ln m₀ hm₀_spec
    have hDbarf : Dbar (ρ ⟨σ (MvPolynomial.X 0), hf⟩) = 0 := by
      rw [hDbar_rho]
      have h0 : (⟨MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ (σ (MvPolynomial.X 0)),
          hm₀_spec _ hf⟩ : A) = 0 := Subtype.ext (by
        change MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ (σ (MvPolynomial.X 0)) = 0
        rw [hδf, mul_zero])
      rw [h0, map_zero]
    have hDbarg : Dbar (ρ ⟨σ (MvPolynomial.X 1), hg⟩) = MvPolynomial.C (res (π ^ m₀)) := by
      rw [hDbar_rho]
      have h1 : (⟨MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ (σ (MvPolynomial.X 1)),
          hm₀_spec _ hg⟩ : A) = algebraMap V A (π ^ m₀) := Subtype.ext (by
        change MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ (σ (MvPolynomial.X 1)) =
          MvPolynomial.C (algebraMap V K (π ^ m₀))
        rw [hδg, mul_one])
      rw [h1, hρ_alg]
    by_cases hm₀0 : m₀ = 0
    · rw [hm₀0, pow_zero, map_one, map_one] at hDbarg
      by_cases hfC : ∃ c₀ : κ, ρ ⟨σ (MvPolynomial.X 0), hf⟩ = MvPolynomial.C c₀
      · obtain ⟨c₀, hc₀⟩ := hfC
        obtain ⟨v, rfl⟩ := hres_surj c₀
        have hmem : (⟨σ (MvPolynomial.X 0), hf⟩ : A) - algebraMap V A v ∈
            Ideal.span {algebraMap V A π} := by
          rw [← hρ_ker, RingHom.mem_ker, map_sub, hc₀, hρ_alg, sub_self]
        obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.mp hmem
        have hdiv : σ (MvPolynomial.X 0) - Polynomial.aeval (σ (MvPolynomial.X 1))
            ((Polynomial.C v).map (algebraMap V K)) =
              MvPolynomial.C (algebraMap V K π) * a'.1 := by
          simpa [Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using
            congr_arg Subtype.val ha'
        obtain ⟨σ', hf', hg', c', u', n', hlt, hc'0, hJ', hn'⟩ :=
          shift_div_pi_lowers_exponent hπ hker ρ hρ_alg hN₀ σ hg hc0 hJ hn
            (Polynomial.C v) a'.1 a'.2 hdiv
        exact ih n' hlt σ' hf' hg' c' u' hc'0 hJ' hn'
      · push Not at hfC
        exact algEquiv_of_aeval_rho_injective hπ hker ρ hρ_alg σ hf hg
          (aeval_injective_of_deriv_zero_one Dbar hDbarf hDbarg hfC)
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm₀0
      have hDbar_ne0 : Dbar ≠ 0 := by
        intro h0
        have hnot := Nat.find_min hδ_clear (show m' < m₀ by omega)
        push Not at hnot
        obtain ⟨a, ha, hnotA⟩ := hnot
        have hker_a : (⟨MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a, hm₀_spec a ha⟩ : A) ∈
            RingHom.ker ρ := by
          rw [RingHom.mem_ker, ← hDbar_rho ⟨a, ha⟩, h0, zero_apply]
        rw [hρ_ker, Ideal.mem_span_singleton] at hker_a
        obtain ⟨b, hb⟩ := hker_a
        have hval := congr_arg Subtype.val hb
        change MvPolynomial.C (algebraMap V K (π ^ m₀)) * δ a =
          MvPolynomial.C (algebraMap V K π) * b.1 at hval
        rw [hm', pow_succ', map_mul, MvPolynomial.C_mul, mul_assoc] at hval
        have hCπ_ne0 : (MvPolynomial.C (algebraMap V K π) : MvPolynomial (Fin 2) K) ≠ 0 :=
          fun h ↦ hπK_ne0 (MvPolynomial.C_injective (Fin 2) K (h.trans (map_zero _).symm))
        exact hnotA (mul_left_cancel₀ hCπ_ne0 hval ▸ b.2)
      have hDbarg0 : Dbar (ρ ⟨σ (MvPolynomial.X 1), hg⟩) = 0 := by
        rw [hDbarg, hm', map_pow]
        have hresπ : res π = 0 := by rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
        rw [hresπ, zero_pow (Nat.succ_ne_zero m'), map_zero]
      obtain ⟨y, hy_coord, hkerDbar⟩ :=
        MvPolynomial.PlaneAutomorphism.exists_isCoordinate_kerSubalgebra_eq_adjoin
          Dbar hDbar_ln hDbar_ne0
      obtain ⟨τ, hτ⟩ := (MvPolynomial.isCoordinate_iff_exists_apply_X (0 : Fin 2) y).mp hy_coord
      let ψκ : MvPolynomial (Fin 2) κ ≃ₐ[κ] κ[X][X] := τ.symm.trans (mvFinTwoEquivIterPoly κ)
      let ρ' : A →+* κ[X][X] := ψκ.toRingHom.comp ρ
      have hρ'_alg : ∀ v : V, ρ' (algebraMap V A v) = Polynomial.C (Polynomial.C (res v)) := by
        intro v
        change ψκ (ρ (algebraMap V A v)) = Polynomial.C (Polynomial.C (res v))
        rw [hρ_alg, ← MvPolynomial.algebraMap_eq, ψκ.commutes]; rfl
      have hρ'_ker : RingHom.ker ρ' = Ideal.span {algebraMap V A π} := by
        ext a
        rw [RingHom.mem_ker]
        change ψκ (ρ a) = 0 ↔ _
        rw [← map_zero ψκ, ψκ.injective.eq_iff, ← RingHom.mem_ker, hρ_ker]
      have hmem_C : ∀ p : MvPolynomial (Fin 2) κ, Dbar p = 0 →
          ∃ q : κ[X], ψκ p = Polynomial.C q := by
        intro p hp
        have hpmem : p ∈ Algebra.adjoin κ ({y} : Set (MvPolynomial (Fin 2) κ)) := by
          rw [← hkerDbar]; exact hp
        clear hp
        induction hpmem using Algebra.adjoin_induction with
        | mem x hx =>
          rw [Set.mem_singleton_iff.mp hx, ← hτ]
          exact ⟨Polynomial.X, by
            change mvFinTwoEquivIterPoly κ (τ.symm (τ (MvPolynomial.X 0))) = _
            rw [τ.symm_apply_apply, mvFinTwoEquivIterPoly_X_zero]⟩
        | algebraMap r => exact ⟨Polynomial.C r, by rw [ψκ.commutes]; rfl⟩
        | add _ _ _ _ ha hb =>
          obtain ⟨q₁, hq₁⟩ := ha; obtain ⟨q₂, hq₂⟩ := hb
          exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂, map_add]⟩
        | mul _ _ _ _ ha hb =>
          obtain ⟨q₁, hq₁⟩ := ha; obtain ⟨q₂, hq₂⟩ := hb
          exact ⟨q₁ * q₂, by rw [map_mul, hq₁, hq₂, map_mul]⟩
      obtain ⟨fb, hfb⟩ := hmem_C _ hDbarf
      obtain ⟨gb, hgb⟩ := hmem_C _ hDbarg0
      obtain ⟨σ', hf', hg', c', u', n', hlt, hc'0, hJ', hn'⟩ :=
        exists_lower_jac_of_rho_C hπ hres_surj hker A ρ' (ψκ.surjective.comp hρ_surj)
          hρ'_alg hρ'_ker hN₀ (fb.natDegree + gb.natDegree) σ hf hg c u hc0 hJ hn fb gb
          hfb hgb rfl
      exact ih n' hlt σ' hf' hg' c' u' hc'0 hJ' hn'

end DvrInduction

section MainTheorem

/-- **Sathaye's Polynomial Ring Criterion over a DVR**: if `V` is a discrete valuation ring with
fraction field `K` and characteristic-zero residue field `κ`, and `B` is a flat finite-type
`V`-algebra whose generic fiber `K ⊗[V] B` is `K`-isomorphic to `K[X_0, X_1]` and whose closed
fiber `κ ⊗[V] B` is `κ`-isomorphic to `κ[X_0, X_1]`, then `B ≃ₐ[V] V[X_0, X_1]`. -/
public theorem nonempty_algEquiv_mvPolynomial_fin_two_of_dvr
    {V K κ B : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field κ] [CharZero κ] [Algebra V κ]
    {π : V} (hπ : Irreducible π)
    (hres_surj : Function.Surjective (algebraMap V κ))
    (hker : RingHom.ker (algebraMap V κ) = Ideal.span {π})
    [CommRing B] [Algebra V B] [Algebra.FiniteType V B] [Module.Flat V B]
    (eK : (K ⊗[V] B) ≃ₐ[K] MvPolynomial (Fin 2) K)
    (eκ : (κ ⊗[V] B) ≃ₐ[κ] MvPolynomial (Fin 2) κ) :
    Nonempty (B ≃ₐ[V] MvPolynomial (Fin 2) V) := by
  classical
  let ι : B →ₐ[V] MvPolynomial (Fin 2) K :=
    (eK.toAlgHom.restrictScalars V).comp Algebra.TensorProduct.includeRight
  have hι_inj : Function.Injective ι :=
    eK.injective.comp (Algebra.TensorProduct.includeRight_injective
      (IsFractionRing.injective V K))
  let A : Subalgebra V (MvPolynomial (Fin 2) K) := ι.range
  let eB : B ≃ₐ[V] A := AlgEquiv.ofInjective ι hι_inj
  have hftA : Algebra.FiniteType V A := Algebra.FiniteType.equiv ‹Algebra.FiniteType V B› eB
  have hspan : ∀ P : MvPolynomial (Fin 2) K,
      ∃ m : ℕ, MvPolynomial.C (algebraMap V K (π ^ m)) * P ∈ A := by
    intro P
    have hclear_tensor : ∀ z : K ⊗[V] B,
        ∃ (m : ℕ) (b : B), algebraMap V K (π ^ m) • z = (1 : K) ⊗ₜ[V] b := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c b =>
        obtain ⟨m, v, hv⟩ := exists_pow_mul_eq_algebraMap hπ c
        refine ⟨m, v • b, ?_⟩
        rw [TensorProduct.smul_tmul', smul_eq_mul, hv, ← mul_one (algebraMap V K v),
          ← Algebra.smul_def, TensorProduct.smul_tmul]
      | add x y hx hy =>
        obtain ⟨m₁, b₁, hb₁⟩ := hx
        obtain ⟨m₂, b₂, hb₂⟩ := hy
        refine ⟨m₁ + m₂, π ^ m₂ • b₁ + π ^ m₁ • b₂, ?_⟩
        rw [smul_add, TensorProduct.tmul_add]
        have h1 : algebraMap V K (π ^ (m₁ + m₂)) • x = (1 : K) ⊗ₜ[V] (π ^ m₂ • b₁) := by
          rw [pow_add, mul_comm, map_mul, mul_smul, hb₁, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one, ← mul_one (algebraMap V K (π ^ m₂)), ← Algebra.smul_def,
            TensorProduct.smul_tmul]
        have h2 : algebraMap V K (π ^ (m₁ + m₂)) • y = (1 : K) ⊗ₜ[V] (π ^ m₁ • b₂) := by
          rw [pow_add, map_mul, mul_smul, hb₂, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one, ← mul_one (algebraMap V K (π ^ m₁)), ← Algebra.smul_def,
            TensorProduct.smul_tmul]
        rw [h1, h2]
    obtain ⟨m, b, hb⟩ := hclear_tensor (eK.symm P)
    refine ⟨m, b, ?_⟩
    change eK ((1 : K) ⊗ₜ[V] b) = MvPolynomial.C (algebraMap V K (π ^ m)) * P
    rw [← hb, map_smul, eK.apply_symm_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  let ρB : B →+* MvPolynomial (Fin 2) κ :=
    (eκ.toAlgHom.restrictScalars V).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hρB_alg : ∀ v : V, ρB (algebraMap V B v) = MvPolynomial.C (algebraMap V κ v) := by
    intro v
    change eκ ((1 : κ) ⊗ₜ[V] algebraMap V B v) = MvPolynomial.C (algebraMap V κ v)
    rw [← mul_one (algebraMap V B v), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
    change eκ (algebraMap κ (κ ⊗[V] B) (algebraMap V κ v)) = _
    rw [eκ.commutes, MvPolynomial.algebraMap_eq]
  have hρB_surj : Function.Surjective ρB := by
    intro p
    have hsurj_t : ∀ z : κ ⊗[V] B, ∃ b : B, (1 : κ) ⊗ₜ[V] b = z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c b =>
        obtain ⟨v, rfl⟩ := hres_surj c
        exact ⟨v • b, by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]⟩
      | add x y hx hy =>
        obtain ⟨b₁, rfl⟩ := hx; obtain ⟨b₂, rfl⟩ := hy
        exact ⟨b₁ + b₂, TensorProduct.tmul_add _ _ _⟩
    obtain ⟨b, hb⟩ := hsurj_t (eκ.symm p)
    exact ⟨b, by change eκ ((1 : κ) ⊗ₜ[V] b) = p; rw [hb, eκ.apply_symm_apply]⟩
  have hρB_ker : RingHom.ker ρB = Ideal.span {algebraMap V B π} := by
    ext b
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hb0
      have ht0 : (1 : κ) ⊗ₜ[V] b = 0 := eκ.injective (hb0.trans (map_zero eκ).symm)
      let Iπ : Ideal B := Ideal.span {algebraMap V B π}
      let qmk : B →ₗ[V] (B ⧸ Iπ) :=
        { toFun := Ideal.Quotient.mk Iπ
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun v x ↦ by simp only [RingHom.id_apply, Algebra.smul_def, map_mul]; rfl }
      have hwd : ∀ (v₁ v₂ : V) (x : B), algebraMap V κ v₁ = algebraMap V κ v₂ →
          qmk (v₁ • x) = qmk (v₂ • x) := by
        intro v₁ v₂ x hveq
        have hvsub : v₁ - v₂ ∈ Ideal.span {π} := by
          rw [← hker, RingHom.mem_ker, map_sub, hveq, sub_self]
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hvsub
        apply sub_eq_zero.mp
        rw [← map_sub, ← sub_smul, hr, Algebra.smul_def]
        change Ideal.Quotient.mk Iπ (algebraMap V B (π * r) * x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, mul_assoc]
        exact Ideal.mem_span_singleton.mpr ⟨algebraMap V B r * x, rfl⟩
      let bilin : κ →ₗ[V] B →ₗ[V] (B ⧸ Iπ) :=
        { toFun := fun c ↦
            { toFun := fun x ↦ qmk (Classical.choose (hres_surj c) • x)
              map_add' := fun x y ↦ by rw [smul_add, map_add]
              map_smul' := fun v x ↦ by
                change qmk (Classical.choose (hres_surj c) • (v • x)) =
                  v • qmk (Classical.choose (hres_surj c) • x)
                rw [smul_comm, map_smul] }
          map_add' := fun c₁ c₂ ↦ by
            ext x
            change qmk (Classical.choose (hres_surj (c₁ + c₂)) • x) =
              qmk (Classical.choose (hres_surj c₁) • x) +
                qmk (Classical.choose (hres_surj c₂) • x)
            rw [← map_add, ← add_smul]
            apply hwd
            rw [Classical.choose_spec (hres_surj (c₁ + c₂)), map_add,
              Classical.choose_spec (hres_surj c₁), Classical.choose_spec (hres_surj c₂)]
          map_smul' := fun v c ↦ by
            ext x
            change qmk (Classical.choose (hres_surj (v • c)) • x) =
              v • qmk (Classical.choose (hres_surj c) • x)
            rw [← map_smul, ← mul_smul]
            apply hwd
            rw [Classical.choose_spec (hres_surj (v • c)), map_mul,
              Classical.choose_spec (hres_surj c), Algebra.smul_def] }
      let liftMap : κ ⊗[V] B →ₗ[V] (B ⧸ Iπ) := TensorProduct.lift bilin
      have h1 : liftMap ((1 : κ) ⊗ₜ[V] b) = Ideal.Quotient.mk Iπ b := by
        change qmk (Classical.choose (hres_surj 1) • b) = qmk b
        rw [hwd (Classical.choose (hres_surj 1)) 1 b
          (by rw [Classical.choose_spec (hres_surj 1), map_one]), one_smul]
      exact Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [← h1, ht0, map_zero]))
    · rintro ⟨q, rfl⟩
      rw [map_mul, hρB_alg]
      have hresπ : algebraMap V κ π = 0 := by
        rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
      rw [hresπ, map_zero, zero_mul]
  let ρ : A →+* MvPolynomial (Fin 2) κ := ρB.comp eB.symm.toRingHom
  have hρ_alg : ∀ v : V, ρ (algebraMap V A v) = MvPolynomial.C (algebraMap V κ v) := fun v ↦ by
    change ρB (eB.symm (algebraMap V A v)) = _; rw [eB.symm.commutes, hρB_alg]
  have hρ_ker : RingHom.ker ρ = Ideal.span {algebraMap V A π} := by
    ext a
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change ρB (eB.symm a) = 0 ↔ _
    rw [← RingHom.mem_ker, hρB_ker, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨eB b, eB.symm.injective ?_⟩
      rw [map_mul, eB.symm.commutes, eB.symm_apply_apply, hb]
    · rintro ⟨x, rfl⟩
      exact ⟨eB.symm x, by rw [map_mul, eB.symm.commutes]⟩
  obtain ⟨eA⟩ := nonempty_algEquiv_of_subalgebra hπ hres_surj hker A hspan ρ
    (hρB_surj.comp eB.symm.surjective) hρ_alg hρ_ker
  exact ⟨eB.trans eA⟩

end MainTheorem

end Polynomial.PlaneFibration
