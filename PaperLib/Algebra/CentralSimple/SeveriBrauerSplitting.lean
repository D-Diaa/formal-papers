module

public import PaperLib.Algebra.CentralSimple.SeveriBrauer
public import PaperLib.Algebra.CentralSimple.TwistedMvPolynomial
public import PaperLib.RepresentationTheory.Semilinear.Descent
public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.CentralSimple.Degree
public import TauCeti.Algebra.CrossedProduct.Splitting.Class

import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.Algebra.Matrix.BaseChange

/-!
# Generic Splitting Field of a Central Simple Algebra via Severi–Brauer Function Fields

For any finite-dimensional central simple algebra `B / K` of degree `n = deg K B` split by a finite
Galois extension `E / K` (`φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E`), normalizing the
Skolem–Noether descent conjugators at the identity (`g 1 = 1`) produces a normalized 2-cocycle
`normalizedSplittingCocycle φ` cohomologous to `TauCeti.cocycleOfSplitting φ`, hence representing
the Brauer class `[B]`.

Applying Hilbert–Speiser Galois descent (`PaperLib.RepresentationTheory.Semilinear.Descent`) to
the twisted `Gal(E / K)`-invariant left ideal of `F ⊗[L] (L ⊗[K] B)` whose rows are scalar
multiples of `[X₀ : X₁ : ⋯ : X_{n-1}]` inside `Matrix (Fin n) (Fin n) F`
(`F = degZeroSubfield (Fin n) E`), this module proves unconditionally under standard Lean axioms
that the invariant function field `L = TwistedMvPolynomial.invariantField g` splits `B`:
`IsSplittingField K B L` and `BrauerGroup.baseChange K L (BrauerGroup.mk (CSA.of K B)) = 1`.

## Main declarations

* `SeveriBrauerSplitting.normalizedSplittingConjugator`,
  `SeveriBrauerSplitting.normalizedSplittingCocycle`: identity-normalized splitting conjugators
  and 2-cocycle representing `[B]`.
* `SeveriBrauerSplitting.crossedProductClass_normalizedSplittingCocycle`: equality
  `crossedProductClass (normalizedSplittingCocycle φ) = mk (CSA.of K B)`.
* `SeveriBrauerSplitting.isSplittingField_invariantField`,
  `SeveriBrauerSplitting.baseChange_invariantField_eq_one`: Galois descent proof that `B` splits
  over `invariantField (normalizedSplittingConjugator φ)`.
-/

public section

open scoped TensorProduct

namespace SeveriBrauerSplitting

universe u v w

/-! ### 1. Identity-normalized splitting conjugators and cocycles -/

section NormalizedSplitting

variable {K : Type u} {B : Type v} {E : Type w}
  [Field K] [Ring B] [Algebra K B] [Field E] [Algebra K E]
  {n : ℕ} [Nonempty (Fin n)] (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)

omit [Nonempty (Fin n)] in
private lemma splittingAut_one_apply (m : Matrix (Fin n) (Fin n) E) :
    TauCeti.splittingAut φ 1 m = m := by
  rw [TauCeti.splittingAut_apply]
  have h1 : (((1 : E ≃ₐ[K] E).symm : E ≃ₐ[K] E) : E → E) = id := rfl
  have hmap : m.map ((1 : E ≃ₐ[K] E).symm) = m := by
    ext i j
    simp [Matrix.map_apply, h1]
  have hcongr : Algebra.TensorProduct.congr (1 : E ≃ₐ[K] E)
      (AlgEquiv.refl : B ≃ₐ[K] B) (φ.symm m) = φ.symm m := by
    induction φ.symm m using _root_.TensorProduct.inductionOn with
    | tmul e b => simp
    | add x y hx hy => rw [map_add, hx, hy]
  rw [hmap, hcongr, φ.apply_symm_apply]

/-- Identity-normalized Skolem–Noether conjugator `g : (E ≃ₐ[K] E) → GL_n(E)` obtained from
`TauCeti.splittingConjugator φ` by setting `g 1 = 1`. -/
noncomputable def normalizedSplittingConjugator (σ : E ≃ₐ[K] E) :
    Matrix.GeneralLinearGroup (Fin n) E :=
  let _ := Classical.decEq (E ≃ₐ[K] E)
  if σ = 1 then 1 else TauCeti.splittingConjugator φ σ

/-- Definitional expansion of `normalizedSplittingConjugator`. -/
theorem normalizedSplittingConjugator_def (σ : E ≃ₐ[K] E) :
    normalizedSplittingConjugator φ σ =
      let _ := Classical.decEq (E ≃ₐ[K] E)
      if σ = 1 then 1 else TauCeti.splittingConjugator φ σ := (rfl)

/-- Normalization at the identity: `normalizedSplittingConjugator φ 1 = 1`. -/
@[simp]
theorem normalizedSplittingConjugator_one :
    normalizedSplittingConjugator φ 1 = 1 := by
  classical
  simp [normalizedSplittingConjugator_def]

/-- Conjugation property for `normalizedSplittingConjugator`: for all `σ` and `m`,
`g σ * m * (g σ)⁻¹ = splittingAut φ σ m`. -/
theorem normalizedSplittingConjugator_mul_mul_inv (σ : E ≃ₐ[K] E)
    (m : Matrix (Fin n) (Fin n) E) :
    (normalizedSplittingConjugator φ σ : Matrix (Fin n) (Fin n) E) * m *
        ((normalizedSplittingConjugator φ σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) =
      TauCeti.splittingAut φ σ m := by
  classical
  by_cases hσ : σ = 1
  · subst hσ
    simp [normalizedSplittingConjugator_def, splittingAut_one_apply]
  · simp [normalizedSplittingConjugator_def, hσ, Matrix.coe_units_inv,
      TauCeti.splittingConjugator_mul_mul_inv]

/-- The normalized 2-cocycle attached to `normalizedSplittingConjugator φ`. -/
noncomputable def normalizedSplittingCocycle : TauCeti.TwoCocycle K E :=
  TauCeti.TwoCocycle.ofConjugators φ (normalizedSplittingConjugator φ)
    (normalizedSplittingConjugator_mul_mul_inv φ)

/-- Definitional expansion of `normalizedSplittingCocycle`. -/
theorem normalizedSplittingCocycle_def :
    normalizedSplittingCocycle φ =
      TauCeti.TwoCocycle.ofConjugators φ (normalizedSplittingConjugator φ)
        (normalizedSplittingConjugator_mul_mul_inv φ) := (rfl)

/-- Cocycle relation between `normalizedSplittingCocycle φ` and
`normalizedSplittingConjugator φ`. -/
theorem scalar_normalizedSplittingCocycle_mul (σ τ : E ≃ₐ[K] E) :
    Matrix.GeneralLinearGroup.scalar (Fin n)
        ((normalizedSplittingCocycle φ).toFun σ τ) *
      (normalizedSplittingConjugator φ σ *
        Matrix.GeneralLinearGroup.map (σ : E →+* E)
          (normalizedSplittingConjugator φ τ)) =
      normalizedSplittingConjugator φ (σ * τ) :=
  TauCeti.TwoCocycle.scalar_ofConjugators_mul φ (normalizedSplittingConjugator φ)
    (normalizedSplittingConjugator_mul_mul_inv φ) σ τ

/-- Normalization of `normalizedSplittingCocycle φ` at `(1, 1)`. -/
@[simp]
theorem normalizedSplittingCocycle_toFun_one_one :
    (normalizedSplittingCocycle φ).toFun 1 1 = 1 := by
  rw [normalizedSplittingCocycle_def, TauCeti.TwoCocycle.ofConjugators_toFun_eq_iff]
  have h1 : (normalizedSplittingConjugator φ 1 :
      Matrix.GeneralLinearGroup (Fin n) E) = 1 := normalizedSplittingConjugator_one φ
  simp [h1]

/-- `normalizedSplittingCocycle φ` is cohomologous to `TauCeti.cocycleOfSplitting φ`. -/
theorem cohomologous_normalizedSplittingCocycle :
    (normalizedSplittingCocycle φ).Cohomologous (TauCeti.cocycleOfSplitting φ) := by
  classical
  set g₁ := normalizedSplittingConjugator φ
  set g₂ := TauCeti.splittingConjugator φ
  let G₂ : Matrix (Fin n) (Fin n) E := (g₂ 1 : Matrix (Fin n) (Fin n) E)
  let G₂_inv : Matrix (Fin n) (Fin n) E :=
    (((g₂ 1)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E)
  have hG₂_inv : G₂_inv = G₂⁻¹ := Matrix.coe_units_inv (g₂ 1)
  have hinv_mul : G₂_inv * G₂ = 1 := by
    change (((g₂ 1)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) *
      (g₂ 1 : Matrix (Fin n) (Fin n) E) = 1
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one]
  have hcomm : ∀ m : Matrix (Fin n) (Fin n) E, G₂ * m = m * G₂ := by
    intro m
    have hconj := TauCeti.splittingConjugator_mul_mul_inv φ 1 m
    rw [splittingAut_one_apply] at hconj
    calc
      G₂ * m = G₂ * m * 1 := (mul_one _).symm
      _ = G₂ * m * (G₂_inv * G₂) := by rw [hinv_mul]
      _ = G₂ * m * G₂⁻¹ * G₂ := by rw [hG₂_inv, ← mul_assoc]
      _ = m * G₂ := by rw [hconj]
  have hdiag : ∀ i j : Fin n, i ≠ j → G₂ i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun (hcomm (Matrix.single j i (1 : E))) i) i
    change (∑ k : Fin n, G₂ i k * Matrix.single j i (1 : E) k i) =
      ∑ k : Fin n, Matrix.single j i (1 : E) i k * G₂ k i at h
    simpa only [Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, and_true, hij.symm, false_and,
      Finset.sum_const_zero] using h
  have heqdiag : ∀ i j : Fin n, G₂ j j = G₂ i i := by
    intro i j
    have h := congrFun (congrFun (hcomm (Matrix.single j i (1 : E))) j) i
    change (∑ k : Fin n, G₂ j k * Matrix.single j i (1 : E) k i) =
      ∑ k : Fin n, Matrix.single j i (1 : E) j k * G₂ k i at h
    simpa only [Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, and_true, true_and] using h
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  have hi₀_ne : G₂ i₀ i₀ ≠ 0 := by
    intro h0
    have hmul : G₂ * G₂_inv = 1 := by
      change (g₂ 1 : Matrix (Fin n) (Fin n) E) *
        (((g₂ 1)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) = 1
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one]
    have hent := congrFun (congrFun hmul i₀) i₀
    have hsum : ∑ k : Fin n, G₂ i₀ k * G₂_inv k i₀ = 1 := by
      simpa only [Matrix.mul_apply, Matrix.one_apply_eq] using hent
    have hzero : ∑ k : Fin n, G₂ i₀ k * G₂_inv k i₀ = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : i₀ = k
      · subst hk; simp [h0]
      · simp [hdiag i₀ k hk]
    exact one_ne_zero (hsum.symm.trans hzero)
  let u₁ : Eˣ := Units.mk0 (G₂ i₀ i₀) hi₀_ne
  have hg₂_1 : g₂ 1 = Matrix.GeneralLinearGroup.scalar (Fin n) u₁ := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change G₂ i j = (Matrix.GeneralLinearGroup.scalar (Fin n) u₁ : Matrix (Fin n) (Fin n) E) i j
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    by_cases hij : i = j
    · subst hij
      simpa [u₁, Matrix.diagonal_apply_eq] using heqdiag i₀ i
    · simpa [Matrix.diagonal_apply_ne _ hij] using hdiag i j hij
  let a : (E ≃ₐ[K] E) → Eˣ := fun σ ↦ if σ = 1 then u₁ else 1
  have ha_rel : ∀ σ : E ≃ₐ[K] E,
      Matrix.GeneralLinearGroup.scalar (Fin n) (a σ) * g₁ σ = g₂ σ := by
    intro σ
    by_cases hσ : σ = 1
    · subst hσ; simp [a, g₁, g₂, hg₂_1]
    · simp [a, g₁, g₂, normalizedSplittingConjugator_def, hσ]
  rw [TauCeti.TwoCocycle.cohomologous_iff]
  refine ⟨fun σ ↦ (a σ)⁻¹, fun σ τ ↦ ?_⟩
  have h1 := scalar_normalizedSplittingCocycle_mul φ σ τ
  have h2 := TauCeti.scalar_cocycleOfSplitting_mul φ σ τ
  change Matrix.GeneralLinearGroup.scalar (Fin n) ((normalizedSplittingCocycle φ).toFun σ τ) *
    (g₁ σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g₁ τ)) = g₁ (σ * τ) at h1
  change Matrix.GeneralLinearGroup.scalar (Fin n) ((TauCeti.cocycleOfSplitting φ).toFun σ τ) *
    (g₂ σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g₂ τ)) = g₂ (σ * τ) at h2
  have hsc : Matrix.GeneralLinearGroup.scalar (Fin n)
        ((TauCeti.cocycleOfSplitting φ).toFun σ τ * a σ *
          Units.map (σ : E →+* E) (a τ)) *
      (g₁ σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g₁ τ)) =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (a (σ * τ) * (normalizedSplittingCocycle φ).toFun σ τ) *
      (g₁ σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g₁ τ)) := by
    have hL : Matrix.GeneralLinearGroup.scalar (Fin n)
          ((TauCeti.cocycleOfSplitting φ).toFun σ τ * a σ *
            Units.map (σ : E →+* E) (a τ)) *
        (g₁ σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g₁ τ)) =
        g₂ (σ * τ) := by
      rw [← ha_rel σ, ← ha_rel τ, map_mul,
        Matrix.GeneralLinearGroup.map_scalar] at h2
      calc
        Matrix.GeneralLinearGroup.scalar (Fin n)
              ((TauCeti.cocycleOfSplitting φ).toFun σ τ * a σ *
                Units.map (σ : E →+* E) (a τ)) *
            (g₁ σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g₁ τ))
            = Matrix.GeneralLinearGroup.scalar (Fin n)
                  ((TauCeti.cocycleOfSplitting φ).toFun σ τ) *
                ((Matrix.GeneralLinearGroup.scalar (Fin n) (a σ) *
                  (Matrix.GeneralLinearGroup.scalar (Fin n) (Units.map (σ : E →+* E) (a τ)) *
                    g₁ σ)) * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g₁ τ)) := by
              simp only [map_mul, mul_assoc]
        _ = Matrix.GeneralLinearGroup.scalar (Fin n)
                  ((TauCeti.cocycleOfSplitting φ).toFun σ τ) *
                ((Matrix.GeneralLinearGroup.scalar (Fin n) (a σ) *
                  (g₁ σ *
                    Matrix.GeneralLinearGroup.scalar (Fin n) (Units.map (σ : E →+* E) (a τ)))) *
                  Matrix.GeneralLinearGroup.map (σ : E →+* E) (g₁ τ)) := by
              have hcm := Matrix.GeneralLinearGroup.scalar_commute
                (Units.map (σ : E →+* E) (a τ)) (g₁ σ)
              rw [hcm]
        _ = g₂ (σ * τ) := by
              simpa only [mul_assoc] using h2
    have hR : Matrix.GeneralLinearGroup.scalar (Fin n)
          (a (σ * τ) * (normalizedSplittingCocycle φ).toFun σ τ) *
        (g₁ σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g₁ τ)) =
        g₂ (σ * τ) := by
      rw [map_mul, mul_assoc, h1, ha_rel (σ * τ)]
    exact hL.trans hR.symm
  have hsc' : Matrix.GeneralLinearGroup.scalar (Fin n)
        ((TauCeti.cocycleOfSplitting φ).toFun σ τ * a σ *
          Units.map (σ : E →+* E) (a τ)) =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (a (σ * τ) * (normalizedSplittingCocycle φ).toFun σ τ) :=
    mul_right_cancel hsc
  have hent := congrFun (congrFun (congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) E ↦
    (M : Matrix (Fin n) (Fin n) E)) hsc') i₀) i₀
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass] at hent
  have hres : ((TauCeti.cocycleOfSplitting φ).toFun σ τ : E) * (a σ : E) * σ (a τ : E) =
      (a (σ * τ) : E) * ((normalizedSplittingCocycle φ).toFun σ τ : E) := hent
  have haσ0 : (a σ : E) ≠ 0 := (a σ).ne_zero
  have haτ0 : σ (a τ : E) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (a τ).ne_zero
  simp only [Units.val_inv_eq_inv_val, inv_inv, map_inv₀]
  calc
    ((TauCeti.cocycleOfSplitting φ).toFun σ τ : E) =
        (((TauCeti.cocycleOfSplitting φ).toFun σ τ : E) * (a σ : E) * σ (a τ : E)) *
          ((σ (a τ : E))⁻¹ * (a σ : E)⁻¹) := by
          field_simp [haσ0, haτ0]
    _ = ((a (σ * τ) : E) * ((normalizedSplittingCocycle φ).toFun σ τ : E)) *
          ((σ (a τ : E))⁻¹ * (a σ : E)⁻¹) := by rw [hres]
    _ = ((normalizedSplittingCocycle φ).toFun σ τ : E) * (σ (a τ : E))⁻¹ *
          (a (σ * τ) : E) * (a σ : E)⁻¹ := by ring

end NormalizedSplitting

section CrossedProductClass

variable {K : Type u} {B : Type u} {E : Type u}
  [Field K] [Ring B] [Algebra K B] [Algebra.IsCentral K B] [IsSimpleRing B]
  [FiniteDimensional K B] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
  {n : ℕ} [Nonempty (Fin n)] (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)

/-- The Brauer class of `normalizedSplittingCocycle φ` equals `BrauerGroup.mk (CSA.of K B)`. -/
theorem crossedProductClass_normalizedSplittingCocycle :
    TauCeti.BrauerGroup.crossedProductClass (normalizedSplittingCocycle φ) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B) := by
  rw [TauCeti.BrauerGroup.crossedProductClass_eq_of_cohomologous
      (cohomologous_normalizedSplittingCocycle φ)]
  exact TauCeti.BrauerGroup.crossedProductClass_cocycleOfSplitting φ

end CrossedProductClass

/-! ### 2. Severi–Brauer splitting via Galois descent -/

section GenericSplitting

private noncomputable def coordRatio {E : Type*} [Field E] {n : ℕ} [NeZero n] (j : Fin n) :
    TwistedMvPolynomial.degZeroSubfield (Fin n) E :=
  ⟨algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
      (MvPolynomial.X j) /
    algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
      (MvPolynomial.X 0),
    TwistedMvPolynomial.X_div_X_mem_degZeroSubfield j 0⟩

private lemma coordRatio_zero {E : Type*} [Field E] {n : ℕ} [NeZero n] :
    (coordRatio (0 : Fin n) : TwistedMvPolynomial.degZeroSubfield (Fin n) E) = 1 := by
  apply Subtype.ext
  have hx0 : algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
      (MvPolynomial.X (0 : Fin n)) ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp (MvPolynomial.X_ne_zero 0)
  simp [coordRatio]

private lemma twistedDegZeroEquiv_coordRatio_sum
    {E : Type*} [Field E] {n : ℕ} [NeZero n]
    (σ : E ≃+* E) (gσ : Matrix.GeneralLinearGroup (Fin n) E) :
    ∃ cσ : TwistedMvPolynomial.degZeroSubfield (Fin n) E, ∀ j : Fin n,
      ∑ l : Fin n,
        TwistedMvPolynomial.twistedDegZeroEquiv σ gσ (coordRatio l) *
          TwistedMvPolynomial.degZeroBaseHom (Fin n) E
            (((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) l j) =
        cσ * coordRatio j := by
  let S := MvPolynomial (Fin n) E
  let R := FractionRing S
  let m : S →+* R := algebraMap S R
  let θ := TwistedMvPolynomial.twistedPolyEquiv σ gσ
  let Θ := TwistedMvPolynomial.twistedFracRingEquiv σ gσ
  let x0 : R := m (MvPolynomial.X 0)
  let y0 : R := Θ x0
  have hx0_ne : x0 ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp (MvPolynomial.X_ne_zero 0)
  have hθ0_ne : θ (MvPolynomial.X 0) ≠ 0 :=
    mt (map_eq_zero_iff θ θ.injective).mp (MvPolynomial.X_ne_zero 0)
  have hy0_eq : y0 = m (θ (MvPolynomial.X 0)) :=
    TwistedMvPolynomial.twistedFracRingEquiv_algebraMap σ gσ (MvPolynomial.X 0)
  have hy0_ne : y0 ≠ 0 := by
    rw [hy0_eq]
    exact mt IsFractionRing.to_map_eq_zero_iff.mp hθ0_ne
  let cσ : TwistedMvPolynomial.degZeroSubfield (Fin n) E :=
    ⟨x0 / y0, by
      rw [hy0_eq]
      exact TwistedMvPolynomial.div_mem_degZeroSubfield
        (MvPolynomial.isHomogeneous_X E 0)
        (TwistedMvPolynomial.isHomogeneous_twistedPolyEquiv σ gσ
          (MvPolynomial.isHomogeneous_X E 0))
        hθ0_ne⟩
  refine ⟨cσ, fun j ↦ Subtype.ext ?_⟩
  have hterm : ∀ l : Fin n,
      (TwistedMvPolynomial.twistedDegZeroEquiv σ gσ (coordRatio l) : R) =
        (x0 / y0) * ∑ r : Fin n,
          m (MvPolynomial.C ((gσ : Matrix (Fin n) (Fin n) E) r l)) *
            (coordRatio (E := E) r : R) := by
    intro l
    rw [TwistedMvPolynomial.coe_twistedDegZeroEquiv_apply]
    change Θ (m (MvPolynomial.X l) / x0) = _
    rw [TwistedMvPolynomial.twistedFracRingEquiv_div,
      TwistedMvPolynomial.twistedFracRingEquiv_algebraMap,
      TwistedMvPolynomial.twistedPolyEquiv_X, map_sum]
    have hsum : (∑ r : Fin n, m (MvPolynomial.C ((gσ : Matrix (Fin n) (Fin n) E) r l) *
        MvPolynomial.X r)) =
        (∑ r : Fin n, m (MvPolynomial.C ((gσ : Matrix (Fin n) (Fin n) E) r l)) *
          (coordRatio (E := E) r : R)) * x0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : (coordRatio (E := E) r : R) * x0 = m (MvPolynomial.X r) :=
        div_mul_cancel₀ _ hx0_ne
      rw [map_mul, mul_assoc, hr]
    change (∑ r : Fin n, m (MvPolynomial.C ((gσ : Matrix (Fin n) (Fin n) E) r l) *
        MvPolynomial.X r)) / y0 = _
    rw [hsum]
    ring
  let fSub : TwistedMvPolynomial.degZeroSubfield (Fin n) E →+* R :=
    (TwistedMvPolynomial.degZeroSubfield (Fin n) E).subtype
  have hsum_coe : (↑(∑ l : Fin n,
      TwistedMvPolynomial.twistedDegZeroEquiv σ gσ (coordRatio l) *
        TwistedMvPolynomial.degZeroBaseHom (Fin n) E
          (((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) :
            Matrix (Fin n) (Fin n) E) l j)) : R) =
      ∑ l : Fin n,
        (TwistedMvPolynomial.twistedDegZeroEquiv σ gσ (coordRatio l) : R) *
          (TwistedMvPolynomial.degZeroBaseHom (Fin n) E
            (((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) :
              Matrix (Fin n) (Fin n) E) l j) : R) := by
    change fSub (∑ l : Fin n, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact map_mul fSub _ _
  rw [hsum_coe]
  have hlhs : (∑ l : Fin n,
      (TwistedMvPolynomial.twistedDegZeroEquiv σ gσ (coordRatio l) : R) *
        (TwistedMvPolynomial.degZeroBaseHom (Fin n) E
          (((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) :
            Matrix (Fin n) (Fin n) E) l j) : R)) =
      (x0 / y0) * ∑ l : Fin n, (∑ r : Fin n,
          m (MvPolynomial.C ((gσ : Matrix (Fin n) (Fin n) E) r l)) *
            (coordRatio (E := E) r : R)) *
        m (MvPolynomial.C (((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) :
          Matrix (Fin n) (Fin n) E) l j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hterm l, TwistedMvPolynomial.coe_degZeroBaseHom_apply]
    ring
  rw [hlhs]
  have hinner : (∑ l : Fin n, (∑ r : Fin n,
        m (MvPolynomial.C ((gσ : Matrix (Fin n) (Fin n) E) r l)) *
          (coordRatio (E := E) r : R)) *
      m (MvPolynomial.C (((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) :
        Matrix (Fin n) (Fin n) E) l j))) = (coordRatio (E := E) j : R) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinv : ∀ r : Fin n,
        ∑ l : Fin n, m (MvPolynomial.C ((gσ : Matrix (Fin n) (Fin n) E) r l)) *
            (coordRatio (E := E) r : R) *
          m (MvPolynomial.C (((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) :
            Matrix (Fin n) (Fin n) E) l j)) =
          (coordRatio (E := E) r : R) * if r = j then 1 else 0 := by
      intro r
      have hfac : (∑ l : Fin n, m (MvPolynomial.C ((gσ : Matrix (Fin n) (Fin n) E) r l)) *
          (coordRatio (E := E) r : R) *
          m (MvPolynomial.C (((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) :
            Matrix (Fin n) (Fin n) E) l j))) =
          (coordRatio (E := E) r : R) * m (MvPolynomial.C
            (∑ l : Fin n, (gσ : Matrix (Fin n) (Fin n) E) r l *
              ((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) :
                Matrix (Fin n) (Fin n) E) l j)) := by
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul, map_mul]
        ring
      have hmat : ∑ l : Fin n, (gσ : Matrix (Fin n) (Fin n) E) r l *
          ((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) l j =
          if r = j then 1 else 0 := by
        have hmul : (gσ : Matrix (Fin n) (Fin n) E) *
            ((gσ⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one]
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul r) j
      rw [hfac, hmat]
      split_ifs <;> simp
    simp_rw [hinv]
    simp
  rw [hinner]
  rfl

private def rowRatioIdeal (F : Type*) [Field F] {n : ℕ} [NeZero n] (v : Fin n → F) :
    Ideal (Matrix (Fin n) (Fin n) F) where
  carrier := {M | ∀ i j : Fin n, M i j = M i 0 * v j}
  zero_mem' i j := by simp
  add_mem' {A B} hA hB i j := by
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at hA hB ⊢
    rw [hA i j, hB i j, add_mul]
  smul_mem' A {M} hM i j := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Matrix.mul_apply] at hM ⊢
    calc
      ∑ k : Fin n, A i k * M k j = ∑ k : Fin n, A i k * (M k 0 * v j) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hM k j]
      _ = (∑ k : Fin n, A i k * M k 0) * v j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

private def rowRatioIdealEquiv (F : Type*) [Field F] {n : ℕ} [NeZero n] (v : Fin n → F)
    (hv0 : v 0 = 1) : rowRatioIdeal F v ≃ₗ[F] (Fin n → F) where
  toFun M i := M.1 i 0
  invFun w := ⟨Matrix.of fun i j ↦ w i * v j, fun i j ↦ by
    simp [Matrix.of_apply, hv0]⟩
  left_inv M := by
    ext i j
    exact (M.2 i j).symm
  right_inv w := by
    ext i
    simp [hv0]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def invariantBaseMatrixIso
    {K : Type u} {B : Type v} {E : Type w}
    [Field K] [Ring B] [Algebra K B] [Field E] [Algebra K E]
    {n : ℕ} (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (F : Type w) [Field F] [Algebra E F] [Algebra K F] [IsScalarTower K E F] :
    F ⊗[K] B ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
  ((TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv K E B F).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) φ)).trans
    (TauCeti.Algebra.matrixBaseChangeAlgEquiv E F (Fin n))

private lemma invariantBaseMatrixIso_tmul
    {K : Type u} {B : Type v} {E : Type w}
    [Field K] [Ring B] [Algebra K B] [Field E] [Algebra K E]
    {n : ℕ} (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (F : Type w) [Field F] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (f : F) (b : B) :
    invariantBaseMatrixIso φ F (f ⊗ₜ[K] b) = f • ((φ (1 ⊗ₜ[K] b)).map (algebraMap E F)) := by
  unfold invariantBaseMatrixIso
  change TauCeti.Algebra.matrixBaseChangeAlgEquiv E F (Fin n)
    (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) φ
      ((TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv K E B F).symm (f ⊗ₜ[K] b))) = _
  rw [TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_tmul]
  change TauCeti.Algebra.matrixBaseChangeAlgEquiv E F (Fin n) (f ⊗ₜ[E] φ (1 ⊗ₜ[K] b)) = _
  rw [TauCeti.Algebra.matrixBaseChangeAlgEquiv_tmul]

private noncomputable def invariantTowerMatrixIso
    {K : Type u} {B : Type v} {E : Type w}
    [Field K] [Ring B] [Algebra K B] [Field E] [Algebra K E]
    {n : ℕ} (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (L F : Type w) [Field L] [Field F] [Algebra K L] [Algebra L F]
    [Algebra E F] [Algebra K F] [IsScalarTower K E F] [IsScalarTower K L F] :
    F ⊗[L] (L ⊗[K] B) ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
  (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv K L B F).trans
    (invariantBaseMatrixIso φ F)

private lemma invariantTowerMatrixIso_tmul
    {K : Type u} {B : Type v} {E : Type w}
    [Field K] [Ring B] [Algebra K B] [Field E] [Algebra K E]
    {n : ℕ} (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (L F : Type w) [Field L] [Field F] [Algebra K L] [Algebra L F]
    [Algebra E F] [Algebra K F] [IsScalarTower K E F] [IsScalarTower K L F]
    (f : F) (l : L) (b : B) :
    invariantTowerMatrixIso φ L F (f ⊗ₜ[L] (l ⊗ₜ[K] b)) =
      (algebraMap L F l * f) • ((φ (1 ⊗ₜ[K] b)).map (algebraMap E F)) := by
  unfold invariantTowerMatrixIso
  rw [AlgEquiv.trans_apply, TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv_tmul,
    invariantBaseMatrixIso_tmul, Algebra.smul_def l f]

private lemma scalarExtension_invariantTowerMatrixIso
    {K : Type u} {B : Type v} {E L F : Type w}
    [Field K] [Ring B] [Algebra K B] [Field E] [Algebra K E]
    {n : ℕ} (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra E F] [Algebra K F]
    [IsScalarTower K E F] [IsScalarTower K L F]
    [MulSemiringAction (E ≃ₐ[K] E) F] [SMulCommClass (E ≃ₐ[K] E) L F]
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (hg_conj : ∀ (σ : E ≃ₐ[K] E) (m : Matrix (Fin n) (Fin n) E),
      (g σ : Matrix (Fin n) (Fin n) E) * m *
          ((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) =
        TauCeti.splittingAut φ σ m)
    (hsmul_E : ∀ (σ : E ≃ₐ[K] E) (e : E),
      σ • (algebraMap E F e) = algebraMap E F (σ e))
    (σ : E ≃ₐ[K] E) (z : F ⊗[L] (L ⊗[K] B)) :
    let Φ := invariantTowerMatrixIso φ L F
    let ρ := Representation.scalarExtension L (E ≃ₐ[K] E) F (L ⊗[K] B)
    let ι_EF : E →+* F := algebraMap E F
    let ασ : F →+* F := MulSemiringAction.toRingHom (E ≃ₐ[K] E) F σ
    Φ (ρ σ z) =
      ((ι_EF.mapMatrix (g σ : Matrix (Fin n) (Fin n) E)) * ((Φ z).map ασ)) *
        (ι_EF.mapMatrix
          (((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E)) := by
  classical
  dsimp only
  let Φ := invariantTowerMatrixIso φ L F
  let ρ := Representation.scalarExtension L (E ≃ₐ[K] E) F (L ⊗[K] B)
  let ι_EF : E →+* F := algebraMap E F
  let ασ : F →+* F := MulSemiringAction.toRingHom (E ≃ₐ[K] E) F σ
  have hασ_EF : ∀ e : E, ασ (ι_EF e) = ι_EF (σ e) := hsmul_E σ
  have hlhs_add : ∀ x y : F ⊗[L] (L ⊗[K] B), Φ (ρ σ (x + y)) = Φ (ρ σ x) + Φ (ρ σ y) :=
    fun x y ↦ by rw [map_add, map_add]
  have hrhs_add : ∀ x y : F ⊗[L] (L ⊗[K] B),
      (ι_EF.mapMatrix (g σ : Matrix (Fin n) (Fin n) E) * ((Φ (x + y)).map ασ)) *
        ι_EF.mapMatrix
          (((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) =
      (ι_EF.mapMatrix (g σ : Matrix (Fin n) (Fin n) E) * ((Φ x).map ασ)) *
          ι_EF.mapMatrix
            (((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) +
        (ι_EF.mapMatrix (g σ : Matrix (Fin n) (Fin n) E) * ((Φ y).map ασ)) *
          ι_EF.mapMatrix
            (((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
    intro x y
    rw [map_add, Matrix.map_add _ (fun _ _ ↦ map_add ασ _ _), mul_add, add_mul]
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => rw [hlhs_add, hrhs_add, hx, hy]
  | tmul f u =>
    rw [Representation.scalarExtension_tmul]
    induction u using _root_.TensorProduct.inductionOn with
    | add u₁ u₂ hu₁ hu₂ =>
      rw [_root_.TensorProduct.tmul_add, _root_.TensorProduct.tmul_add, map_add, map_add,
        Matrix.map_add _ (fun _ _ ↦ map_add ασ _ _), mul_add, add_mul, hu₁, hu₂]
    | tmul l b =>
      rw [invariantTowerMatrixIso_tmul, invariantTowerMatrixIso_tmul]
      have hsc_left : ασ (algebraMap L F l * f) = algebraMap L F l * (σ • f) := by
        change σ • (algebraMap L F l * f) = algebraMap L F l * (σ • f)
        rw [← Algebra.smul_def, smul_comm, Algebra.smul_def]
      have hmap_mat : ((algebraMap L F l * f) • (φ (1 ⊗ₜ[K] b)).map ι_EF).map ασ =
          (algebraMap L F l * (σ • f)) • ((φ (1 ⊗ₜ[K] b)).map σ).map ι_EF := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hsc_left]
        rw [hασ_EF]
      rw [hmap_mat, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have hconj := hg_conj σ ((φ (1 ⊗ₜ[K] b)).map σ)
      have hsplit : TauCeti.splittingAut φ σ ((φ (1 ⊗ₜ[K] b)).map σ) = φ (1 ⊗ₜ[K] b) := by
        rw [TauCeti.splittingAut_map, φ.symm_apply_apply]
        simp
      rw [hsplit] at hconj
      have hmap_conj := congrArg (Matrix.map · ι_EF) hconj
      simpa only [Matrix.map_mul, RingHom.mapMatrix_apply] using hmap_conj.symm

private lemma rowRatioIdeal_isSemilinearSubmodule
    {K : Type u} {B : Type v} {E L F : Type w}
    [Field K] [Ring B] [Algebra K B] [Field E] [Algebra K E]
    {n : ℕ} [NeZero n] (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra E F] [Algebra K F]
    [IsScalarTower K E F] [IsScalarTower K L F]
    [MulSemiringAction (E ≃ₐ[K] E) F] [SMulCommClass (E ≃ₐ[K] E) L F]
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (hg_conj : ∀ (σ : E ≃ₐ[K] E) (m : Matrix (Fin n) (Fin n) E),
      (g σ : Matrix (Fin n) (Fin n) E) * m *
          ((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) =
        TauCeti.splittingAut φ σ m)
    (hsmul_E : ∀ (σ : E ≃ₐ[K] E) (e : E),
      σ • (algebraMap E F e) = algebraMap E F (σ e))
    (v : Fin n → F) (hv0 : v 0 = 1)
    (hv_act : ∀ σ : E ≃ₐ[K] E, ∃ cσ : F, ∀ j : Fin n,
      ∑ l : Fin n, (σ • v l) *
        (algebraMap E F (((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) l j)) = cσ * v j) :
    let Φ := invariantTowerMatrixIso φ L F
    let J_F : Ideal (F ⊗[L] (L ⊗[K] B)) := (rowRatioIdeal F v).comap Φ.toRingHom
    let U_F : Submodule F (F ⊗[L] (L ⊗[K] B)) :=
      (J_F : Submodule (F ⊗[L] (L ⊗[K] B)) _).restrictScalars F
    (Representation.scalarExtension L (E ≃ₐ[K] E) F (L ⊗[K] B)).IsSemilinearSubmodule U_F := by
  dsimp only
  let Φ := invariantTowerMatrixIso φ L F
  let ι_EF : E →+* F := algebraMap E F
  rw [Representation.isSemilinearSubmodule_iff]
  intro σ z hz
  change Φ (Representation.scalarExtension L (E ≃ₐ[K] E) F (L ⊗[K] B) σ z) ∈ rowRatioIdeal F v
  rw [scalarExtension_invariantTowerMatrixIso φ g hg_conj hsmul_E σ z]
  obtain ⟨cσ, hcσ⟩ := hv_act σ
  have hz_Iv : ∀ i j : Fin n, Φ z i j = Φ z i 0 * v j := hz
  let Gσ : Matrix (Fin n) (Fin n) F := ι_EF.mapMatrix (g σ : Matrix (Fin n) (Fin n) E)
  let Gσ_inv : Matrix (Fin n) (Fin n) F :=
    ι_EF.mapMatrix
      (((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E)
  let ασ : F →+* F := MulSemiringAction.toRingHom (E ≃ₐ[K] E) F σ
  have hασ : ∀ x : F, ασ x = σ • x := fun _ ↦ rfl
  intro i j
  have hcalc : ∀ t : Fin n,
      (Gσ * ((Φ z).map ασ) * Gσ_inv) i t =
        (∑ k : Fin n, Gσ i k * (ασ (Φ z k 0) * cσ)) * v t := by
    intro t
    rw [Matrix.mul_apply]
    calc
      ∑ l : Fin n, (Gσ * (Φ z).map ασ) i l * Gσ_inv l t
          = ∑ l : Fin n, (∑ k : Fin n, Gσ i k * ασ (Φ z k l)) * Gσ_inv l t := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp [Matrix.mul_apply, Matrix.map_apply]
      _ = ∑ k : Fin n, Gσ i k * (ασ (Φ z k 0) * ∑ l : Fin n, ασ (v l) * Gσ_inv l t) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hz_Iv k l, map_mul]
            ring
      _ = ∑ k : Fin n, Gσ i k * (ασ (Φ z k 0) * (cσ * v t)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have heq : (∑ l : Fin n, ασ (v l) * Gσ_inv l t) = cσ * v t := by
              simp only [hασ, Gσ_inv, RingHom.mapMatrix_apply, Matrix.map_apply]
              exact hcσ t
            rw [heq]
      _ = (∑ k : Fin n, Gσ i k * (ασ (Φ z k 0) * cσ)) * v t := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcalc j, hcalc 0, hv0, mul_one]

private lemma isSplittingField_of_galoisDescent_matrix
    {K : Type u} {B : Type v} {E L F : Type w}
    [Field K] [Ring B] [Algebra K B] [Algebra.IsCentral K B] [IsSimpleRing B]
    [FiniteDimensional K B] [Field E] [Algebra K E] [FiniteDimensional K E]
    {n : ℕ} [NeZero n] (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra E F] [Algebra K F]
    [IsScalarTower K E F] [IsScalarTower K L F]
    [MulSemiringAction (E ≃ₐ[K] E) F] [SMulCommClass (E ≃ₐ[K] E) L F]
    [IsGaloisGroup (E ≃ₐ[K] E) L F]
    (g : (E ≃ₐ[K] E) → Matrix.GeneralLinearGroup (Fin n) E)
    (hg_conj : ∀ (σ : E ≃ₐ[K] E) (m : Matrix (Fin n) (Fin n) E),
      (g σ : Matrix (Fin n) (Fin n) E) * m *
          ((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) =
        TauCeti.splittingAut φ σ m)
    (hsmul_E : ∀ (σ : E ≃ₐ[K] E) (e : E),
      σ • (algebraMap E F e) = algebraMap E F (σ e))
    (v : Fin n → F) (hv0 : v 0 = 1)
    (hv_act : ∀ σ : E ≃ₐ[K] E, ∃ cσ : F, ∀ j : Fin n,
      ∑ l : Fin n, (σ • v l) *
        (algebraMap E F (((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) l j)) = cσ * v j) :
    TauCeti.Algebra.IsSplittingField K B L := by
  classical
  have hdeg : TauCeti.Algebra.deg K B = n := by
    have hsq : Module.finrank K B = n ^ 2 :=
      TauCeti.Algebra.finrank_eq_sq_of_algEquiv_matrix K B E φ
    exact TauCeti.Algebra.deg_eq_of_finrank_eq_sq hsq
  have hdegL : TauCeti.Algebra.deg L (L ⊗[K] B) = n := by
    rw [TauCeti.Algebra.deg_baseChange K L B, hdeg]
  let Φ := invariantTowerMatrixIso φ L F
  let I_v : Ideal (Matrix (Fin n) (Fin n) F) := rowRatioIdeal F v
  have hfin_Iv : Module.finrank F I_v = n := by
    rw [(rowRatioIdealEquiv F v hv0).finrank_eq]
    simp
  let J_F : Ideal (F ⊗[L] (L ⊗[K] B)) := I_v.comap Φ.toRingHom
  let eJ : J_F ≃ₗ[F] I_v :=
    { toFun := fun x ↦ ⟨Φ x.1, x.2⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, by
        change Φ (Φ.symm y.1) ∈ I_v
        rw [Φ.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (Φ.toLinearEquiv.map_smul c x.1) }
  have hfin_JF : Module.finrank F J_F = n := by
    rw [eJ.finrank_eq, hfin_Iv]
  let ρ : Representation L (E ≃ₐ[K] E) (F ⊗[L] (L ⊗[K] B)) :=
    Representation.scalarExtension L (E ≃ₐ[K] E) F (L ⊗[K] B)
  let U_F : Submodule F (F ⊗[L] (L ⊗[K] B)) :=
    (J_F : Submodule (F ⊗[L] (L ⊗[K] B)) _).restrictScalars F
  have hfin_UF : Module.finrank F U_F = n := hfin_JF
  have hU_F : ρ.IsSemilinearSubmodule U_F :=
    rowRatioIdeal_isSemilinearSubmodule φ g hg_conj hsmul_E v hv0 hv_act
  let W : Submodule L ρ.invariants := ρ.galoisSubmoduleToInvariants ⟨U_F, hU_F⟩
  let e_inv := Representation.scalarExtensionInvariantsEquiv L (E ≃ₐ[K] E) F (L ⊗[K] B)
  let I_L_sub : Submodule L (L ⊗[K] B) := W.comap e_inv.toLinearMap
  let I_L : Ideal (L ⊗[K] B) :=
    { carrier := (I_L_sub : Set (L ⊗[K] B))
      zero_mem' := I_L_sub.zero_mem
      add_mem' := fun hx hy ↦ I_L_sub.add_mem hx hy
      smul_mem' := by
        intro x y hy
        change e_inv (x * y) ∈ W
        change e_inv y ∈ W at hy
        rw [Representation.mem_galoisSubmoduleToInvariants_iff,
          Representation.coe_scalarExtensionInvariantsEquiv_apply] at hy ⊢
        have hmul : (1 ⊗ₜ[L] (x * y) : F ⊗[L] (L ⊗[K] B)) =
            (1 ⊗ₜ[L] x) * (1 ⊗ₜ[L] y) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        change (1 ⊗ₜ[L] (x * y) : F ⊗[L] (L ⊗[K] B)) ∈ J_F
        rw [hmul]
        exact J_F.mul_mem_left (1 ⊗ₜ[L] x) hy }
  let ρ_U : Representation L (E ≃ₐ[K] E) U_F := ρ.semilinearSubrep hU_F
  let e_W_inv : W ≃ₗ[L] ρ_U.invariants :=
    { toFun := fun w ↦
        let hw : w.1.1 ∈ U_F := (ρ.mem_galoisSubmoduleToInvariants_iff ⟨U_F, hU_F⟩ w.1).mp w.2
        ⟨(⟨w.1.1, hw⟩ : U_F), (ρ_U.mem_invariants (⟨w.1.1, hw⟩ : U_F)).mpr fun σ ↦ by
          apply Subtype.ext
          change (ρ_U σ (⟨w.1.1, hw⟩ : U_F) : F ⊗[L] (L ⊗[K] B)) = w.1.1
          rw [Representation.coe_semilinearSubrep_apply]
          exact (ρ.mem_invariants w.1.1).mp w.1.2 σ⟩
      invFun := fun u ↦
        let hu : u.1.1 ∈ ρ.invariants := (ρ.mem_invariants u.1.1).mpr fun σ ↦ by
          have h := congrArg Subtype.val ((ρ_U.mem_invariants u.1).mp u.2 σ)
          rwa [Representation.coe_semilinearSubrep_apply] at h
        ⟨⟨u.1.1, hu⟩, (ρ.mem_galoisSubmoduleToInvariants_iff ⟨U_F, hU_F⟩ ⟨u.1.1, hu⟩).mpr u.1.2⟩
      left_inv := fun w ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun u ↦ Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  let e_IL_W : I_L ≃ₗ[L] W :=
    { toFun := fun x ↦ ⟨e_inv x.1, x.2⟩
      invFun := fun w ↦ ⟨e_inv.symm w.1, by
        change e_inv (e_inv.symm w.1) ∈ W
        rw [e_inv.apply_symm_apply]
        exact w.2⟩
      left_inv := fun x ↦ Subtype.ext (e_inv.symm_apply_apply x.1)
      right_inv := fun w ↦ Subtype.ext (e_inv.apply_symm_apply w.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  have hfin_IL : Module.finrank L I_L = n := by
    have h1 : Module.finrank L I_L = Module.finrank L W := e_IL_W.finrank_eq
    have h2 : Module.finrank L W = Module.finrank L ρ_U.invariants := e_W_inv.finrank_eq
    have h3 : Module.finrank F U_F = Module.finrank L ρ_U.invariants :=
      Representation.finrank_eq_finrank_invariants F ρ_U
    omega
  refine (PaperLib.Algebra.isSplittingField_iff_exists_isSeveriBrauerIdeal K B L).mpr ⟨I_L, ?_⟩
  rw [PaperLib.Algebra.isSeveriBrauerIdeal_iff, hfin_IL, hdegL]

/-- **Generic splitting theorem for `invariantField`**: for any finite-dimensional central simple
`K`-algebra `B` split by a finite Galois extension `E / K` via
`φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E`, the invariant function field
`L = TwistedMvPolynomial.invariantField (normalizedSplittingConjugator φ)` splits `B`. -/
theorem isSplittingField_invariantField
    {K : Type u} {B : Type v} {E : Type w}
    [Field K] [Ring B] [Algebra K B] [Algebra.IsCentral K B] [IsSimpleRing B]
    [FiniteDimensional K B] [Field E] [Algebra K E] [FiniteDimensional K E]
    {n : ℕ} [NeZero n] (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    let _ : Algebra K
        (TwistedMvPolynomial.invariantField (normalizedSplittingConjugator φ)) :=
      (TwistedMvPolynomial.invariantBaseHom (normalizedSplittingConjugator φ)).toAlgebra
    TauCeti.Algebra.IsSplittingField K B
      (TwistedMvPolynomial.invariantField (normalizedSplittingConjugator φ)) := by
  let g := normalizedSplittingConjugator φ
  let c := normalizedSplittingCocycle φ
  let F := TwistedMvPolynomial.degZeroSubfield (Fin n) E
  let L := TwistedMvPolynomial.invariantField g
  let _ : Algebra K L := (TwistedMvPolynomial.invariantBaseHom g).toAlgebra
  let ι_EF : E →+* F := TwistedMvPolynomial.degZeroBaseHom (Fin n) E
  let _ : Algebra E F := ι_EF.toAlgebra
  let _ : Algebra K F := (ι_EF.comp (algebraMap K E)).toAlgebra
  have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K L F :=
    IsScalarTower.of_algebraMap_eq fun k ↦
      Subtype.ext (congrArg Subtype.val (TwistedMvPolynomial.coe_invariantBaseHom_apply g k)).symm
  have hg1 : g 1 = 1 := normalizedSplittingConjugator_one φ
  have hc : ∀ σ τ : E ≃ₐ[K] E,
      Matrix.GeneralLinearGroup.scalar (Fin n) (c.toFun σ τ) *
        (g σ * Matrix.GeneralLinearGroup.map (σ : E →+* E) (g τ)) = g (σ * τ) :=
    scalar_normalizedSplittingCocycle_mul φ
  let _ : MulSemiringAction (E ≃ₐ[K] E) F :=
    { smul σ z := TwistedMvPolynomial.twistedDegZeroEquiv σ.toRingEquiv (g σ) z
      one_smul z := by
        have h1 : (1 : E ≃ₐ[K] E).toRingEquiv = RingEquiv.refl E := by
          ext x; rfl
        change TwistedMvPolynomial.twistedDegZeroEquiv (1 : E ≃ₐ[K] E).toRingEquiv (g 1) z = z
        rw [hg1, h1, TwistedMvPolynomial.twistedDegZeroEquiv_refl_one, RingEquiv.refl_apply]
      mul_smul σ τ z := by
        have htrans : (τ.toRingEquiv.trans σ.toRingEquiv) = (σ * τ).toRingEquiv := by
          ext x; rfl
        have hσ : (σ.toRingEquiv : E →+* E) = (σ : E →+* E) := rfl
        have hcov : Matrix.GeneralLinearGroup.scalar (Fin n) (c.toFun σ τ) *
            (g σ * Matrix.GeneralLinearGroup.map (σ.toRingEquiv : E →+* E) (g τ)) = g (σ * τ) := by
          rw [hσ]
          exact hc σ τ
        have h := TwistedMvPolynomial.twistedDegZeroEquiv_comp_of_cocycle
          (σ := σ.toRingEquiv) (τ := τ.toRingEquiv) hcov z
        rw [htrans] at h
        exact h.symm
      smul_add σ x y := map_add _ x y
      smul_zero σ := map_zero _
      smul_one σ := map_one _
      smul_mul σ x y := map_mul _ x y }
  have hfaith : FaithfulSMul (E ≃ₐ[K] E) F := by
    refine ⟨fun {σ₁ σ₂} h ↦ ?_⟩
    ext a
    have ha := h (ι_EF a)
    change TwistedMvPolynomial.twistedDegZeroEquiv σ₁.toRingEquiv (g σ₁) (ι_EF a) =
      TwistedMvPolynomial.twistedDegZeroEquiv σ₂.toRingEquiv (g σ₂) (ι_EF a) at ha
    rw [TwistedMvPolynomial.twistedDegZeroEquiv_degZeroBaseHom,
      TwistedMvPolynomial.twistedDegZeroEquiv_degZeroBaseHom] at ha
    have hcoe := congrArg (fun z : F ↦ (z : FractionRing (MvPolynomial (Fin n) E))) ha
    simp only [TwistedMvPolynomial.coe_degZeroBaseHom_apply] at hcoe
    exact MvPolynomial.C_injective _ _ (IsFractionRing.injective _ _ hcoe)
  have hcomm : SMulCommClass (E ≃ₐ[K] E) L F := ⟨fun σ x y ↦ by
    have hx : σ • (x : F) = (x : F) :=
      (TwistedMvPolynomial.mem_invariantField_iff g x.1).mp x.2 σ
    change σ • ((x : F) * y) = (x : F) * (σ • y)
    rw [smul_mul', hx]⟩
  have _ : IsGaloisGroup (E ≃ₐ[K] E) L F :=
    IsGaloisGroup.mk hfaith hcomm ⟨fun b hb ↦
      ⟨⟨b, (TwistedMvPolynomial.mem_invariantField_iff g b).mpr hb⟩, rfl⟩⟩
  have hsmul_E : ∀ (σ : E ≃ₐ[K] E) (e : E), σ • (algebraMap E F e) = algebraMap E F (σ e) :=
    fun σ e ↦ TwistedMvPolynomial.twistedDegZeroEquiv_degZeroBaseHom σ.toRingEquiv (g σ) e
  have hv_act : ∀ σ : E ≃ₐ[K] E, ∃ cσ : F, ∀ j : Fin n,
      ∑ l : Fin n, (σ • coordRatio (E := E) (n := n) l) *
        (algebraMap E F (((g σ)⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) l j)) =
        cσ * coordRatio (E := E) (n := n) j := by
    intro σ
    obtain ⟨cσ, hcσ⟩ := twistedDegZeroEquiv_coordRatio_sum σ.toRingEquiv (g σ)
    refine ⟨cσ, fun j ↦ ?_⟩
    have hsmul : ∀ z : F, σ • z =
        TwistedMvPolynomial.twistedDegZeroEquiv σ.toRingEquiv (g σ) z := fun _ ↦ rfl
    simp_rw [hsmul, RingHom.algebraMap_toAlgebra]
    exact hcσ j
  exact isSplittingField_of_galoisDescent_matrix φ g (normalizedSplittingConjugator_mul_mul_inv φ)
    hsmul_E coordRatio coordRatio_zero hv_act

/-- Brauer-group form of `isSplittingField_invariantField`:
`BrauerGroup.baseChange K (invariantField g) (mk (CSA.of K B)) = 1`. -/
theorem baseChange_invariantField_eq_one
    {K : Type u} {B : Type u} {E : Type u}
    [Field K] [Ring B] [Algebra K B] [Algebra.IsCentral K B] [IsSimpleRing B]
    [FiniteDimensional K B] [Field E] [Algebra K E] [FiniteDimensional K E]
    {n : ℕ} [NeZero n] (φ : E ⊗[K] B ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    let _ : Algebra K (TwistedMvPolynomial.invariantField (normalizedSplittingConjugator φ)) :=
      (TwistedMvPolynomial.invariantBaseHom (normalizedSplittingConjugator φ)).toAlgebra
    TauCeti.BrauerGroup.baseChange K
        (TwistedMvPolynomial.invariantField (normalizedSplittingConjugator φ))
        (TauCeti.BrauerGroup.mk (TauCeti.CSA.of K B)) = 1 := by
  let _ : Algebra K (TwistedMvPolynomial.invariantField (normalizedSplittingConjugator φ)) :=
    (TwistedMvPolynomial.invariantBaseHom (normalizedSplittingConjugator φ)).toAlgebra
  rw [← MonoidHom.mem_ker, TauCeti.BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField]
  exact isSplittingField_invariantField φ

end GenericSplitting

end SeveriBrauerSplitting
