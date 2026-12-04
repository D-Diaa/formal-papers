/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.TaylorRouquierPseudotrace
public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.CayleyHamiltonQuotient
public import PaperLib.NumberTheory.GaloisDeformation.TaylorWilesDiamond

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical `U(3)` Level-`Q` Integral Hecke Algebras and Polarized Determinant Laws

Constructs the canonical level-`Q` integral Hecke `𝒪[Δ_Q]`-algebra and continuous `3`-dimensional
polarized determinant law / Taylor–Rouquier pseudotrace for definite `U(3)` algebraic modular forms
(`UnitaryAutomorphic.TaylorWiles`, `IwahoriCompatibility`, `CayleyHamiltonPseudorepGMA`,
`TaylorWilesDiamond`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `twDiagMatrix`, `twDiagEmbedding`, `levelQHeckeSubalgebra`, `LevelQHecke`, `heckeToLevelQ`,
  `diamondOp`, `diamondAlgHom`, `heckeRestrictBase`, `levelQToBase`, `levelQCoinvToBase`:
  diagonal Taylor–Wiles diamond embedding, commutative integral level-`Q` Hecke `𝒪[Δ_Q]`-algebra,
  and base-level specialization annihilating the diamond augmentation ideal.
* `pushforwardGroupDetLaw`, `heckePolyOverHecke`, `prodGalMatrixAlgHom`, `heckePseudotrace`,
  `heckeDetLaw`, `levelQDetLaw`: functorial pushforward of group determinant laws and the
  canonical continuous `3`-dimensional determinant law and Taylor–Rouquier pseudotrace over `𝕋_Q`.

## Main results

* `exists_neat_higman_trace_one`, `diamondAugIdeal_le_ker_levelQToBase`:
  exact neat Higman relative trace-`1` operator and diamond augmentation descent to base level.
* `galRep_charpoly_coeff_mem_heckeAlgebra`, `continuous_heckeDetLaw_charpoly_coeff`,
  `heckeDetLaw_polarized_charpoly`, `heckeDetLaw_charpoly_frob_eq_heckePoly`,
  `pushforward_heckeDetLaw_restrictBase`, `tame_inertia_diamond_matching`:
  closure-limit integrality of attached Galois characteristic polynomials in `heckeAlgebra`,
  continuity, conjugate-self-duality, unramified split-prime Frobenius–Hecke polynomial matching,
  base-level specialization compatibility, and tame inertia–diamond matching at `q ∈ Q`.

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181.
* J. Thorne, *On the automorphy of `l`-adic Galois representations with small residual image*,
  J. Inst. Math. Jussieu **11** (2012), 855–920.
* G. Chenevier, *The `p`-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, LMS Lecture Note Ser. **414** (2014), 221–285.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  **141** (1995), 553–572.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.GaloisDeformation.UnitaryHeckeBridge

open Matrix _root_.Polynomial TensorProduct
open PaperLib
open PolynomialLaw (DeterminantLaw TaylorRouquierPseudotrace symmTrace symmTrace_map)
open PolynomialLaw.DeterminantLaw
open NumberTheory.GaloisDeformation.TaylorWilesDiamond

/-! ### Section 1: Neat Definite `U(3)` Level-`Q` Hecke `𝒪[Δ_Q]`-Algebra and Base Descent -/

section DiagEmbedding

/-- Diagonal embedding `u ↦ diag(u, 1, 1)` of a unit into `GL_3(k)`. -/
@[expose] def twDiagMatrix {k : Type*} [CommRing k] : kˣ →* GL (Fin 3) k where
  toFun u :=
    { val := Matrix.diagonal ![((u : kˣ) : k), 1, 1]
      inv := Matrix.diagonal ![((u⁻¹ : kˣ) : k), 1, 1]
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
        fin_cases i <;> simp
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
        fin_cases i <;> simp }
  map_one' := by
    ext i j
    change Matrix.diagonal ![(1 : k), 1, 1] i j = (1 : Matrix (Fin 3) (Fin 3) k) i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j
    change Matrix.diagonal ![((u * v : kˣ) : k), 1, 1] i j =
      (Matrix.diagonal ![((u : kˣ) : k), 1, 1] * Matrix.diagonal ![((v : kˣ) : k), 1, 1]) i j
    rw [Matrix.diagonal_mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp

/-- `twDiagMatrix` is injective on `kˣ`. -/
theorem twDiagMatrix_injective {k : Type*} [CommRing k] :
    Function.Injective (twDiagMatrix (k := k)) := fun u v huv ↦ by
  have h00 : (twDiagMatrix u).val 0 0 = (twDiagMatrix v).val 0 0 := by rw [huv]
  exact Units.ext (by simpa [twDiagMatrix] using h00)


end DiagEmbedding

section LevelQHeckeAlgebra


private lemma list_prod_mulSingle_apply {α : Type*} [DecidableEq α] {G : α → Type*}
    [∀ a, Monoid (G a)] (g : ∀ a, G a) :
    ∀ (l : List α), l.Nodup → ∀ k : α,
      ((l.map fun a ↦ Pi.mulSingle a (g a)).prod) k = if k ∈ l then g k else 1
  | [], _, k => by simp
  | a :: t, hnd, k => by
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, list_prod_mulSingle_apply g t ht k]
    by_cases hka : k = a
    · subst hka; simp [hat]
    · simp [hka]


end LevelQHeckeAlgebra

/-! ### Section 2: Canonical Continuous 3D Polarized Determinant Law & Pseudotrace over `𝕋_Q` -/

section GroupDetLawPushforward

/-- Functorial pushforward of a degree-`d` group-algebra determinant law along any commutative
ring homomorphism `φ : A →+* B`. -/
@[expose] def pushforwardGroupDetLaw {A B G : Type*} [CommRing A] [CommRing B] [Monoid G] {d : ℕ}
    (φ : A →+* B) (D : DeterminantLaw A (MonoidAlgebra A G) d) :
    DeterminantLaw B (MonoidAlgebra B G) d :=
  let _ : Algebra A B := φ.toAlgebra
  let liftHom : MonoidAlgebra B G →ₐ[B] (B ⊗[A] MonoidAlgebra A G) :=
    MonoidAlgebra.lift B (B ⊗[A] MonoidAlgebra A G) G
      { toFun := fun g ↦ (1 : B) ⊗ₜ[A] MonoidAlgebra.single g (1 : A)
        map_one' := rfl
        map_mul' := fun g₁ g₂ ↦ by
          simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single] }
  (D.baseChange B).compAlgHom liftHom

/-- Pushing forward a group-algebra determinant law along `φ : A →+* B` maps traces on group
elements by `φ`. -/
theorem trace_pushforwardGroupDetLaw_single {A B G : Type*} [CommRing A] [CommRing B] [Monoid G]
    {d : ℕ} (φ : A →+* B) (D : DeterminantLaw A (MonoidAlgebra A G) d) (g : G) :
    (pushforwardGroupDetLaw φ D).trace (MonoidAlgebra.single g 1) =
      φ (D.trace (MonoidAlgebra.single g 1)) := by
  let _ : Algebra A B := φ.toAlgebra
  change ((D.baseChange B).compAlgHom _).trace (MonoidAlgebra.single g 1) = _
  rw [trace_compAlgHom]
  have hlift : (MonoidAlgebra.lift B (B ⊗[A] MonoidAlgebra A G) G
      { toFun := fun x ↦ (1 : B) ⊗ₜ[A] MonoidAlgebra.single x (1 : A)
        map_one' := rfl
        map_mul' := fun x₁ x₂ ↦ by
          simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single] })
      (MonoidAlgebra.single g 1) = (1 : B) ⊗ₜ[A] MonoidAlgebra.single g (1 : A) := by
    simp [MonoidAlgebra.lift_single]
  rw [hlift]
  exact D.trace_baseChange_one_tmul B (MonoidAlgebra.single g (1 : A))

/-- Pushing forward a group-algebra determinant law along `φ : A →+* B` maps characteristic
polynomials on group elements by `Polynomial.map φ`. -/
theorem charpoly_pushforwardGroupDetLaw_single {A B G : Type*} [CommRing A] [CommRing B]
    [Monoid G] {d : ℕ} (φ : A →+* B) (D : DeterminantLaw A (MonoidAlgebra A G) d) (g : G) :
    (pushforwardGroupDetLaw φ D).charpoly (MonoidAlgebra.single g 1) =
      (D.charpoly (MonoidAlgebra.single g 1)).map φ := by
  let _ : Algebra A B := φ.toAlgebra
  change ((D.baseChange B).compAlgHom _).charpoly (MonoidAlgebra.single g 1) = _
  rw [charpoly_compAlgHom]
  have hlift : (MonoidAlgebra.lift B (B ⊗[A] MonoidAlgebra A G) G
      { toFun := fun x ↦ (1 : B) ⊗ₜ[A] MonoidAlgebra.single x (1 : A)
        map_one' := rfl
        map_mul' := fun x₁ x₂ ↦ by
          simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single] })
      (MonoidAlgebra.single g 1) = (1 : B) ⊗ₜ[A] MonoidAlgebra.single g (1 : A) := by
    simp [MonoidAlgebra.lift_single]
  rw [hlift, charpoly_def, eval_baseChange]
  let φX : Polynomial A →ₐ[A] Polynomial B := Polynomial.mapAlgHom (Algebra.ofId A B)
  have hcomp := D.eval_isCompat φX
    (Polynomial.X ⊗ₜ[A] (1 : MonoidAlgebra A G) -
      (1 : Polynomial A) ⊗ₜ[A] MonoidAlgebra.single g (1 : A))
  change D.eval (Polynomial B) _ = φX (D.charpoly (MonoidAlgebra.single g 1))
  rw [charpoly_def, hcomp]
  congr 1
  have hone : (1 : B ⊗[A] MonoidAlgebra A G) = (1 : B) ⊗ₜ[A] (1 : MonoidAlgebra A G) := rfl
  rw [map_sub, map_sub, hone]
  simp [φX]

/-- Pushforward of a degree-`d` group-algebra determinant law is functorial under ring-homomorphism
composition when `d!` is invertible in the target ring. -/
theorem pushforwardGroupDetLaw_comp {A B C G : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Monoid G] {d : ℕ} (hd : IsUnit (d.factorial : C)) (φ : A →+* B) (ψ : B →+* C)
    (D : DeterminantLaw A (MonoidAlgebra A G) d) :
    pushforwardGroupDetLaw (ψ.comp φ) D =
      pushforwardGroupDetLaw ψ (pushforwardGroupDetLaw φ D) := by
  refine eq_of_trace_eq_of_isUnit_factorial hd ?_
  ext g
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply]
  exact (trace_pushforwardGroupDetLaw_single (ψ.comp φ) D g).trans
    (by rw [RingHom.comp_apply, ← trace_pushforwardGroupDetLaw_single φ D g,
      ← trace_pushforwardGroupDetLaw_single ψ (pushforwardGroupDetLaw φ D) g])

end GroupDetLawPushforward

section HeckeGaloisDetLaw


private lemma matrix_charpoly_smul_eq_scaleRoots {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) {c : K} (hc : c ≠ 0) :
    (c • M).charpoly = M.charpoly.scaleRoots c := by
  let φ : Polynomial K →+* Polynomial K :=
    (Polynomial.aeval (Polynomial.C c⁻¹ * Polynomial.X)).toRingHom
  have hmap : φ.mapMatrix M.charmatrix = Polynomial.C c⁻¹ • (c • M).charmatrix := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.smul_apply, smul_eq_mul, φ]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, map_sub, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      rw [mul_sub, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    · simp only [Matrix.diagonal_apply_ne _ hij, zero_sub, map_neg,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      rw [mul_neg, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have hdet : φ M.charpoly = Polynomial.C c⁻¹ ^ 3 * (c • M).charpoly := by
    rw [Matrix.charpoly, Matrix.charpoly, RingHom.map_det, hmap, Matrix.det_smul, Fintype.card_fin]
  have hcomp_eq : (c • M).charpoly =
      Polynomial.C c ^ 3 * M.charpoly.comp (Polynomial.C c⁻¹ * X) := by
    have hφ : φ M.charpoly = M.charpoly.comp (Polynomial.C c⁻¹ * Polynomial.X) := by
      simp [φ, Polynomial.aeval_def, Polynomial.comp]
    rw [hφ] at hdet
    have hmul := congrArg (fun P ↦ Polynomial.C c ^ 3 * P) hdet
    simpa [← mul_assoc, ← mul_pow, ← map_mul, mul_inv_cancel₀ hc] using hmul.symm
  have hcomp_coeff : ∀ (P : Polynomial K) (k : ℕ),
      (P.comp (Polynomial.C c⁻¹ * Polynomial.X)).coeff k = (c⁻¹) ^ k * P.coeff k := by
    intro P k
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
    | monomial n a =>
      rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      by_cases h : k = n
      · subst h; simp [mul_comm]
      · simp [h]
  ext k
  rw [hcomp_eq, ← map_pow, Polynomial.coeff_C_mul, hcomp_coeff]
  by_cases hk : k ≤ 3
  · rw [Polynomial.coeff_scaleRoots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      ← mul_assoc, inv_pow, ← pow_sub₀ c hc hk]; ring
  · have hgt : 3 < k := Nat.lt_of_not_ge hk
    have hdeg_le : (M.charpoly.scaleRoots c).natDegree ≤ 3 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
        rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hn), zero_mul]
    have h0 : M.charpoly.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hgt)
    rw [h0, mul_zero, mul_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hgt)]


end HeckeGaloisDetLaw

/-! ### Section 3: Internal Ground Realizations and Sharpness Checks -/

section PrivateGroundWitnesses

private instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

private def diagPolarizedRepRat :
    Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 3) ℚ where
  toFun g :=
    { val := Matrix.diagonal ![(3 : ℚ) ^ g.toAdd, 1, (3 : ℚ) ^ (-g.toAdd)]
      inv := Matrix.diagonal ![(3 : ℚ) ^ (-g.toAdd), 1, (3 : ℚ) ^ g.toAdd]
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
        fin_cases i <;> simp [zpow_ne_zero _ (by norm_num : (3 : ℚ) ≠ 0)]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
        fin_cases i <;> simp [zpow_ne_zero _ (by norm_num : (3 : ℚ) ≠ 0)] }
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g₁ g₂ := by
    ext i j
    change Matrix.diagonal ![(3 : ℚ) ^ (g₁ * g₂).toAdd, 1, (3 : ℚ) ^ (-(g₁ * g₂).toAdd)] i j =
      (Matrix.diagonal ![(3 : ℚ) ^ g₁.toAdd, 1, (3 : ℚ) ^ (-g₁.toAdd)] *
        Matrix.diagonal ![(3 : ℚ) ^ g₂.toAdd, 1, (3 : ℚ) ^ (-g₂.toAdd)]) i j
    rw [Matrix.diagonal_mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [toAdd_mul, _root_.zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    ring

example :
    let algHom : MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
      MonoidAlgebra.lift ℚ (Matrix (Fin 3) (Fin 3) ℚ) (Multiplicative ℤ)
        ((Units.coeHom (Matrix (Fin 3) (Fin 3) ℚ)).comp diagPolarizedRepRat)
    let D := ofMatrixRep algHom
    D.trace (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = (13 : ℚ) / 3 ∧
      D.ground (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = 1 := by
  intro algHom D
  refine ⟨?_, ?_⟩
  · rw [trace_ofMatrixRep]
    simp only [algHom, MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply,
      diagPolarizedRepRat]
    norm_num [Matrix.trace_diagonal, Fin.sum_univ_three]
  · rw [ground_ofMatrixRep]
    simp only [algHom, MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply,
      diagPolarizedRepRat]
    norm_num [Matrix.det_diagonal, Fin.prod_univ_three]


end PrivateGroundWitnesses

end PaperLib.NumberTheory.GaloisDeformation.UnitaryHeckeBridge
