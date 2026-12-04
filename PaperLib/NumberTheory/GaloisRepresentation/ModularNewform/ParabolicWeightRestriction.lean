module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ParabolicWeightCore

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Filtration
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Transformation
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Degeneracy
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Hecke
import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Injective
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# Parabolic Weight Restriction of Modular Newforms to Weight-Two Cuspidal Symbols

This module establishes (under standard Lean axioms) Hida / Ash–Stevens parabolic weight
restriction from general weight `k ≥ 2` (`w = k - 2`) at level `Γ₁(M)` to weight `2` (`w = 0`)
cuspidal modular symbols at `p`-power level `Γ₁(M p^r)`, uniformly for all positive levels
`N ∣ M` and all height-one primes `𝔭` of `𝓞 K_f` (including the case `residuePrime 𝔭 ∣ M`):

1. **Eichler–Shimura parabolic non-degeneracy** (`not_exists_coboundary_periodMap`): for any
   nonzero cusp form `F` of weight `k = w + 2 ≥ 2` on `Γ₁(M)`, its period functional cannot
   restrict on parabolic symbols `{γ • ∞, ∞} ⊗ P` (`γ ∈ Γ₁(M)`) to a `1`-coboundary.
2. **Bottom-row `X₁^w` congruence** (`binaryFormRep_X_one_pow_eq_of_mem_Gamma1`): over any ring
   of characteristic dividing `p ^ s`, `Γ₁(M p^s)` fixes the bottom-row polynomial `X₁ ^ w`,
   inducing the Hecke- and twisted-diamond-equivariant weight-two lift onto
   `ModularSymbols ℤ (Gamma1 (M * p ^ r)) 0`.
3. **Adic saturation and cuspidal weight-two congruence**
   (`exists_weightTwo_cuspidalModularSymbol_congruence`): combining Krull DVR saturation with
   the `r`-independent `H¹`-annihilator from `ParabolicWeightCore` yields, for every precision
   `m ≥ 1`, a unit-attaining `A_m`-valued eigenfunctional on
   `CuspidalModularSymbols ℤ (Gamma1 (M * p ^ r))` matching `a_ℓ(f)` and `χ_f(ℓ) ℓ^{k - 2}` at
   all primes `ℓ ∤ M p`.

## Main results

* `ParabolicWeightRestriction.not_exists_coboundary_periodMap`: Eichler–Shimura parabolic
  non-degeneracy of the complex period map for nonzero cusp forms on `Γ₁(M)`.
* `ParabolicWeightRestriction.binaryFormRep_X_one_pow_eq_of_mem_Gamma1`: invariance of `X₁^w`
  under `Γ₁(M p^s)` over rings in which `p^s = 0`.
* `ParabolicWeightRestriction.exists_weightTwo_cuspidalModularSymbol_congruence`: Hida /
  Ash–Stevens weight-two cuspidal modular symbol congruence modulo `𝔭^m` at level `M p^r` for
  all `N ∣ M` and all primes `𝔭` (both `residuePrime 𝔭 ∤ M` and `residuePrime 𝔭 ∣ M`).

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chapter 8.
* H. Hida, *Galois representations into `GL₂(ℤ_p[[X]])` attached to ordinary cusp forms*,
  Invent. Math. **85** (1986), 545–613.
* A. Ash and G. Stevens, *Cohomology of arithmetic groups and congruences between systems of
  Hecke eigenvalues*, J. Reine Angew. Math. **365** (1986), 192–220.
-/

public section

open CongruenceSubgroup DoubleCoset HeckeRing.GL2 HeckeRing.GLn
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Matrix Matrix.SpecialLinearGroup MonoidAlgebra MulOpposite MvPolynomial
open OnePoint hiding map_smul
open PaperLib.GaloisRepresentation.ModularNewform.ParabolicWeightCore
open Representation TauCeti TauCeti.ModularSymbols TensorProduct
open _root_.UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm MonoidAlgebra NumberField Pointwise Topology
open scoped _root_.UpperHalfPlane

namespace PaperLib.GaloisRepresentation.ModularNewform.ParabolicWeightRestriction

/-! ### 1. Eichler–Shimura Parabolic Non-Degeneracy and Adic DVR Cocycle Descent -/

section ParabolicNonDegeneracy

/-- Evaluation of a complex polynomial `Q : Polynomial ℂ` on the upper half-plane `ℍ`. -/
private noncomputable def evalPolyUHP (Q : Polynomial ℂ) : ℍ → ℂ := fun τ ↦ Q.eval (τ : ℂ)

private theorem poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by simp [← Polynomial.coe_evalRingHom]

private theorem mdiff_evalPolyUHP (Q : Polynomial ℂ) : MDiff (evalPolyUHP Q) :=
  Q.differentiable.mdifferentiable.comp mdifferentiable_coe

private theorem normalizedDeriv_evalPolyUHP (Q : Polynomial ℂ) :
    Derivative.normalizedDerivOfComplex (evalPolyUHP Q) =
      evalPolyUHP (Polynomial.C (2 * Real.pi * Complex.I)⁻¹ * Polynomial.derivative Q) := by
  funext τ
  have hev : evalPolyUHP Q ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] fun z : ℂ ↦ Q.eval z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [evalPolyUHP, ofComplex_apply_of_im_pos hz]
  rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq, (Q.hasDerivAt (τ : ℂ)).deriv]
  simp [evalPolyUHP]

private theorem iterate_normalizedDeriv_evalPolyUHP (Q : Polynomial ℂ) (n : ℕ) :
    Derivative.normalizedDerivOfComplex^[n] (evalPolyUHP Q) =
      evalPolyUHP
        (Polynomial.C ((2 * Real.pi * Complex.I)⁻¹ ^ n) * Polynomial.derivative^[n] Q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, normalizedDeriv_evalPolyUHP, Polynomial.derivative_C_mul,
      ← mul_assoc, ← Polynomial.C_mul, ← pow_succ',
      ← Function.iterate_succ_apply' Polynomial.derivative]

private theorem iterate_normalizedDeriv_evalPolyUHP_eq_zero {w : ℕ} {Q : Polynomial ℂ}
    (hQ : Q.natDegree ≤ w) :
    Derivative.normalizedDerivOfComplex^[w + 1] (evalPolyUHP Q) = 0 := by
  rw [iterate_normalizedDeriv_evalPolyUHP,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hQ), mul_zero]
  funext _; simp [evalPolyUHP]

private theorem poly_eq_const_of_periodic_uhp {Q : Polynomial ℂ} {m : ℝ} (hm : 0 < m)
    (hper : ∀ τ : ℍ, Q.eval ((τ : ℂ) + m) = Q.eval (τ : ℂ)) :
    Q = Polynomial.C (Q.eval Complex.I) := by
  set R : Polynomial ℂ := Q - Polynomial.C (Q.eval Complex.I)
  have hroot (k : ℕ) : R.IsRoot (Complex.I + (k : ℕ) * (m : ℂ)) := by
    suffices Q.eval (Complex.I + (k : ℕ) * (m : ℂ)) = Q.eval Complex.I by
      simp [R, Polynomial.IsRoot, this]
    induction k with
    | zero => simp
    | succ k ih =>
      let τk : ℍ := ⟨Complex.I + (k : ℕ) * (m : ℂ), by simp⟩
      have heq : ((τk : ℂ) + m) = Complex.I + ((k + 1 : ℕ) : ℂ) * (m : ℂ) := by
        change (Complex.I + (k : ℕ) * (m : ℂ)) + (m : ℂ) = _; push_cast; ring
      rw [← heq, hper τk, ih]
  refine sub_eq_zero.mp (by_contra fun hR ↦ ?_)
  let f : ℕ → ℂ := fun k ↦ Complex.I + (k : ℕ) * (m : ℂ)
  have hinj : Function.Injective f := fun a b hab ↦ Nat.cast_injective
    (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne') (by simpa [f] using hab))
  have hsub : (Finset.range (R.natDegree + 1)).image f ⊆ R.roots.toFinset := fun z hz ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr (hroot k))
  have h1 : R.natDegree + 1 ≤ R.roots.toFinset.card := by
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub
  have h2 := (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R); omega

private noncomputable def extendBinaryFormFunctional {w : ℕ}
    (v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] ℂ) : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ :=
  (binaryFormMonomialBasis ℂ w).constr ℂ fun j ↦ v₀ (binaryFormMonomialBasis ℤ w j)

private theorem extendBinaryFormFunctional_map {w : ℕ}
    (v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] ℂ) (P : homogeneousSubmodule (Fin 2) ℤ w) :
    extendBinaryFormFunctional v₀ (mapHomogeneousSubmodule (Int.castRingHom ℂ) w P) = v₀ P := by
  conv_lhs => rw [← (binaryFormMonomialBasis ℤ w).sum_repr P, map_sum, map_sum]
  conv_rhs => rw [← (binaryFormMonomialBasis ℤ w).sum_repr P, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : mapHomogeneousSubmodule (Int.castRingHom ℂ) w
      (((binaryFormMonomialBasis ℤ w).repr P j) • binaryFormMonomialBasis ℤ w j) =
      (((binaryFormMonomialBasis ℤ w).repr P j : ℤ) : ℂ) • binaryFormMonomialBasis ℂ w j :=
    Subtype.ext (by simp [smul_eq_C_mul, coe_binaryFormMonomialBasis])
  rw [hsmul, LinearMap.map_smul, extendBinaryFormFunctional, Module.Basis.constr_basis,
    map_zsmul, zsmul_eq_mul, smul_eq_mul]

private noncomputable def coboundaryPoly {w : ℕ}
    (v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] ℂ) (g : SL(2, ℤ)) : Polynomial ℂ :=
  ∑ j : Fin (w + 1), Polynomial.C ((w.choose j : ℂ) *
    v₀ (binaryFormRep ℤ w (op (g : Matrix (Fin 2) (Fin 2) ℤ)) (binaryFormMonomialBasis ℤ w j))) *
    (-Polynomial.X) ^ (w - (j : ℕ))

private theorem natDegree_coboundaryPoly_le {w : ℕ}
    (v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] ℂ) (g : SL(2, ℤ)) :
    (coboundaryPoly v₀ g).natDegree ≤ w := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  exact Nat.sub_le w j

private theorem eval_coboundaryPoly_eq {w : ℕ}
    (v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] ℂ) (g : SL(2, ℤ)) (z : ℂ) :
    (coboundaryPoly v₀ g).eval z = extendBinaryFormFunctional v₀
      (binaryFormRep ℂ w (op (g : Matrix (Fin 2) (Fin 2) ℤ)) ⟨(X 0 - C z * X 1) ^ w, by
        simpa using ((isHomogeneous_X ℂ (0 : Fin 2)).sub (isHomogeneous_C_mul_X z 1)).pow w⟩) := by
  have hexp : (⟨(X 0 - C z * X 1) ^ w, by
      simpa using ((isHomogeneous_X ℂ (0 : Fin 2)).sub (isHomogeneous_C_mul_X z 1)).pow w⟩ :
        homogeneousSubmodule (Fin 2) ℂ w) =
      ∑ j : Fin (w + 1), ((w.choose j : ℂ) * (-z) ^ (w - (j : ℕ))) •
        binaryFormMonomialBasis ℂ w j := by
    apply Subtype.ext
    rw [Submodule.coe_mk, Submodule.coe_sum, sub_eq_neg_add (X 0 : MvPolynomial (Fin 2) ℂ),
      add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, coe_binaryFormMonomialBasis, smul_eq_C_mul]
    simp only [map_mul, map_pow, map_neg, map_natCast]; ring
  rw [hexp, map_sum, map_sum, coboundaryPoly, poly_eval_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, ← mapHomogeneousSubmodule_binaryFormMonomialBasis
    (Int.castRingHom ℂ) j, ← mapHomogeneousSubmodule_binaryFormRep, extendBinaryFormFunctional_map]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_X]; ring

private theorem slash_evalPolyUHP_coboundaryPoly {w : ℕ}
    (v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] ℂ) (σ : SL(2, ℤ)) (τ : ℍ) :
    (evalPolyUHP (coboundaryPoly v₀ 1) ∣[-(w : ℤ)] σ) τ =
      (coboundaryPoly v₀ σ⁻¹).eval (τ : ℂ) := by
  rw [ModularForm.SL_slash_apply, neg_neg, zpow_natCast, mul_comm, evalPolyUHP,
    eval_coboundaryPoly_eq v₀ 1, eval_coboundaryPoly_eq v₀ (σ⁻¹ : SL(2, ℤ)),
    Matrix.SpecialLinearGroup.coe_one, op_one, map_one, one_apply_eq_self,
    ← smul_eq_mul, ← LinearMap.map_smul]
  congr 1; apply Subtype.ext
  rw [Submodule.coe_smul, coe_binaryFormRep_apply]; dsimp only
  rw [smul_eq_C_mul, C_pow (σ := Fin 2) (denom σ τ) w, ← mul_pow]
  have hden : denom (mapGL ℝ σ) τ ≠ 0 := denom_ne_zero (mapGL ℝ σ) τ
  have hmoeb : ((σ • τ : ℍ) : ℂ) * denom σ τ = num σ τ := by
    rw [ModularGroup.sl_moeb, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      coe_smul_of_det_pos (by simp)]
    exact div_mul_cancel₀ _ hden
  rw [Matrix.SpecialLinearGroup.coe_inv σ, map_pow, map_sub, map_mul, algHom_C, algebraMap_eq,
    linearSubst_X, linearSubst_X]
  congr 1
  have h0 : C (denom σ τ) * (X 0 - C ((σ • τ : ℍ) : ℂ) * X 1 : MvPolynomial (Fin 2) ℂ) =
      C (denom σ τ) * X 0 - C (num σ τ) * X 1 := by
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_comm (denom σ τ), hmoeb]
  rw [h0]
  simp only [Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.map_apply, num, denom,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.coe_castRingHom, Complex.ofReal_intCast, Int.cast_neg, map_add, map_mul, map_intCast]
  ring

/-- **Eichler–Shimura Parabolic Non-Degeneracy.** For any nonzero cusp form `F` of weight
`k = w + 2 ≥ 2` on `Γ₁(M)` (`M ≠ 0`), its period functional on `𝕄_w(Γ₁(M); ℤ)` cannot restrict on
parabolic symbols `{γ • ∞, ∞} ⊗ P` (`γ ∈ Γ₁(M)`) to a `1`-coboundary `P ↦ v₀(P ∣ γ) - v₀(P)`. -/
theorem not_exists_coboundary_periodMap {M w : ℕ} [NeZero M] {k : ℤ}
    (hk_eq : k = (w : ℤ) + 2) {F : CuspForm ((Gamma1 M).map (mapGL ℝ)) k} (hF : F ≠ 0) :
    ¬ ∃ v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] ℂ,
      ∀ γ ∈ Gamma1 M, ∀ P : homogeneousSubmodule (Fin 2) ℤ w,
        periodMap ℤ (Gamma1 M) hk_eq F (symbol (Gamma1 M) (mapGL ℚ γ • ∞) ∞ P) =
          v₀ (binaryFormRep ℤ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) - v₀ P := by
  rintro ⟨v₀, hv₀⟩
  set c_w : ℂ := (-2 * Real.pi * Complex.I) ^ (w + 1) / (w.factorial : ℂ)
  have h1 : (1 : ℝ) ∈ ((Gamma1 M).map (mapGL ℝ)).strictPeriods :=
    one_mem_strictPeriods_Gamma1_map M
  let G_fun : ℍ → ℂ :=
    eichlerIntegral 1 (w + 1) F - evalPolyUHP (Polynomial.C c_w * coboundaryPoly v₀ 1)
  have hsub_slash (σ : SL(2, ℤ)) (τ : ℍ) : (G_fun ∣[-(w : ℤ)] σ) τ =
      (eichlerIntegral 1 (w + 1) F ∣[-(w : ℤ)] σ) τ -
        c_w * (evalPolyUHP (coboundaryPoly v₀ 1) ∣[-(w : ℤ)] σ) τ := by
    have hpoly : evalPolyUHP (Polynomial.C c_w * coboundaryPoly v₀ 1) =
        c_w • evalPolyUHP (coboundaryPoly v₀ 1) := by funext z; simp [evalPolyUHP]
    dsimp only [G_fun]
    rw [hpoly, SlashAction.sub_slash, ModularForm.SL_smul_slash]; rfl
  have hG_slash_mem {σ : SL(2, ℤ)} (hσ : σ ∈ Gamma1 M) : G_fun ∣[-(w : ℤ)] σ = G_fun := by
    funext τ
    rw [hsub_slash, CuspFormClass.eichlerIntegral_slash_apply_of_mem hk_eq F one_pos h1
        (Subgroup.mem_map_of_mem _ hσ) τ,
      cuspIntegral_mul_sub_pow F hk_eq (τ : ℂ) (mapGL ℚ σ⁻¹ • ∞) ∞,
      slash_evalPolyUHP_coboundaryPoly]
    have hsum_eq :
        ∑ j ∈ Finset.range (w + 1),
          (w.choose j : ℂ) * (-(τ : ℂ)) ^ (w - j) *
            cuspIntegral (fun z ↦ F z * (z : ℂ) ^ j) (mapGL ℚ σ⁻¹ • ∞) ∞ =
        (coboundaryPoly v₀ 1).eval (τ : ℂ) - (coboundaryPoly v₀ σ⁻¹).eval (τ : ℂ) := by
      rw [← Fin.sum_univ_eq_sum_range, coboundaryPoly, coboundaryPoly, poly_eval_sum,
        poly_eval_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hint_eq : (fun z : ℍ ↦ F z * (z : ℂ) ^ (j : ℕ)) =
          periodIntegrand F (binaryFormMonomialBasis ℤ w j) := by funext z; simp
      have hper : cuspIntegral (fun z ↦ F z * (z : ℂ) ^ (j : ℕ)) (mapGL ℚ σ⁻¹ • ∞) ∞ =
          -(v₀ (binaryFormRep ℤ w (op ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
              (binaryFormMonomialBasis ℤ w j)) -
            v₀ (binaryFormMonomialBasis ℤ w j)) := by
        rw [cuspIntegral_symm, hint_eq, ← periodMap_symbol (R := ℤ) (Γ := Gamma1 M) hk_eq,
          hv₀ σ⁻¹ (inv_mem hσ)]
      rw [hper, Matrix.SpecialLinearGroup.coe_one, op_one, map_one, one_apply_eq_self]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
        Polynomial.eval_X]; ring
    rw [hsum_eq]
    simp only [G_fun, Pi.sub_apply, evalPolyUHP, Polynomial.eval_mul, Polynomial.eval_C]; ring
  have hG_bdd (σ : SL(2, ℤ)) : IsBoundedAtImInfty (G_fun ∣[-(w : ℤ)] σ) := by
    let Γ' := ConjAct.toConjAct (mapGL ℝ σ)⁻¹ • (Gamma1 M).map (mapGL ℝ)
    have _ : Γ'.IsArithmetic := by
      simpa [Γ', ← (Rat.castHom ℝ).algebraMap_toAlgebra, map_inv, map_mapGL]
        using Subgroup.IsArithmetic.conj ((Gamma1 M).map (mapGL ℝ)) (mapGL ℚ σ)⁻¹
    let F' := _root_.CuspForm.translate F (mapGL ℝ σ)
    have hF' : ⇑F' = ⇑F ∣[k] σ := by
      rw [_root_.CuspForm.coe_translate, ModularForm.SL_slash,
        Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hTM_coe : ((ModularGroup.T ^ (M : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, (M : ℤ); 0, 1] := ModularGroup.coe_T_zpow (M : ℤ)
    have hTM_Gamma : ModularGroup.T ^ (M : ℤ) ∈ Gamma M := by rw [Gamma_mem, hTM_coe]; simp
    have hconj_mem : σ * ModularGroup.T ^ (M : ℤ) * σ⁻¹ ∈ Gamma1 M :=
      Gamma_le_Gamma1 M ((Gamma_normal M).conj_mem _ hTM_Gamma σ)
    have hM_per : (M : ℝ) ∈ Γ'.strictPeriods := by
      rw [Subgroup.mem_strictPeriods_iff]
      have hTM_mem : mapGL ℝ (ModularGroup.T ^ (M : ℤ)) ∈ Γ' := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
          ConjAct.toConjAct_smul]
        refine Subgroup.mem_map.mpr ⟨σ * ModularGroup.T ^ (M : ℤ) * σ⁻¹, hconj_mem, ?_⟩
        simp [mul_assoc]
      convert hTM_mem
      ext a b
      fin_cases a <;> fin_cases b <;> simp [GeneralLinearGroup.upperRightHom]
    let P_per : Polynomial ℂ :=
      ∑ j ∈ Finset.range (w + 1),
        Polynomial.C ((w.choose j : ℂ) *
          cuspIntegral (fun z ↦ F' z * (z : ℂ) ^ j) (mapGL ℚ σ⁻¹ • ∞) ∞) *
          (-Polynomial.X) ^ (w - j)
    let R_σ : Polynomial ℂ := -(Polynomial.C c_w * P_per) - Polynomial.C c_w * coboundaryPoly v₀ σ⁻¹
    have hG_decomp (τ : ℍ) :
        (G_fun ∣[-(w : ℤ)] σ) τ = eichlerIntegral (M : ℝ) (w + 1) F' τ + R_σ.eval (τ : ℂ) := by
      rw [hsub_slash, CuspFormClass.eichlerIntegral_slash_apply hk_eq F one_pos h1 F' hM_pos
          hM_per σ hF' τ, cuspIntegral_mul_sub_pow F' hk_eq (τ : ℂ) (mapGL ℚ σ⁻¹ • ∞) ∞,
        slash_evalPolyUHP_coboundaryPoly]
      have hP_eval : P_per.eval (τ : ℂ) =
          ∑ j ∈ Finset.range (w + 1),
            (w.choose j : ℂ) * (-(τ : ℂ)) ^ (w - j) *
              cuspIntegral (fun z ↦ F' z * (z : ℂ) ^ j) (mapGL ℚ σ⁻¹ • ∞) ∞ := by
        rw [poly_eval_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_neg, Polynomial.eval_X]; ring
      simp only [R_σ, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
        Polynomial.eval_C, hP_eval]; ring
    have hR_per (τ : ℍ) : R_σ.eval ((τ : ℂ) + (M : ℝ)) = R_σ.eval (τ : ℂ) := by
      let τM : ℍ := ⟨(τ : ℂ) + (M : ℝ), by simpa using τ.im_pos⟩
      have hGM : (G_fun ∣[-(w : ℤ)] σ) τM = (G_fun ∣[-(w : ℤ)] σ) τ := by
        let TM : SL(2, ℤ) := ModularGroup.T ^ (M : ℤ)
        have h1_inv : (G_fun ∣[-(w : ℤ)] σ) ∣[-(w : ℤ)] TM = G_fun ∣[-(w : ℤ)] σ := by
          rw [← SlashAction.slash_mul,
            show σ * TM = (σ * TM * σ⁻¹) * σ by group,
            SlashAction.slash_mul, hG_slash_mem hconj_mem]
        have hval := congrFun h1_inv τ
        rw [ModularForm.SL_slash_apply, neg_neg, zpow_natCast] at hval
        have hden : denom TM τ = 1 := by
          have h10 : ((TM : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 0 := by rw [hTM_coe]; rfl
          have h11 : ((TM : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 1 := by rw [hTM_coe]; rfl
          simp [denom, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
            Matrix.SpecialLinearGroup.map_apply_coe, h10, h11]
        have hsmul : TM • τ = τM := by
          change ModularGroup.T ^ (M : ℤ) • τ = τM
          rw [modular_T_zpow_smul]; ext; simp [τM, add_comm]
        simpa [hden, hsmul] using hval
      have hEM : eichlerIntegral (M : ℝ) (w + 1) F' τM = eichlerIntegral (M : ℝ) (w + 1) F' τ := by
        have hp := periodic_eichlerIntegral_comp_ofComplex (h := (M : ℝ)) (f := F') (w + 1) (τ : ℂ)
        dsimp only [Function.comp_apply] at hp
        rwa [ofComplex_apply τM, ofComplex_apply τ] at hp
      have hd1 := hG_decomp τM; rw [hGM, hEM] at hd1
      exact add_left_cancel (hd1.symm.trans (hG_decomp τ))
    have hR_const := poly_eq_const_of_periodic_uhp hM_pos hR_per
    have hfn : G_fun ∣[-(w : ℤ)] σ =
        fun τ ↦ eichlerIntegral (M : ℝ) (w + 1) F' τ + R_σ.eval Complex.I := funext fun τ ↦ by
      rw [hG_decomp τ, congrArg (Polynomial.eval (τ : ℂ)) hR_const, Polynomial.eval_C]
    rw [hfn]
    exact (isZeroAtImInfty_eichlerIntegral hM_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex F' hM_per)
      (ModularFormClass.holo F') (ModularFormClass.bdd_at_infty F') w).isBoundedAtImInfty.add
      (Filter.const_boundedAtFilter atImInfty (R_σ.eval Complex.I))
  let G_form : ModularForm ((Gamma1 M).map (mapGL ℝ)) (-(w : ℤ)) :=
    { toFun := G_fun
      slash_action_eq' := by
        rintro _ ⟨σ, hσ, rfl⟩
        rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
        exact hG_slash_mem hσ
      holo' := (mdifferentiable_eichlerIntegral one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex F h1)
        (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F) (w + 1)).sub
        (mdiff_evalPolyUHP _)
      bdd_at_cusps' := by
        intro c hc
        have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
        obtain ⟨σ, hσ⟩ := isCusp_SL2Z_iff'.mp hc'
        exact (isBoundedAt_iff_exists_SL2Z hc').mpr ⟨σ, hσ.symm, hG_bdd σ⟩ }
  have hG_poly : ∃ Q : Polynomial ℂ,
      Q.natDegree ≤ w ∧ eichlerIntegral 1 (w + 1) F = evalPolyUHP Q := by
    have hdeg : (Polynomial.C c_w * coboundaryPoly v₀ 1).natDegree ≤ w :=
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_coboundaryPoly_le v₀ 1)
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · obtain ⟨c₀, hc₀⟩ := ModularForm.eq_const_of_weight_zero G_form
      refine ⟨Polynomial.C c₀ + Polynomial.C c_w * coboundaryPoly v₀ 1,
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hdeg), funext fun τ ↦ ?_⟩
      have hτ : G_fun τ = c₀ := congrFun hc₀ τ
      simp only [G_fun, Pi.sub_apply, sub_eq_iff_eq_add] at hτ
      rw [hτ]; simp [evalPolyUHP]
    · have hzero : (G_form : ℍ → ℂ) = 0 := by
        rw [ModularForm.isZero_of_neg_weight (by omega) G_form]; exact FunLike.coe_zero
      refine ⟨Polynomial.C c_w * coboundaryPoly v₀ 1, hdeg, funext fun τ ↦ ?_⟩
      exact sub_eq_zero.mp (congrFun hzero τ)
  obtain ⟨Q, hQdeg, hEQ⟩ := hG_poly
  have hderiv := CuspFormClass.iterate_normalizedDerivOfComplex_eichlerIntegral F one_pos h1 w
  rw [hEQ, iterate_normalizedDeriv_evalPolyUHP_eq_zero hQdeg] at hderiv
  exact hF (DFunLike.coe_injective hderiv.symm)

/-- Predicate that a `ℤ`-linear functional `Λ` on `ModularSymbols ℤ (Gamma1 M) w` restricts on
parabolic symbols `{γ • ∞, ∞} ⊗ P` (`γ ∈ Γ₁(M)`) to a `1`-coboundary `P ↦ v₀(P ∣ γ) - v₀(P)`. -/
private def IsSymbolCoboundary (M w : ℕ) {R : Type*} [CommRing R]
    (Λ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] R) : Prop :=
  ∃ v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] R,
    ∀ γ ∈ Gamma1 M, ∀ P : homogeneousSubmodule (Fin 2) ℤ w,
      Λ (symbol (Gamma1 M) (mapGL ℚ γ • ∞) ∞ P) =
        v₀ (binaryFormRep ℤ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) - v₀ P

/-- Descent of the complex period eigenfunctional of level-raised `f` from `ℂ` to the number field
`K_f = TauCeti.CoefficientField f`, preserving Hecke/diamond eigenvalues and parabolic
non-coboundary status. -/
private theorem exists_coeffField_eigenfunctional {N M k : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (hk : 2 ≤ k) (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    let K := TauCeti.CoefficientField f
    ∃ ω_K : ModularSymbols ℤ (Gamma1 M) (k - 2) →ₗ[ℤ] K,
      ¬ IsSymbolCoboundary M (k - 2) ω_K ∧
      (∀ (ℓ : ℕ) [NeZero ℓ], ℓ.Prime → ¬ ℓ ∣ M →
        ∀ x, ω_K (heckeTSymbol ℤ (k - 2) M ℓ x) =
          (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : K) * ω_K x) ∧
      (∀ (u : (ZMod M)ˣ) (x : ModularSymbols ℤ (Gamma1 M) (k - 2)),
        ω_K (diamondSymbol ℤ (k - 2) M u x) =
          (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitsMap hNM u) : K) * ω_K x) := by
  let K := TauCeti.CoefficientField f
  let _ : NumberField K := TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  set w : ℕ := k - 2
  have hk_eq : (k : ℤ) = (w : ℤ) + 2 := by omega
  have hdvd : 1 * N ∣ M := by simpa using hNM
  let f_M : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ) :=
    CuspForm.levelRaiseₗ 1 (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) f.toCuspForm
  have hf_M_ne : f_M ≠ 0 := fun h0 ↦
    f.ne_zero (CuspForm.levelRaiseₗ_injective (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd)
      (h0.trans (map_zero _).symm))
  let ω_ℂ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] ℂ := periodMap ℤ (Gamma1 M) hk_eq f_M
  have hncob_ℂ : ¬ IsSymbolCoboundary M w ω_ℂ := not_exists_coboundary_periodMap hk_eq hf_M_ne
  have hhecke_ℂ (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓM : ¬ ℓ ∣ M)
      (x : ModularSymbols ℤ (Gamma1 M) w) :
      ω_ℂ (heckeTSymbol ℤ w M ℓ x) =
        ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : K) : ℂ) * ω_ℂ x := by
    have hcop : Nat.Coprime ℓ M := hℓ.coprime_iff_not_dvd.mpr hℓM
    have heig : heckeTCuspNat (k : ℤ) ℓ f.toCuspForm =
        ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : K) : ℂ) • f.toCuspForm := by
      rw [← Newform.toEigenform_toCuspForm f, f.toEigenform.heckeTCuspNat_eq_eigenvalue_smul hℓ]
      have hc := f.toEigenform.qExpansion_coeff_eq_eigenvalue_mul_coeff_one ⟨ℓ, hℓ.pos⟩
      rw [PNat.mk_coe, Newform.toEigenform_toCuspForm, f.isNorm, mul_one] at hc
      rw [Matrix.GeneralLinearGroup.coe_newformCoeffInt, hc]
    have hraise : heckeTCuspNat (k : ℤ) ℓ f_M =
        ((Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : K) : ℂ) • f_M := by
      dsimp only [f_M]
      rw [CuspForm.levelRaiseₗ_apply,
        heckeTCuspNat_levelRaise (k := (k : ℤ)) hdvd hℓ hcop f.toCuspForm, heig,
        ← CuspForm.levelRaiseₗ_apply, LinearMap.map_smul, CuspForm.levelRaiseₗ_apply]
    have hper := LinearMap.congr_fun (periodMap_heckeTCuspNat (R := ℤ) M ℓ hk_eq f_M) x
    rw [hraise, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply] at hper
    exact hper.symm
  have hdiam_ℂ (u : (ZMod M)ˣ) (x : ModularSymbols ℤ (Gamma1 M) w) :
      ω_ℂ (diamondSymbol ℤ w M u x) =
        ((Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitsMap hNM u) : K) : ℂ) * ω_ℂ x := by
    have hdvd_eq : (Dvd.intro_left 1 rfl).trans hdvd = hNM := Subsingleton.elim _ _
    have hraise : diamondOpCusp (k : ℤ) u f_M =
        ((Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitsMap hNM u) : K) : ℂ) • f_M := by
      dsimp only [f_M]
      rw [CuspForm.levelRaiseₗ_apply, CuspForm.diamondOpCusp_levelRaise hdvd (k : ℤ) u f.toCuspForm,
        hdvd_eq, diamondOpCusp_apply_of_mem_cuspFormCharSpace (k : ℤ) f.χ _ f.mem_charSpace,
        Matrix.GeneralLinearGroup.coe_newformCharInt,
        ← CuspForm.levelRaiseₗ_apply, LinearMap.map_smul, CuspForm.levelRaiseₗ_apply]
    have hper := LinearMap.congr_fun (periodMap_diamondOpCusp (R := ℤ) M u hk_eq f_M) x
    rw [hraise, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply] at hper
    exact hper.symm
  obtain ⟨S_gen, hS_gen⟩ := Module.Finite.fg_top (R := ℤ) (M := ModularSymbols ℤ (Gamma1 M) w)
  let W₀ : Submodule K ℂ := Submodule.span K (ω_ℂ '' (S_gen : Set (ModularSymbols ℤ (Gamma1 M) w)))
  have _ : FiniteDimensional K W₀ := Module.Finite.span_of_finite K (S_gen.finite_toSet.image ω_ℂ)
  have hmem_W₀ (x : ModularSymbols ℤ (Gamma1 M) w) : ω_ℂ x ∈ W₀ := by
    have hx : x ∈ Submodule.span ℤ (S_gen : Set (ModularSymbols ℤ (Gamma1 M) w)) :=
      hS_gen.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem s hs => exact Submodule.subset_span ⟨s, hs, rfl⟩
    | zero => rw [map_zero]; exact W₀.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact W₀.add_mem ha hb
    | smul n a _ ha => rw [map_zsmul]; exact zsmul_mem ha n
  let ω_W : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] W₀ :=
    { toFun := fun x ↦ ⟨ω_ℂ x, hmem_W₀ x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ω_ℂ x y)
      map_smul' := fun n x ↦ Subtype.ext (map_zsmul ω_ℂ n x) }
  let b_W := Module.finBasis K W₀
  have hexists_r : ∃ r : Fin (Module.finrank K W₀),
      ¬ IsSymbolCoboundary M w ((b_W.coord r).restrictScalars ℤ ∘ₗ ω_W) := by
    by_contra! hall
    choose v_r hv_r using hall
    apply hncob_ℂ
    refine ⟨∑ r, (b_W r : ℂ) • ((Algebra.linearMap K ℂ).restrictScalars ℤ ∘ₗ v_r r),
      fun γ hγ P ↦ ?_⟩
    have hval := congrArg (Subtype.val : W₀ → ℂ)
      (b_W.sum_repr (ω_W (symbol (Gamma1 M) (mapGL ℚ γ • ∞) ∞ P))).symm
    rw [Submodule.coe_sum] at hval
    change ω_ℂ (symbol (Gamma1 M) (mapGL ℚ γ • ∞) ∞ P) = _ at hval
    rw [hval]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, Algebra.linearMap_apply, Submodule.coe_smul_of_tower,
      smul_eq_mul, Algebra.smul_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := hv_r r γ hγ P
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Module.Basis.coord_apply] at hr
    rw [hr, map_sub]; ring
  obtain ⟨r, hr⟩ := hexists_r
  refine ⟨(b_W.coord r).restrictScalars ℤ ∘ₗ ω_W, hr, ?_, ?_⟩
  · intro ℓ _ hℓ hℓM x
    have hW : ω_W (heckeTSymbol ℤ w M ℓ x) =
        (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : K) • ω_W x :=
      Subtype.ext (hhecke_ℂ ℓ hℓ hℓM x)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hW, LinearMap.map_smul,
      smul_eq_mul]
  · intro u x
    have hW : ω_W (diamondSymbol ℤ w M u x) =
        (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitsMap hNM u) : K) • ω_W x :=
      Subtype.ext (hdiam_ℂ u x)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hW, LinearMap.map_smul,
      smul_eq_mul]

private theorem exists_denom_valuationSubring {F : Type*} [Field F] (R : ValuationSubring F)
    {α : Type*} (S : Finset α) (g : α → F) :
    ∃ d : R, d ≠ 0 ∧ ∀ a ∈ S, (d : F) * g a ∈ R := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a S _ ih =>
    obtain ⟨d₀, hd₀, hS⟩ := ih
    by_cases hz : (d₀ : F) * g a ∈ R
    · exact ⟨d₀, hd₀, fun b hb ↦ (Finset.mem_insert.mp hb).elim (· ▸ hz) (hS b)⟩
    · have hinv : ((d₀ : F) * g a)⁻¹ ∈ R := (R.mem_or_inv_mem ((d₀ : F) * g a)).resolve_left hz
      have hne : (d₀ : F) * g a ≠ 0 := fun h0 ↦ hz (h0 ▸ R.zero_mem)
      let u : R := ⟨((d₀ : F) * g a)⁻¹, hinv⟩
      have hu : u ≠ 0 := fun h0 ↦ inv_ne_zero hne (congrArg Subtype.val h0)
      refine ⟨u * d₀, mul_ne_zero hu hd₀, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · change (((d₀ : F) * g b)⁻¹ * (d₀ : F)) * g b ∈ R
        rw [mul_assoc, inv_mul_cancel₀ hne]; exact R.one_mem
      · change (((d₀ : F) * g a)⁻¹ * (d₀ : F)) * g b ∈ R
        rw [mul_assoc]; exact mul_mem hinv (hS b hb)

/-- Abstract DVR saturation bound: if `Λ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] R` over a discrete
valuation ring `R` has no nonzero scalar multiple that is a parabolic `1`-coboundary on `Γ₁(M)`,
then there exists `c₀ : ℕ` such that for every uniformizer `ϖ` of `R` and every `D : ℕ`,
`ϖ ^ D • Λ` reduced modulo `𝔪_R ^ (D + c₀ + 1)` is not a parabolic `1`-coboundary on `Γ₁(M)`. -/
private theorem exists_krull_coboundary_bound_of_dvr {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {M w : ℕ} [NeZero M] (Λ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] R)
    (hΛ_nontors : ∀ {c : R}, c ≠ 0 → ¬ IsSymbolCoboundary M w (c • Λ)) :
    ∃ c₀ : ℕ, ∀ {ϖ : R}, Irreducible ϖ → ∀ D : ℕ,
      ¬ IsSymbolCoboundary M w
        ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (D + c₀ + 1))).toIntAlgHom.toLinearMap ∘ₗ
          (ϖ ^ D • Λ)) := by
  have _ : Group.FG SL(2, ℤ) := Group.isMulFG_iff.mpr ⟨{ModularGroup.S, ModularGroup.T},
    by simpa using SpecialLinearGroup.SL2Z_generators⟩
  have _ : Group.FG ↥(Gamma1 M) := Subgroup.fg_of_index_ne_zero (Gamma1 M)
  obtain ⟨G_fin, hG_fin⟩ := Group.exists_of_isMulFG ↥(Gamma1 M)
  let cobGen (i : Fin (w + 1)) (g : G_fin) (j : Fin (w + 1)) : ℤ :=
    (binaryFormMonomialBasis ℤ w).repr
      (binaryFormRep ℤ w (op (g.1.1 : Matrix (Fin 2) (Fin 2) ℤ))
        (binaryFormMonomialBasis ℤ w j)) i -
      (binaryFormMonomialBasis ℤ w).repr (binaryFormMonomialBasis ℤ w j) i
  have hcob_iff_gen {B : Type} [CommRing B] (Φ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] B) :
      IsSymbolCoboundary M w Φ ↔ ∃ c : Fin (w + 1) → B, ∀ (g : G_fin) (j : Fin (w + 1)),
        Φ (symbol (Gamma1 M) (mapGL ℚ (g.1.1 : SL(2, ℤ)) • ∞) ∞ (binaryFormMonomialBasis ℤ w j)) =
          ∑ i : Fin (w + 1), (cobGen i g j : B) * c i := by
    constructor
    · rintro ⟨v₀, hv₀⟩
      refine ⟨fun i ↦ v₀ (binaryFormMonomialBasis ℤ w i), fun g j ↦ ?_⟩
      rw [hv₀ g.1.1 g.1.2]
      have hexp (Q : homogeneousSubmodule (Fin 2) ℤ w) : v₀ Q = ∑ i : Fin (w + 1),
          ((binaryFormMonomialBasis ℤ w).repr Q i : B) * v₀ (binaryFormMonomialBasis ℤ w i) := by
        conv_lhs => rw [← (binaryFormMonomialBasis ℤ w).sum_repr Q, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, zsmul_eq_mul]
      rw [hexp, hexp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [cobGen, sub_mul]
    · rintro ⟨c, hc⟩
      let v₀ : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B := AddMonoidHom.toIntLinearMap
        { toFun := fun Q ↦ ∑ i : Fin (w + 1), ((binaryFormMonomialBasis ℤ w).repr Q i : B) * c i
          map_zero' := by simp
          map_add' := fun Q₁ Q₂ ↦ by simp [add_mul, Finset.sum_add_distrib] }
      have hv₀_gen (g : G_fin) (P : homogeneousSubmodule (Fin 2) ℤ w) :
          Φ (symbol (Gamma1 M) (mapGL ℚ (g.1.1 : SL(2, ℤ)) • ∞) ∞ P) =
            v₀ (binaryFormRep ℤ w (op (g.1.1 : Matrix (Fin 2) (Fin 2) ℤ)) P) - v₀ P := by
        conv_lhs => rw [← (binaryFormMonomialBasis ℤ w).sum_repr P]; simp only [map_sum, map_zsmul]
        conv_rhs => rw [← (binaryFormMonomialBasis ℤ w).sum_repr P]
        simp only [map_sum, map_zsmul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← zsmul_sub]; congr 1; rw [hc g j]
        change _ = (∑ i : Fin (w + 1), _) - (∑ i : Fin (w + 1), _)
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [cobGen, sub_mul]
      have hall : ∀ g : ↥(Gamma1 M), g ∈ Subgroup.closure (G_fin : Set ↥(Gamma1 M)) →
          ∀ P : homogeneousSubmodule (Fin 2) ℤ w,
            Φ (symbol (Gamma1 M) (mapGL ℚ (g.1 : SL(2, ℤ)) • ∞) ∞ P) =
              v₀ (binaryFormRep ℤ w (op (g.1 : Matrix (Fin 2) (Fin 2) ℤ)) P) - v₀ P := by
        intro g hg_mem
        induction hg_mem using Subgroup.closure_induction with
        | mem x hx => exact hv₀_gen ⟨x, hx⟩
        | one => intro P; simp [Matrix.SpecialLinearGroup.coe_one]
        | mul x y _ _ ihx ihy =>
          intro P; rw [Subgroup.coe_mul, symbol_mul_smul_infty x.2 P, map_add, ihy, ihx,
            Matrix.SpecialLinearGroup.coe_mul, binaryFormRep_op_mul_apply]; abel
        | inv x _ ihx =>
          intro P
          have h0 := symbol_mul_smul_infty x.2
            (binaryFormRep ℤ w (op ((x⁻¹).1 : Matrix (Fin 2) (Fin 2) ℤ)) P) (y := x.1⁻¹)
          rw [mul_inv_cancel, map_one, one_smul, symbol_self, LinearMap.zero_apply,
            ← binaryFormRep_op_mul_apply, ← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul,
            inv_mul_cancel, Subgroup.coe_one, Matrix.SpecialLinearGroup.coe_one, op_one, map_one,
            one_apply_eq_self] at h0
          rw [Subgroup.coe_inv, eq_neg_of_add_eq_zero_left h0.symm, map_neg, ihx,
            ← binaryFormRep_op_mul_apply, ← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul,
            inv_mul_cancel, Subgroup.coe_one, Matrix.SpecialLinearGroup.coe_one, op_one, map_one,
            one_apply_eq_self]; abel
      exact ⟨v₀, fun γ hγ ↦ hall ⟨γ, hγ⟩ (hG_fin.symm ▸ Subgroup.mem_top (⟨γ, hγ⟩ : ↥(Gamma1 M)))⟩
  let zΛ : G_fin → Fin (w + 1) → R := fun g j ↦
    Λ (symbol (Gamma1 M) (mapGL ℚ (g.1.1 : SL(2, ℤ)) • ∞) ∞ (binaryFormMonomialBasis ℤ w j))
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible R
  let B_gen : Submodule R (G_fin → Fin (w + 1) → R) :=
    Submodule.span R (Set.range fun i : Fin (w + 1) ↦ fun g j ↦ (cobGen i g j : R))
  let B_sat : Submodule R (G_fin → Fin (w + 1) → R) :=
    { carrier := {x | ∃ n : ℕ, ϖ₀ ^ n • x ∈ B_gen}
      zero_mem' := ⟨0, by simp [B_gen.zero_mem]⟩
      add_mem' := fun {x y} ⟨nx, hx⟩ ⟨ny, hy⟩ ↦ ⟨nx + ny, by
        rw [smul_add, add_comm nx ny, pow_add, mul_smul]
        exact B_gen.add_mem (B_gen.smul_mem _ hx) (by
          rw [mul_comm, mul_smul]; exact B_gen.smul_mem _ hy)⟩
      smul_mem' := fun r {x} ⟨nx, hx⟩ ↦ ⟨nx, smul_comm r (ϖ₀ ^ nx) x ▸ B_gen.smul_mem r hx⟩ }
  have hB_le_sat : B_gen ≤ B_sat := fun x hx ↦ ⟨0, by simpa using hx⟩
  have hz₀_notMem : zΛ ∉ B_sat := by
    rintro ⟨n, hn⟩; apply hΛ_nontors (pow_ne_zero n hϖ₀.ne_zero); rw [hcob_iff_gen]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hn
    refine ⟨c, fun g j ↦ ?_⟩
    have hgj := (congrFun (congrFun hc g) j).symm
    simp only [zΛ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgj
    exact hgj.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  let Q_sat := (G_fin → Fin (w + 1) → R) ⧸ B_sat
  have hQ_ne : (Submodule.Quotient.mk (p := B_sat) zΛ : Q_sat) ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  have hQ_tf {x : Q_sat} (hx : ϖ₀ • x = 0) : x = 0 := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective B_sat x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨n, hn⟩ := hx
    exact (Submodule.Quotient.mk_eq_zero B_sat).mpr ⟨n + 1, by simpa [pow_succ, mul_smul] using hn⟩
  have hiInf := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Q_sat)
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hex_c₀ : ∃ c₀ : ℕ, (Submodule.Quotient.mk (p := B_sat) zΛ : Q_sat) ∉
      (IsLocalRing.maximalIdeal R ^ (c₀ + 1)) • (⊤ : Submodule R Q_sat) := by
    by_contra! hall
    have hmem : (Submodule.Quotient.mk (p := B_sat) zΛ : Q_sat) ∈
        (⨅ i : ℕ, (IsLocalRing.maximalIdeal R ^ i) • (⊤ : Submodule R Q_sat)) := by
      rw [Submodule.mem_iInf]
      rintro (_ | c₀)
      · simp
      · exact hall c₀
    rw [hiInf, Submodule.mem_bot] at hmem; exact hQ_ne hmem
  obtain ⟨c₀, hc₀⟩ := hex_c₀
  refine ⟨c₀, fun {ϖ} hϖ D hcob_mod ↦ ?_⟩
  set N_exp : ℕ := D + c₀ + 1
  let A := R ⧸ (IsLocalRing.maximalIdeal R ^ N_exp)
  let q : R →+* A := Ideal.Quotient.mk _
  obtain ⟨c_bar, hc_bar⟩ := (hcob_iff_gen _).mp hcob_mod
  choose c_lift hc_lift using fun i ↦ Ideal.Quotient.mk_surjective (c_bar i)
  have hpow_ϖ (n : ℕ) : IsLocalRing.maximalIdeal R ^ n = Ideal.span {ϖ ^ n} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  let b_vec : G_fin → Fin (w + 1) → R := ∑ i : Fin (w + 1), c_lift i • fun g j ↦ (cobGen i g j : R)
  have hb_mem : b_vec ∈ B_gen := B_gen.sum_mem fun i _ ↦
    B_gen.smul_mem (c_lift i) (Submodule.subset_span (Set.mem_range_self i))
  have hdiff_div (g : G_fin) (j : Fin (w + 1)) :
      ∃ y : R, (ϖ ^ D • zΛ - b_vec) g j = ϖ ^ N_exp * y := by
    have h_eq := hc_bar g j
    have hq_lhs : (q.toIntAlgHom.toLinearMap ∘ₗ (ϖ ^ D • Λ))
        (symbol (Gamma1 M) (mapGL ℚ (g.1.1 : SL(2, ℤ)) • ∞) ∞ (binaryFormMonomialBasis ℤ w j)) =
        q ((ϖ ^ D • zΛ) g j) := rfl
    have hq_rhs : (∑ i : Fin (w + 1), (cobGen i g j : A) * c_bar i) = q (b_vec g j) := by
      dsimp only [q]
      simp only [b_vec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        map_intCast, hc_lift]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rwa [hq_lhs, hq_rhs, Ideal.Quotient.eq, hpow_ϖ N_exp, Ideal.mem_span_singleton] at h_eq
  choose y_fun hy_fun using fun g j ↦ hdiff_div g j
  let y_vec : G_fin → Fin (w + 1) → R := fun g j ↦ y_fun g j
  have hvec_eq : ϖ ^ D • zΛ = b_vec + (ϖ ^ D * ϖ ^ (c₀ + 1)) • y_vec := by
    ext g j; have hy := hy_fun g j; simp only [Pi.sub_apply, sub_eq_iff_eq_add] at hy
    rw [hy]; dsimp only [N_exp, y_vec]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hQ_eq : ϖ ^ D • (Submodule.Quotient.mk (p := B_sat) zΛ : Q_sat) =
      ϖ ^ D • (ϖ ^ (c₀ + 1) • Submodule.Quotient.mk (p := B_sat) y_vec) := by
    rw [← Submodule.Quotient.mk_smul, hvec_eq, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero B_sat).mpr (hB_le_sat hb_mem), zero_add, mul_smul,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
  obtain ⟨u_assoc, hu_assoc⟩ :=
    Associated.symm (IsDiscreteValuationRing.associated_of_irreducible R hϖ hϖ₀)
  have hQ_tf_ϖ {x : Q_sat} (hx : ϖ • x = 0) : x = 0 := by
    apply hQ_tf
    have h1 : (u_assoc : R) * ϖ₀ = ϖ := by simpa [mul_comm] using hu_assoc
    have h2 : (u_assoc⁻¹ : Rˣ) • ((u_assoc : R) • (ϖ₀ • x)) = 0 := by
      rw [← mul_smul, h1, hx, smul_zero]
    simpa [Units.smul_def, ← mul_smul] using h2
  have hcancel : ∀ n : ℕ, ∀ x y : Q_sat, ϖ ^ n • x = ϖ ^ n • y → x = y := fun n ↦ by
    induction n with
    | zero => intro x y h; simpa using h
    | succ n ih =>
      intro x y h; refine ih _ _ (sub_eq_zero.mp (hQ_tf_ϖ ?_))
      rw [smul_sub, ← mul_smul, ← mul_smul, ← pow_succ', h, sub_self]
  apply hc₀; rw [hcancel D _ _ hQ_eq, hpow_ϖ (c₀ + 1)]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- Adic completion descent over an abstract number field `K`: clears denominators of
`ω_K : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] K` inside `𝒪_𝔭 = 𝔭.adicCompletionIntegers K`. -/
private theorem exists_dvr_eigenfunctional_of_numberField {K : Type} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) {M w : ℕ} [NeZero M]
    (ω_K : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] K) (hncob_K : ¬ IsSymbolCoboundary M w ω_K) :
    ∃ (Λ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] 𝔭.adicCompletionIntegers K) (c₀ : ℕ),
      (∀ (T : Module.End ℤ (ModularSymbols ℤ (Gamma1 M) w)) (α : 𝓞 K),
        (∀ x, ω_K (T x) = (α : K) * ω_K x) →
        ∀ x, Λ (T x) = algebraMap (𝓞 K) (𝔭.adicCompletionIntegers K) α * Λ x) ∧
      (∀ {ϖ : 𝔭.adicCompletionIntegers K}, Irreducible ϖ → ∀ D : ℕ,
        ¬ IsSymbolCoboundary M w
          ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) ^
              (D + c₀ + 1))).toIntAlgHom.toLinearMap ∘ₗ (ϖ ^ D • Λ))) := by
  let K_𝔭 := 𝔭.adicCompletion K
  let 𝒪_𝔭 := 𝔭.adicCompletionIntegers K
  let ω_𝔭 : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] K_𝔭 :=
    (Algebra.linearMap K K_𝔭).restrictScalars ℤ ∘ₗ ω_K
  have hncob_𝔭 : ¬ IsSymbolCoboundary M w ω_𝔭 := by
    rintro ⟨v₀, hv₀⟩
    let V : Submodule K K_𝔭 := Submodule.span K
      (insert 1 (Set.range fun j : Fin (w + 1) ↦ v₀ (binaryFormMonomialBasis ℤ w j)))
    have h1_V : (1 : K_𝔭) ∈ V := Submodule.subset_span (Set.mem_insert 1 _)
    have hv_V (P : homogeneousSubmodule (Fin 2) ℤ w) : v₀ P ∈ V := by
      rw [← (binaryFormMonomialBasis ℤ w).sum_repr P, map_sum]
      exact V.sum_mem fun j _ ↦ map_zsmul v₀ _ _ ▸
        zsmul_mem (Submodule.subset_span (Set.mem_insert_of_mem 1 (Set.mem_range_self j))) _
    let ι₁ : K →ₗ[K] V := LinearMap.toSpanSingleton K V ⟨1, h1_V⟩
    have hker : LinearMap.ker ι₁ = ⊥ := LinearMap.ker_eq_bot'.mpr fun c hc ↦ by
      have hval := congrArg (Subtype.val : V → K_𝔭) hc
      simp only [ι₁, LinearMap.toSpanSingleton_apply, Submodule.coe_smul_of_tower,
        Algebra.smul_def, mul_one, ZeroMemClass.coe_zero] at hval
      exact RingHom.injective (algebraMap K K_𝔭) hval
    obtain ⟨π_K, hπ_K⟩ := LinearMap.exists_leftInverse_of_injective ι₁ hker
    have hmem_c (c : K) : algebraMap K K_𝔭 c ∈ V := by
      simpa [Algebra.smul_def] using V.smul_mem c h1_V
    have hπ_alg (c : K) : π_K ⟨algebraMap K K_𝔭 c, hmem_c c⟩ = c := by
      have h := LinearMap.congr_fun hπ_K c
      have hι : ι₁ c = ⟨algebraMap K K_𝔭 c, hmem_c c⟩ :=
        Subtype.ext (by simp [ι₁, Algebra.smul_def])
      rwa [LinearMap.comp_apply, LinearMap.id_apply, hι] at h
    apply hncob_K
    let v_K : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] K := AddMonoidHom.toIntLinearMap
      { toFun := fun P ↦ π_K ⟨v₀ P, hv_V P⟩
        map_zero' := by rw [show (⟨v₀ 0, hv_V 0⟩ : V) = 0 from Subtype.ext (map_zero v₀), map_zero]
        map_add' := fun P Q ↦ by
          rw [show (⟨v₀ (P + Q), hv_V (P + Q)⟩ : V) = ⟨v₀ P, hv_V P⟩ + ⟨v₀ Q, hv_V Q⟩ from
            Subtype.ext (map_add v₀ P Q), map_add] }
    refine ⟨v_K, fun γ hγ P ↦ ?_⟩
    have h_app := congrArg π_K (Subtype.ext (hv₀ γ hγ P) :
      (⟨algebraMap K K_𝔭 (ω_K (symbol (Gamma1 M) (mapGL ℚ γ • ∞) ∞ P)), hmem_c _⟩ : V) =
        ⟨v₀ (binaryFormRep ℤ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P), hv_V _⟩ - ⟨v₀ P, hv_V P⟩)
    rwa [hπ_alg, map_sub] at h_app
  obtain ⟨S_gen, hS_gen⟩ := Module.Finite.fg_top (R := ℤ) (M := ModularSymbols ℤ (Gamma1 M) w)
  obtain ⟨d₀, hd₀_ne, hd₀_mem⟩ := exists_denom_valuationSubring 𝒪_𝔭 S_gen (fun s ↦ ω_𝔭 s)
  have hd₀_all (x : ModularSymbols ℤ (Gamma1 M) w) : (d₀ : K_𝔭) * ω_𝔭 x ∈ 𝒪_𝔭 := by
    have hx : x ∈ Submodule.span ℤ (S_gen : Set _) := hS_gen.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem s hs => exact hd₀_mem s hs
    | zero => rw [map_zero, mul_zero]; exact 𝒪_𝔭.zero_mem
    | add _ _ _ _ ha hb => rw [map_add, mul_add]; exact add_mem ha hb
    | smul n _ _ ha =>
      rw [map_zsmul, zsmul_eq_mul, mul_left_comm, ← zsmul_eq_mul]; exact zsmul_mem ha n
  let Λ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] 𝒪_𝔭 := AddMonoidHom.toIntLinearMap
    { toFun := fun x ↦ ⟨(d₀ : K_𝔭) * ω_𝔭 x, hd₀_all x⟩
      map_zero' := Subtype.ext (by dsimp only; rw [map_zero, mul_zero]; rfl)
      map_add' := fun x y ↦ Subtype.ext (by dsimp only; rw [map_add, mul_add]; rfl) }
  have hΛ_coe (x : ModularSymbols ℤ (Gamma1 M) w) : (Λ x : K_𝔭) = (d₀ : K_𝔭) * ω_𝔭 x := rfl
  have hΛ_nontors {c : 𝒪_𝔭} (hc : c ≠ 0) : ¬ IsSymbolCoboundary M w (c • Λ) := by
    rintro ⟨v₀, hv₀⟩; apply hncob_𝔭
    have hcd_ne : (c : K_𝔭) * (d₀ : K_𝔭) ≠ 0 :=
      mul_ne_zero (fun h ↦ hc (Subtype.ext h)) (fun h ↦ hd₀_ne (Subtype.ext h))
    let v_𝔭 : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] K_𝔭 := AddMonoidHom.toIntLinearMap
      { toFun := fun P ↦ ((c : K_𝔭) * (d₀ : K_𝔭))⁻¹ * (v₀ P : K_𝔭)
        map_zero' := by rw [map_zero, ZeroMemClass.coe_zero, mul_zero]
        map_add' := fun P Q ↦ by rw [map_add, AddMemClass.coe_add, mul_add] }
    refine ⟨v_𝔭, fun γ hγ P ↦ ?_⟩
    have hval := congrArg (Subtype.val : 𝒪_𝔭 → K_𝔭) (hv₀ γ hγ P)
    rw [LinearMap.smul_apply, smul_eq_mul, Subring.coe_mul, hΛ_coe, ← mul_assoc,
      AddSubgroupClass.coe_sub] at hval
    simp only [v_𝔭, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← mul_sub, ← hval, inv_mul_cancel_left₀ hcd_ne]
  obtain ⟨c₀, hc₀⟩ := exists_krull_coboundary_bound_of_dvr Λ hΛ_nontors
  refine ⟨Λ, c₀, fun T α hT x ↦ Subtype.ext ?_, hc₀⟩
  rw [Subring.coe_mul, HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply, hΛ_coe, hΛ_coe]
  change (d₀ : K_𝔭) * algebraMap K K_𝔭 (ω_K (T x)) = _ * ((d₀ : K_𝔭) * algebraMap K K_𝔭 (ω_K x))
  rw [hT x, map_mul]; exact mul_left_comm _ _ _

end ParabolicNonDegeneracy

/-! ### 2. Bottom-Row `X₁^w` Reduction and Weight-Two Lift -/

section WeightTwoLift

private noncomputable def xOnePow (R : Type*) [CommRing R] (w : ℕ) :
    homogeneousSubmodule (Fin 2) R w :=
  ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩

private theorem exists_binaryFormRep_X_one_pow_sub_eq_smul (w : ℕ) {n t : ℤ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hc : n ∣ A 1 0) (hd : n ∣ A 1 1 - t) :
    ∃ Q : homogeneousSubmodule (Fin 2) ℤ w,
      binaryFormRep ℤ w (op A) (xOnePow ℤ w) - t ^ w • xOnePow ℤ w = n • Q := by
  obtain ⟨c', hc'⟩ := hc
  obtain ⟨d', hd'⟩ := hd
  have hd_eq : A 1 1 = t + n * d' := eq_add_of_sub_eq' hd'
  let u : MvPolynomial (Fin 2) ℤ := C t * X 1
  let v : MvPolynomial (Fin 2) ℤ := C c' * X 0 + C d' * X 1
  have hu : u.IsHomogeneous 1 := isHomogeneous_C_mul_X t 1
  have hv : v.IsHomogeneous 1 := (isHomogeneous_C_mul_X c' 0).add (isHomogeneous_C_mul_X d' 1)
  have hpow : ∀ m : ℕ, ∃ P : MvPolynomial (Fin 2) ℤ,
      P.IsHomogeneous m ∧ (u + C n * v) ^ m - u ^ m = C n * P := by
    intro m
    induction m with
    | zero => exact ⟨0, isHomogeneous_zero _ _ 0, by simp⟩
    | succ m ih =>
      obtain ⟨P, hP, hPm⟩ := ih
      refine ⟨P * (u + C n * v) + u ^ m * v,
        (hP.mul (hu.add ((isHomogeneous_C _ n).mul hv))).add (by simpa using (hu.pow m).mul hv),
        ?_⟩
      calc (u + C n * v) ^ (m + 1) - u ^ (m + 1)
          = ((u + C n * v) ^ m - u ^ m) * (u + C n * v) + u ^ m * (C n * v) := by
            rw [pow_succ, pow_succ]; ring
        _ = C n * (P * (u + C n * v) + u ^ m * v) := by rw [hPm]; ring
  obtain ⟨P, hP, hPw⟩ := hpow w
  refine ⟨⟨P, hP⟩, Subtype.ext ?_⟩
  rw [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_smul, coe_binaryFormRep_apply]
  have hCn : (n : MvPolynomial (Fin 2) ℤ) = C n := by simp
  have hCt : (t : MvPolynomial (Fin 2) ℤ) = C t := by simp
  simp only [xOnePow, zsmul_eq_mul, Int.cast_pow, hCn, hCt]
  have hX1 : linearSubst (A.map (Int.cast : ℤ → ℤ)) (X 1) = u + C n * v := by
    rw [linearSubst_X, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply, hc', hd_eq]
    simp only [u, v, Int.cast_id, map_add, map_mul]; ring
  have hu_pow : u ^ w = C t ^ w * X 1 ^ w := by simp [u, mul_pow]
  rw [map_pow, hX1, ← hu_pow, hPw]

/-- **Bottom-Row `X₁^w` Congruence.** For any `γ ∈ Γ₁(M * p ^ s)` and any commutative ring `R` in
which `((p ^ s : ℕ) : R) = 0`, the bottom row of `γ` satisfies `(c, d) ≡ (0, 1) (mod p ^ s)`, so
`binaryFormRep R w` fixes `X₁ ^ w`. -/
theorem binaryFormRep_X_one_pow_eq_of_mem_Gamma1 {R : Type*} [CommRing R] (w M p s : ℕ)
    (hp_zero : ((p ^ s : ℕ) : R) = 0) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 (M * p ^ s)) :
    binaryFormRep R w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩ =
      ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩ := by
  obtain ⟨hc, hd⟩ := mem_Gamma1_iff_dvd_lowerRow.mp hγ
  have hps : ((p ^ s : ℕ) : ℤ) ∣ ((M * p ^ s : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
  obtain ⟨Q, hQ⟩ := exists_binaryFormRep_X_one_pow_sub_eq_smul w (hps.trans hc) (hps.trans hd)
  have hmap := congrArg (mapHomogeneousSubmodule (Int.castRingHom R) w) hQ
  rw [map_sub, one_pow, one_smul, mapHomogeneousSubmodule_binaryFormRep] at hmap
  have hX : mapHomogeneousSubmodule (Int.castRingHom R) w (xOnePow ℤ w) =
      ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩ := Subtype.ext (by simp [xOnePow])
  have hzero : mapHomogeneousSubmodule (Int.castRingHom R) w (((p ^ s : ℕ) : ℤ) • Q) = 0 := by
    apply Subtype.ext
    rw [coe_mapHomogeneousSubmodule_apply, Submodule.coe_smul, zsmul_eq_mul,
      map_mul, map_intCast, Int.cast_natCast, ← map_natCast (C (σ := Fin 2) (R := R)),
      hp_zero, map_zero, zero_mul]
    rfl
  rw [hX, hzero] at hmap
  exact sub_eq_zero.mp hmap

private def HasBottomRowInv (L w : ℕ) (B : Type) [CommRing B] : Prop :=
  (∀ t : ℤ, (L : ℤ) ∣ t - 1 → (t : B) ^ w = 1) ∧
    ∀ (t : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ), (L : ℤ) ∣ A 1 0 → (L : ℤ) ∣ A 1 1 - t →
      ∀ v : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B,
        v (binaryFormRep ℤ w (op A) (xOnePow ℤ w)) = (t : B) ^ w * v (xOnePow ℤ w)

private theorem hasBottomRowInv_of_zero_or_level (L w : ℕ) {B : Type} [CommRing B]
    (h : w = 0 ∨ (L : B) = 0) : HasBottomRowInv L w B := by
  rcases h with rfl | hLB
  · exact ⟨fun _ _ ↦ pow_zero _,
      fun _ A _ _ v ↦ by rw [binaryFormRep_zero_apply, pow_zero, one_mul]⟩
  · refine ⟨fun t ht ↦ ?_, fun t A hc hd v ↦ ?_⟩
    · obtain ⟨k, hk⟩ := ht
      have ht_eq : (t : B) = 1 := by
        have hsub : ((t - 1 : ℤ) : B) = 0 := by
          rw [hk, Int.cast_mul, Int.cast_natCast, hLB, zero_mul]
        rw [Int.cast_sub, Int.cast_one] at hsub; exact sub_eq_zero.mp hsub
      rw [ht_eq, one_pow]
    · obtain ⟨Q, hQ⟩ := exists_binaryFormRep_X_one_pow_sub_eq_smul w hc hd
      have hv := congrArg v hQ
      rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_pow,
        Int.cast_natCast, hLB, zero_mul] at hv
      exact sub_eq_zero.mp hv

private noncomputable def rawWeightTwoMap {B : Type} [CommRing B] {M w : ℕ}
    (Λ_B : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] B) :
    degreeZero ℤ ⊗[ℤ] homogeneousSubmodule (Fin 2) ℤ 0 →ₗ[ℤ] B :=
  TensorProduct.lift <| LinearMap.mk₂ ℤ
    (fun D P ↦ MvPolynomial.constantCoeff P.1 • Λ_B (Coinvariants.mk _ (D ⊗ₜ xOnePow ℤ w)))
    (fun _ _ _ ↦ by simp [add_tmul, smul_add])
    (fun c D P ↦ by
      rw [← TensorProduct.smul_tmul', LinearMap.map_smul]
      change MvPolynomial.constantCoeff P.1 • Λ_B (c • _) = _
      rw [Λ_B.map_smul c, smul_comm])
    (fun _ _ _ ↦ by simp [add_smul])
    (fun c D P ↦ by
      have hc : MvPolynomial.constantCoeff ((c • P).1) = c * MvPolynomial.constantCoeff P.1 := by
        rw [Submodule.coe_smul, zsmul_eq_mul, map_mul, map_intCast, Int.cast_id]
      rw [hc, mul_smul])

@[simp]
private theorem rawWeightTwoMap_tmul {B : Type} [CommRing B] {M w : ℕ}
    (Λ_B : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] B)
    (D : degreeZero ℤ) (P : homogeneousSubmodule (Fin 2) ℤ 0) :
    rawWeightTwoMap Λ_B (D ⊗ₜ P) =
      MvPolynomial.constantCoeff P.1 • Λ_B (Coinvariants.mk _ (D ⊗ₜ xOnePow ℤ w)) := rfl

private noncomputable def weightTwoLift {B : Type} [CommRing B] {M L w : ℕ}
    (hML : M ∣ L) (h_inv : HasBottomRowInv L w B) (Λ_B : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] B) :
    ModularSymbols ℤ (Gamma1 L) 0 →ₗ[ℤ] B :=
  Coinvariants.lift _ (rawWeightTwoMap Λ_B) fun γ ↦ LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      change rawWeightTwoMap Λ_B ((symbolRep ℤ 0 γ.1) (x + y)) = rawWeightTwoMap Λ_B (x + y)
      rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hx hy
    | tmul D P =>
      change rawWeightTwoMap Λ_B (symbolRep ℤ 0 γ.1 (D ⊗ₜ P)) = rawWeightTwoMap Λ_B (D ⊗ₜ P)
      rw [symbolRep_tmul, binaryFormSLRep_zero_apply, rawWeightTwoMap_tmul, rawWeightTwoMap_tmul]
      congr 1
      obtain ⟨hc, hd⟩ := mem_Gamma1_iff_dvd_lowerRow.mp (inv_mem γ.2)
      let v : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B :=
        Λ_B ∘ₗ Coinvariants.mk _ ∘ₗ TensorProduct.mk ℤ _ _ (degreeZeroRep ℤ γ.1 D)
      have hv := h_inv.2 1 ((γ.1⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) hc hd v
      rw [Int.cast_one, one_pow, one_mul] at hv
      have hself := Coinvariants.mk_self_apply (symbolRep ℤ w |>.comp (Gamma1 M).subtype)
        ⟨γ.1, Gamma1_le_Gamma1_of_dvd hML γ.2⟩ (D ⊗ₜ xOnePow ℤ w)
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, symbolRep_tmul,
        binaryFormSLRep_apply] at hself
      exact hv.symm.trans (congrArg Λ_B hself)

private theorem weightTwoLift_mk {B : Type} [CommRing B] {M L w : ℕ}
    (hML : M ∣ L) (h_inv : HasBottomRowInv L w B) (Λ_B : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] B)
    (z : degreeZero ℤ ⊗[ℤ] homogeneousSubmodule (Fin 2) ℤ 0) :
    weightTwoLift hML h_inv Λ_B (Coinvariants.mk _ z) = rawWeightTwoMap Λ_B z :=
  Coinvariants.lift_mk _ _ _ z

private theorem weightTwoLift_map_ringHom {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂]
    (φ : B₁ →+* B₂) {M L w : ℕ} (hML : M ∣ L)
    (h_inv₁ : HasBottomRowInv L w B₁) (h_inv₂ : HasBottomRowInv L w B₂)
    (Λ₁ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] B₁) (x : ModularSymbols ℤ (Gamma1 L) 0) :
    φ (weightTwoLift hML h_inv₁ Λ₁ x) =
      weightTwoLift hML h_inv₂ (φ.toIntAlgHom.toLinearMap ∘ₗ Λ₁) x := by
  obtain ⟨z, rfl⟩ := Coinvariants.mk_surjective _ x
  rw [weightTwoLift_mk, weightTwoLift_mk]
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul D P =>
    rw [rawWeightTwoMap_tmul, rawWeightTwoMap_tmul, map_zsmul]; rfl

private theorem weightTwoLift_symbol_one {B : Type} [CommRing B] {M L w : ℕ}
    (hML : M ∣ L) (h_inv : HasBottomRowInv L w B) (Λ_B : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] B)
    (α β : OnePoint ℚ) :
    weightTwoLift hML h_inv Λ_B (symbol (Gamma1 L) α β 1) =
      Λ_B (symbol (Gamma1 M) α β (xOnePow ℤ w)) := by
  have h1 : MvPolynomial.constantCoeff ((1 : homogeneousSubmodule (Fin 2) ℤ 0).1) = 1 := by
    change MvPolynomial.constantCoeff (1 : MvPolynomial (Fin 2) ℤ) = 1; simp
  rw [symbol_apply, symbol_apply, weightTwoLift_mk, rawWeightTwoMap_tmul, h1, one_smul]

private theorem weightTwoLift_comp_diamondSymbol {B : Type} [CommRing B] {M L w : ℕ}
    [NeZero M] [NeZero L] (hML : M ∣ L) (h_inv : HasBottomRowInv L w B)
    (Λ_B : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] B)
    {ℓ : ℕ} (hcopL : Nat.Coprime ℓ L) (hcopM : Nat.Coprime ℓ M) {χ_B : B}
    (hΛ_diam : ∀ x, Λ_B (diamondSymbol ℤ w M (ZMod.unitOfCoprime ℓ hcopM) x) = χ_B * Λ_B x)
    (x : ModularSymbols ℤ (Gamma1 L) 0) :
    weightTwoLift hML h_inv Λ_B (diamondSymbol ℤ 0 L (ZMod.unitOfCoprime ℓ hcopL) x) =
      (χ_B * (ℓ : B) ^ w) * weightTwoLift hML h_inv Λ_B x := by
  obtain ⟨z, rfl⟩ := Coinvariants.mk_surjective _ x
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul D P =>
    let σ_L : SL(2, ℤ) := gamma0Twist L ℓ hcopL
    have hσM : σ_L ∈ Gamma0 M := mem_Gamma0_iff_dvd.mpr
      ((Int.natCast_dvd_natCast.mpr hML).trans ⟨1, by simp [σ_L]⟩)
    have huM : (Gamma0Map M).toHomUnits ⟨σ_L, hσM⟩ = ZMod.unitOfCoprime ℓ hcopM :=
      Units.ext (by simp [σ_L, Gamma0Map_apply])
    rw [diamondSymbol_mk ⟨σ_L, gamma0Twist_mem_Gamma0 hcopL⟩
      (Gamma0Map_toHomUnits_gamma0Twist hcopL), symbolIntRep_tmul,
      binaryFormAdjugateRep_zero_apply, weightTwoLift_mk, weightTwoLift_mk,
      rawWeightTwoMap_tmul, rawWeightTwoMap_tmul, mul_smul_comm]
    congr 1
    have hM_diam := hΛ_diam (Coinvariants.mk _ (D ⊗ₜ xOnePow ℤ w))
    rw [diamondSymbol_mk ⟨σ_L, hσM⟩ huM, symbolIntRep_tmul, intMatrix_mapGL,
      binaryFormAdjugateRep_apply] at hM_diam
    have hadj10 : (L : ℤ) ∣ (adjugate (σ_L : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 := by
      rw [adjugate_fin_two]; simp [σ_L]
    have hadj11 : (L : ℤ) ∣ (adjugate (σ_L : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 - σ_L 0 0 := by
      rw [adjugate_fin_two]; simp
    let v : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B :=
      Λ_B ∘ₗ Coinvariants.mk _ ∘ₗ TensorProduct.mk ℤ _ _ (degreeZeroGLRep ℤ (mapGL ℚ σ_L) D)
    have hv := h_inv.2 (σ_L 0 0) (adjugate (σ_L : Matrix (Fin 2) (Fin 2) ℤ)) hadj10 hadj11 v
    change Λ_B (Coinvariants.mk _ (degreeZeroGLRep ℤ (mapGL ℚ σ_L) D ⊗ₜ
        binaryFormRep ℤ w (op (adjugate (σ_L : Matrix (Fin 2) (Fin 2) ℤ))) (xOnePow ℤ w))) =
      (σ_L 0 0 : B) ^ w *
        Λ_B (Coinvariants.mk _ (degreeZeroGLRep ℤ (mapGL ℚ σ_L) D ⊗ₜ xOnePow ℤ w)) at hv
    rw [hv] at hM_diam
    have hdet : σ_L 0 0 * (ℓ : ℤ) - σ_L 0 1 * (L : ℤ) = 1 := by
      have hd := Matrix.SpecialLinearGroup.det_coe σ_L
      rw [Matrix.det_fin_two] at hd
      simpa [σ_L, gamma0Twist_apply_one_zero hcopL, gamma0Twist_apply_one_one hcopL] using hd
    have hdet_dvd : (L : ℤ) ∣ σ_L 0 0 * (ℓ : ℤ) - 1 := ⟨σ_L 0 1, by linarith⟩
    have hinv_unit : (ℓ : B) ^ w * (σ_L 0 0 : B) ^ w = 1 := by
      rw [← mul_pow, show (ℓ : B) * (σ_L 0 0 : B) = ((σ_L 0 0 * (ℓ : ℤ) : ℤ) : B) by
        push_cast; ring]
      exact h_inv.1 _ hdet_dvd
    calc Λ_B (Coinvariants.mk _ (degreeZeroGLRep ℤ (mapGL ℚ σ_L) D ⊗ₜ xOnePow ℤ w))
        = ((ℓ : B) ^ w * (σ_L 0 0 : B) ^ w) *
            Λ_B (Coinvariants.mk _ (degreeZeroGLRep ℤ (mapGL ℚ σ_L) D ⊗ₜ xOnePow ℤ w)) := by
          rw [hinv_unit, one_mul]
      _ = (ℓ : B) ^ w * (χ_B * Λ_B (Coinvariants.mk _ (D ⊗ₜ xOnePow ℤ w))) := by
          rw [mul_assoc, hM_diam]
      _ = (χ_B * (ℓ : B) ^ w) * Λ_B (Coinvariants.mk _ (D ⊗ₜ xOnePow ℤ w)) := by ring

private theorem weightTwoLift_comp_heckeTSymbol {B : Type} [CommRing B] {M L w : ℕ}
    [NeZero M] [NeZero L] (hML : M ∣ L) (h_inv : HasBottomRowInv L w B)
    (Λ_B : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] B)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hcopL : Nat.Coprime ℓ L) (hcopM : Nat.Coprime ℓ M)
    {a_B : B} (hΛ_hecke : ∀ x, Λ_B (heckeTSymbol ℤ w M ℓ x) = a_B * Λ_B x)
    (x : ModularSymbols ℤ (Gamma1 L) 0) :
    weightTwoLift hML h_inv Λ_B (heckeTSymbol ℤ 0 L ℓ x) =
      a_B * weightTwoLift hML h_inv Λ_B x := by
  obtain ⟨z, rfl⟩ := Coinvariants.mk_surjective _ x
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul D P =>
    let σ_L : SL(2, ℤ) := gamma0Twist L ℓ hcopL
    let σ_M : SL(2, ℤ) := gamma0Twist M ℓ hcopM
    have hσL_M : σ_L ∈ Gamma0 M := mem_Gamma0_iff_dvd.mpr
      ((Int.natCast_dvd_natCast.mpr hML).trans ⟨1, by simp [σ_L]⟩)
    have hcoset_eq (i : Option (Fin ℓ)) :
        op (primeRep σ_L ℓ i) • ((Gamma1 M).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
          op (primeRep σ_M ℓ i) • ((Gamma1 M).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
      cases i with
      | some b => simp
      | none =>
        refine (rightCoset_eq_iff _).mpr (Subgroup.mem_map.mpr ⟨σ_M * σ_L⁻¹, ?_, ?_⟩)
        · exact (mul_inv_mem_Gamma1_iff_Gamma0Map_eq ⟨σ_M, gamma0Twist_mem_Gamma0 hcopM⟩
            ⟨σ_L, hσL_M⟩).mpr (by simp [Gamma0Map_apply, σ_L, σ_M])
        · simp [primeRep_none, mul_assoc]
    let A_mat : Option (Fin ℓ) → Matrix (Fin 2) (Fin 2) ℤ
      | Option.some b => !![1, (b : ℤ); 0, (ℓ : ℤ)]
      | Option.none => !![σ_L 0 0 * (ℓ : ℤ), σ_L 0 1; (L : ℤ) * (ℓ : ℤ), (ℓ : ℤ)]
    have hA_coe (i : Option (Fin ℓ)) :
        (primeRep σ_L ℓ i : Matrix (Fin 2) (Fin 2) ℚ) = (A_mat i).map (Int.cast : ℤ → ℚ) := by
      cases i with
      | some b => ext r s; fin_cases r <;> fin_cases s <;> simp [A_mat]
      | none =>
        rw [coe_primeRep_none hℓ.pos]; ext r s; fin_cases r <;> fin_cases s <;> simp [A_mat, σ_L]
    have ha_mem (i : Option (Fin ℓ)) : primeRep σ_L ℓ i ∈ intEntries 2 :=
      (mem_intEntries 2).mpr ((hasIntEntries_iff 2).mpr ⟨A_mat i, hA_coe i⟩)
    have hcover_L := doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets_of_prime hℓ
      (gamma0Twist_apply_one_zero hcopL) (gamma0Twist_apply_one_one hcopL)
    have hinj_L : Function.Injective fun i ↦
        op (primeRep σ_L ℓ i) • ((Gamma1 L).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) :=
      op_primeRep_smul_injective hℓ.one_lt
    have hcover_M : doubleCoset ((diagCosetGamma1 M ℓ).out : GL (Fin 2) ℚ)
        ((Gamma1 M).map (mapGL ℚ)) ((Gamma1 M).map (mapGL ℚ)) =
        ⋃ i, op (primeRep σ_L ℓ i) • ((Gamma1 M).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
      rw [doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets_of_prime hℓ
        (gamma0Twist_apply_one_zero hcopM) (gamma0Twist_apply_one_one hcopM)]
      exact Set.iUnion_congr fun i ↦ (hcoset_eq i).symm
    have hinj_M : Function.Injective fun i ↦
        op (primeRep σ_L ℓ i) • ((Gamma1 M).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) :=
      op_primeRep_smul_injective hℓ.one_lt
    rw [heckeTSymbol_def, heckeSymbol_mk_eq_sum_of_rightCosets (Gamma1 L) (Gamma1 L) _ _
      (primeRep σ_L ℓ) ha_mem hcover_L hinj_L, map_sum, weightTwoLift_mk, rawWeightTwoMap_tmul]
    have hterm_L (i : Option (Fin ℓ)) :
        weightTwoLift hML h_inv Λ_B
          (Coinvariants.mk _ (symbolIntRep ℤ 0 ⟨primeRep σ_L ℓ i, ha_mem i⟩ (D ⊗ₜ P))) =
          MvPolynomial.constantCoeff P.1 •
            Λ_B (Coinvariants.mk _ (degreeZeroGLRep ℤ (primeRep σ_L ℓ i) D ⊗ₜ xOnePow ℤ w)) := by
      rw [symbolIntRep_tmul, binaryFormAdjugateRep_zero_apply, weightTwoLift_mk,
        rawWeightTwoMap_tmul]
    simp_rw [hterm_L, ← Finset.smul_sum]
    rw [mul_smul_comm]; congr 1
    have hM_hecke := hΛ_hecke (Coinvariants.mk _ (D ⊗ₜ xOnePow ℤ w))
    rw [heckeTSymbol_def, heckeSymbol_mk_eq_sum_of_rightCosets (Gamma1 M) (Gamma1 M) _ _
      (primeRep σ_L ℓ) ha_mem hcover_M hinj_M, map_sum] at hM_hecke
    rw [← hM_hecke]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [symbolIntRep_tmul, (intMatrix_eq_iff 2).mpr (hA_coe i), binaryFormAdjugateRep_apply]
    have hadj : (L : ℤ) ∣ (adjugate (A_mat i)) 1 0 ∧ (L : ℤ) ∣ (adjugate (A_mat i)) 1 1 - 1 := by
      cases i with
      | some b => rw [adjugate_fin_two_of]; exact ⟨by simp, by simp⟩
      | none =>
        rw [adjugate_fin_two_of]
        refine ⟨⟨-(ℓ : ℤ), by simp⟩, ⟨σ_L 0 1, ?_⟩⟩
        have hdet : σ_L 0 0 * (ℓ : ℤ) - σ_L 0 1 * (L : ℤ) = 1 := by
          have hd := Matrix.SpecialLinearGroup.det_coe σ_L
          rw [Matrix.det_fin_two] at hd
          simpa [σ_L, gamma0Twist_apply_one_zero hcopL, gamma0Twist_apply_one_one hcopL] using hd
        simp only [Matrix.of_apply, cons_val_one, cons_val_fin_one]; linarith
    let v : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B :=
      Λ_B ∘ₗ Coinvariants.mk _ ∘ₗ TensorProduct.mk ℤ _ _ (degreeZeroGLRep ℤ (primeRep σ_L ℓ i) D)
    have hv := h_inv.2 1 (adjugate (A_mat i)) hadj.1 hadj.2 v
    rw [Int.cast_one, one_pow, one_mul] at hv; exact hv.symm

end WeightTwoLift

/-! ### 3. Adic Saturation and Cuspidal Weight-Two Congruence -/

section CuspidalCongruence

private def intLinearMapOfAdd {M N : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (f : M → N) (hadd : ∀ x y, f (x + y) = f x + f y) :
    M →ₗ[ℤ] N where
  toFun := f
  map_add' := hadd
  map_smul' n x := by
    cases Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
    cases Subsingleton.elim ‹Module ℤ N› (AddCommGroup.toIntModule N)
    have h0 : f 0 = 0 := left_eq_add.mp (show f 0 = f 0 + f 0 by simpa using hadd 0 0)
    exact AddMonoidHom.map_zsmul ⟨⟨f, h0⟩, hadd⟩ n x

private theorem zsmul_linearMap_eq_zero_of_apply {A M : Type*} [CommRing A] [Module ℤ A]
    [AddCommGroup M] [Module ℤ M] (ψ : M →ₗ[ℤ] A) (n : ℤ)
    (h : ∀ x, (n : A) * ψ x = 0) : n • ψ = 0 := by
  cases Subsingleton.elim ‹Module ℤ A› (AddCommGroup.toIntModule A)
  exact LinearMap.ext fun x ↦ by
    change n • ψ x = 0
    rw [zsmul_eq_mul, h]

private theorem linearMap_comp_eq_smul_of_apply {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module ℤ M] (ψ : M →ₗ[ℤ] A) (T : Module.End ℤ M) (c : A)
    (h : ∀ x, ψ (T x) = c * ψ x) : ψ ∘ₗ T = c • ψ :=
  LinearMap.ext fun x ↦ by rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, h]

private theorem residuePrime_mem_maximalIdeal_adicCompletionIntegers {K : Type} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    (residuePrime 𝔭 : 𝔭.adicCompletionIntegers K) ∈
      IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ← map_natCast (algebraMap (𝓞 K) (𝔭.adicCompletionIntegers K)),
    𝔭.isUnit_algebraMap_adicCompletionIntegers_iff]
  exact not_not.mpr (residuePrime_natCast_mem_asIdeal 𝔭)

private theorem pow_eq_zero_quot_of_mem_maximalIdeal {R : Type} [CommRing R] [IsLocalRing R]
    {p : ℕ} (hp_mem : (p : R) ∈ IsLocalRing.maximalIdeal R) (n : ℕ) :
    ((p ^ n : ℕ) : R ⧸ (IsLocalRing.maximalIdeal R ^ n)) = 0 := by
  rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk _), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hp_mem n

private theorem exists_cuspidal_nonvanishing_witness {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {p M w s r c₀ v_tot K_tot : ℕ}
    (hp_mem : (p : R) ∈ IsLocalRing.maximalIdeal R)
    (Λ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] R)
    {ϖ : R} {u_K : Rˣ} (hu_K : (K_tot : R) = (u_K : R) * ϖ ^ v_tot)
    (hc₀ : ¬ IsSymbolCoboundary M w
      ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (v_tot + c₀ + 1))).toIntAlgHom.toLinearMap
        ∘ₗ (ϖ ^ v_tot • Λ)))
    (hh1 : ∀ {B : Type} [CommRing B], (1 ≤ w → ((M * p ^ r : ℕ) : B) = 0) →
      ∀ (c : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] B)),
        IsParabolicCocycle M w c →
        (∀ g : ↥(Gamma1 M), g.1 ∈ Gamma1 (M * p ^ r) →
          c g ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩ = 0) →
        CoboundaryEquiv M w (fun g ↦ (K_tot : ℤ) • c g) 0)
    (hV_le_s : v_tot + c₀ + 1 ≤ s) (hr_ge : 1 ≤ w → s ≤ r)
    (hinv_s : HasBottomRowInv (M * p ^ r) w (R ⧸ (IsLocalRing.maximalIdeal R ^ s))) :
    let q_s : R →+* R ⧸ (IsLocalRing.maximalIdeal R ^ s) := Ideal.Quotient.mk _
    let ψ_s := weightTwoLift (dvd_mul_right M (p ^ r)) hinv_s (q_s.toIntAlgHom.toLinearMap ∘ₗ Λ)
    ∃ x₀ : CuspidalModularSymbols ℤ (Gamma1 (M * p ^ r)),
      ∀ y : R, q_s y = ψ_s x₀.1 → y ∉ IsLocalRing.maximalIdeal R ^ (v_tot + c₀ + 1) := by
  set V : ℕ := v_tot + c₀; set L : ℕ := M * p ^ r
  let A_s := R ⧸ (IsLocalRing.maximalIdeal R ^ s); let q_s : R →+* A_s := Ideal.Quotient.mk _
  let A_V := R ⧸ (IsLocalRing.maximalIdeal R ^ (V + 1)); let q_V : R →+* A_V := Ideal.Quotient.mk _
  let π_sV : A_s →+* A_V := Ideal.Quotient.factor (Ideal.pow_le_pow_right hV_le_s)
  let ψ_s := weightTwoLift (dvd_mul_right M (p ^ r)) hinv_s (q_s.toIntAlgHom.toLinearMap ∘ₗ Λ)
  change ∃ x₀ : CuspidalModularSymbols ℤ (Gamma1 L),
    ∀ y : R, q_s y = ψ_s x₀.1 → y ∉ IsLocalRing.maximalIdeal R ^ (V + 1)
  by_contra! hall
  have hLV (hw1 : 1 ≤ w) : (L : A_V) = 0 := by
    have hrV : V + 1 ≤ r := hV_le_s.trans (hr_ge hw1)
    obtain ⟨k_d, hk_d⟩ := pow_dvd_pow p hrV
    have hL_eq : L = (M * k_d) * p ^ (V + 1) := by dsimp only [L]; rw [hk_d]; ring
    rw [hL_eq, Nat.cast_mul, pow_eq_zero_quot_of_mem_maximalIdeal hp_mem (V + 1), mul_zero]
  have hinv_V : HasBottomRowInv L w A_V := hasBottomRowInv_of_zero_or_level L w <| by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (hLV hw)
  have hcusp_V (x : CuspidalModularSymbols ℤ (Gamma1 L)) :
      weightTwoLift (dvd_mul_right M (p ^ r)) hinv_V
        (q_V.toIntAlgHom.toLinearMap ∘ₗ Λ) x.1 = 0 := by
    have hmap := weightTwoLift_map_ringHom π_sV (dvd_mul_right M (p ^ r)) hinv_s hinv_V
      (q_s.toIntAlgHom.toLinearMap ∘ₗ Λ) x.1
    have hlin : π_sV.toIntAlgHom.toLinearMap ∘ₗ (q_s.toIntAlgHom.toLinearMap ∘ₗ Λ) =
        q_V.toIntAlgHom.toLinearMap ∘ₗ Λ := LinearMap.ext fun _ ↦ rfl
    rw [hlin] at hmap
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ψ_s x.1)
    obtain ⟨y', hy', hy'_mem⟩ := hall x
    have hmem : y ∈ IsLocalRing.maximalIdeal R ^ (V + 1) := by
      have hdiff : y - y' ∈ IsLocalRing.maximalIdeal R ^ s :=
        Ideal.Quotient.eq.mp (hy.trans hy'.symm)
      simpa using Ideal.add_mem _ (Ideal.pow_le_pow_right hV_le_s hdiff) hy'_mem
    rw [← hmap, ← hy]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  let Λ_V : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] A_V := q_V.toIntAlgHom.toLinearMap ∘ₗ Λ
  let c_V : ↥(Gamma1 M) → (homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] A_V) :=
    fun g ↦ Λ_V ∘ₗ symbol (Gamma1 M) (mapGL ℚ g.1 • ∞) ∞
  have hcoc_V : IsParabolicCocycle M w c_V := fun x y P ↦ by
    change Λ_V (symbol (Gamma1 M) (mapGL ℚ (x.1 * y.1) • ∞) ∞ P) = _
    rw [symbol_mul_smul_infty x.2 P, map_add]; rfl
  have hcusp_cV (g : ↥(Gamma1 M)) (hgL : g.1 ∈ Gamma1 L) :
      c_V g ⟨X 1 ^ w, isHomogeneous_X_pow 1 w⟩ = 0 := by
    change Λ_V (symbol (Gamma1 M) (mapGL ℚ g.1 • ∞) ∞ (xOnePow ℤ w)) = 0
    rw [← weightTwoLift_symbol_one (dvd_mul_right M (p ^ r)) hinv_V Λ_V]
    exact hcusp_V ⟨_, symbol_smul_mem_cuspidalModularSymbols (Gamma1 L) hgL ∞⟩
  obtain ⟨v_V, hv_V⟩ := hh1 hLV c_V hcoc_V hcusp_cV
  apply hc₀
  let u_inv_V : A_V := q_V (↑(u_K⁻¹) : R)
  let v_scaled : homogeneousSubmodule (Fin 2) ℤ w →ₗ[ℤ] A_V :=
    intLinearMapOfAdd (fun P ↦ u_inv_V * v_V P) fun _ _ ↦ by simp [mul_add]
  refine ⟨v_scaled, fun γ hγ P ↦ ?_⟩
  have hv_eq := congrArg (u_inv_V * ·) (hv_V ⟨γ, hγ⟩ P)
  simp only [Pi.zero_apply, LinearMap.zero_apply, sub_zero, LinearMap.smul_apply, mul_sub] at hv_eq
  refine Eq.trans ?_ hv_eq
  change q_V (ϖ ^ v_tot * Λ (symbol (Gamma1 M) (mapGL ℚ γ • ∞) ∞ P)) =
    q_V (↑(u_K⁻¹) : R) * ((K_tot : ℤ) • q_V (Λ (symbol (Gamma1 M) (mapGL ℚ γ • ∞) ∞ P)))
  rw [zsmul_eq_mul, Int.cast_natCast, ← map_natCast q_V, ← map_mul, ← map_mul]
  exact congrArg q_V (by rw [hu_K, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul])

private theorem exists_dvr_quotient_descent {R X : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup X] [Module ℤ X]
    {m V s : ℕ} (hs : s = m + V + 1) {ϖ : R} (hϖ : Irreducible ϖ)
    (ψ_s : X →+ R ⧸ (IsLocalRing.maximalIdeal R ^ s))
    (hV_wit : ∃ x₀ : X, ∀ y : R,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ s) y = ψ_s x₀ →
      y ∉ IsLocalRing.maximalIdeal R ^ (V + 1)) :
    let q_s : R →+* R ⧸ (IsLocalRing.maximalIdeal R ^ s) := Ideal.Quotient.mk _
    let A_m := R ⧸ (IsLocalRing.maximalIdeal R ^ m)
    let q_m : R →+* A_m := Ideal.Quotient.mk _
    ∃ (v_min : ℕ) (ψ_m : X →ₗ[ℤ] A_m),
      (∃ x₀ : X, IsUnit (ψ_m x₀)) ∧
      (∀ x : X, ∃ z : R, q_m z = ψ_m x ∧ q_s (ϖ ^ v_min * z) = ψ_s x) ∧
      (∀ {z₁ z₂ : R}, q_s (ϖ ^ v_min * z₁) = q_s (ϖ ^ v_min * z₂) → q_m z₁ = q_m z₂) := by
  classical
  let q_s : R →+* R ⧸ (IsLocalRing.maximalIdeal R ^ s) := Ideal.Quotient.mk _
  let A_m := R ⧸ (IsLocalRing.maximalIdeal R ^ m); let q_m : R →+* A_m := Ideal.Quotient.mk _
  have hpow_ϖ (n : ℕ) : IsLocalRing.maximalIdeal R ^ n = Ideal.span {ϖ ^ n} := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hex_n : ∃ n : ℕ, ∃ x₀ : X,
      ∀ y : R, q_s y = ψ_s x₀ → y ∉ IsLocalRing.maximalIdeal R ^ (n + 1) := ⟨V, hV_wit⟩
  let v_min : ℕ := Nat.find hex_n; obtain ⟨x₀, hx₀⟩ := Nat.find_spec hex_n
  have hv_le : v_min ≤ V := Nat.find_min' hex_n hV_wit
  have hall_div (x : X) (y : R) (hy : q_s y = ψ_s x) : ∃ z : R, y = ϖ ^ v_min * z := by
    rcases Nat.eq_zero_or_pos v_min with hv0 | hv_pos
    · exact ⟨y, by simp [hv0]⟩
    · have hnot := Nat.find_min hex_n (by omega : v_min - 1 < v_min)
      push Not at hnot; obtain ⟨y', hy', hy'_mem⟩ := hnot x
      have hdiff : y - y' ∈ IsLocalRing.maximalIdeal R ^ s :=
        Ideal.Quotient.eq.mp (hy.trans hy'.symm)
      have hmem : y ∈ IsLocalRing.maximalIdeal R ^ v_min := by
        have h1 := Ideal.pow_le_pow_right (by omega : v_min ≤ s) hdiff
        have h2 : y' ∈ IsLocalRing.maximalIdeal R ^ v_min := by
          simpa [Nat.sub_add_cancel hv_pos] using hy'_mem
        simpa using Ideal.add_mem _ h1 h2
      rwa [hpow_ϖ v_min, Ideal.mem_span_singleton] at hmem
  have hdiv_unique {z₁ z₂ : R}
      (heq : q_s (ϖ ^ v_min * z₁) = q_s (ϖ ^ v_min * z₂)) : q_m z₁ = q_m z₂ := by
    rw [Ideal.Quotient.eq, hpow_ϖ s, Ideal.mem_span_singleton] at heq; obtain ⟨c, hc⟩ := heq
    have hs_split : s = v_min + (s - v_min) := by omega
    have hmul_eq : ϖ ^ v_min * (z₁ - z₂) = ϖ ^ v_min * (ϖ ^ (s - v_min) * c) := by
      calc ϖ ^ v_min * (z₁ - z₂) = ϖ ^ v_min * z₁ - ϖ ^ v_min * z₂ := mul_sub _ _ _
        _ = ϖ ^ s * c := hc
        _ = ϖ ^ v_min * (ϖ ^ (s - v_min) * c) := by
          conv_lhs => rw [hs_split, pow_add]; rw [mul_assoc]
    have hz_eq := mul_left_cancel₀ (pow_ne_zero v_min hϖ.ne_zero) hmul_eq
    have hdvd_m : ϖ ^ m ∣ z₁ - z₂ := (pow_dvd_pow ϖ (by omega : m ≤ s - v_min)).trans ⟨c, hz_eq⟩
    rwa [Ideal.Quotient.eq, hpow_ϖ m, Ideal.mem_span_singleton]
  choose y_lift hy_lift using fun x : X ↦ Ideal.Quotient.mk_surjective (ψ_s x)
  choose z_lift hz_lift using fun x ↦ hall_div x (y_lift x) (hy_lift x)
  let ψ_m : X →ₗ[ℤ] A_m := intLinearMapOfAdd (fun x ↦ q_m (z_lift x)) fun x₁ x₂ ↦ by
    rw [← map_add]; refine hdiv_unique ?_
    rw [← hz_lift (x₁ + x₂), hy_lift (x₁ + x₂), map_add, ← hy_lift x₁, ← hy_lift x₂,
      hz_lift x₁, hz_lift x₂, ← map_add, mul_add]
  have hunit_x₀ : IsUnit (ψ_m x₀) := by
    change IsUnit (q_m (z_lift x₀))
    refine IsUnit.map q_m (IsLocalRing.notMem_maximalIdeal.mp fun hz_mem ↦ ?_)
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hz_mem; obtain ⟨u', hu'⟩ := hz_mem
    apply hx₀ (y_lift x₀) (hy_lift x₀); rw [hpow_ϖ (v_min + 1), Ideal.mem_span_singleton]
    exact ⟨u', by rw [hz_lift x₀, hu', pow_succ]; ring⟩
  exact ⟨v_min, ψ_m, ⟨x₀, hunit_x₀⟩, fun x ↦ ⟨z_lift x, rfl, by rw [← hz_lift x, hy_lift x]⟩,
    hdiv_unique⟩

private theorem cuspidal_descent_op_eq {R : Type} [CommRing R] [IsLocalRing R]
    {L s m v_min : ℕ} {ϖ : R}
    (ψ_s : ModularSymbols ℤ (Gamma1 L) 0 → R ⧸ (IsLocalRing.maximalIdeal R ^ s))
    (ψ_m : CuspidalModularSymbols ℤ (Gamma1 L) →ₗ[ℤ] R ⧸ (IsLocalRing.maximalIdeal R ^ m))
    (hlift : ∀ x : CuspidalModularSymbols ℤ (Gamma1 L), ∃ z : R,
      Ideal.Quotient.mk _ z = ψ_m x ∧ Ideal.Quotient.mk _ (ϖ ^ v_min * z) = ψ_s x.1)
    (huniq : ∀ {z₁ z₂ : R},
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ s) (ϖ ^ v_min * z₁) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ s) (ϖ ^ v_min * z₂) →
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ m) z₁ =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ m) z₂)
    (T_c : Module.End ℤ (CuspidalModularSymbols ℤ (Gamma1 L)))
    (T_s : Module.End ℤ (ModularSymbols ℤ (Gamma1 L) 0)) (hcoe : ∀ x, (T_c x).1 = T_s x.1)
    (c : R) (h_eq : ∀ x, ψ_s (T_s x) = Ideal.Quotient.mk _ c * ψ_s x)
    (x : CuspidalModularSymbols ℤ (Gamma1 L)) :
    ψ_m (T_c x) = Ideal.Quotient.mk _ c * ψ_m x := by
  obtain ⟨z₁, hz₁_m, hz₁_s⟩ := hlift (T_c x); obtain ⟨z₂, hz₂_m, hz₂_s⟩ := hlift x
  rw [← hz₁_m, ← hz₂_m, ← map_mul]
  exact huniq (by rw [hz₁_s, hcoe, h_eq, ← hz₂_s, ← map_mul, mul_left_comm])

private theorem exists_dvr_cuspidal_eigenfunctional {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {p M w m : ℕ} [NeZero M] (hp : p.Prime)
    (hp_mem : (p : R) ∈ IsLocalRing.maximalIdeal R) (hchar : ∀ n : ℕ, 0 < n → (n : R) ≠ 0)
    (hm : 1 ≤ m) (Λ : ModularSymbols ℤ (Gamma1 M) w →ₗ[ℤ] R) (c₀ : ℕ)
    (hc₀ : ∀ {ϖ : R}, Irreducible ϖ → ∀ D : ℕ,
      ¬ IsSymbolCoboundary M w
        ((Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (D + c₀ + 1))).toIntAlgHom.toLinearMap ∘ₗ
          (ϖ ^ D • Λ))) :
    let A_m := R ⧸ (IsLocalRing.maximalIdeal R ^ m)
    let q_m : R →+* A_m := Ideal.Quotient.mk _
    ∃ (s r : ℕ), m ≤ s ∧ 1 ≤ r ∧
      let L := M * p ^ r
      have _ : NeZero L := ⟨mul_ne_zero (NeZero.ne M) (pow_ne_zero r hp.ne_zero)⟩
      ∃ ψ_m : CuspidalModularSymbols ℤ (Gamma1 L) →ₗ[ℤ] A_m,
        (∃ x₀, IsUnit (ψ_m x₀)) ∧
        ((p ^ s : ℕ) : ℤ) • ψ_m = 0 ∧
        (∀ {ℓ : ℕ} [NeZero ℓ], ℓ.Prime → Nat.Coprime ℓ L → Nat.Coprime ℓ M →
          ∀ {a_ℓ : R}, (∀ x, Λ (heckeTSymbol ℤ w M ℓ x) = a_ℓ * Λ x) →
          ∀ x, ψ_m (cuspidalHeckeT ℤ L ℓ x) = q_m a_ℓ * ψ_m x) ∧
        (∀ {ℓ : ℕ}, ∀ (hcopL : Nat.Coprime ℓ L) (hcopM : Nat.Coprime ℓ M) {χ_ℓ : R},
          (∀ x, Λ (diamondSymbol ℤ w M (ZMod.unitOfCoprime ℓ hcopM) x) = χ_ℓ * Λ x) →
          ∀ x, ψ_m (cuspidalDiamond ℤ L (ZMod.unitOfCoprime ℓ hcopL) x) =
            q_m (χ_ℓ * (ℓ : R) ^ w) * ψ_m x) :=
  Exists.elim (exists_parabolicCocycle_coboundary_annihilator M p w hp) fun _ hK ↦
  Exists.elim hK fun r₀ ⟨hK_pos, _, hh1⟩ ↦
  Exists.elim (IsDiscreteValuationRing.exists_irreducible R) fun ϖ hϖ ↦
  Exists.elim (IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hchar _ hK_pos) hϖ)
    fun v_tot hv ↦
  Exists.elim hv fun u_K hu_K ↦
  let V : ℕ := v_tot + c₀
  let s : ℕ := m + V + 1
  let r : ℕ := if w = 0 then 1 else max s r₀
  have hs_ge_m : m ≤ s := by omega
  have hr_ge_one : 1 ≤ r := by dsimp only [r]; split_ifs <;> omega
  have hr0 : w = 0 → r = 1 := fun hw ↦ by dsimp only [r]; simp [hw]
  have hrs : 1 ≤ w → s ≤ r := fun hw ↦ by
    dsimp only [r]; split_ifs <;> [omega; exact le_max_left _ _]
  have hr_r0 : 1 ≤ w → r₀ ≤ r := fun hw ↦ by
    dsimp only [r]; split_ifs <;> [omega; exact le_max_right _ _]
  let L : ℕ := M * p ^ r
  have _ : NeZero L := ⟨mul_ne_zero (NeZero.ne M) (pow_ne_zero r hp.ne_zero)⟩
  let A_s := R ⧸ (IsLocalRing.maximalIdeal R ^ s)
  let q_s : R →+* A_s := Ideal.Quotient.mk _
  have hinv_s : HasBottomRowInv L w A_s := hasBottomRowInv_of_zero_or_level L w <| by
    rcases Nat.eq_zero_or_pos w with rfl | hw_pos
    · exact Or.inl rfl
    · refine Or.inr ?_
      obtain ⟨k_d, hk_d⟩ := pow_dvd_pow p (hrs hw_pos)
      have hL_eq : L = (M * k_d) * p ^ s := by dsimp only [L]; rw [hk_d]; ring
      rw [hL_eq, Nat.cast_mul, pow_eq_zero_quot_of_mem_maximalIdeal hp_mem s, mul_zero]
  let ψ_s := weightTwoLift (dvd_mul_right M (p ^ r)) hinv_s (q_s.toIntAlgHom.toLinearMap ∘ₗ Λ)
  have hV_wit : ∃ x₀ : CuspidalModularSymbols ℤ (Gamma1 L),
      ∀ y : R, q_s y = ψ_s x₀.1 → y ∉ IsLocalRing.maximalIdeal R ^ (V + 1) :=
    exists_cuspidal_nonvanishing_witness hp_mem Λ hu_K (hc₀ hϖ v_tot) (hh1 hr0 hr_r0)
      (by omega) hrs hinv_s
  Exists.elim (exists_dvr_quotient_descent (rfl : s = m + V + 1) hϖ
      (ψ_s.toAddMonoidHom.comp (CuspidalModularSymbols ℤ (Gamma1 L)).subtype.toAddMonoidHom) hV_wit)
    fun _ hdesc ↦
  Exists.elim hdesc fun ψ_m ⟨hunit, hlift, huniq⟩ ↦
  have hps_zero : ((p ^ s : ℕ) : ℤ) • ψ_m = 0 :=
    zsmul_linearMap_eq_zero_of_apply ψ_m ((p ^ s : ℕ) : ℤ) fun x ↦ by
      rw [Int.cast_natCast]; obtain ⟨k_d, hk_d⟩ := pow_dvd_pow p hs_ge_m
      rw [hk_d, Nat.cast_mul, pow_eq_zero_quot_of_mem_maximalIdeal hp_mem m, zero_mul, zero_mul]
  ⟨s, r, hs_ge_m, hr_ge_one, ψ_m, hunit, hps_zero,
    fun {ℓ} _ hℓ hcopL hcopM {a_ℓ} hΛ x ↦
      cuspidal_descent_op_eq ψ_s ψ_m hlift huniq (cuspidalHeckeT ℤ L ℓ) (heckeTSymbol ℤ 0 L ℓ)
        (coe_cuspidalHeckeT_apply L ℓ) a_ℓ
        (weightTwoLift_comp_heckeTSymbol (dvd_mul_right M (p ^ r)) hinv_s _ hℓ hcopL hcopM
          fun y ↦ by change q_s (Λ _) = q_s a_ℓ * q_s (Λ y); rw [hΛ y, map_mul]) x,
    fun {ℓ} hcopL hcopM {χ_ℓ} hΛ x ↦
      have hcast : q_s (χ_ℓ * (ℓ : R) ^ w) = q_s χ_ℓ * (ℓ : A_s) ^ w := by
        rw [map_mul, map_pow, map_natCast]
      cuspidal_descent_op_eq ψ_s ψ_m hlift huniq
        (cuspidalDiamond ℤ L (ZMod.unitOfCoprime ℓ hcopL))
        (diamondSymbol ℤ 0 L (ZMod.unitOfCoprime ℓ hcopL))
        (coe_cuspidalDiamond_apply L _) (χ_ℓ * (ℓ : R) ^ w)
        (fun y ↦ hcast.symm ▸ weightTwoLift_comp_diamondSymbol (dvd_mul_right M (p ^ r)) hinv_s _
          hcopL hcopM (fun z ↦ by change q_s (Λ _) = q_s χ_ℓ * q_s (Λ z); rw [hΛ z, map_mul]) y) x⟩

private theorem exists_weightTwo_cuspidalModularSymbol_congruence_of_field
    {K : Type} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K))
    {N M k m : ℕ} [NeZero M] (hNM : N ∣ M) (hm : 1 ≤ m)
    (a_coeff : ℕ → 𝓞 K) (χ_coeff : (ZMod N)ˣ → 𝓞 K)
    (ω_K : ModularSymbols ℤ (Gamma1 M) (k - 2) →ₗ[ℤ] K)
    (hncob_K : ¬ IsSymbolCoboundary M (k - 2) ω_K)
    (hhecke_K : ∀ (ℓ : ℕ) [NeZero ℓ], ℓ.Prime → ¬ ℓ ∣ M →
      ∀ x, ω_K (heckeTSymbol ℤ (k - 2) M ℓ x) = (a_coeff ℓ : K) * ω_K x)
    (hdiam_K : ∀ (u : (ZMod M)ˣ) (x : ModularSymbols ℤ (Gamma1 M) (k - 2)),
      ω_K (diamondSymbol ℤ (k - 2) M u x) = (χ_coeff (ZMod.unitsMap hNM u) : K) * ω_K x) :
    let p := residuePrime 𝔭
    let 𝒪_𝔭 := 𝔭.adicCompletionIntegers K
    let A_m := 𝒪_𝔭 ⧸ (IsLocalRing.maximalIdeal 𝒪_𝔭 ^ m)
    let q_m : 𝒪_𝔭 →+* A_m := Ideal.Quotient.mk _
    ∃ (s r : ℕ), m ≤ s ∧ 1 ≤ r ∧
      let L := M * p ^ r
      have _ : NeZero L :=
        ⟨mul_ne_zero (NeZero.ne M) (pow_ne_zero r (prime_residuePrime 𝔭).ne_zero)⟩
      ∃ ψ_m : CuspidalModularSymbols ℤ (Gamma1 L) →ₗ[ℤ] A_m,
        (∃ x₀, IsUnit (ψ_m x₀)) ∧
        (∀ c : A_m, (∀ x, c * ψ_m x = 0) → c = 0) ∧
        ((p ^ s : ℕ) : ℤ) • ψ_m = 0 ∧
        ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p),
          let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
          have hcopL : Nat.Coprime ℓ L :=
            (hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓMp (dvd_mul_of_dvd_left hd p)).mul_right
              ((hℓ.coprime_iff_not_dvd.mpr fun hd ↦
                hℓMp (dvd_mul_of_dvd_right hd M)).pow_right r)
          have hcopN : Nat.Coprime ℓ N :=
            hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓMp (dvd_mul_of_dvd_left (hd.trans hNM) p)
          ψ_m ∘ₗ cuspidalHeckeT ℤ L ℓ =
            q_m (algebraMap (𝓞 K) 𝒪_𝔭 (a_coeff ℓ)) • ψ_m ∧
          ψ_m ∘ₗ cuspidalDiamond ℤ L (ZMod.unitOfCoprime ℓ hcopL) =
            q_m (algebraMap (𝓞 K) 𝒪_𝔭 (χ_coeff (ZMod.unitOfCoprime ℓ hcopN)) *
              (ℓ : 𝒪_𝔭) ^ (k - 2)) • ψ_m := by
  obtain ⟨Λ, c₀, hΛ_eig, hc₀⟩ := exists_dvr_eigenfunctional_of_numberField 𝔭 ω_K hncob_K
  have hchar (n : ℕ) (hn : 0 < n) : (n : 𝔭.adicCompletionIntegers K) ≠ 0 := fun h0 ↦ by
    have hval := congrArg (Subtype.val : _ → 𝔭.adicCompletion K) h0
    rw [Subring.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at hval; exact hn.ne' hval
  obtain ⟨s, r, hms, hr1, ψ_m, ⟨x₀, hunit⟩, hps, hψ_hecke, hψ_diam⟩ :=
    exists_dvr_cuspidal_eigenfunctional (prime_residuePrime 𝔭)
      (residuePrime_mem_maximalIdeal_adicCompletionIntegers 𝔭) hchar hm Λ c₀ hc₀
  have hann (c : _) (hc : ∀ x, c * ψ_m x = 0) : c = 0 := by
    obtain ⟨u, hu⟩ := hunit; exact (Units.mul_left_eq_zero u).mp (hu ▸ hc x₀)
  refine ⟨s, r, hms, hr1, ψ_m, ⟨x₀, hunit⟩, hann, hps, fun {ℓ} hℓ hℓMp ↦ ?_⟩
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓM : ¬ ℓ ∣ M := fun hd ↦ hℓMp (dvd_mul_of_dvd_left hd _)
  have hcopM : Nat.Coprime ℓ M := hℓ.coprime_iff_not_dvd.mpr hℓM
  have hcopL : Nat.Coprime ℓ (M * residuePrime 𝔭 ^ r) :=
    hcopM.mul_right ((hℓ.coprime_iff_not_dvd.mpr fun hd ↦
      hℓMp (dvd_mul_of_dvd_right hd M)).pow_right r)
  have hcopN : Nat.Coprime ℓ N := hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓM (hd.trans hNM)
  refine ⟨linearMap_comp_eq_smul_of_apply ψ_m (cuspidalHeckeT ℤ _ ℓ) _
      (hψ_hecke hℓ hcopL hcopM (hΛ_eig (heckeTSymbol ℤ (k - 2) M ℓ) _ (hhecke_K ℓ hℓ hℓM))),
    linearMap_comp_eq_smul_of_apply ψ_m (cuspidalDiamond ℤ _ (ZMod.unitOfCoprime ℓ hcopL)) _ ?_⟩
  have hunit_eq : ZMod.unitsMap hNM (ZMod.unitOfCoprime ℓ hcopM) =
      ZMod.unitOfCoprime ℓ hcopN := Units.ext (by simp)
  exact hψ_diam hcopL hcopM
    (hΛ_eig (diamondSymbol ℤ (k - 2) M (ZMod.unitOfCoprime ℓ hcopM)) _
      (fun y ↦ hunit_eq ▸ hdiam_K (ZMod.unitOfCoprime ℓ hcopM) y))

/-- **Hida / Ash–Stevens Parabolic Weight Restriction.**
For any levels `N, M : ℕ` (`N ≠ 0`, `M ≠ 0`, `N ∣ M`), weight `k ≥ 2`, cuspidal newform
`f : HeckeRing.GL2.Newform N (k : ℤ)`, height-one prime `𝔭` of `𝓞 (TauCeti.CoefficientField f)`
with residue prime `p = residuePrime 𝔭` (allowing both `p ∤ M` and `p ∣ M`), and precision
`m ≥ 1`, putting `𝒪_𝔭 := 𝔭.adicCompletionIntegers (TauCeti.CoefficientField f)` and
`A_m := 𝒪_𝔭 ⧸ (IsLocalRing.maximalIdeal 𝒪_𝔭 ^ m)` with projection `q_m : 𝒪_𝔭 →+* A_m`, there exist
exponents `s ≥ m` and `r ≥ 1` (`L := M * p ^ r`) and a `ℤ`-linear eigenfunctional
`ψ_m : CuspidalModularSymbols ℤ (Gamma1 L) →ₗ[ℤ] A_m` with unit-attaining image (hence trivial
`A_m`-scalar annihilator), `p ^ s`-torsion, and matching Hecke/diamond eigenvalues `a_ℓ(f)` and
`χ_f(ℓ) ℓ^{k - 2}` at all primes `ℓ ∤ M * p`. -/
theorem exists_weightTwo_cuspidalModularSymbol_congruence {N M k m : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (hk : 2 ≤ k) (hm : 1 ≤ m) (f : HeckeRing.GL2.Newform N (k : ℤ))
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    let K := TauCeti.CoefficientField f
    let _ : NumberField K := TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    let p := residuePrime 𝔭
    let 𝒪_𝔭 := 𝔭.adicCompletionIntegers K
    let A_m := 𝒪_𝔭 ⧸ (IsLocalRing.maximalIdeal 𝒪_𝔭 ^ m)
    let q_m : 𝒪_𝔭 →+* A_m := Ideal.Quotient.mk _
    ∃ (s r : ℕ), m ≤ s ∧ 1 ≤ r ∧
      let L := M * p ^ r
      have _ : NeZero L :=
        ⟨mul_ne_zero (NeZero.ne M) (pow_ne_zero r (prime_residuePrime 𝔭).ne_zero)⟩
      ∃ ψ_m : CuspidalModularSymbols ℤ (Gamma1 L) →ₗ[ℤ] A_m,
        (∃ x₀, IsUnit (ψ_m x₀)) ∧
        (∀ c : A_m, (∀ x, c * ψ_m x = 0) → c = 0) ∧
        ((p ^ s : ℕ) : ℤ) • ψ_m = 0 ∧
        ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓMp : ¬ ℓ ∣ M * p),
          let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
          have hcopL : Nat.Coprime ℓ L :=
            (hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓMp (dvd_mul_of_dvd_left hd p)).mul_right
              ((hℓ.coprime_iff_not_dvd.mpr fun hd ↦
                hℓMp (dvd_mul_of_dvd_right hd M)).pow_right r)
          have hcopN : Nat.Coprime ℓ N :=
            hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓMp (dvd_mul_of_dvd_left (hd.trans hNM) p)
          ψ_m ∘ₗ cuspidalHeckeT ℤ L ℓ =
            q_m (algebraMap (𝓞 K) 𝒪_𝔭 (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ)) •
              ψ_m ∧
          ψ_m ∘ₗ cuspidalDiamond ℤ L (ZMod.unitOfCoprime ℓ hcopL) =
            q_m (algebraMap (𝓞 K) 𝒪_𝔭
              (Matrix.GeneralLinearGroup.newformCharInt f (ZMod.unitOfCoprime ℓ hcopN)) *
                (ℓ : 𝒪_𝔭) ^ (k - 2)) • ψ_m :=
  Exists.elim (exists_coeffField_eigenfunctional hNM hk f) fun ω_K ⟨hncob_K, hhecke_K, hdiam_K⟩ ↦
    @exists_weightTwo_cuspidalModularSymbol_congruence_of_field
      (TauCeti.CoefficientField f) _
      (TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)) 𝔭 N M k m _ hNM hm
      (Matrix.GeneralLinearGroup.newformCoeffInt f hk)
      (Matrix.GeneralLinearGroup.newformCharInt f) ω_K hncob_K hhecke_K hdiam_K

end CuspidalCongruence

end PaperLib.GaloisRepresentation.ModularNewform.ParabolicWeightRestriction

end
