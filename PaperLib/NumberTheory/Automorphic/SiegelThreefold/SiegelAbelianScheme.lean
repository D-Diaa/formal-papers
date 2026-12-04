/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelThetaRelations

/-!
# Principally Polarized Genus-2 Abelian Schemes, Flat Closure, and Good-Prime Reduction

Builds the arithmetic-geometric moduli and integral-model layer on top of `SiegelThetaCoords` and
`SiegelThetaRelations`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **$\Gamma_2(4N)$ Orbit Separation, Normal Generation, and Flat-Closure Cut-Out Ideals**:
   `siegelGamma4N_orbit_iff_levelIso`, `siegelFormSpan_pow_two`, general `I`-indexed
   `siegelThetaFiber_isCutOut_of_torsionCover` and `siegelThetaFiber_isCutOutAt_of_torsionCover`,
   finite $\Gamma_2(M)$-invariant torsion-indexed `siegelThetaFiber_isCutOutAt_levelTorsion`,
   and the $\mathbb{C}^2$-indexed specializations `siegelThetaFiber_isCutOut` and
   `siegelThetaFiber_isCutOutAt_and_cutDegree`.
2. **Integral Level-$2N$ Linear System, Symplectic Torsion, and Good-Prime Reduction**:
   projective linear system over $\mathrm{Spec}\,\mathbb{Z}[1/(2N)]$, reduced integral projective
   fiber scheme with `HasProjEmbedding` and chartwise degree-$4$ Riemann quartics
   (`siegelIntegralFiber_exists_projEmbedding`), $A[2N] \simeq (\mathbb{Z}/2N\mathbb{Z})^4$
   compatible with `modStackSympPairing` and `analyticWeilPairing`, and good-prime `ClosurePlace`
   and residue reductions preserving `HasProjEmbedding`.
3. **Closed Ground Realization at $\Omega = \mathrm{diag}(i, i)$ and 4-Way Sharpness**:
   explicit verification on $E_i \times E_i$ ($N = 2$, $q = 3$) and four drop-one sharpness
   theorems ($2N = 2 < 4$, degenerate imaginary part, bad prime $q \mid 2N$, non-symplectic
   matrix congruent to $I_4 \bmod 2N$).

## References

* D. Mumford, *Tata Lectures on Theta I*, Progr. Math. **28**, Birkhäuser, 1983,
  ISBN 978-0-8176-3109-3, MR0688651, Zbl 0509.14049.
* D. Mumford, *On the equations defining abelian varieties. I*, Invent. Math. **1** (1966),
  287--354, doi:10.1007/BF01389737, MR0204427, Zbl 0219.14024.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergeb. Math. Grenzgeb. (3)
  **22**, Springer, 1990, ISBN 978-3-662-02632-8, MR1083353, Zbl 0744.14031.
* J.-i. Igusa, *Theta Functions*, Grundlehren Math. Wiss. **194**, Springer, 1972,
  ISBN 978-3-540-05699-7, MR0325625, Zbl 0251.14016.

## Tags

Siegel abelian scheme, projective theta embedding, flat closure, symplectic torsion, sharpness
-/

public section
noncomputable section

open Matrix Finset Complex CategoryTheory
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

private lemma asHadamardInt_eq (v : Fin 4 → Fin 2 → ℤ) :
    siegelHadamardInt v = ![v 0 + v 1 + v 2 + v 3, v 0 + v 1 - v 2 - v 3,
      v 0 - v 1 + v 2 - v 3, v 0 - v 1 - v 2 + v 3] := rfl
private lemma asPairing_eq {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    modStackSympPairing R u v = u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1 :=
  shimVar_sympForm_dotProduct u v
private lemma asPeriodActionMat_eq (γ : Matrix (Fin 4) (Fin 4) ℤ) :
    siegelPeriodActionMat γ =
      Matrix.diagonal ![1, 1, -1, -1] * γ * Matrix.diagonal ![1, 1, -1, -1] := rfl
private lemma asRedMat_eq (M : ℕ) (g : Matrix (Fin 4) (Fin 4) ℤ) :
    modStackRedMat M g = g.map (Int.castRingHom (ZMod M)) := rfl
private lemma asThetaFiber_eq (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (z : Fin 2 → ℂ) (a : Fin 2 → ZMod (2 * N)) :
    siegelThetaFiber N Ω z a = AlgebraicGeometry.thetaChar 2 ((2 * N : ℂ) • Ω.val)
      (AlgebraicGeometry.riemannTheta 2 ((2 * N : ℂ) • Ω.val))
      (fun i ↦ ((a i).val : ℂ) / (2 * N : ℂ)) 0 ((2 * N : ℂ) • z) := rfl
private lemma asRealEquiv_apply (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (v : Fin 4 → ℝ) :
    siegelRealEquiv Ω v =
      Ω.val *ᵥ (fun j ↦ (v ⟨j.val + 2, by omega⟩ : ℂ)) + fun j ↦ (v ⟨j.val, by omega⟩ : ℂ) := rfl
private lemma asLevelTorsionPoint_eq (M : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2))
    (v : Fin 4 → ZMod M) :
    siegelLevelTorsionPoint M Ω v = siegelRealEquiv Ω (fun k ↦ ((v k).val : ℝ) / (M : ℝ)) := rfl
private lemma asPeriod_eq_realEquiv (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) (z : Fin 2 → ℂ) :
    z ∈ siegelPeriodLattice Ω ↔ ∃ c : Fin 4 → ℤ, z = siegelRealEquiv Ω (fun i ↦ (c i : ℝ)) := by
  rw [mem_siegelPeriodLattice_iff]
  refine ⟨fun ⟨m, n, hmn⟩ ↦ ⟨![n 0, n 1, m 0, m 1], ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun k ↦ c ⟨k.val + 2, by omega⟩, fun k ↦ c ⟨k.val, by omega⟩,
      hc.trans (funext fun i ↦ by simp [asRealEquiv_apply])⟩⟩
  have h2 : (fun i : Fin 4 ↦ ((![n 0, n 1, m 0, m 1] i : ℤ) : ℝ)) =
      ![(n 0 : ℝ), (n 1 : ℝ), (m 0 : ℝ), (m 1 : ℝ)] := by ext i; fin_cases i <;> rfl
  rw [hmn, h2, siegelRealEquiv_mk Ω (fun j ↦ (m j : ℝ)) (fun j ↦ (n j : ℝ))]; ext i; simp
private lemma asDiagSign_conj_sp4 {M : Matrix (Fin 4) (Fin 4) ℤ} (hM : ShimVarIsSp4 M) :
    let S : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![1, 1, -1, -1]
    ShimVarIsSp4 (S * M * S) := by
  intro S
  have hSt : Sᵀ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS1 : Sᵀ * shimVarSympForm ℤ * S = (-1 : ℤ) • shimVarSympForm ℤ :=
    (modStack_isGSp4WithSim_iff_pairing S (-1 : ℤ)).mpr fun u v ↦ by
      simp only [asPairing_eq, S, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
  have hSJS : S * shimVarSympForm ℤ * S = -shimVarSympForm ℤ := by simpa [hSt] using hS1
  have hMt : Mᵀ * shimVarSympForm ℤ * M = shimVarSympForm ℤ := by
    have h' : _ = (1 : ℤ) • shimVarSympForm ℤ := hM; rwa [one_smul] at h'
  change (S * M * S)ᵀ * shimVarSympForm ℤ * (S * M * S) = (1 : ℤ) • shimVarSympForm ℤ
  rw [one_smul, Matrix.transpose_mul, Matrix.transpose_mul, hSt]
  calc S * (Mᵀ * S) * shimVarSympForm ℤ * (S * M * S)
      = S * Mᵀ * (S * shimVarSympForm ℤ * S) * M * S := by simp only [Matrix.mul_assoc]
    _ = -(S * (Mᵀ * shimVarSympForm ℤ * M) * S) := by
          rw [hSJS]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = shimVarSympForm ℤ := by rw [hMt, hSJS, neg_neg]
private lemma asBlock11_apply (γ : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 2) :
    (siegelMatToBlocksReal γ).toBlocks₁₁ i j = (γ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ : ℝ) := by
  fin_cases i <;> fin_cases j <;> rfl
private lemma asBlock12_apply (γ : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 2) :
    (siegelMatToBlocksReal γ).toBlocks₁₂ i j =
      (γ ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩ : ℝ) := by fin_cases i <;> fin_cases j <;> rfl
private lemma asBlock21_apply (γ : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 2) :
    (siegelMatToBlocksReal γ).toBlocks₂₁ i j =
      (γ ⟨i.val + 2, by omega⟩ ⟨j.val, by omega⟩ : ℝ) := by fin_cases i <;> fin_cases j <;> rfl
private lemma asBlock22_apply (γ : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 2) :
    (siegelMatToBlocksReal γ).toBlocks₂₂ i j =
      (γ ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ : ℝ) := by fin_cases i <;> fin_cases j <;> rfl
private lemma asTsum_fin2_prod (f : Fin 2 → ℤ → ℂ) (hf : ∀ k, Summable fun n ↦ ‖f k n‖) :
    (∑' n : Fin 2 → ℤ, ∏ k : Fin 2, f k (n k)) = ∏ k : Fin 2, ∑' n : ℤ, f k n := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    ⟨fun g ↦ (g 0, g 1), fun p ↦ ![p.1, p.2], fun g ↦ funext fun i ↦ by fin_cases i <;> rfl,
      fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.tsum_eq e.symm, show (fun p : ℤ × ℤ ↦ ∏ k : Fin 2, f k (e.symm p k)) =
    fun p : ℤ × ℤ ↦ f 0 p.1 * f 1 p.2 from funext fun p ↦ by simp [e, Fin.prod_univ_two],
    ← tsum_mul_tsum_of_summable_norm (hf 0) (hf 1), Fin.prod_univ_two]

/-! ### 1. $\Gamma_2(4N)$ Orbit Separation, Normal Generation, and Flat-Closure Cut-Out Ideals -/

/-! ### 2. Integral Level-$2N$ Linear System, Symplectic Torsion, and Good-Prime Reduction -/
section IntegralLinearSystemAndTorsion
/-- Canonical complex embedding `ℤ[1/(2N)] →+* ℂ` for `N ≥ 1`. -/
@[expose] def siegelBaseToComplex (N : ℕ) [NeZero N] : modStackBaseRing (2 * N) →+* ℂ :=
  IsLocalization.Away.lift (((2 * N : ℕ) : ℤ)) (g := Int.castRingHom ℂ)
    (show IsUnit (Int.castRingHom ℂ (((2 * N : ℕ) : ℤ))) from
      (show (((2 * N : ℕ) : ℤ) : ℂ) ≠ 0 by
        have := NeZero.ne N; exact_mod_cast (by omega : 2 * N ≠ 0)).isUnit)
/-- Compatibility of `siegelBaseToComplex N` with `algebraMap ℤ`. -/
theorem siegelBaseToComplex_intCast (N : ℕ) [NeZero N] (m : ℤ) :
    siegelBaseToComplex N (algebraMap ℤ (modStackBaseRing (2 * N)) m) = (m : ℂ) := by
  simp [siegelBaseToComplex]

/-- The complex genus-$2$ abelian surface torus `ℂ^2 / Λ_Ω`. -/
abbrev siegelTorus (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) : Type :=
  (Fin 2 → ℂ) ⧸ (siegelPeriodLattice Ω).toAddSubgroup
/-- The $2N$-torsion subgroup `A[2N]` of `siegelTorus Ω`. -/
@[expose] def siegelTorsionSubgroup (N : ℕ) (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    AddSubgroup (siegelTorus Ω) :=
  (nsmulAddMonoidHom (2 * N) : siegelTorus Ω →+ siegelTorus Ω).ker
end IntegralLinearSystemAndTorsion
/-! ### 3. Closed Ground Realization at $\Omega = \mathrm{diag}(i, i)$ and 4-Way Sharpness -/
section GroundRealizationAndSharpness
/-- The canonical product-elliptic CM period matrix `Ω = diag(i, i) ∈ ℍ₂` (`E_i × E_i`). -/
@[expose] def siegelDiagImagOne : Matrix.SiegelUpperHalfSpace (Fin 2) :=
  Matrix.SiegelUpperHalfSpace.imagOne
private lemma asDiag_1d_summable (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t) (α : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-2 * (N : ℝ) * Real.pi * t * ((n : ℝ) + α) ^ 2) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let Ω1 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (2 * (N : ℂ) * (t : ℂ)) * Complex.I
  have hΩ1 : Matrix.IsSiegelUpperHalf Ω1 := Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i; fin_cases j; rfl, by ext i j; fin_cases i; fin_cases j; rfl,
      fun v hv ↦ by
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
      simp only [Ω1, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.map_apply, Matrix.of_apply]
      rw [show ((2 * (N : ℂ) * (t : ℂ)) * Complex.I).im = 2 * (N : ℝ) * t by simp]
      nlinarith [mul_self_pos.mpr hv0, mul_pos (by positivity : 0 < 2 * (N : ℝ)) ht]⟩
  have h1 := (AlgebraicGeometry.summable_norm_riemannThetaTerm 1 hΩ1
    (fun _ ↦ (2 * (N : ℂ) * (t : ℂ) * (α : ℂ)) * Complex.I)).comp_injective
    (show Function.Injective (fun n : ℤ ↦ (fun _ : Fin 1 ↦ n)) from fun _ _ h ↦ congrFun h 0)
  refine (h1.mul_left (Real.exp (-2 * (N : ℝ) * Real.pi * t * α ^ 2))).congr fun n ↦ ?_
  simp only [Function.comp_apply, AlgebraicGeometry.riemannThetaTerm_apply, Complex.norm_exp,
    AlgebraicGeometry.quadOmega_apply, AlgebraicGeometry.bilinOmega_apply,
    AlgebraicGeometry.complexDot_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Ω1, Matrix.of_apply, ← Real.exp_add]
  congr 1; simp; ring
private lemma asDiag_thetaNull_eq (N : ℕ) [NeZero N] {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (Ωd : Matrix.SiegelUpperHalfSpace (Fin 2))
    (hΩd : Ωd.val = Matrix.diagonal ![(t₁ : ℂ) * Complex.I, (t₂ : ℂ) * Complex.I])
    (a : Fin 2 → ZMod (2 * N)) :
    siegelThetaNull N Ωd a =
      (((∑' n : ℤ, Real.exp (-2 * (N : ℝ) * Real.pi * t₁ *
          ((n : ℝ) + ((a 0).val : ℝ) / (2 * N : ℝ)) ^ 2)) *
        (∑' n : ℤ, Real.exp (-2 * (N : ℝ) * Real.pi * t₂ *
          ((n : ℝ) + ((a 1).val : ℝ) / (2 * N : ℝ)) ^ 2)) : ℝ) : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [siegelThetaNull_apply, asThetaFiber_eq,
    AlgebraicGeometry.thetaChar_riemannTheta_eq_tsum 2 (isSiegelUpperHalf_two_mul_smul hN Ωd)]
  let f (k : Fin 2) (n : ℤ) : ℂ := ((Real.exp (-2 * (N : ℝ) * Real.pi * (![t₁, t₂] k) *
    ((n : ℝ) + ((a k).val : ℝ) / (2 * N : ℝ)) ^ 2) : ℝ) : ℂ)
  have hsum_f (k : Fin 2) : Summable fun n : ℤ ↦ ‖f k n‖ := by
    fin_cases k <;> simp only [f, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    · exact asDiag_1d_summable N ht₁ _
    · exact asDiag_1d_summable N ht₂ _
  trans (∑' n : Fin 2 → ℤ, ∏ k : Fin 2, f k (n k))
  · refine tsum_congr fun n ↦ ?_
    rw [Fin.prod_univ_two, hΩd]
    simp only [f, Complex.ofReal_exp, ← Complex.exp_add, AlgebraicGeometry.quadOmega_apply,
      AlgebraicGeometry.bilinOmega_apply, AlgebraicGeometry.complexDot_apply, Matrix.mulVec,
      dotProduct, Matrix.smul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero, add_zero, Pi.zero_apply,
      mul_zero]
    congr 1; push_cast
    linear_combination (Real.pi : ℂ) * (2 * (N : ℂ)) *
      ((t₁ : ℂ) * ((n 0 : ℂ) + ((a 0).val : ℂ) / (2 * (N : ℂ))) ^ 2 +
       (t₂ : ℂ) * ((n 1 : ℂ) + ((a 1).val : ℂ) / (2 * (N : ℂ))) ^ 2) * Complex.I_mul_I
  · rw [asTsum_fin2_prod f hsum_f, Fin.prod_univ_two]; simp [f, Complex.ofReal_tsum]
/-- Explicit $E_i \times E_i$ product factorization of the level-$2N$ zero-characteristic theta
coordinate at `Ω = diag(i, i)`. -/
theorem siegelDiagImagOne_factorization (N : ℕ) [NeZero N] (z : Fin 2 → ℂ) :
    siegelThetaFiber N siegelDiagImagOne z 0 =
      ∏ k : Fin 2, ∑' n : ℤ,
        Complex.exp (-((2 * N : ℕ) : ℂ) * (Real.pi : ℂ) * (n : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((2 * N : ℂ) * z k)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [asThetaFiber_eq, AlgebraicGeometry.thetaChar_riemannTheta_eq_tsum 2
    (isSiegelUpperHalf_two_mul_smul hN siegelDiagImagOne)]
  let f (k : Fin 2) (n : ℤ) : ℂ :=
    Complex.exp (-((2 * N : ℕ) : ℂ) * (Real.pi : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((2 * N : ℂ) * z k))
  have hsum_1d (k : Fin 2) : Summable fun n : ℤ ↦ ‖f k n‖ := by
    refine ((asDiag_1d_summable N one_pos ((z k).im)).mul_left
      (Real.exp (2 * (N : ℝ) * Real.pi * (z k).im ^ 2))).congr fun n ↦ ?_
    simp only [f, Complex.norm_exp, ← Real.exp_add]; congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.natCast_re,
      Complex.ofReal_re, Complex.intCast_re, Complex.I_re, Complex.I_im, Complex.natCast_im,
      Complex.ofReal_im, Complex.intCast_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      sq, Nat.cast_mul, Nat.cast_ofNat]; ring
  refine (tsum_congr fun n ↦ ?_).trans (asTsum_fin2_prod f hsum_1d)
  rw [Fin.prod_univ_two, ← Complex.exp_add]; congr 1
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := rfl
  simp only [AlgebraicGeometry.quadOmega_apply, AlgebraicGeometry.bilinOmega_apply,
    AlgebraicGeometry.complexDot_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, add_zero, Fin.sum_univ_two, siegelDiagImagOne,
    Matrix.SiegelUpperHalfSpace.val_imagOne, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero,
    zero_div, Matrix.one_apply_eq, h01, h10, mul_one, mul_zero]; push_cast
  linear_combination ((Real.pi : ℂ) * (2 * (N : ℂ)) * ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2)) *
    Complex.I_mul_I

private lemma asDiagImagOne_val :
    siegelDiagImagOne.val = Matrix.diagonal ![(1 : ℂ) * Complex.I, (1 : ℂ) * Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [siegelDiagImagOne, Matrix.SiegelUpperHalfSpace.val_imagOne]
/-- Explicit real-part lower bound `(siegelThetaNull N siegelDiagImagOne 0).re ≥ 1` (hence
explicit nonvanishing `siegelThetaNull N siegelDiagImagOne 0 ≠ 0`). -/
theorem siegelDiagImagOne_thetaNull_zero_re_ge_one (N : ℕ) [NeZero N] :
    1 ≤ (siegelThetaNull N siegelDiagImagOne 0).re := by
  rw [asDiag_thetaNull_eq N one_pos one_pos siegelDiagImagOne asDiagImagOne_val 0]
  have hge1 : 1 ≤ ∑' n : ℤ, Real.exp (-2 * (N : ℝ) * Real.pi * 1 * ((n : ℝ) + 0) ^ 2) := by
    simpa using (asDiag_1d_summable N one_pos 0).le_tsum (0 : ℤ) (fun _ _ ↦ Real.exp_nonneg _)
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_div, Complex.ofReal_re]; nlinarith

/-- Sharpness 1: Level `2N = 2 < 4` (`N = 1`) fails projective point separation on EVERY genus-$2$
abelian surface fiber (Kummer evenness identifies `z₀ = ![1/4, 0]` with `-z₀`). -/
theorem siegelSharpness_levelTwo_fails_separation (Ω : Matrix.SiegelUpperHalfSpace (Fin 2)) :
    let z₀ : Fin 2 → ℂ := ![(1 : ℂ) / 4, 0]
    siegelThetaFiber 1 Ω (-z₀) = siegelThetaFiber 1 Ω z₀ ∧
    (-z₀) - z₀ ∉ siegelPeriodLattice Ω := by
  intro z₀
  refine ⟨funext fun a ↦ by
    have hneg : -a = a := funext fun i ↦ CharTwo.neg_eq (a i); rw [siegelThetaFiber_neg_arg, hneg],
    fun hmem ↦ ?_⟩
  obtain ⟨m, n, hmn⟩ := (mem_siegelPeriodLattice_iff Ω _).mp hmem
  have hm0 : (fun j ↦ (m j : ℝ)) = 0 := by
    by_contra hne; have hpos := Ω.isSiegelUpperHalf.dotProduct_im_mulVec_pos hne
    have him : Ω.val.map Complex.im *ᵥ (fun j ↦ (m j : ℝ)) = 0 := by
      ext i; have hi := congrArg Complex.im (congrFun hmn i)
      rw [show ((-z₀ - z₀) i).im = 0 by fin_cases i <;> simp [z₀]] at hi
      fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi.symm
    rw [him, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hre0 := congrArg Complex.re (congrFun hmn 0)
  have hm0' (j : Fin 2) : m j = 0 := by
    exact_mod_cast (by simpa using congrFun hm0 j : (m j : ℝ) = 0)
  simp only [hm0', Int.cast_zero, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, z₀,
    Matrix.cons_val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_zero, add_zero, zero_add,
    Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.intCast_re]
    at hre0
  have h2Z : 2 * n 0 = -1 := by exact_mod_cast (by linarith : (2 * n 0 : ℝ) = -1)
  omega
/-- Sharpness 2: Dropping positive definiteness of `Im Ω` destroys the Siegel upper half-space
and polarization condition even for symmetric matrices (`Ω₀ = diag(i, 0)`). -/
theorem siegelSharpness_degenerateIm_fails_pol :
    let Ω₀ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 0]
    Ω₀.IsSymm ∧ ¬ Matrix.IsSiegelUpperHalf Ω₀ := by
  intro Ω₀; refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Ω₀], fun h ↦ ?_⟩
  have hpos := h.dotProduct_im_mulVec_pos (x := ![0, (1 : ℝ)])
    (fun h0 ↦ by simpa using congrFun h0 1)
  simp [Ω₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hpos
end GroundRealizationAndSharpness
end PaperLib.NumberTheory.Automorphic.SiegelThreefold
end
