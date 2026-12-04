module

public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.TwistedTensorRep
public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.AsaiCharPoly
public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.QuadraticEulerIdentity
public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.ConjugateSelfDual
public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.SatakeParitySplit
public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.RankinSelbergPoles
public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.SymmetricExteriorSplit
public import PaperLib.NumberTheory.Automorphic.AsaiTensorFactorization.GoldbergEllipticBlock
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.Summary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asai Tensor Factorizations, Relative Weyl Invariance, and Unitary Pole Dichotomy

Headline synthesis uniting Part I's unramified unitary Satake transform and $L$-group base change
(`UnramifiedUnitarySatake.SatakeBaseChange`, `UnramifiedUnitarySatake.RelativeWeylInvariant`) with
Part II's twisted tensor representations, quadratic Euler identities, conjugate-self-dual
transfers, symmetric–exterior splittings, and local pole dichotomy of Goldberg (1994, *J. Reine
Angew. Math.* **448**, pp. 65–95, §§2–5) and Cartier (1979, *PSPM* **33.1**, pp. 111–155, §§3–4):

1. Unitary Satake cosection to Asai & Rankin–Selberg polynomials (`IsConjugateSelfDualPair`,
   $P_{\mathrm{Asai}^+}(X) P_{\mathrm{Asai}^-}(X) = P_{\mathrm{RS}}(X^2)$, exact degree `n ^ 2`).
2. Hyperoctahedral Weyl group $W_0(r) = (\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$ invariance of
   $P_{\mathrm{Asai}^{\pm}}$, $P_{\mathrm{RS}}$, and local Euler factors for $U(2r)$ and $U(2r+1)$.
3. Complex local Euler factorization, half-period shift $s \mapsto s + \pi i / \log q$, and
   temperedness equivalence (`∀ k, ‖(α k : ℂ)‖ = 1`) for right half-plane holomorphicity.
4. Goldberg's odd-rank pole forcing, generic parity split, simple-pole dichotomy, Steinberg sign
   switch, untwisted $\mathrm{Sym}^2 \oplus (\Lambda^2 \otimes \omega_{E/F})$ split, and sharpness.
-/

@[expose] public section

open Matrix Polynomial UnramifiedUnitarySatake

namespace AsaiTensorFactorization

/-! ### 1. Bridge from Unitary Satake Cosection & Base Change to Asai Polynomials -/

section SatakeToAsaiBridge

/-- Agreement of the alternating antidiagonal pinning matrices across Part I and Part II. -/
theorem pinnedPhi_eq_pinnedPhiMat (n : ℕ) (C : Type*) [CommRing C] :
    LanglandsDualTransfer.pinnedPhi n C = ConjugateSelfDual.pinnedPhiMat n C := by
  ext i j
  rw [LanglandsDualTransfer.pinnedPhi_apply, ConjugateSelfDual.pinnedPhiMat_apply]
/-- Agreement of the invertible pinning elements `pinnedPhiGL` in $\mathrm{GL}_n(C)$. -/
theorem pinnedPhiGL_eq (n : ℕ) (C : Type*) [CommRing C] :
    LanglandsDualTransfer.pinnedPhiGL n C = ConjugateSelfDual.pinnedPhiGL n C :=
  Units.ext ((LanglandsDualTransfer.val_pinnedPhiGL n C).trans (pinnedPhi_eq_pinnedPhiMat n C))
/-- Agreement of the inverse-transpose contragredient across Part I and Part II. -/
theorem inv_transposeGL_eq_contragredientGL {n : ℕ} {C : Type*} [CommRing C]
    (g : GeneralLinearGroup (Fin n) C) :
    (LanglandsDualTransfer.transposeGL g)⁻¹ = ConjugateSelfDual.contragredientGL g :=
  Units.ext <| by
    rw [LanglandsDualTransfer.transposeGL_inv, LanglandsDualTransfer.val_transposeGL,
      ConjugateSelfDual.val_contragredientGL]
/-- Exact agreement of `outerTheta n` from Part I with `ConjugateSelfDual.thetaGL` from Part II. -/
theorem outerTheta_eq_thetaGL {n : ℕ} {C : Type*} [CommRing C] (g : GeneralLinearGroup (Fin n) C) :
    LanglandsDualTransfer.outerTheta n g = ConjugateSelfDual.thetaGL g := by
  rw [LanglandsDualTransfer.outerTheta_apply, pinnedPhiGL_eq, inv_transposeGL_eq_contragredientGL]
  rfl
/-- Exact agreement of `baseChangeGL g` from Part I with $g \cdot \theta_n(g)$ in Part II. -/
theorem baseChangeGL_eq_mul_thetaGL {n : ℕ} {C : Type*} [CommRing C]
    (g : GeneralLinearGroup (Fin n) C) :
    LanglandsDualTransfer.baseChangeGL g = g * ConjugateSelfDual.thetaGL g := by
  rw [LanglandsDualTransfer.baseChangeGL_def, outerTheta_eq_thetaGL]
/-- Agreement of `satakeCosection n α` from Part I with `SatakeParitySplit.satakeDiag n α`. -/
theorem satakeCosection_eq_satakeDiag (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    SatakeBaseChange.satakeCosection n α = SatakeParitySplit.satakeDiag n α :=
  Units.ext (SatakeBaseChange.val_satakeCosection n α)
/-- Definitional agreement of `satakeBaseChangeDiag n α` with `SatakeParitySplit.satakeFrobVec`. -/
theorem satakeBaseChangeDiag_eq_satakeFrobVec (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    SatakeBaseChange.satakeBaseChangeDiag n α = SatakeParitySplit.satakeFrobVec n α := rfl
/-- Identification `baseChangeGL (satakeCosection n α) = diagGL (satakeBaseChangeDiag n α)`. -/
theorem baseChangeGL_satakeCosection_eq_csdDiagGL (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    LanglandsDualTransfer.baseChangeGL (SatakeBaseChange.satakeCosection n α) =
      ConjugateSelfDual.diagGL (SatakeBaseChange.satakeBaseChangeDiag n α) := by
  rw [baseChangeGL_eq_mul_thetaGL, satakeCosection_eq_satakeDiag,
    SatakeParitySplit.satakeDiag_mul_thetaGL, satakeBaseChangeDiag_eq_satakeFrobVec]
/-- Equality of `TwistedTensorRep.asaiPlusMat ⟨g₁, g₂, 1⟩` and `twistedAsaiOp g₁.val g₂.val`. -/
theorem asaiPlusMat_eq_twistedAsaiOp {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : GeneralLinearGroup (Fin n) C) :
    TwistedTensorRep.asaiPlusMat (⟨g₁, g₂, 1⟩ : TwistedTensorRep.ResGLLGroup n C) =
      QuadraticEulerIdentity.twistedAsaiOp g₁.val g₂.val := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [TwistedTensorRep.asaiPlusMat_gal_one_apply, QuadraticEulerIdentity.twistedAsaiOp_apply]
/-- Equality of `TwistedTensorRep.asaiMinusMat ⟨g₁, g₂, 1⟩` and `-twistedAsaiOp g₁.val g₂.val`. -/
theorem asaiMinusMat_eq_neg_twistedAsaiOp {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : GeneralLinearGroup (Fin n) C) :
    TwistedTensorRep.asaiMinusMat (⟨g₁, g₂, 1⟩ : TwistedTensorRep.ResGLLGroup n C) =
      -QuadraticEulerIdentity.twistedAsaiOp g₁.val g₂.val := by
  rw [TwistedTensorRep.asaiMinusMat_gal_one, asaiPlusMat_eq_twistedAsaiOp]
/-- Equality of `(ConjugateSelfDual.asaiPlus g₁ g₂).val` and `asaiPlusMat ⟨g₁, g₂, 1⟩`. -/
theorem asaiPlus_val_eq_asaiPlusMat {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : GeneralLinearGroup (Fin n) C) :
    (ConjugateSelfDual.asaiPlus g₁ g₂).val =
      TwistedTensorRep.asaiPlusMat (⟨g₁, g₂, 1⟩ : TwistedTensorRep.ResGLLGroup n C) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [ConjugateSelfDual.val_asaiPlus, TwistedTensorRep.asaiPlusMat_gal_one_apply,
    Matrix.mul_apply, Finset.sum_eq_single (l, k)]
  · simp [ConjugateSelfDual.swapMat_apply]
  · intro r _ hr
    simp [ConjugateSelfDual.swapMat_apply,
      show r.swap ≠ (k, l) from fun h ↦ hr ((Prod.swap_swap r).symm.trans (congrArg Prod.swap h))]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
/-- Equality of `(ConjugateSelfDual.asaiMinus g₁ g₂).val` and `asaiMinusMat ⟨g₁, g₂, 1⟩`. -/
theorem asaiMinus_val_eq_asaiMinusMat {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : GeneralLinearGroup (Fin n) C) :
    (ConjugateSelfDual.asaiMinus g₁ g₂).val =
      TwistedTensorRep.asaiMinusMat (⟨g₁, g₂, 1⟩ : TwistedTensorRep.ResGLLGroup n C) := by
  rw [ConjugateSelfDual.val_asaiMinus, TwistedTensorRep.asaiMinusMat_gal_one,
    asaiPlus_val_eq_asaiPlusMat]
/-- Bridge: `eulerDetPoly (asaiPlusEnd A B) = revCharPoly (twistedAsaiOp A B)`. -/
theorem eulerDetPoly_asaiPlusEnd_eq_revCharPoly {n : ℕ} {C : Type*} [CommRing C]
    (A B : Matrix (Fin n) (Fin n) C) :
    SymmetricExteriorSplit.eulerDetPoly (SymmetricExteriorSplit.asaiPlusEnd A B) =
      QuadraticEulerIdentity.revCharPoly (QuadraticEulerIdentity.twistedAsaiOp A B) := by
  let b : Module.Basis (Fin n × Fin n) C (Matrix (Fin n) (Fin n) C) :=
    (Pi.basisFun C (Fin n × Fin n)).map (TwistedTensorRep.matToVecEquiv n C).symm
  rw [SymmetricExteriorSplit.eulerDetPoly_eq_det_toMatrix b,
    QuadraticEulerIdentity.revCharPoly_eq_det_revCharMatrix]
  have hmat : LinearMap.toMatrix b b (SymmetricExteriorSplit.asaiPlusEnd A B) =
      QuadraticEulerIdentity.twistedAsaiOp A B := by
    ext ⟨i, j⟩ ⟨k, l⟩
    have hb_apply : b (k, l) = single k l (1 : C) := by
      change (TwistedTensorRep.matToVecEquiv n C).symm (Pi.basisFun C (Fin n × Fin n) (k, l)) = _
      rw [Pi.basisFun_apply, TwistedTensorRep.matToVecEquiv_symm_single]
    have hb_repr : ∀ M : Matrix (Fin n) (Fin n) C, b.repr M (i, j) = M i j := fun _ ↦ rfl
    rw [LinearMap.toMatrix_apply, hb_apply, hb_repr, SymmetricExteriorSplit.asaiPlusEnd_apply,
      transpose_single, QuadraticEulerIdentity.twistedAsaiOp_apply]
    simp only [Matrix.mul_apply, single_apply, transpose_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp
      · exact fun _ _ hrl ↦ by simp [Ne.symm hrl]
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
    · intro s _ hsk
      rw [Finset.sum_eq_zero (fun _ _ ↦ by simp [Ne.symm hsk]), zero_mul]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
  rw [hmat]
  rfl
/-- Operator-to-matrix bridge for `asaiMinusEnd`. -/
theorem eulerDetPoly_asaiMinusEnd_eq_revCharPoly {n : ℕ} {C : Type*} [CommRing C]
    (A B : Matrix (Fin n) (Fin n) C) :
    SymmetricExteriorSplit.eulerDetPoly (SymmetricExteriorSplit.asaiMinusEnd A B) =
      QuadraticEulerIdentity.revCharPoly (-QuadraticEulerIdentity.twistedAsaiOp A B) := by
  rw [SymmetricExteriorSplit.asaiMinusEnd_eq_neg, SymmetricExteriorSplit.eulerDetPoly_neg,
    eulerDetPoly_asaiPlusEnd_eq_revCharPoly, QuadraticEulerIdentity.revCharPoly_neg_eq_comp_neg_X]
/-- Unramified unitary Frobenius element $(c_n(\alpha), \theta_n(c_n(\alpha)), 1)$. -/
def unitaryFrobLGroup (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) : TwistedTensorRep.ResGLLGroup n C :=
  ⟨SatakeBaseChange.satakeCosection n α,
    LanglandsDualTransfer.outerTheta n (SatakeBaseChange.satakeCosection n α), 1⟩
@[simp] theorem unitaryFrobLGroup_leftGL (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    (unitaryFrobLGroup n α).leftGL = SatakeBaseChange.satakeCosection n α := rfl
@[simp] theorem unitaryFrobLGroup_rightGL (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    (unitaryFrobLGroup n α).rightGL =
      LanglandsDualTransfer.outerTheta n (SatakeBaseChange.satakeCosection n α) := rfl
@[simp] theorem unitaryFrobLGroup_gal (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    (unitaryFrobLGroup n α).gal = 1 := rfl
/-- Even Asai reverse characteristic polynomial $P_{\mathrm{Asai}^+}(X; \alpha) \in C[X]$. -/
noncomputable def unitaryAsaiPlusPoly (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) : Polynomial C :=
  AsaiCharPoly.reverseCharpoly (TwistedTensorRep.asaiPlusMat (unitaryFrobLGroup n α))
/-- Odd Asai reverse characteristic polynomial $P_{\mathrm{Asai}^-}(X; \alpha) \in C[X]$. -/
noncomputable def unitaryAsaiMinusPoly (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) : Polynomial C :=
  AsaiCharPoly.reverseCharpoly (TwistedTensorRep.asaiMinusMat (unitaryFrobLGroup n α))
/-- Base-change Rankin–Selberg polynomial $P_{\mathrm{RS}}(X; \mathrm{BC}_n(\alpha))$. -/
noncomputable def unitaryRankinSelbergPoly (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) : Polynomial C :=
  let bc := LanglandsDualTransfer.baseChangeGL (SatakeBaseChange.satakeCosection n α)
  ConjugateSelfDual.revCharPoly
    (kroneckerMap (· * ·) bc.val (ConjugateSelfDual.contragredientGL bc).val)
theorem unitaryAsaiPlusPoly_def (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    unitaryAsaiPlusPoly n α =
      AsaiCharPoly.reverseCharpoly (TwistedTensorRep.asaiPlusMat (unitaryFrobLGroup n α)) := rfl
theorem unitaryAsaiMinusPoly_def (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    unitaryAsaiMinusPoly n α =
      AsaiCharPoly.reverseCharpoly (TwistedTensorRep.asaiMinusMat (unitaryFrobLGroup n α)) := rfl
theorem unitaryRankinSelbergPoly_def (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    unitaryRankinSelbergPoly n α =
      let bc := LanglandsDualTransfer.baseChangeGL (SatakeBaseChange.satakeCosection n α)
      ConjugateSelfDual.revCharPoly
        (kroneckerMap (· * ·) bc.val (ConjugateSelfDual.contragredientGL bc).val) := rfl
/-- Bridge identifying `unitaryAsaiPlusPoly n α` with `ConjugateSelfDual.revCharPoly` on
`SatakeParitySplit.satakeDiag n α`. -/
theorem unitaryAsaiPlusPoly_eq_satakeDiag (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    unitaryAsaiPlusPoly n α = ConjugateSelfDual.revCharPoly
      (ConjugateSelfDual.asaiPlus (SatakeParitySplit.satakeDiag n α)
        (ConjugateSelfDual.thetaGL (SatakeParitySplit.satakeDiag n α))).val := by
  change AsaiCharPoly.reverseCharpoly (TwistedTensorRep.asaiPlusMat
    ⟨SatakeBaseChange.satakeCosection n α,
      LanglandsDualTransfer.outerTheta n (SatakeBaseChange.satakeCosection n α), 1⟩) = _
  rw [← asaiPlus_val_eq_asaiPlusMat, outerTheta_eq_thetaGL, satakeCosection_eq_satakeDiag]
  rfl
/-- Bridge identifying `unitaryAsaiMinusPoly n α` with `ConjugateSelfDual.revCharPoly` on
`SatakeParitySplit.satakeDiag n α`. -/
theorem unitaryAsaiMinusPoly_eq_satakeDiag (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    unitaryAsaiMinusPoly n α = ConjugateSelfDual.revCharPoly
      (ConjugateSelfDual.asaiMinus (SatakeParitySplit.satakeDiag n α)
        (ConjugateSelfDual.thetaGL (SatakeParitySplit.satakeDiag n α))).val := by
  change AsaiCharPoly.reverseCharpoly (TwistedTensorRep.asaiMinusMat
    ⟨SatakeBaseChange.satakeCosection n α,
      LanglandsDualTransfer.outerTheta n (SatakeBaseChange.satakeCosection n α), 1⟩) = _
  rw [← asaiMinus_val_eq_asaiMinusMat, outerTheta_eq_thetaGL, satakeCosection_eq_satakeDiag]
  rfl
/-- Sign-twist involution $P_{\mathrm{Asai}^-}(X; \alpha) = P_{\mathrm{Asai}^+}(-X; \alpha)$. -/
theorem unitaryAsaiMinusPoly_eq_comp_neg (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    unitaryAsaiMinusPoly n α = (unitaryAsaiPlusPoly n α).comp (-X) := by
  rw [unitaryAsaiPlusPoly_eq_satakeDiag, unitaryAsaiMinusPoly_eq_satakeDiag,
    ConjugateSelfDual.revCharPoly_asaiMinus_eq_comp_neg]
/-- Closed-form diagonal-and-off-diagonal eigenvalue products for $P_{\mathrm{Asai}^{\pm}}$. -/
theorem unitaryAsaiPoly_eq_diag_offDiag_prod (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    let μ := SatakeBaseChange.satakeBaseChangeDiag n α
    unitaryAsaiPlusPoly n α =
        (∏ i : Fin n, (1 - Polynomial.C (μ i : C) * X)) *
          ∏ p ∈ AsaiCharPoly.offDiagPairs n,
            (1 - Polynomial.C ((μ p.1 : C) * (μ p.2 : C)) * X ^ 2) ∧
      unitaryAsaiMinusPoly n α =
        (∏ i : Fin n, (1 + Polynomial.C (μ i : C) * X)) *
          ∏ p ∈ AsaiCharPoly.offDiagPairs n,
            (1 - Polynomial.C ((μ p.1 : C) * (μ p.2 : C)) * X ^ 2) := by
  dsimp only
  let β := SatakeBaseChange.satakeCosectionDiag n α
  let γ : Fin n → Cˣ := fun i ↦ (β (Fin.rev i))⁻¹
  have hleft : SatakeBaseChange.satakeCosection n α = AsaiCharPoly.diagGL β :=
    Units.ext (SatakeBaseChange.val_satakeCosection n α)
  have hright : LanglandsDualTransfer.outerTheta n (SatakeBaseChange.satakeCosection n α) =
      AsaiCharPoly.diagGL γ := by
    have hc : SatakeBaseChange.satakeCosection n α = ConjugateSelfDual.diagGL β :=
      Units.ext (SatakeBaseChange.val_satakeCosection n α)
    rw [outerTheta_eq_thetaGL, hc, ConjugateSelfDual.thetaGL_diagGL]
    exact Units.ext rfl
  have hfrob : unitaryFrobLGroup n α = ⟨AsaiCharPoly.diagGL β, AsaiCharPoly.diagGL γ, 1⟩ :=
    TwistedTensorRep.ResGLLGroup.ext hleft hright rfl
  have hμ : ∀ i : Fin n, (β i : C) * (γ i : C) =
      (SatakeBaseChange.satakeBaseChangeDiag n α i : C) := fun _ ↦ rfl
  have hp : unitaryAsaiPlusPoly n α =
      (∏ i : Fin n, (1 - Polynomial.C (SatakeBaseChange.satakeBaseChangeDiag n α i : C) * X)) *
        ∏ p ∈ AsaiCharPoly.offDiagPairs n,
          (1 - Polynomial.C ((SatakeBaseChange.satakeBaseChangeDiag n α p.1 : C) *
            (SatakeBaseChange.satakeBaseChangeDiag n α p.2 : C)) * X ^ 2) := by
    rw [unitaryAsaiPlusPoly_def, hfrob, AsaiCharPoly.reverseCharpoly_def,
      AsaiCharPoly.det_one_sub_X_smul_asaiPlusMat_diag]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
      (Finset.prod_congr rfl fun p _ ↦ ?_)
    · rw [hμ i]
    · have hp_eq : (β p.1 : C) * (β p.2 : C) * (γ p.1 : C) * (γ p.2 : C) =
          ((β p.1 : C) * (γ p.1 : C)) * ((β p.2 : C) * (γ p.2 : C)) := by ring
      rw [hp_eq, hμ p.1, hμ p.2]
  refine ⟨hp, ?_⟩
  rw [unitaryAsaiMinusPoly_eq_comp_neg, hp, mul_comp, prod_comp, prod_comp]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ by simp [sub_neg_eq_add])
    (Finset.prod_congr rfl fun _ _ ↦ by simp)
/-- Closed-form $n^2$-factor product formula for `unitaryRankinSelbergPoly n α`. -/
theorem unitaryRankinSelbergPoly_eq_prod (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) :
    let μ := SatakeBaseChange.satakeBaseChangeDiag n α
    unitaryRankinSelbergPoly n α =
      ∏ p : Fin n × Fin n, (1 - Polynomial.C ((μ p.1 * (μ p.2)⁻¹ : Cˣ) : C) * X) := by
  dsimp only
  rw [unitaryRankinSelbergPoly_def]
  dsimp only
  rw [baseChangeGL_satakeCosection_eq_csdDiagGL, ConjugateSelfDual.contragredientGL_diagGL,
    ConjugateSelfDual.val_diagGL, ConjugateSelfDual.val_diagGL, diagonal_kronecker_diagonal,
    ConjugateSelfDual.revCharPoly_diagonal]
  rfl
/-- Conjugate-self-duality and self-reciprocity of unramified unitary base change. -/
theorem isConjugateSelfDualPair_satakeCosection (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    ConjugateSelfDual.IsConjugateSelfDualPair (SatakeBaseChange.satakeCosection n α)
        (LanglandsDualTransfer.outerTheta n (SatakeBaseChange.satakeCosection n α)) ∧
      ConjugateSelfDual.IsSelfReciprocal (SatakeBaseChange.satakeBaseChangeDiag n α) ∧
      ConjugateSelfDual.IsConjugateSelfDualPair
        (LanglandsDualTransfer.baseChangeGL (SatakeBaseChange.satakeCosection n α)) 1 := by
  let revPerm : Equiv.Perm (Fin n) :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  have hself : ConjugateSelfDual.IsSelfReciprocal (SatakeBaseChange.satakeBaseChangeDiag n α) := by
    rw [ConjugateSelfDual.isSelfReciprocal_iff_exists_perm]
    refine ⟨revPerm, fun i ↦ ?_⟩
    rw [satakeBaseChangeDiag_eq_satakeFrobVec]
    exact SatakeParitySplit.satakeFrobVec_rev n α i
  refine ⟨?_, hself, ?_⟩
  · rw [outerTheta_eq_thetaGL]
    exact ConjugateSelfDual.isConjugateSelfDualPair_thetaGL _
  · rw [baseChangeGL_satakeCosection_eq_csdDiagGL, ← ConjugateSelfDual.diagGL_one]
    apply ConjugateSelfDual.isConjugateSelfDualPair_diagGL_of_isSelfReciprocal
    simpa using hself
/-- Universal Asai–Rankin–Selberg polynomial factorization (Goldberg 1994, §§2–3). -/
theorem unitaryAsai_mul_eq_rankinSelberg_comp_sq (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    unitaryAsaiPlusPoly n α * unitaryAsaiMinusPoly n α =
      (unitaryRankinSelbergPoly n α).comp (X ^ 2) := by
  rw [unitaryAsaiPlusPoly_eq_satakeDiag, unitaryAsaiMinusPoly_eq_satakeDiag,
    unitaryRankinSelbergPoly_def]
  dsimp only
  rw [baseChangeGL_eq_mul_thetaGL, satakeCosection_eq_satakeDiag]
  exact ConjugateSelfDual.asai_mul_thetaGL_eq_rankinSelberg_comp_sq
    (SatakeParitySplit.satakeDiag n α)
/-- Constant-term normalizations (`coeff 0 = 1`) and degree bounds (`≤ n ^ 2`) over `CommRing C`. -/
theorem coeff_zero_and_natDegree_le_unitaryAsai (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    (unitaryAsaiPlusPoly n α).coeff 0 = 1 ∧
      (unitaryAsaiMinusPoly n α).coeff 0 = 1 ∧
      (unitaryRankinSelbergPoly n α).coeff 0 = 1 ∧
      (unitaryAsaiPlusPoly n α).natDegree ≤ n ^ 2 ∧
      (unitaryAsaiMinusPoly n α).natDegree ≤ n ^ 2 ∧
      (unitaryRankinSelbergPoly n α).natDegree ≤ n ^ 2 := by
  have hcard : Fintype.card (Fin n × Fin n) = n ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  let bc := LanglandsDualTransfer.baseChangeGL (SatakeBaseChange.satakeCosection n α)
  let M_p := TwistedTensorRep.asaiPlusMat (unitaryFrobLGroup n α)
  let M_m := TwistedTensorRep.asaiMinusMat (unitaryFrobLGroup n α)
  let M_rs := kroneckerMap (· * ·) bc.val (ConjugateSelfDual.contragredientGL bc).val
  exact ⟨QuadraticEulerIdentity.revCharPoly_coeff_zero M_p,
    QuadraticEulerIdentity.revCharPoly_coeff_zero M_m,
    QuadraticEulerIdentity.revCharPoly_coeff_zero M_rs,
    (QuadraticEulerIdentity.revCharPoly_natDegree_le M_p).trans (le_of_eq hcard),
    (QuadraticEulerIdentity.revCharPoly_natDegree_le M_m).trans (le_of_eq hcard),
    (QuadraticEulerIdentity.revCharPoly_natDegree_le M_rs).trans (le_of_eq hcard)⟩
/-- Exact degree `n ^ 2` for $P_{\mathrm{Asai}^{\pm}}$ and $P_{\mathrm{RS}}$ over nontrivial $C$. -/
theorem natDegree_unitaryAsai_and_rankinSelberg (n : ℕ) {C : Type*} [CommRing C] [Nontrivial C]
    (α : Fin (n / 2) → Cˣ) :
    (unitaryAsaiPlusPoly n α).natDegree = n ^ 2 ∧
      (unitaryAsaiMinusPoly n α).natDegree = n ^ 2 ∧
      (unitaryRankinSelbergPoly n α).natDegree = n ^ 2 := by
  have hcard : Fintype.card (Fin n × Fin n) = n ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  have hExact : ∀ G : GeneralLinearGroup (Fin n × Fin n) C,
      (QuadraticEulerIdentity.revCharPoly G.val).natDegree = n ^ 2 := fun G ↦
    le_antisymm ((QuadraticEulerIdentity.revCharPoly_natDegree_le G.val).trans (le_of_eq hcard)) <|
      hcard ▸ le_natDegree_of_ne_zero (by
        rw [QuadraticEulerIdentity.revCharPoly_coeff_card]
        exact ((IsUnit.pow _ isUnit_one.neg).mul (GeneralLinearGroup.det G).isUnit).ne_zero)
  let w := unitaryFrobLGroup n α
  let bc := LanglandsDualTransfer.baseChangeGL (SatakeBaseChange.satakeCosection n α)
  exact ⟨hExact (TwistedTensorRep.asaiSignedGLHom n C false w),
    hExact (TwistedTensorRep.asaiSignedGLHom n C true w),
    hExact (QuadraticEulerIdentity.kroneckerGL bc (ConjugateSelfDual.contragredientGL bc))⟩
/-- End-to-end spherical Hecke to Asai–Rankin–Selberg synthesis uniting Cartier's canonical
unitary Satake isomorphism and surjective unramified base-change algebra map
(`UnramifiedUnitarySatake.canonicalSphericalHeckeBaseChangeHom`,
`UnramifiedUnitarySatake.unramifiedBaseChangeHom`) with the Asai polynomial factorization. -/
theorem unramifiedBaseChangeHom_and_asai_factorization (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (F : RelativeWeylInvariant.permInvariantSubalgebra n C) :
    Function.Surjective (UnramifiedUnitarySatake.unramifiedBaseChangeHom n C) ∧
      RelativeWeylInvariant.evalTorusLaurent (R := C) α
          (SatakeMasterBridge.canonicalUnitarySatakeWeylEquiv n C
            (UnramifiedUnitarySatake.canonicalSphericalHeckeBaseChangeHom n C F)).val =
        RelativeWeylInvariant.evalTorusLaurent (R := C)
          (SatakeParitySplit.satakeFrobVec n α) F.val ∧
      unitaryAsaiPlusPoly n α * unitaryAsaiMinusPoly n α =
        (unitaryRankinSelbergPoly n α).comp (X ^ 2) := by
  refine ⟨UnramifiedUnitarySatake.unramifiedBaseChangeHom_surjective n C, ?_,
    unitaryAsai_mul_eq_rankinSelberg_comp_sq n α⟩
  have hcan : SatakeMasterBridge.canonicalUnitarySatakeWeylEquiv n C
      (UnramifiedUnitarySatake.canonicalSphericalHeckeBaseChangeHom n C F) =
      UnramifiedUnitarySatake.unramifiedBaseChangeHom n C F :=
    (SatakeMasterBridge.canonicalUnitarySatakeWeylEquiv n C).apply_symm_apply _
  rw [hcan, UnramifiedUnitarySatake.eval_unramifiedBaseChangeHom_eq_satakeBaseChangeDiag,
    satakeBaseChangeDiag_eq_satakeFrobVec]

end SatakeToAsaiBridge

/-! ### 2. Relative Weyl Group $W_0(r) = (\mathbb{Z}/2\mathbb{Z})^r \rtimes S_r$ Invariance -/

section RelativeWeylInvariance

private theorem cond_cond_inv {G : Type*} [Group G] (b₁ b₂ : Bool) (u : G) :
    cond b₁ (cond b₂ u⁻¹ u)⁻¹ (cond b₂ u⁻¹ u) = cond (Bool.xor b₁ b₂) u⁻¹ u := by
  cases b₁
  · cases b₂
    · rfl
    · rfl
  · cases b₂
    · rfl
    · exact inv_inv u
private theorem satakeFrobVec_of_not_lt (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) {i : Fin n} (h1 : ¬ (i : ℕ) < n / 2)
    (h2 : ¬ (Fin.rev i : ℕ) < n / 2) :
    SatakeParitySplit.satakeFrobVec n α i = 1 := by
  change (if h : (i : ℕ) < n / 2 then α ⟨i, h⟩ else 1) *
    (if h : (Fin.rev i : ℕ) < n / 2 then α ⟨Fin.rev i, h⟩ else 1)⁻¹ = 1
  rw [dite_eq_right h1, dite_eq_right h2, inv_one, mul_one]
/-- Natural signed-permutation action of `HyperoctahedralWeyl r` on `α : Fin r → Cˣ`. -/
def weylActSatake {r : ℕ} {C : Type*} [CommRing C]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl r) (α : Fin r → Cˣ) (i : Fin r) : Cˣ :=
  cond (w.signs i) (α (w.perm⁻¹ i))⁻¹ (α (w.perm⁻¹ i))
@[simp] theorem weylActSatake_apply {r : ℕ} {C : Type*} [CommRing C]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl r) (α : Fin r → Cˣ) (i : Fin r) :
    weylActSatake w α i = cond (w.signs i) (α (w.perm⁻¹ i))⁻¹ (α (w.perm⁻¹ i)) := rfl
/-- Scoped `SMul` instance for `HyperoctahedralWeyl r` acting on `Fin r → Cˣ`. -/
scoped instance instSMulHyperoctahedralSatake (r : ℕ) (C : Type*) [CommRing C] :
    SMul (RelativeWeylInvariant.HyperoctahedralWeyl r) (Fin r → Cˣ) where smul := weylActSatake
@[simp] theorem smul_satake_apply {r : ℕ} {C : Type*} [CommRing C]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl r) (α : Fin r → Cˣ) (i : Fin r) :
    (w • α) i = cond (w.signs i) (α (w.perm⁻¹ i))⁻¹ (α (w.perm⁻¹ i)) := rfl
/-- Associativity `(w₁ * w₂) • α = w₁ • (w₂ • α)` for the `HyperoctahedralWeyl` Satake action. -/
theorem weyl_mul_smul {r : ℕ} {C : Type*} [CommRing C]
    (w₁ w₂ : RelativeWeylInvariant.HyperoctahedralWeyl r) (α : Fin r → Cˣ) :
    (w₁ * w₂) • α = w₁ • (w₂ • α) :=
  funext fun i ↦ by
    rw [smul_satake_apply, smul_satake_apply, smul_satake_apply, RelativeWeylInvariant.mul_perm,
      RelativeWeylInvariant.mul_signs, _root_.mul_inv_rev, Equiv.Perm.coe_mul,
      Function.comp_apply, cond_cond_inv]
/-- Scoped `MulAction` instance of `HyperoctahedralWeyl r` on `Fin r → Cˣ`. -/
scoped instance instMulActionHyperoctahedralSatake (r : ℕ) (C : Type*) [CommRing C] :
    MulAction (RelativeWeylInvariant.HyperoctahedralWeyl r) (Fin r → Cˣ) :=
  { one_smul := fun _ ↦ funext fun _ ↦ rfl, mul_smul := weyl_mul_smul }
theorem ofSigns_smul_satake_apply {r : ℕ} {C : Type*} [CommRing C]
    (ε : Fin r → Bool) (α : Fin r → Cˣ) (i : Fin r) :
    (RelativeWeylInvariant.ofSigns ε • α) i = cond (ε i) (α i)⁻¹ (α i) := rfl
theorem ofPerm_smul_satake_apply {r : ℕ} {C : Type*} [CommRing C]
    (σ : Equiv.Perm (Fin r)) (α : Fin r → Cˣ) (i : Fin r) :
    (RelativeWeylInvariant.ofPerm σ • α) i = α (σ⁻¹ i) := rfl
private theorem unitaryAsaiPlus_eq_of_diag_perm (n : ℕ) {C : Type*} [CommRing C]
    {α' α : Fin (n / 2) → Cˣ} {τ : Equiv.Perm (Fin n)}
    (hτ : ∀ i : Fin n, SatakeBaseChange.satakeBaseChangeDiag n α' i =
      SatakeBaseChange.satakeBaseChangeDiag n α (τ i)) :
    unitaryAsaiPlusPoly n α' = unitaryAsaiPlusPoly n α := by
  have hdiag_red : ∀ β : Fin (n / 2) → Cˣ, unitaryAsaiPlusPoly n β =
      QuadraticEulerIdentity.revCharPoly (QuadraticEulerIdentity.twistedAsaiOp
        (diagonal fun i ↦ (SatakeBaseChange.satakeBaseChangeDiag n β i : C)) 1) := fun β ↦ by
    let g₁ := SatakeBaseChange.satakeCosection n β
    have hprod : g₁.val * (LanglandsDualTransfer.outerTheta n g₁).val =
        diagonal (fun i ↦ (SatakeBaseChange.satakeBaseChangeDiag n β i : C)) := by
      rw [← Units.val_mul, ← LanglandsDualTransfer.baseChangeGL_def,
        SatakeBaseChange.val_baseChangeGL_satakeCosection]
    change QuadraticEulerIdentity.revCharPoly (TwistedTensorRep.asaiPlusMat ⟨g₁, _, 1⟩) = _
    rw [asaiPlusMat_eq_twistedAsaiOp, QuadraticEulerIdentity.revCharPoly_twistedAsaiOp_right_gl,
      hprod]
  let P := ConjugateSelfDual.permGL (C := C) τ
  let μ := SatakeBaseChange.satakeBaseChangeDiag n α
  have hd : (fun i ↦ (SatakeBaseChange.satakeBaseChangeDiag n α' i : C)) =
      fun i ↦ (μ (τ i) : C) := funext fun i ↦ congrArg Units.val (hτ i)
  have hconj : diagonal (fun i ↦ (μ (τ i) : C)) = P.val * diagonal (fun i ↦ (μ i : C)) * P⁻¹.val :=
    (congrArg Units.val (ConjugateSelfDual.permGL_mul_diagGL_mul_inv (C := C) τ μ)).symm
  have hone : (1 : Matrix (Fin n) (Fin n) C) = P.val * 1 * P⁻¹.val := by
    rw [Matrix.mul_one, Units.mul_inv]
  rw [hdiag_red α', hdiag_red α, hd]
  conv_lhs => rw [hconj, hone]
  exact QuadraticEulerIdentity.revCharPoly_twistedAsaiOp_twistedConj P P _ 1
private def liftSignFlipFun (n : ℕ) (ε : Fin (n / 2) → Bool) (i : Fin n) : Fin n :=
  if h1 : (i : ℕ) < n / 2 then (if ε ⟨i, h1⟩ then Fin.rev i else i)
  else if h2 : (Fin.rev i : ℕ) < n / 2 then (if ε ⟨Fin.rev i, h2⟩ then Fin.rev i else i)
  else i
private theorem liftSignFlipFun_involutive (n : ℕ) (ε : Fin (n / 2) → Bool) :
    Function.Involutive (liftSignFlipFun n ε) := fun i ↦ by
  dsimp only [liftSignFlipFun]
  by_cases h1 : (i : ℕ) < n / 2
  · rw [dite_eq_left h1]
    cases hε : ε ⟨i, h1⟩
    · simp [h1, hε]
    · simp only [↓reduceIte]
      have hnot1 : ¬ (Fin.rev i : ℕ) < n / 2 := by
        rw [Fin.val_rev]
        omega
      have h2 : (Fin.rev (Fin.rev i) : ℕ) < n / 2 := (Fin.rev_rev i).symm ▸ h1
      rw [dite_eq_right hnot1, dite_eq_left h2]
      have hk : (⟨(Fin.rev (Fin.rev i) : ℕ), h2⟩ : Fin (n / 2)) = ⟨i, h1⟩ :=
        Fin.ext (by simp [Fin.rev_rev])
      rw [hk, hε]
      simp [Fin.rev_rev]
  · rw [dite_eq_right h1]
    by_cases h2 : (Fin.rev i : ℕ) < n / 2
    · rw [dite_eq_left h2]
      cases hε : ε ⟨Fin.rev i, h2⟩
      · rw [show (if false = true then Fin.rev i else i) = i from rfl, dite_eq_right h1,
          dite_eq_left h2, hε]
        rfl
      · simp only [↓reduceIte, dite_eq_left h2, hε, Fin.rev_rev]
    · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
private def liftSignFlipPerm (n : ℕ) (ε : Fin (n / 2) → Bool) : Equiv.Perm (Fin n) :=
  { toFun := liftSignFlipFun n ε, invFun := liftSignFlipFun n ε,
    left_inv := liftSignFlipFun_involutive n ε, right_inv := liftSignFlipFun_involutive n ε }
private theorem satakeBaseChangeDiag_ofSigns (n : ℕ) {C : Type*} [CommRing C]
    (ε : Fin (n / 2) → Bool) (α : Fin (n / 2) → Cˣ) (i : Fin n) :
    SatakeBaseChange.satakeBaseChangeDiag n (RelativeWeylInvariant.ofSigns ε • α) i =
      SatakeBaseChange.satakeBaseChangeDiag n α (liftSignFlipPerm n ε i) := by
  simp only [satakeBaseChangeDiag_eq_satakeFrobVec]
  change SatakeParitySplit.satakeFrobVec n (RelativeWeylInvariant.ofSigns ε • α) i =
    SatakeParitySplit.satakeFrobVec n α (liftSignFlipFun n ε i)
  dsimp only [liftSignFlipFun]
  by_cases h1 : (i : ℕ) < n / 2
  · rw [dite_eq_left h1]
    let k : Fin (n / 2) := ⟨i, h1⟩
    rw [SatakeParitySplit.satakeFrobVec_of_lt n _ k, ofSigns_smul_satake_apply]
    cases ε k
    · exact (SatakeParitySplit.satakeFrobVec_of_lt n α k).symm
    · exact (SatakeParitySplit.satakeFrobVec_rev_of_lt n α k).symm
  · rw [dite_eq_right h1]
    by_cases h2 : (Fin.rev i : ℕ) < n / 2
    · rw [dite_eq_left h2]
      let k : Fin (n / 2) := ⟨Fin.rev i, h2⟩
      have hi : i = Fin.rev ⟨k, by omega⟩ := (Fin.rev_rev i).symm
      have hlhs : SatakeParitySplit.satakeFrobVec n (RelativeWeylInvariant.ofSigns ε • α) i =
          ((RelativeWeylInvariant.ofSigns ε • α) k)⁻¹ :=
        hi ▸ SatakeParitySplit.satakeFrobVec_rev_of_lt n _ k
      rw [hlhs, ofSigns_smul_satake_apply]
      cases ε k
      · rw [Bool.cond_false, show (if false = true then Fin.rev i else i) = i from rfl, hi]
        exact (SatakeParitySplit.satakeFrobVec_rev_of_lt n α k).symm
      · rw [Bool.cond_true, inv_inv,
          show (if true = true then Fin.rev i else i) = ⟨k, by omega⟩ from rfl]
        exact (SatakeParitySplit.satakeFrobVec_of_lt n α k).symm
    · rw [dite_eq_right h2]
      exact (satakeFrobVec_of_not_lt n _ h1 h2).trans (satakeFrobVec_of_not_lt n α h1 h2).symm
private def liftCoordPermFun (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) (i : Fin n) : Fin n :=
  if h1 : (i : ℕ) < n / 2 then Fin.castLE (Nat.div_le_self n 2) (σ ⟨i, h1⟩)
  else if h2 : (Fin.rev i : ℕ) < n / 2 then
    Fin.rev (Fin.castLE (Nat.div_le_self n 2) (σ ⟨Fin.rev i, h2⟩))
  else i
private theorem liftCoordPermFun_left_inv (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) :
    Function.LeftInverse (liftCoordPermFun n σ.symm) (liftCoordPermFun n σ) := fun i ↦ by
  dsimp only [liftCoordPermFun]
  by_cases h1 : (i : ℕ) < n / 2
  · rw [dite_eq_left h1]
    have hlt : (Fin.castLE (Nat.div_le_self n 2) (σ ⟨i, h1⟩) : ℕ) < n / 2 := (σ ⟨i, h1⟩).isLt
    rw [dite_eq_left hlt]
    ext
    simp
  · rw [dite_eq_right h1]
    by_cases h2 : (Fin.rev i : ℕ) < n / 2
    · rw [dite_eq_left h2]
      let j := Fin.rev (Fin.castLE (Nat.div_le_self n 2) (σ ⟨Fin.rev i, h2⟩))
      have hnot1 : ¬ (j : ℕ) < n / 2 := by
        simp only [j, Fin.val_rev, Fin.val_castLE]
        have hk := (σ ⟨Fin.rev i, h2⟩).isLt
        omega
      have hlt2 : (Fin.rev j : ℕ) < n / 2 := by
        simp only [j, Fin.rev_rev, Fin.val_castLE]
        exact (σ ⟨Fin.rev i, h2⟩).isLt
      change liftCoordPermFun n σ.symm j = i
      dsimp only [liftCoordPermFun]
      rw [dite_eq_right hnot1, dite_eq_left hlt2]
      have hk : (⟨(Fin.rev j : ℕ), hlt2⟩ : Fin (n / 2)) = σ ⟨Fin.rev i, h2⟩ :=
        Fin.ext (by simp [j, Fin.rev_rev])
      rw [hk, Equiv.symm_apply_apply]
      exact Fin.rev_rev i
    · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]
private def liftCoordPerm (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) : Equiv.Perm (Fin n) :=
  { toFun := liftCoordPermFun n σ, invFun := liftCoordPermFun n σ.symm,
    left_inv := liftCoordPermFun_left_inv n σ, right_inv := liftCoordPermFun_left_inv n σ.symm }
private theorem satakeBaseChangeDiag_ofPerm (n : ℕ) {C : Type*} [CommRing C]
    (σ : Equiv.Perm (Fin (n / 2))) (α : Fin (n / 2) → Cˣ) (i : Fin n) :
    SatakeBaseChange.satakeBaseChangeDiag n (RelativeWeylInvariant.ofPerm σ • α) i =
      SatakeBaseChange.satakeBaseChangeDiag n α (liftCoordPerm n σ⁻¹ i) := by
  simp only [satakeBaseChangeDiag_eq_satakeFrobVec]
  change SatakeParitySplit.satakeFrobVec n (RelativeWeylInvariant.ofPerm σ • α) i =
    SatakeParitySplit.satakeFrobVec n α (liftCoordPermFun n σ⁻¹ i)
  dsimp only [liftCoordPermFun]
  by_cases h1 : (i : ℕ) < n / 2
  · rw [dite_eq_left h1]
    let k : Fin (n / 2) := ⟨i, h1⟩
    exact (SatakeParitySplit.satakeFrobVec_of_lt n _ k).trans
      (SatakeParitySplit.satakeFrobVec_of_lt n α (σ⁻¹ k)).symm
  · rw [dite_eq_right h1]
    by_cases h2 : (Fin.rev i : ℕ) < n / 2
    · rw [dite_eq_left h2]
      let k : Fin (n / 2) := ⟨Fin.rev i, h2⟩
      have hi : i = Fin.rev ⟨k, by omega⟩ := (Fin.rev_rev i).symm
      exact (hi ▸ SatakeParitySplit.satakeFrobVec_rev_of_lt n _ k).trans
        (SatakeParitySplit.satakeFrobVec_rev_of_lt n α (σ⁻¹ k)).symm
    · rw [dite_eq_right h2]
      exact (satakeFrobVec_of_not_lt n _ h1 h2).trans (satakeFrobVec_of_not_lt n α h1 h2).symm
/-- Full hyperoctahedral relative Weyl group invariance of $P_{\mathrm{Asai}^+}(X; \alpha)$. -/
theorem unitaryAsaiPlusPoly_weyl_invariant (n : ℕ) {C : Type*} [CommRing C]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl (n / 2)) (α : Fin (n / 2) → Cˣ) :
    unitaryAsaiPlusPoly n (w • α) = unitaryAsaiPlusPoly n α := by
  rw [RelativeWeylInvariant.eq_ofSigns_mul_ofPerm w, weyl_mul_smul,
    unitaryAsaiPlus_eq_of_diag_perm n (satakeBaseChangeDiag_ofSigns n w.signs _),
    unitaryAsaiPlus_eq_of_diag_perm n (satakeBaseChangeDiag_ofPerm n w.perm α)]
/-- Full hyperoctahedral relative Weyl group invariance of $P_{\mathrm{Asai}^-}(X; \alpha)$. -/
theorem unitaryAsaiMinusPoly_weyl_invariant (n : ℕ) {C : Type*} [CommRing C]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl (n / 2)) (α : Fin (n / 2) → Cˣ) :
    unitaryAsaiMinusPoly n (w • α) = unitaryAsaiMinusPoly n α := by
  rw [unitaryAsaiMinusPoly_eq_comp_neg, unitaryAsaiMinusPoly_eq_comp_neg,
    unitaryAsaiPlusPoly_weyl_invariant]
/-- Full hyperoctahedral Weyl invariance of $P_{\mathrm{RS}}(X; \mathrm{BC}_n(\alpha))$. -/
theorem unitaryRankinSelbergPoly_weyl_invariant (n : ℕ) {C : Type*} [CommRing C]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl (n / 2)) (α : Fin (n / 2) → Cˣ) :
    unitaryRankinSelbergPoly n (w • α) = unitaryRankinSelbergPoly n α := by
  have hcomp : (unitaryRankinSelbergPoly n (w • α)).comp (X ^ 2) =
      (unitaryRankinSelbergPoly n α).comp (X ^ 2) := by
    rw [← unitaryAsai_mul_eq_rankinSelberg_comp_sq, ← unitaryAsai_mul_eq_rankinSelberg_comp_sq,
      unitaryAsaiPlusPoly_weyl_invariant, unitaryAsaiMinusPoly_weyl_invariant]
  ext d
  simpa [← expand_eq_comp_X_pow, coeff_expand two_pos] using
    congrArg (fun P : Polynomial C ↦ P.coeff (2 * d)) hcomp
/-- Canonical index equivalence `Fin ((2 * r) / 2) ≃ Fin r` for even unitary rank $2r$. -/
def finHalfEvenEquiv (r : ℕ) : Fin ((2 * r) / 2) ≃ Fin r :=
  { toFun := fun k ↦ ⟨k.1, by omega⟩, invFun := fun k ↦ ⟨k.1, by omega⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
/-- Canonical index equivalence `Fin ((2 * r + 1) / 2) ≃ Fin r` for odd unitary rank $2r + 1$. -/
def finHalfOddEquiv (r : ℕ) : Fin ((2 * r + 1) / 2) ≃ Fin r :=
  { toFun := fun k ↦ ⟨k.1, by omega⟩, invFun := fun k ↦ ⟨k.1, by omega⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
private theorem weyl_smul_eq_ite {r : ℕ} {C : Type*} [CommRing C]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl r) (α : Fin r → Cˣ) :
    (w • α) = fun k ↦ if w.signs k then (α (w.perm⁻¹ k))⁻¹ else α (w.perm⁻¹ k) :=
  funext fun k ↦ by
    rw [smul_satake_apply]
    cases w.signs k
    · rfl
    · rfl
/-- Explicit $W_0(r)$-invariance of $P_{\mathrm{Asai}^{\pm}}$ and base-change polynomial for
even $U(2r)$ alongside $|W_0(r)| = 2^r r!$. -/
theorem unitaryAsai_even_weyl_invariant (r : ℕ) {C : Type*} [CommRing C]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl r) (α : Fin r → Cˣ) :
    Fintype.card (RelativeWeylInvariant.HyperoctahedralWeyl r) = 2 ^ r * Nat.factorial r ∧
      SatakeBaseChange.revCharpoly (LanglandsDualTransfer.baseChangeGL
          (SatakeBaseChange.satakeCosectionEven r (w • α))).val =
        SatakeBaseChange.revCharpoly (LanglandsDualTransfer.baseChangeGL
          (SatakeBaseChange.satakeCosectionEven r α)).val ∧
      unitaryAsaiPlusPoly (2 * r) ((w • α) ∘ finHalfEvenEquiv r) =
        unitaryAsaiPlusPoly (2 * r) (α ∘ finHalfEvenEquiv r) ∧
      unitaryAsaiMinusPoly (2 * r) ((w • α) ∘ finHalfEvenEquiv r) =
        unitaryAsaiMinusPoly (2 * r) (α ∘ finHalfEvenEquiv r) := by
  let w' : RelativeWeylInvariant.HyperoctahedralWeyl ((2 * r) / 2) :=
    ⟨(finHalfEvenEquiv r).trans (w.perm.trans (finHalfEvenEquiv r).symm),
      fun k ↦ w.signs (finHalfEvenEquiv r k)⟩
  have hact : ((w • α) ∘ finHalfEvenEquiv r) = w' • (α ∘ finHalfEvenEquiv r) := funext fun _ ↦ rfl
  refine ⟨RelativeWeylInvariant.card_hyperoctahedralWeyl r, ?_,
    hact ▸ unitaryAsaiPlusPoly_weyl_invariant (2 * r) w' _,
    hact ▸ unitaryAsaiMinusPoly_weyl_invariant (2 * r) w' _⟩
  rw [weyl_smul_eq_ite]
  exact SatakeBaseChange.revCharpoly_baseChangeGL_satakeCosectionEven_weyl r α w.signs w.perm⁻¹
/-- Explicit $W_0(r)$-invariance of $P_{\mathrm{Asai}^{\pm}}$ and base-change polynomial for
odd $U(2r + 1)$. -/
theorem unitaryAsai_odd_weyl_invariant (r : ℕ) {C : Type*} [CommRing C]
    (w : RelativeWeylInvariant.HyperoctahedralWeyl r) (α : Fin r → Cˣ) :
    SatakeBaseChange.revCharpoly (LanglandsDualTransfer.baseChangeGL
        (SatakeBaseChange.satakeCosectionOdd r (w • α))).val =
      SatakeBaseChange.revCharpoly (LanglandsDualTransfer.baseChangeGL
        (SatakeBaseChange.satakeCosectionOdd r α)).val ∧
      unitaryAsaiPlusPoly (2 * r + 1) ((w • α) ∘ finHalfOddEquiv r) =
        unitaryAsaiPlusPoly (2 * r + 1) (α ∘ finHalfOddEquiv r) ∧
      unitaryAsaiMinusPoly (2 * r + 1) ((w • α) ∘ finHalfOddEquiv r) =
        unitaryAsaiMinusPoly (2 * r + 1) (α ∘ finHalfOddEquiv r) := by
  let w' : RelativeWeylInvariant.HyperoctahedralWeyl ((2 * r + 1) / 2) :=
    ⟨(finHalfOddEquiv r).trans (w.perm.trans (finHalfOddEquiv r).symm),
      fun k ↦ w.signs (finHalfOddEquiv r k)⟩
  have hact : ((w • α) ∘ finHalfOddEquiv r) = w' • (α ∘ finHalfOddEquiv r) := funext fun _ ↦ rfl
  refine ⟨?_, hact ▸ unitaryAsaiPlusPoly_weyl_invariant (2 * r + 1) w' _,
    hact ▸ unitaryAsaiMinusPoly_weyl_invariant (2 * r + 1) w' _⟩
  rw [weyl_smul_eq_ite]
  exact SatakeBaseChange.revCharpoly_baseChangeGL_satakeCosectionOdd_weyl r α w.signs w.perm⁻¹

end RelativeWeylInvariance

/-! ### 3. Complex Local Euler-Factor Factorization, Half-Period Shift, & Tempered Holomorphicity -/

section ComplexLocalEulerFactors

/-- Unramified inert local even Asai Euler factor $L_v(s, \alpha, \mathrm{Asai}^+)$. -/
noncomputable def localAsaiPlusEuler (n : ℕ) (q : ℝ) (s : ℂ) (α : Fin (n / 2) → ℂˣ) : ℂ :=
  ((unitaryAsaiPlusPoly n α).eval ((q : ℂ) ^ (-s)))⁻¹
/-- Unramified inert local odd Asai Euler factor $L_v(s, \alpha, \mathrm{Asai}^-)$. -/
noncomputable def localAsaiMinusEuler (n : ℕ) (q : ℝ) (s : ℂ) (α : Fin (n / 2) → ℂˣ) : ℂ :=
  ((unitaryAsaiMinusPoly n α).eval ((q : ℂ) ^ (-s)))⁻¹
/-- Quadratic base-change local Rankin–Selberg Euler factor ($q_E = q^2$). -/
noncomputable def localBaseChangeRSEuler (n : ℕ) (q : ℝ) (s : ℂ) (α : Fin (n / 2) → ℂˣ) : ℂ :=
  ((unitaryRankinSelbergPoly n α).eval ((q : ℂ) ^ (-(2 * s))))⁻¹
theorem localAsaiPlusEuler_def (n : ℕ) (q : ℝ) (s : ℂ) (α : Fin (n / 2) → ℂˣ) :
    localAsaiPlusEuler n q s α = ((unitaryAsaiPlusPoly n α).eval ((q : ℂ) ^ (-s)))⁻¹ := rfl
theorem localAsaiMinusEuler_def (n : ℕ) (q : ℝ) (s : ℂ) (α : Fin (n / 2) → ℂˣ) :
    localAsaiMinusEuler n q s α = ((unitaryAsaiMinusPoly n α).eval ((q : ℂ) ^ (-s)))⁻¹ := rfl
theorem localBaseChangeRSEuler_def (n : ℕ) (q : ℝ) (s : ℂ) (α : Fin (n / 2) → ℂˣ) :
    localBaseChangeRSEuler n q s α =
      ((unitaryRankinSelbergPoly n α).eval ((q : ℂ) ^ (-(2 * s))))⁻¹ := rfl
/-- Bridge connecting unitary local Euler factors to `QuadraticEulerIdentity.localEuler`. -/
theorem localEuler_bridge_unitaryAsai (n : ℕ) {q : ℝ} (hq : 0 < q) (s : ℂ)
    (α : Fin (n / 2) → ℂˣ) :
    let bc := LanglandsDualTransfer.baseChangeGL (SatakeBaseChange.satakeCosection n α)
    localAsaiPlusEuler n q s α =
        QuadraticEulerIdentity.localEuler q s
          (TwistedTensorRep.asaiPlusMat (unitaryFrobLGroup n α)) ∧
      localAsaiMinusEuler n q s α =
        QuadraticEulerIdentity.localEuler q s
          (TwistedTensorRep.asaiMinusMat (unitaryFrobLGroup n α)) ∧
      localBaseChangeRSEuler n q s α =
        QuadraticEulerIdentity.localEuler (q ^ 2) s
          (kroneckerMap (· * ·) bc.val (ConjugateSelfDual.contragredientGL bc).val) := by
  dsimp only
  refine ⟨rfl, rfl, ?_⟩
  have hparam : (q : ℂ) ^ (-(2 * s)) = QuadraticEulerIdentity.inertParam (q ^ 2) s :=
    (QuadraticEulerIdentity.quadInertParam_eq_inertParam_two_mul hq s).symm
  rw [localBaseChangeRSEuler_def, hparam]
  rfl
/-- Unconditional complex local Asai Euler factorization and $W_0$-invariance. -/
theorem localBaseChangeRSEuler_eq_asai_mul (n : ℕ) (q : ℝ) (s : ℂ)
    (w : RelativeWeylInvariant.HyperoctahedralWeyl (n / 2)) (α : Fin (n / 2) → ℂˣ) :
    localBaseChangeRSEuler n q s α =
        localAsaiPlusEuler n q s α * localAsaiMinusEuler n q s α ∧
      localAsaiPlusEuler n q s (w • α) = localAsaiPlusEuler n q s α ∧
      localAsaiMinusEuler n q s (w • α) = localAsaiMinusEuler n q s α ∧
      localBaseChangeRSEuler n q s (w • α) = localBaseChangeRSEuler n q s α := by
  have hsq : ((q : ℂ) ^ (-s)) ^ 2 = (q : ℂ) ^ (-(2 * s)) :=
    (QuadraticEulerIdentity.inertParam_two_mul q s).symm
  have hpoly := congrArg (eval ((q : ℂ) ^ (-s))) (unitaryAsai_mul_eq_rankinSelberg_comp_sq n α)
  rw [eval_mul, eval_comp, eval_pow, eval_X, hsq] at hpoly
  refine ⟨by rw [localBaseChangeRSEuler_def, localAsaiPlusEuler_def, localAsaiMinusEuler_def,
      ← hpoly, mul_inv],
    by rw [localAsaiPlusEuler_def, localAsaiPlusEuler_def, unitaryAsaiPlusPoly_weyl_invariant],
    by rw [localAsaiMinusEuler_def, localAsaiMinusEuler_def, unitaryAsaiMinusPoly_weyl_invariant],
    by rw [localBaseChangeRSEuler_def, localBaseChangeRSEuler_def,
      unitaryRankinSelbergPoly_weyl_invariant]⟩
/-- Vertical half-period exchange law ($s \mapsto s + \pi i / \log q$). -/
theorem localAsaiEuler_add_imagHalfPeriod (n : ℕ) {q : ℝ} (hq : 1 < q) (s : ℂ)
    (α : Fin (n / 2) → ℂˣ) :
    localAsaiPlusEuler n q (s + RankinSelbergPoles.imagHalfPeriod q) α =
        localAsaiMinusEuler n q s α ∧
      localAsaiMinusEuler n q (s + RankinSelbergPoles.imagHalfPeriod q) α =
        localAsaiPlusEuler n q s α ∧
      localBaseChangeRSEuler n q (s + RankinSelbergPoles.imagHalfPeriod q) α =
        localBaseChangeRSEuler n q s α := by
  have hshift := RankinSelbergPoles.cpow_neg_add_imagHalfPeriod hq s
  have hp : localAsaiPlusEuler n q (s + RankinSelbergPoles.imagHalfPeriod q) α =
      localAsaiMinusEuler n q s α := by
    rw [localAsaiPlusEuler_def, localAsaiMinusEuler_def, unitaryAsaiMinusPoly_eq_comp_neg,
      hshift, eval_comp, eval_neg, eval_X]
  have hm : localAsaiMinusEuler n q (s + RankinSelbergPoles.imagHalfPeriod q) α =
      localAsaiPlusEuler n q s α := by
    rw [localAsaiMinusEuler_def, localAsaiPlusEuler_def, unitaryAsaiMinusPoly_eq_comp_neg,
      hshift, eval_comp, eval_neg, eval_X, neg_neg]
  refine ⟨hp, hm, ?_⟩
  rw [(localBaseChangeRSEuler_eq_asai_mul n q _ 1 α).1,
    (localBaseChangeRSEuler_eq_asai_mul n q s 1 α).1, hp, hm, mul_comm]
/-- Flattened $n^2$-tuple of Rankin–Selberg Satake eigenvalues $\mu_i \mu_j^{-1}$. -/
def rsEigenvalues (n : ℕ) {C : Type*} [CommRing C] (α : Fin (n / 2) → Cˣ) (m : Fin (n * n)) : C :=
  let p := finProdFinEquiv.symm m
  let μ := SatakeBaseChange.satakeBaseChangeDiag n α
  ((μ p.1 * (μ p.2)⁻¹ : Cˣ) : C)
@[simp] theorem rsEigenvalues_apply (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (m : Fin (n * n)) :
    rsEigenvalues n α m =
      ((SatakeBaseChange.satakeBaseChangeDiag n α (finProdFinEquiv.symm m).1 *
        (SatakeBaseChange.satakeBaseChangeDiag n α (finProdFinEquiv.symm m).2)⁻¹ : Cˣ) : C) := rfl
/-- Polynomial bridge `unitaryRankinSelbergPoly n α = spectralRevPoly (rsEigenvalues n α)`. -/
theorem unitaryRankinSelbergPoly_eq_spectralRevPoly (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) :
    unitaryRankinSelbergPoly n α = RankinSelbergPoles.spectralRevPoly (rsEigenvalues n α) := by
  rw [unitaryRankinSelbergPoly_eq_prod]
  change (∏ p : Fin n × Fin n, RankinSelbergPoles.linearRevFactor
      ((SatakeBaseChange.satakeBaseChangeDiag n α p.1 *
        (SatakeBaseChange.satakeBaseChangeDiag n α p.2)⁻¹ : Cˣ) : C)) =
    ∏ m : Fin (n * n), RankinSelbergPoles.linearRevFactor (rsEigenvalues n α m)
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ ↦ by simp [rsEigenvalues_apply]
/-- Analytic bridge between `unitaryRankinSelbergPoly` and `factoredInvEuler (q ^ 2)`. -/
theorem eval_unitaryRankinSelbergPoly_eq_factoredInvEuler (n : ℕ) {q : ℝ} (hq : 0 < q)
    (s : ℂ) (α : Fin (n / 2) → ℂˣ) :
    (unitaryRankinSelbergPoly n α).eval ((q : ℂ) ^ (-(2 * s))) =
      RankinSelbergPoles.factoredInvEuler (q ^ 2) s (rsEigenvalues n α) := by
  have hparam : (q : ℂ) ^ (-(2 * s)) = ((q ^ 2 : ℝ) : ℂ) ^ (-s) :=
    (QuadraticEulerIdentity.quadInertParam_eq_inertParam_two_mul hq s).symm
  rw [unitaryRankinSelbergPoly_eq_spectralRevPoly, hparam,
    ← RankinSelbergPoles.factoredInvEuler_eq_eval_spectralRevPoly]
/-- Unit-circle Ramanujan–Petersson temperedness predicate `∀ k, ‖(α k : ℂ)‖ = 1`. -/
def IsTemperedSatakeParam (n : ℕ) (α : Fin (n / 2) → ℂˣ) : Prop :=
  ∀ k : Fin (n / 2), ‖(α k : ℂ)‖ = 1
@[simp] theorem isTemperedSatakeParam_iff (n : ℕ) (α : Fin (n / 2) → ℂˣ) :
    IsTemperedSatakeParam n α ↔ ∀ k : Fin (n / 2), ‖(α k : ℂ)‖ = 1 := Iff.rfl
private theorem norm_unit_inv_eq_one {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) : ‖((u⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  simp [hu]
/-- Self-reciprocity norm equivalence `(∀ m, ‖rsEigenvalues n α m‖ ≤ 1) ↔ IsTemperedSatakeParam`. -/
theorem norm_rsEigenvalues_le_one_iff_isTempered (n : ℕ) (α : Fin (n / 2) → ℂˣ) :
    (∀ m : Fin (n * n), ‖rsEigenvalues n α m‖ ≤ 1) ↔ IsTemperedSatakeParam n α := by
  constructor
  · intro hbound k
    let i₁ : Fin n := Fin.castLE (Nat.div_le_self n 2) k
    let i₂ : Fin n := Fin.rev i₁
    have hμ1 := SatakeBaseChange.satakeBaseChangeDiag_castLE n α k
    have hμ2 := SatakeBaseChange.satakeBaseChangeDiag_rev_castLE n α k
    have hb1 := hbound (finProdFinEquiv (i₁, i₂))
    rw [rsEigenvalues_apply, Equiv.symm_apply_apply, hμ1, hμ2, inv_inv, Units.val_mul,
      norm_mul] at hb1
    have hb2 := hbound (finProdFinEquiv (i₂, i₁))
    rw [rsEigenvalues_apply, Equiv.symm_apply_apply, hμ2, hμ1, Units.val_mul, norm_mul] at hb2
    have hmul_one : ‖(α k : ℂ)‖ * ‖(((α k)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
      rw [← norm_mul, Units.mul_inv, norm_one]
    have h0 : 0 ≤ ‖(α k : ℂ)‖ := norm_nonneg _
    nlinarith
  · intro htemp m
    have hμ_unit : ∀ i : Fin n, ‖(SatakeBaseChange.satakeBaseChangeDiag n α i : ℂ)‖ = 1 := by
      intro i
      rw [satakeBaseChangeDiag_eq_satakeFrobVec]
      by_cases h1 : (i : ℕ) < n / 2
      · exact (congrArg (fun u : ℂˣ ↦ ‖(u : ℂ)‖)
          (SatakeParitySplit.satakeFrobVec_of_lt n α ⟨i, h1⟩)).trans (htemp ⟨i, h1⟩)
      · by_cases h2 : (Fin.rev i : ℕ) < n / 2
        · let k : Fin (n / 2) := ⟨Fin.rev i, h2⟩
          rw [show i = Fin.rev ⟨k, by omega⟩ from (Fin.rev_rev i).symm,
            SatakeParitySplit.satakeFrobVec_rev_of_lt]
          exact norm_unit_inv_eq_one (htemp k)
        · rw [satakeFrobVec_of_not_lt n α h1 h2, Units.val_one, norm_one]
    rw [rsEigenvalues_apply, Units.val_mul, norm_mul, hμ_unit, norm_unit_inv_eq_one (hμ_unit _)]
    norm_num
/-- Necessary and sufficient temperedness characterization for right half-plane zero-freeness. -/
theorem rightHalfPlane_zeroFree_iff_isTemperedSatakeParam (n : ℕ) {q : ℝ} (hq : 1 < q)
    (α : Fin (n / 2) → ℂˣ) :
    ((∀ s : ℂ, 0 < s.re →
        (unitaryAsaiPlusPoly n α).eval ((q : ℂ) ^ (-s)) ≠ 0 ∧
          (unitaryAsaiMinusPoly n α).eval ((q : ℂ) ^ (-s)) ≠ 0) ↔
      IsTemperedSatakeParam n α) ∧
    ((∀ s : ℂ, 0 < s.re →
        (unitaryRankinSelbergPoly n α).eval ((q : ℂ) ^ (-(2 * s))) ≠ 0) ↔
      IsTemperedSatakeParam n α) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hrs_iff : (∀ s : ℂ, 0 < s.re →
      (unitaryRankinSelbergPoly n α).eval ((q : ℂ) ^ (-(2 * s))) ≠ 0) ↔
      IsTemperedSatakeParam n α := by
    simp_rw [eval_unitaryRankinSelbergPoly_eq_factoredInvEuler n hq_pos _ α]
    rw [RankinSelbergPoles.zeroFree_rightHalfPlane_iff_tempered (one_lt_pow₀ hq two_ne_zero),
      norm_rsEigenvalues_le_one_iff_isTempered]
  refine ⟨?_, hrs_iff⟩
  rw [← hrs_iff]
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  have hsq : ((q : ℂ) ^ (-s)) ^ 2 = (q : ℂ) ^ (-(2 * s)) :=
    (QuadraticEulerIdentity.inertParam_two_mul q s).symm
  have hpoly := congrArg (eval ((q : ℂ) ^ (-s))) (unitaryAsai_mul_eq_rankinSelberg_comp_sq n α)
  rw [eval_mul, eval_comp, eval_pow, eval_X, hsq] at hpoly
  rw [← hpoly, mul_ne_zero_iff]
private theorem differentiable_eval_cpow_neg {q : ℝ} (hq : 0 < q) (P : Polynomial ℂ) :
    Differentiable ℂ (fun s : ℂ ↦ P.eval ((q : ℂ) ^ (-s))) := by
  have hpow : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne'))
  have hpow_m : ∀ m : ℕ, Differentiable ℂ (fun s : ℂ ↦ ((q : ℂ) ^ (-s)) ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ d ih =>
      rw [show (fun s : ℂ ↦ ((q : ℂ) ^ (-s)) ^ (d + 1)) =
        fun s : ℂ ↦ ((q : ℂ) ^ (-s)) ^ d * (q : ℂ) ^ (-s) from funext fun _ ↦ pow_succ _ d]
      exact ih.mul hpow
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [show (fun s : ℂ ↦ (p + r).eval ((q : ℂ) ^ (-s))) =
      fun s : ℂ ↦ p.eval ((q : ℂ) ^ (-s)) + r.eval ((q : ℂ) ^ (-s)) from funext fun _ ↦ eval_add]
    exact hp.add hr
  | monomial m c =>
    rw [show (fun s : ℂ ↦ (monomial m c).eval ((q : ℂ) ^ (-s))) =
      fun s : ℂ ↦ c * ((q : ℂ) ^ (-s)) ^ m from funext fun _ ↦ eval_monomial]
    exact (differentiable_const c).mul (hpow_m m)
/-- Tempered right half-plane holomorphicity (`DifferentiableOn ℂ`) and non-vanishing. -/
theorem differentiableOn_localAsai_and_rs_of_tempered (n : ℕ) {q : ℝ} (hq : 1 < q)
    {α : Fin (n / 2) → ℂˣ} (htemp : IsTemperedSatakeParam n α) :
    DifferentiableOn ℂ (fun s ↦ localAsaiPlusEuler n q s α) {s : ℂ | 0 < s.re} ∧
      DifferentiableOn ℂ (fun s ↦ localAsaiMinusEuler n q s α) {s : ℂ | 0 < s.re} ∧
      DifferentiableOn ℂ (fun s ↦ localBaseChangeRSEuler n q s α) {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 0 < s.re →
        localAsaiPlusEuler n q s α ≠ 0 ∧
          localAsaiMinusEuler n q s α ≠ 0 ∧
          localBaseChangeRSEuler n q s α ≠ 0 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hzf_asai := (rightHalfPlane_zeroFree_iff_isTemperedSatakeParam n hq α).1.mpr htemp
  have hzf_rs := (rightHalfPlane_zeroFree_iff_isTemperedSatakeParam n hq α).2.mpr htemp
  have hrs_eq_fact : (fun s ↦ localBaseChangeRSEuler n q s α) =
      fun s ↦ RankinSelbergPoles.factoredEuler (q ^ 2) s (rsEigenvalues n α) :=
    funext fun s ↦ by
      rw [localBaseChangeRSEuler_def, eval_unitaryRankinSelbergPoly_eq_factoredInvEuler n hq_pos]
      rfl
  refine ⟨fun s hs ↦ (((differentiable_eval_cpow_neg hq_pos (unitaryAsaiPlusPoly n α)) s).inv
      (hzf_asai s hs).1).differentiableWithinAt,
    fun s hs ↦ (((differentiable_eval_cpow_neg hq_pos (unitaryAsaiMinusPoly n α)) s).inv
      (hzf_asai s hs).2).differentiableWithinAt, ?_,
    fun s hs ↦ ⟨inv_ne_zero (hzf_asai s hs).1, inv_ne_zero (hzf_asai s hs).2,
      inv_ne_zero (hzf_rs s hs)⟩⟩
  rw [hrs_eq_fact]
  exact RankinSelbergPoles.differentiableOn_factoredEuler_rightHalfPlane
    (one_lt_pow₀ hq two_ne_zero) ((norm_rsEigenvalues_le_one_iff_isTempered n α).mpr htemp)

end ComplexLocalEulerFactors

/-! ### 4. Goldberg's Even/Odd Parity Split & Simple-Pole Dichotomy -/

section ParityAndSimplePoleDichotomy

/-- Universal odd-rank pole forcing for $U(2r + 1)$ (Goldberg 1994, Theorem 5.1). -/
theorem odd_unitary_asaiPlus_universal_pole_at_one {K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) (r : ℕ) (α : Fin ((2 * r + 1) / 2) → Kˣ) :
    (unitaryAsaiPlusPoly (2 * r + 1) α).eval 1 = 0 ∧
      r + 1 ≤ RankinSelbergPoles.poleOrderAt (unitaryAsaiPlusPoly (2 * r + 1) α) 1 ∧
      1 ≤ RankinSelbergPoles.poleOrderAt (unitaryAsaiPlusPoly (2 * r + 1) α) 1 ∧
      r ≤ RankinSelbergPoles.poleOrderAt (unitaryAsaiMinusPoly (2 * r + 1) α) 1 := by
  have h1m_ne : (1 - (X : Polynomial K)) ≠ 0 := fun h0 ↦ by simpa using congrArg (eval 0) h0
  have h1p_ne : (1 + (X : Polynomial K)) ≠ 0 := fun h0 ↦ by simpa using congrArg (eval 0) h0
  have hpow_ne : ((1 - (X : Polynomial K) ^ 2) ^ r) ≠ 0 :=
    (show (1 - (X : Polynomial K) ^ 2) = (1 - X) * (1 + X) by ring) ▸
      pow_ne_zero r (mul_ne_zero h1m_ne h1p_ne)
  have hrem_ne : SatakeParitySplit.offDiagRemPoly (2 * r + 1) α ≠ 0 := fun h0 ↦ by
    simpa [h0] using SatakeParitySplit.offDiagRemPoly_eval_zero (2 * r + 1) α
  have hlin_p_ne : (∏ k : Fin ((2 * r + 1) / 2),
      (1 - Polynomial.C (α k).val * X) * (1 - Polynomial.C ((α k)⁻¹).val * X)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ mul_ne_zero
      (fun h0 ↦ by simpa using congrArg (eval 0) h0) (fun h0 ↦ by simpa using congrArg (eval 0) h0)
  have hlin_m_ne : (∏ k : Fin ((2 * r + 1) / 2),
      (1 + Polynomial.C (α k).val * X) * (1 + Polynomial.C ((α k)⁻¹).val * X)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ mul_ne_zero
      (fun h0 ↦ by simpa using congrArg (eval 0) h0) (fun h0 ↦ by simpa using congrArg (eval 0) h0)
  have hpow_ord := (SatakeParitySplit.rootMultiplicity_one_sub_X_sq_pow h2 r).1
  have h1m_ord : RankinSelbergPoles.poleOrderAt (1 - (X : Polynomial K)) 1 = 1 := by
    have hrew : (1 - (X : Polynomial K)) = RankinSelbergPoles.linearRevFactor (1 : K) := by
      change (1 : Polynomial K) - X = 1 - Polynomial.C (1 : K) * X
      rw [C_1, one_mul]
    classical
    rw [hrew, RankinSelbergPoles.poleOrderAt_linearRevFactor_one, ite_eq_left rfl]
  have hp_ord : r + 1 ≤ RankinSelbergPoles.poleOrderAt (unitaryAsaiPlusPoly (2 * r + 1) α) 1 := by
    rw [unitaryAsaiPlusPoly_eq_satakeDiag, SatakeParitySplit.revCharPoly_asaiPlus_satakeDiag_odd,
      RankinSelbergPoles.poleOrderAt_mul (mul_ne_zero h1m_ne hlin_p_ne)
        (mul_ne_zero hpow_ne hrem_ne),
      RankinSelbergPoles.poleOrderAt_mul h1m_ne hlin_p_ne,
      RankinSelbergPoles.poleOrderAt_mul hpow_ne hrem_ne,
      h1m_ord, RankinSelbergPoles.poleOrderAt_def ((1 - X ^ 2) ^ r), hpow_ord]
    omega
  have hm_ord : r ≤ RankinSelbergPoles.poleOrderAt (unitaryAsaiMinusPoly (2 * r + 1) α) 1 := by
    rw [unitaryAsaiMinusPoly_eq_satakeDiag, SatakeParitySplit.revCharPoly_asaiMinus_satakeDiag_odd,
      RankinSelbergPoles.poleOrderAt_mul (mul_ne_zero h1p_ne hlin_m_ne)
        (mul_ne_zero hpow_ne hrem_ne),
      RankinSelbergPoles.poleOrderAt_mul hpow_ne hrem_ne,
      RankinSelbergPoles.poleOrderAt_def ((1 - X ^ 2) ^ r), hpow_ord]
    omega
  have hnz := RankinSelbergPoles.ne_zero_of_coeff_zero_eq_one
    (coeff_zero_and_natDegree_le_unitaryAsai (2 * r + 1) α).1
  exact ⟨(RankinSelbergPoles.poleOrderAt_pos_iff hnz 1).mp (by omega), hp_ord, by omega, hm_ord⟩
/-- Synthesized generic parity pole-order law ($U(2r)$ vs $U(2r + 1)$, Goldberg 1994, Thm 5.1). -/
theorem unitary_parity_pole_orders_generic {K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) (r : ℕ)
    {α_even : Fin ((2 * r) / 2) → Kˣ}
    (hgen_even : SatakeParitySplit.IsGenericSatakeParam (2 * r) α_even)
    {α_odd : Fin ((2 * r + 1) / 2) → Kˣ}
    (hgen_odd : SatakeParitySplit.IsGenericSatakeParam (2 * r + 1) α_odd) :
    RankinSelbergPoles.poleOrderAt (unitaryAsaiPlusPoly (2 * r) α_even) 1 = r ∧
      RankinSelbergPoles.poleOrderAt (unitaryAsaiMinusPoly (2 * r) α_even) 1 = r ∧
      RankinSelbergPoles.poleOrderAt (unitaryRankinSelbergPoly (2 * r) α_even) 1 = 2 * r ∧
      RankinSelbergPoles.poleOrderAt (unitaryAsaiPlusPoly (2 * r + 1) α_odd) 1 = r + 1 ∧
      RankinSelbergPoles.poleOrderAt (unitaryAsaiMinusPoly (2 * r + 1) α_odd) 1 = r ∧
      RankinSelbergPoles.poleOrderAt (unitaryRankinSelbergPoly (2 * r + 1) α_odd) 1 =
        2 * r + 1 := by
  have he := SatakeParitySplit.rootMultiplicity_one_asai_even h2 r hgen_even
  have ho := SatakeParitySplit.rootMultiplicity_one_asai_odd h2 r hgen_odd
  have hep : RankinSelbergPoles.poleOrderAt (unitaryAsaiPlusPoly (2 * r) α_even) 1 = r := by
    rw [unitaryAsaiPlusPoly_eq_satakeDiag, RankinSelbergPoles.poleOrderAt_def, he.1]
  have hem : RankinSelbergPoles.poleOrderAt (unitaryAsaiMinusPoly (2 * r) α_even) 1 = r := by
    rw [unitaryAsaiMinusPoly_eq_satakeDiag, RankinSelbergPoles.poleOrderAt_def, he.2.1]
  have hop : RankinSelbergPoles.poleOrderAt (unitaryAsaiPlusPoly (2 * r + 1) α_odd) 1 = r + 1 := by
    rw [unitaryAsaiPlusPoly_eq_satakeDiag, RankinSelbergPoles.poleOrderAt_def, ho.1]
  have hom : RankinSelbergPoles.poleOrderAt (unitaryAsaiMinusPoly (2 * r + 1) α_odd) 1 = r := by
    rw [unitaryAsaiMinusPoly_eq_satakeDiag, RankinSelbergPoles.poleOrderAt_def, ho.2.1]
  have hc_even := coeff_zero_and_natDegree_le_unitaryAsai (2 * r) α_even
  have hc_odd := coeff_zero_and_natDegree_le_unitaryAsai (2 * r + 1) α_odd
  refine ⟨hep, hem, ?_, hop, hom, ?_⟩
  · rw [← RankinSelbergPoles.poleOrderAt_add_eq_of_signSplit_one h2 hc_even.1 hc_even.2.1
      (unitaryAsai_mul_eq_rankinSelberg_comp_sq (2 * r) α_even), hep, hem]
    omega
  · rw [← RankinSelbergPoles.poleOrderAt_add_eq_of_signSplit_one h2 hc_odd.1 hc_odd.2.1
      (unitaryAsai_mul_eq_rankinSelberg_comp_sq (2 * r + 1) α_odd), hop, hom]
    omega
/-- Goldberg's simple-pole dichotomy and companion pole shift (Goldberg 1994, Thm 5.2 / Cor 5.5). -/
theorem goldberg_conjugateSelfDual_simple_pole_dichotomy {n : ℕ} {K : Type*}
    [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0) {g₁ g₂ : GeneralLinearGroup (Fin n) K}
    (hcsd : ConjugateSelfDual.IsConjugateSelfDualPair g₁ g₂)
    (hsimple : RankinSelbergPoles.poleOrderAt
      (ConjugateSelfDual.revCharPoly
        (kroneckerMap (· * ·) (g₁ * g₂).val
          (ConjugateSelfDual.contragredientGL (g₁ * g₂)).val)) 1 = 1) :
    let P_plus := ConjugateSelfDual.revCharPoly (ConjugateSelfDual.asaiPlus g₁ g₂).val
    let P_minus := ConjugateSelfDual.revCharPoly (ConjugateSelfDual.asaiMinus g₁ g₂).val
    let P_RS := ConjugateSelfDual.revCharPoly
      (kroneckerMap (· * ·) (g₁ * g₂).val (ConjugateSelfDual.contragredientGL (g₁ * g₂)).val)
    ((RankinSelbergPoles.poleOrderAt P_plus 1 = 1 ∧
        RankinSelbergPoles.poleOrderAt P_minus 1 = 0 ∧
        RankinSelbergPoles.poleOrderAt P_plus (-1) = 0 ∧
        RankinSelbergPoles.poleOrderAt P_minus (-1) = 1) ∨
      (RankinSelbergPoles.poleOrderAt P_plus 1 = 0 ∧
        RankinSelbergPoles.poleOrderAt P_minus 1 = 1 ∧
        RankinSelbergPoles.poleOrderAt P_plus (-1) = 1 ∧
        RankinSelbergPoles.poleOrderAt P_minus (-1) = 0)) ∧
      ((P_plus.eval 1 = 0 ∧ P_minus.eval 1 ≠ 0 ∧
          (derivative P_plus).eval 1 * P_minus.eval 1 = 2 * (derivative P_RS).eval 1) ∨
        (P_plus.eval 1 ≠ 0 ∧ P_minus.eval 1 = 0 ∧
          P_plus.eval 1 * (derivative P_minus).eval 1 = 2 * (derivative P_RS).eval 1)) := by
  have hplus0 := QuadraticEulerIdentity.revCharPoly_coeff_zero
    (ConjugateSelfDual.asaiPlus g₁ g₂).val
  have hminus0 := QuadraticEulerIdentity.revCharPoly_coeff_zero
    (ConjugateSelfDual.asaiMinus g₁ g₂).val
  have hsign := ConjugateSelfDual.revCharPoly_asaiMinus_eq_comp_neg g₁ g₂
  have hfac := hcsd.asai_mul_eq_rankinSelberg
  exact ⟨RankinSelbergPoles.goldberg_companion_pole_shift h2 hplus0 hsign hfac hsimple,
    (RankinSelbergPoles.goldberg_simple_pole_deriv_factorization h2 hplus0 hminus0 hfac hsimple).2⟩
/-- Goldberg's intertwiner dichotomy and Steinberg block sign switch. -/
theorem goldberg_steinbergDiag_sign_switch (m : ℕ) {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Invertible (2 : K)] {q : K} (hq : 1 < q) :
    let Δ := diagonal (GoldbergEllipticBlock.steinbergDiag m q)
    Module.finrank K ↥(LinearMap.ker (1 - SymmetricExteriorSplit.tensorPairEnd (Δ * Δ) (Δ * Δ))) =
        1 ∧
      ((Module.finrank K ↥(LinearMap.ker (1 - SymmetricExteriorSplit.asaiPlusEnd Δ Δ)) = 1 ∧
          LinearMap.ker (1 - SymmetricExteriorSplit.asaiMinusEnd Δ Δ) = ⊥) ∨
        (LinearMap.ker (1 - SymmetricExteriorSplit.asaiPlusEnd Δ Δ) = ⊥ ∧
          Module.finrank K ↥(LinearMap.ker (1 - SymmetricExteriorSplit.asaiMinusEnd Δ Δ)) = 1)) ∧
      LinearMap.ker (1 - SymmetricExteriorSplit.asaiPlusEnd Δ Δ) =
        Submodule.span K {single 0 0 1} ∧
      LinearMap.ker (1 - SymmetricExteriorSplit.asaiMinusEnd Δ Δ) = ⊥ ∧
      LinearMap.ker (1 - SymmetricExteriorSplit.asaiPlusEnd ((-1 : K) • Δ) Δ) = ⊥ ∧
      LinearMap.ker (1 - SymmetricExteriorSplit.asaiMinusEnd ((-1 : K) • Δ) Δ) =
        Submodule.span K {single 0 0 1} := by
  let Δ := diagonal (GoldbergEllipticBlock.steinbergDiag m q)
  have hpos_p := GoldbergEllipticBlock.ker_asaiPlus_steinbergDiag_pos m hq
  have hpos_m := GoldbergEllipticBlock.ker_asaiMinus_steinbergDiag_pos m hq
  have hrs_dim : Module.finrank K
      ↥(LinearMap.ker (1 - SymmetricExteriorSplit.tensorPairEnd (Δ * Δ) (Δ * Δ))) = 1 := by
    rw [GoldbergEllipticBlock.finrank_ker_tensorPairEnd_eq_add, hpos_p.2, hpos_m, finrank_bot,
      add_zero]
  exact ⟨hrs_dim, GoldbergEllipticBlock.goldberg_simple_pole_dichotomy Δ Δ hrs_dim,
    hpos_p.1, hpos_m, GoldbergEllipticBlock.ker_asaiPlus_steinbergDiag_neg m hq,
    (GoldbergEllipticBlock.ker_asaiMinus_steinbergDiag_neg m hq).1⟩

end ParityAndSimplePoleDichotomy

/-! ### 5. Untwisted Diagonal Restriction: Symmetric and Exterior Squares -/

section UntwistedSymmExteriorRestriction

/-- Complex local symmetric-square Euler factor $L_v(s, d, \mathrm{Sym}^2)$. -/
noncomputable def localSymmSqEuler {n : ℕ} (q : ℝ) (s : ℂ) (d : Fin n → ℂ) : ℂ :=
  ((SymmetricExteriorSplit.symmSqPoly d).eval ((q : ℂ) ^ (-s)))⁻¹
/-- Complex local exterior-square Euler factor $L_v(s, d, \Lambda^2)$. -/
noncomputable def localExtSqEuler {n : ℕ} (q : ℝ) (s : ℂ) (d : Fin n → ℂ) : ℂ :=
  ((SymmetricExteriorSplit.extSqPoly d).eval ((q : ℂ) ^ (-s)))⁻¹
/-- Quadratic-character-twisted local symmetric-square Euler factor. -/
noncomputable def localTwistedSymmSqEuler {n : ℕ} (q : ℝ) (s : ℂ) (d : Fin n → ℂ) : ℂ :=
  ((SymmetricExteriorSplit.symmSqPoly d).eval (-(q : ℂ) ^ (-s)))⁻¹
/-- Quadratic-character-twisted local exterior-square Euler factor. -/
noncomputable def localTwistedExtSqEuler {n : ℕ} (q : ℝ) (s : ℂ) (d : Fin n → ℂ) : ℂ :=
  ((SymmetricExteriorSplit.extSqPoly d).eval (-(q : ℂ) ^ (-s)))⁻¹

@[simp] theorem localSymmSqEuler_apply {n : ℕ} (q : ℝ) (s : ℂ) (d : Fin n → ℂ) :
    localSymmSqEuler q s d = ((SymmetricExteriorSplit.symmSqPoly d).eval ((q : ℂ) ^ (-s)))⁻¹ := rfl
@[simp] theorem localExtSqEuler_apply {n : ℕ} (q : ℝ) (s : ℂ) (d : Fin n → ℂ) :
    localExtSqEuler q s d = ((SymmetricExteriorSplit.extSqPoly d).eval ((q : ℂ) ^ (-s)))⁻¹ := rfl
@[simp] theorem localTwistedSymmSqEuler_apply {n : ℕ} (q : ℝ) (s : ℂ) (d : Fin n → ℂ) :
    localTwistedSymmSqEuler q s d =
      ((SymmetricExteriorSplit.symmSqPoly d).eval (-(q : ℂ) ^ (-s)))⁻¹ := rfl
@[simp] theorem localTwistedExtSqEuler_apply {n : ℕ} (q : ℝ) (s : ℂ) (d : Fin n → ℂ) :
    localTwistedExtSqEuler q s d =
      ((SymmetricExteriorSplit.extSqPoly d).eval (-(q : ℂ) ^ (-s)))⁻¹ := rfl
/-- Untwisted base-change $\mathrm{Sym}^2 \oplus (\Lambda^2 \otimes \omega_{E/F})$ decomposition
(Goldberg 1994, Theorem 2.2). -/
theorem localUntwistedAsai_symm_ext_factorization {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ)
    (q : ℝ) (s : ℂ) (d : Fin n → ℂ) :
    (SymmetricExteriorSplit.symmSkewDirectSumEquiv n ℂ).conj
        (SymmetricExteriorSplit.asaiPlusEnd g g) =
      (SymmetricExteriorSplit.symmSquareEnd g).prodMap (-SymmetricExteriorSplit.extSquareEnd g) ∧
    (SymmetricExteriorSplit.symmSkewDirectSumEquiv n ℂ).conj
        (SymmetricExteriorSplit.asaiMinusEnd g g) =
      (-SymmetricExteriorSplit.symmSquareEnd g).prodMap (SymmetricExteriorSplit.extSquareEnd g) ∧
    QuadraticEulerIdentity.localEuler q s
        (QuadraticEulerIdentity.twistedAsaiOp (diagonal d) (diagonal d)) =
      localSymmSqEuler q s d * localTwistedExtSqEuler q s d ∧
    QuadraticEulerIdentity.localEuler q s
        (-QuadraticEulerIdentity.twistedAsaiOp (diagonal d) (diagonal d)) =
      localTwistedSymmSqEuler q s d * localExtSqEuler q s d := by
  have hp_poly : QuadraticEulerIdentity.revCharPoly
      (QuadraticEulerIdentity.twistedAsaiOp (diagonal d) (diagonal d)) =
      SymmetricExteriorSplit.symmSqPoly d * (SymmetricExteriorSplit.extSqPoly d).comp (-X) := by
    rw [← eulerDetPoly_asaiPlusEnd_eq_revCharPoly,
      SymmetricExteriorSplit.eulerDetPoly_asaiPlus_diagonal]
  have hm_poly : QuadraticEulerIdentity.revCharPoly
      (-QuadraticEulerIdentity.twistedAsaiOp (diagonal d) (diagonal d)) =
      (SymmetricExteriorSplit.symmSqPoly d).comp (-X) * SymmetricExteriorSplit.extSqPoly d := by
    rw [← eulerDetPoly_asaiMinusEnd_eq_revCharPoly,
      SymmetricExteriorSplit.eulerDetPoly_asaiMinus_diagonal]
  refine ⟨SymmetricExteriorSplit.conj_asaiPlusEnd_untwisted g,
    SymmetricExteriorSplit.conj_asaiMinusEnd_untwisted g, ?_, ?_⟩
  · change ((QuadraticEulerIdentity.revCharPoly _).eval ((q : ℂ) ^ (-s)))⁻¹ = _
    rw [hp_poly, eval_mul, eval_comp, eval_neg, eval_X, mul_inv, localSymmSqEuler_apply,
      localTwistedExtSqEuler_apply]
  · change ((QuadraticEulerIdentity.revCharPoly _).eval ((q : ℂ) ^ (-s)))⁻¹ = _
    rw [hm_poly, eval_mul, eval_comp, eval_neg, eval_X, mul_inv, localTwistedSymmSqEuler_apply,
      localExtSqEuler_apply]

end UntwistedSymmExteriorRestriction

/-! ### 6. Concrete Non-Vacuity Witnesses & Unified 4-Part Sharpness Suite -/

section ConcreteWitnessesAndSharpness

/-- Unit $i \in \mathbb{C}^\times$ (`Complex.I`, with inverse $-i$) on the unit circle. -/
noncomputable def unitComplexI : ℂˣ :=
  { val := Complex.I, inv := -Complex.I, val_inv := by simp, inv_val := by simp }

@[simp] theorem val_unitComplexI : (unitComplexI : ℂ) = Complex.I := rfl
@[simp] theorem val_inv_unitComplexI : ((unitComplexI⁻¹ : ℂˣ) : ℂ) = -Complex.I := rfl
theorem norm_unitComplexI : ‖(unitComplexI : ℂ)‖ = 1 := by simp
private theorem inv_eval_q3 {P : Polynomial ℂ} {v : ℂ} (h : (P.eval (1 / 3 : ℂ))⁻¹ = v) :
    (P.eval (((3 : ℝ) : ℂ) ^ (-(1 : ℂ))))⁻¹ = v := by
  have h3 : ((3 : ℝ) : ℂ) ^ (-(1 : ℂ)) = (1 / 3 : ℂ) := QuadraticEulerIdentity.inertParam_three_one
  rw [h3]
  exact h
/-- Concrete complex local Euler evaluations at $q = 3, s = 1$ for $U(1)$ and $U(2)$. -/
theorem witness_u1_and_u2_complex_q3 :
    localAsaiPlusEuler 1 3 1 Fin.elim0 = (3 / 2 : ℂ) ∧
      localAsaiMinusEuler 1 3 1 Fin.elim0 = (3 / 4 : ℂ) ∧
      localBaseChangeRSEuler 1 3 1 Fin.elim0 = (9 / 8 : ℂ) ∧
      IsTemperedSatakeParam 2 ![unitComplexI] ∧
      localAsaiPlusEuler 2 3 1 ![unitComplexI] = (81 / 80 : ℂ) ∧
      localBaseChangeRSEuler 2 3 1 ![unitComplexI] = (6561 / 6400 : ℂ) := by
  have hu1_p : unitaryAsaiPlusPoly 1 (Fin.elim0 : Fin (1 / 2) → ℂˣ) = 1 - X := by
    rw [unitaryAsaiPlusPoly_eq_satakeDiag]
    have hp := SatakeParitySplit.revCharPoly_asaiPlus_satakeDiag_odd (C := ℂ) 0 Fin.elim0
    have hrem : SatakeParitySplit.offDiagRemPoly 1 (Fin.elim0 : Fin (1 / 2) → ℂˣ) = 1 :=
      Finset.prod_eq_one fun u _ ↦ by
        have hlt := u.1.2
        have hj := u.1.1.2.isLt
        omega
    simpa [hrem, Finset.prod_eq_one fun k _ ↦ Fin.elim0 k] using hp
  have hu1_Lp : localAsaiPlusEuler 1 3 1 Fin.elim0 = (3 / 2 : ℂ) := by
    rw [localAsaiPlusEuler_def, hu1_p]
    exact inv_eval_q3 (by norm_num [eval_sub, eval_one, eval_X])
  have hu1_Lm : localAsaiMinusEuler 1 3 1 Fin.elim0 = (3 / 4 : ℂ) := by
    rw [localAsaiMinusEuler_def, unitaryAsaiMinusPoly_eq_comp_neg, hu1_p]
    exact inv_eval_q3 (by norm_num [eval_comp, eval_sub, eval_one, eval_neg, eval_X])
  have hu1_Lrs : localBaseChangeRSEuler 1 3 1 Fin.elim0 = (9 / 8 : ℂ) := by
    rw [(localBaseChangeRSEuler_eq_asai_mul 1 3 1 1 Fin.elim0).1, hu1_Lp, hu1_Lm]
    norm_num
  have htemp2 : IsTemperedSatakeParam 2 ![unitComplexI] := fun k ↦ by
    fin_cases k
    exact norm_unitComplexI
  have hI2 : Polynomial.C Complex.I * Polynomial.C Complex.I = (-1 : Polynomial ℂ) := by
    rw [← C_mul, Complex.I_mul_I, map_neg, map_one]
  have hu2_p : unitaryAsaiPlusPoly 2 (![unitComplexI] : Fin (2 / 2) → ℂˣ) = 1 - X ^ 4 := by
    rw [unitaryAsaiPlusPoly_eq_satakeDiag,
      SatakeParitySplit.revCharPoly_asaiPlus_satakeDiag_even (C := ℂ) 1 ![unitComplexI],
      Fin.prod_univ_one, pow_one]
    have hrem : SatakeParitySplit.offDiagRemPoly 2 (![unitComplexI] : Fin (2 / 2) → ℂˣ) = 1 :=
      Finset.prod_eq_one fun u _ ↦ False.elim <| u.2 <| Fin.ext <| by
        have hlt := u.1.2
        have hj := u.1.1.2.isLt
        simp only [Fin.val_rev]
        omega
    rw [hrem, mul_one]
    simp only [cons_val_zero, val_unitComplexI, val_inv_unitComplexI, map_neg, neg_mul,
      sub_neg_eq_add]
    calc
      (1 - Polynomial.C Complex.I * X) * (1 + Polynomial.C Complex.I * X) * (1 - X ^ 2)
          = (1 - (Polynomial.C Complex.I * Polynomial.C Complex.I) * X ^ 2) * (1 - X ^ 2) := by ring
      _ = 1 - X ^ 4 := by
            rw [hI2]
            ring
  have hu2_Lp : localAsaiPlusEuler 2 3 1 ![unitComplexI] = (81 / 80 : ℂ) := by
    rw [localAsaiPlusEuler_def, hu2_p]
    exact inv_eval_q3 (by norm_num [eval_sub, eval_pow, eval_one, eval_X])
  have hu2_Lm : localAsaiMinusEuler 2 3 1 ![unitComplexI] = (81 / 80 : ℂ) := by
    rw [localAsaiMinusEuler_def, unitaryAsaiMinusPoly_eq_comp_neg, hu2_p]
    exact inv_eval_q3 (by norm_num [eval_comp, eval_sub, eval_pow, eval_one, eval_neg, eval_X])
  have hu2_Lrs : localBaseChangeRSEuler 2 3 1 ![unitComplexI] = (6561 / 6400 : ℂ) := by
    rw [(localBaseChangeRSEuler_eq_asai_mul 2 3 1 1 ![unitComplexI]).1, hu2_Lp, hu2_Lm]
    norm_num
  exact ⟨hu1_Lp, hu1_Lm, hu1_Lrs, htemp2, hu2_Lp, hu2_Lrs⟩
/-- Concrete complex local Euler evaluations at $q = 3, s = 1$ for $U(3)$ and $U(4)$. -/
theorem witness_u3_and_u4_complex_q3 :
    IsTemperedSatakeParam 3 ![unitComplexI] ∧
      localAsaiPlusEuler 3 3 1 ![unitComplexI] = (19683 / 13120 : ℂ) ∧
      localAsaiMinusEuler 3 3 1 ![unitComplexI] = (19683 / 26240 : ℂ) ∧
      IsTemperedSatakeParam 4 ![unitComplexI, -1] ∧
      localAsaiPlusEuler 4 3 1 ![unitComplexI, -1] ≠ 0 ∧
      localBaseChangeRSEuler 4 3 1 ![unitComplexI, -1] =
        localAsaiPlusEuler 4 3 1 ![unitComplexI, -1] *
          localAsaiMinusEuler 4 3 1 ![unitComplexI, -1] := by
  have htemp3 : IsTemperedSatakeParam 3 ![unitComplexI] := fun k ↦ by
    fin_cases k
    exact norm_unitComplexI
  let α3 : Fin ((2 * 1 + 1) / 2) → ℂˣ := ![unitComplexI]
  let u01 : {u : SatakeParitySplit.OffDiagUpper 3 // u.1.2 ≠ Fin.rev u.1.1} :=
    ⟨⟨(0, 1), by decide⟩, by decide⟩
  let u12 : {u : SatakeParitySplit.OffDiagUpper 3 // u.1.2 ≠ Fin.rev u.1.1} :=
    ⟨⟨(1, 2), by decide⟩, by decide⟩
  have hI2 : Polynomial.C Complex.I * Polynomial.C Complex.I = (-1 : Polynomial ℂ) := by
    rw [← C_mul, Complex.I_mul_I, map_neg, map_one]
  have hrem3 : SatakeParitySplit.offDiagRemPoly 3 α3 = 1 + X ^ 4 := by
    change (∏ u : {u : SatakeParitySplit.OffDiagUpper 3 // u.1.2 ≠ Fin.rev u.1.1},
        (1 - Polynomial.C (SatakeParitySplit.satakeFrobVec 3 α3 u.1.1.1 *
          SatakeParitySplit.satakeFrobVec 3 α3 u.1.1.2).val * X ^ 2)) = 1 + X ^ 4
    rw [show (Finset.univ : Finset _) = {u01, u12} by decide,
      Finset.prod_pair (by decide : u01 ≠ u12)]
    dsimp only [u01, u12]
    have hf0 : SatakeParitySplit.satakeFrobVec 3 α3 0 = unitComplexI :=
      SatakeParitySplit.satakeFrobVec_of_lt 3 α3 0
    have hf1 : SatakeParitySplit.satakeFrobVec 3 α3 1 = 1 :=
      SatakeParitySplit.satakeFrobVec_odd_mid 1 α3
    have hf2 : SatakeParitySplit.satakeFrobVec 3 α3 2 = unitComplexI⁻¹ :=
      SatakeParitySplit.satakeFrobVec_rev_of_lt 3 α3 0
    rw [hf0, hf1, hf2, mul_one, one_mul, val_unitComplexI, val_inv_unitComplexI, map_neg, neg_mul,
      sub_neg_eq_add]
    calc
      (1 - Polynomial.C Complex.I * X ^ 2) * (1 + Polynomial.C Complex.I * X ^ 2)
          = 1 - (Polynomial.C Complex.I * Polynomial.C Complex.I) * X ^ 4 := by ring
      _ = 1 + X ^ 4 := by
            rw [hI2]
            ring
  have hu3_p : unitaryAsaiPlusPoly 3 α3 = (1 - X) * (1 - X ^ 8) := by
    rw [unitaryAsaiPlusPoly_eq_satakeDiag,
      SatakeParitySplit.revCharPoly_asaiPlus_satakeDiag_odd (C := ℂ) 1 α3,
      Fin.prod_univ_one, hrem3, pow_one]
    simp only [α3, cons_val_zero, val_unitComplexI, val_inv_unitComplexI, map_neg, neg_mul,
      sub_neg_eq_add]
    calc
      (1 - X) * ((1 - Polynomial.C Complex.I * X) * (1 + Polynomial.C Complex.I * X)) *
          ((1 - X ^ 2) * (1 + X ^ 4))
          = (1 - X) * (1 - (Polynomial.C Complex.I * Polynomial.C Complex.I) * X ^ 2) *
              ((1 - X ^ 2) * (1 + X ^ 4)) := by ring
      _ = (1 - X) * (1 - X ^ 8) := by
            rw [hI2]
            ring
  have hu3_Lp : localAsaiPlusEuler 3 3 1 α3 = (19683 / 13120 : ℂ) := by
    rw [localAsaiPlusEuler_def, hu3_p]
    exact inv_eval_q3 (by norm_num [eval_mul, eval_sub, eval_pow, eval_one, eval_X])
  have hu3_Lm : localAsaiMinusEuler 3 3 1 α3 = (19683 / 26240 : ℂ) := by
    rw [localAsaiMinusEuler_def, unitaryAsaiMinusPoly_eq_comp_neg, hu3_p]
    exact inv_eval_q3 (by norm_num [eval_comp, eval_mul, eval_sub, eval_pow, eval_one, eval_neg,
      eval_X])
  have htemp4 : IsTemperedSatakeParam 4 ![unitComplexI, -1] := fun k ↦ by
    fin_cases k
    · exact norm_unitComplexI
    · simp
  have hdiff4 := differentiableOn_localAsai_and_rs_of_tempered 4 (by norm_num : (1 : ℝ) < 3) htemp4
  exact ⟨htemp3, hu3_Lp, hu3_Lm, htemp4, (hdiff4.2.2.2 1 (by norm_num)).1,
    (localBaseChangeRSEuler_eq_asai_mul 4 3 1 1 ![unitComplexI, -1]).1⟩

/-- Nontrivial signed-permutation witnesses in $W_0(2)$ acting on $\alpha = (2, 3) \in
(\mathbb{Q}^\times)^2$ for $U(4)$ and $U(5)$. -/
theorem witness_weyl_w0_two_reflections_rat :
    let α : Fin 2 → ℚˣ := ![SatakeBaseChange.twoUnitQ, SatakeBaseChange.threeUnitQ]
    let w₁ : RelativeWeylInvariant.HyperoctahedralWeyl 2 := ⟨Equiv.swap 0 1, ![true, false]⟩
    let w₂ : RelativeWeylInvariant.HyperoctahedralWeyl 2 := RelativeWeylInvariant.coordSignFlip 0
    (w₁ • α) 0 = (SatakeBaseChange.threeUnitQ)⁻¹ ∧
      (w₁ • α) ≠ α ∧
      (w₂ • α) ≠ α ∧
      unitaryAsaiPlusPoly 4 (w₁ • α) = unitaryAsaiPlusPoly 4 α ∧
      unitaryAsaiMinusPoly 4 (w₂ • α) = unitaryAsaiMinusPoly 4 α ∧
      unitaryAsaiPlusPoly 5 (w₁ • α) = unitaryAsaiPlusPoly 5 α := by
  let α : Fin 2 → ℚˣ := ![SatakeBaseChange.twoUnitQ, SatakeBaseChange.threeUnitQ]
  let w₁ : RelativeWeylInvariant.HyperoctahedralWeyl 2 := ⟨Equiv.swap 0 1, ![true, false]⟩
  let w₂ : RelativeWeylInvariant.HyperoctahedralWeyl 2 := RelativeWeylInvariant.coordSignFlip 0
  have hw1_0 : (w₁ • α) 0 = (SatakeBaseChange.threeUnitQ)⁻¹ := by
    rw [smul_satake_apply, show (Equiv.swap (0 : Fin 2) 1)⁻¹ 0 = 1 by decide]
    rfl
  have hw1_ne : (w₁ • α) ≠ α := fun heq ↦ by
    have h0 := congrArg (fun f : Fin 2 → ℚˣ ↦ (f 0 : ℚ)) heq
    rw [hw1_0] at h0
    norm_num [show ((SatakeBaseChange.threeUnitQ⁻¹ : ℚˣ) : ℚ) = 1 / 3 from rfl,
      show (α 0 : ℚ) = 2 from rfl] at h0
  have hw2_ne : (w₂ • α) ≠ α := fun heq ↦ by
    have h0 := congrArg (fun f : Fin 2 → ℚˣ ↦ (f 0 : ℚ)) heq
    have hw2_0 : (w₂ • α) 0 = (SatakeBaseChange.twoUnitQ)⁻¹ := rfl
    rw [hw2_0] at h0
    change (1 / 2 : ℚ) = 2 at h0
    norm_num at h0
  exact ⟨hw1_0, hw1_ne, hw2_ne, unitaryAsaiPlusPoly_weyl_invariant 4 w₁ α,
    unitaryAsaiMinusPoly_weyl_invariant 4 w₂ α, unitaryAsaiPlusPoly_weyl_invariant 5 w₁ α⟩
/-- Concrete witnesses for symmetric/exterior Euler factors and `rotMat2` at $q = 3, s = 1$. -/
theorem witness_untwisted_symm_ext_and_rotMat2_q3 :
    localSymmSqEuler 3 1 (![Complex.I, -Complex.I] : Fin 2 → ℂ) = (27 / 32 : ℂ) ∧
      localExtSqEuler 3 1 (![Complex.I, -Complex.I] : Fin 2 → ℂ) = (3 / 2 : ℂ) ∧
      localTwistedSymmSqEuler 3 1 (![Complex.I, -Complex.I] : Fin 2 → ℂ) = (27 / 16 : ℂ) ∧
      localTwistedExtSqEuler 3 1 (![Complex.I, -Complex.I] : Fin 2 → ℂ) = (3 / 4 : ℂ) ∧
      localExtSqEuler 3 1 (![(1 : ℂ), -1] : Fin 2 → ℂ) = (3 / 4 : ℂ) ∧
      QuadraticEulerIdentity.revCharPoly
          (QuadraticEulerIdentity.twistedAsaiOp
            (GoldbergEllipticBlock.rotMat2 ℂ) (GoldbergEllipticBlock.rotMat2 ℂ)) =
        (1 - X) * (1 + X) ^ 3 := by
  obtain ⟨hext, hsymm, _⟩ := GoldbergEllipticBlock.witness_symmExt_poly_complex_two
  have hext2 : SymmetricExteriorSplit.extSqPoly (![(1 : ℂ), -1] : Fin 2 → ℂ) = 1 + X := by
    rw [SymmetricExteriorSplit.extSqPoly_eq_prod,
      show SymmetricExteriorSplit.offDiagPairs 2 = {(0, 1)} by decide, Finset.prod_singleton]
    simp [sub_neg_eq_add]
  have h3_inv : ((3 : ℝ) : ℂ) ^ (-(1 : ℂ)) = (1 / 3 : ℂ) :=
    QuadraticEulerIdentity.inertParam_three_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [localSymmSqEuler_apply, hsymm, h3_inv]
    norm_num [eval_mul, eval_pow, eval_add, eval_sub, eval_one, eval_X]
  · rw [localExtSqEuler_apply, hext, h3_inv]
    norm_num [eval_sub, eval_one, eval_X]
  · rw [localTwistedSymmSqEuler_apply, hsymm, h3_inv]
    norm_num [eval_mul, eval_pow, eval_add, eval_sub, eval_one, eval_X]
  · rw [localTwistedExtSqEuler_apply, hext, h3_inv]
    norm_num [eval_sub, eval_one, eval_X]
  · rw [localExtSqEuler_apply, hext2, h3_inv]
    norm_num [eval_add, eval_one, eval_X]
  · rw [← eulerDetPoly_asaiPlusEnd_eq_revCharPoly]
    exact GoldbergEllipticBlock.eulerDetPoly_asaiPlus_rotMat2 ℂ

/-- Non-tempered Arthur-type Satake unit $\alpha_0 = q^{1/2} \in \mathbb{C}^\times$ ($q > 0$). -/
noncomputable def arthurSatakeUnit (q : ℝ) (hq : 0 < q) : ℂˣ where
  val := ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  inv := ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  val_inv := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hq]
    norm_num
  inv_val := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hq]
    norm_num
@[simp] theorem val_arthurSatakeUnit (q : ℝ) (hq : 0 < q) :
    (arthurSatakeUnit q hq : ℂ) = ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) := rfl
theorem norm_arthurSatakeUnit {q : ℝ} (hq : 0 < q) :
    ‖(arthurSatakeUnit q hq : ℂ)‖ = q ^ (1 / 2 : ℝ) := by
  rw [val_arthurSatakeUnit, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]

/-- Non-tempered Arthur parameter sharpness: $|\alpha_0| = q^{1/2}$ produces a pole at $s = 1 / 2$
in the open right half-plane $\mathrm{Re}(s) > 0$. -/
theorem sharpness_nontempered_arthur_half_pole {q : ℝ} (hq : 1 < q) :
    let hq0 : 0 < q := zero_lt_one.trans hq
    let α : Fin (2 / 2) → ℂˣ := ![arthurSatakeUnit q hq0]
    ‖(α 0 : ℂ)‖ = q ^ (1 / 2 : ℝ) ∧
      ¬ IsTemperedSatakeParam 2 α ∧
      (1 / 2 : ℂ).re = 1 / 2 ∧
      (unitaryAsaiPlusPoly 2 α).eval ((q : ℂ) ^ (-(1 / 2 : ℂ))) = 0 ∧
      (unitaryRankinSelbergPoly 2 α).eval ((q : ℂ) ^ (-(2 * (1 / 2 : ℂ)))) = 0 ∧
      (arthurSatakeUnit 9 (by norm_num) : ℂ) = 3 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let α : Fin (2 / 2) → ℂˣ := ![arthurSatakeUnit q hq0]
  have hnorm : ‖(α 0 : ℂ)‖ = q ^ (1 / 2 : ℝ) := norm_arthurSatakeUnit hq0
  have hgt1 : 1 < q ^ (1 / 2 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  have hnot_temp : ¬ IsTemperedSatakeParam 2 α := fun ht ↦ by
    have h1 := ht 0
    rw [hnorm] at h1
    linarith
  have hcpow_half : (q : ℂ) ^ (-(1 / 2 : ℂ)) = ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hq0.le]
  have hcancel : 1 - (arthurSatakeUnit q hq0 : ℂ) * (q : ℂ) ^ (-(1 / 2 : ℂ)) = 0 := by
    rw [val_arthurSatakeUnit, hcpow_half, ← Complex.ofReal_mul, ← Real.rpow_add hq0]
    norm_num
  have hp0 : (unitaryAsaiPlusPoly 2 α).eval ((q : ℂ) ^ (-(1 / 2 : ℂ))) = 0 := by
    rw [unitaryAsaiPlusPoly_eq_satakeDiag,
      SatakeParitySplit.revCharPoly_asaiPlus_satakeDiag_even (C := ℂ) 1 α, Fin.prod_univ_one]
    simp only [α, cons_val_zero, eval_mul, eval_sub, eval_one, eval_C, eval_X]
    rw [hcancel, zero_mul, zero_mul]
  have hrs0 : (unitaryRankinSelbergPoly 2 α).eval ((q : ℂ) ^ (-(2 * (1 / 2 : ℂ)))) = 0 := by
    have hsq : ((q : ℂ) ^ (-(1 / 2 : ℂ))) ^ 2 = (q : ℂ) ^ (-(2 * (1 / 2 : ℂ))) :=
      (QuadraticEulerIdentity.inertParam_two_mul q (1 / 2 : ℂ)).symm
    have hpoly := congrArg (eval ((q : ℂ) ^ (-(1 / 2 : ℂ))))
      (unitaryAsai_mul_eq_rankinSelberg_comp_sq 2 α)
    rw [eval_mul, eval_comp, eval_pow, eval_X, hsq, hp0, zero_mul] at hpoly
    exact hpoly.symm
  have h9 : (arthurSatakeUnit 9 (by norm_num) : ℂ) = 3 := by
    rw [val_arthurSatakeUnit, show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  exact ⟨hnorm, hnot_temp, by norm_num, hp0, hrs0, h9⟩

/-- Unified fourfold sharpness suite across conjugate-self-duality, inert norm $q_E = q^2$,
unit-circle temperedness, and characteristic-$2$ breakdown. -/
theorem asai_sharpness_fourfold_suite :
    (let g₁ : GeneralLinearGroup (Fin 1) ℚ :=
        ConjugateSelfDual.diagGL (fun _ ↦ ConjugateSelfDual.ratUnitTwo)
      let g₂ : GeneralLinearGroup (Fin 1) ℚ := 1
      ¬ ConjugateSelfDual.IsConjugateSelfDualPair g₁ g₂ ∧
        ConjugateSelfDual.revCharPoly (ConjugateSelfDual.asaiPlus g₁ g₂).val *
            ConjugateSelfDual.revCharPoly (ConjugateSelfDual.asaiMinus g₁ g₂).val ≠
          (ConjugateSelfDual.revCharPoly
            (kroneckerMap (· * ·) (g₁ * g₂).val
              (ConjugateSelfDual.contragredientGL (g₁ * g₂)).val)).comp (X ^ 2)) ∧
    (((unitaryRankinSelbergPoly 1 (Fin.elim0 : Fin (1 / 2) → ℂˣ)).eval
          (((3 : ℝ) : ℂ) ^ (-(1 : ℂ))))⁻¹ ≠
        localAsaiPlusEuler 1 3 1 Fin.elim0 * localAsaiMinusEuler 1 3 1 Fin.elim0 ∧
      QuadraticEulerIdentity.localEuler 3 1
          (kroneckerMap (· * ·) ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)
            ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1)) ≠
        QuadraticEulerIdentity.localEuler 3 1
            (QuadraticEulerIdentity.twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) *
          QuadraticEulerIdentity.localEuler 3 1
            (-QuadraticEulerIdentity.twistedAsaiOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 1)) ∧
    ((unitaryAsaiPlusPoly 2 (![arthurSatakeUnit 3 (by norm_num)] : Fin (2 / 2) → ℂˣ)).eval
        (((3 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) = 0) ∧
    (SymmetricExteriorSplit.symmMatSubmodule 2 (ZMod 2) =
        SymmetricExteriorSplit.skewMatSubmodule 2 (ZMod 2) ∧
      SymmetricExteriorSplit.symmMatSubmodule 2 (ZMod 2) ⊓
          SymmetricExteriorSplit.skewMatSubmodule 2 (ZMod 2) ≠ ⊥ ∧
      TwistedTensorRep.asaiPlusRep 2 (ZMod 2) = TwistedTensorRep.asaiMinusRep 2 (ZMod 2) ∧
      ¬ AsaiCharPoly.IsEquivLGroupRep
          (TwistedTensorRep.asaiPlusRep 2 ℚ) (TwistedTensorRep.asaiMinusRep 2 ℚ)) := by
  refine ⟨⟨ConjugateSelfDual.not_isConjugateSelfDualPair_rat_counterexample,
      ConjugateSelfDual.nonConjugateSelfDual_rat_counterexample.2.2.2.2.2.2⟩,
    ⟨?_, QuadraticEulerIdentity.localEuler_unsquared_ne_asai_product_q3_s1⟩,
    (sharpness_nontempered_arthur_half_pole (q := 3) (by norm_num)).2.2.2.1,
    ⟨GoldbergEllipticBlock.symmMatSubmodule_eq_skewMatSubmodule_zmod_two 2,
      GoldbergEllipticBlock.inf_symm_skew_zmod_two_ne_bot,
      AsaiCharPoly.asaiPlusRep_eq_asaiMinusRep_zmod_two 2,
      AsaiCharPoly.not_isEquivLGroupRep_asaiPlus_asaiMinus_of_charZero (by decide) ℚ⟩⟩
  have hrs1 : unitaryRankinSelbergPoly 1 (Fin.elim0 : Fin (1 / 2) → ℂˣ) = 1 - X := by
    rw [unitaryRankinSelbergPoly_def]
    exact ConjugateSelfDual.revCharPoly_rankinSelberg_fin_one _
  have h3_inv : ((3 : ℝ) : ℂ) ^ (-(1 : ℂ)) = (1 / 3 : ℂ) :=
    QuadraticEulerIdentity.inertParam_three_one
  have hq3 := witness_u1_and_u2_complex_q3
  rw [hrs1, h3_inv, hq3.1, hq3.2.1]
  simp
  norm_num

end ConcreteWitnessesAndSharpness

end AsaiTensorFactorization

end
