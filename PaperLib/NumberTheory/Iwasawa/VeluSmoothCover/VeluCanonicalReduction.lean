/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.VeluSmoothCover.VeluFrobeniusLifting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm

/-!
# Canonical Characteristic-`p` Frobenius Branch Valuation Integrality

Over a valuation subring `O` of an algebraically closed characteristic-zero field `K` with ordinary
characteristic-`p` reduction `W_k`, this module proves `velu_integral_canonical`: the canonical
subgroup Velu `p`-isogeny `φ₀ : W_K → E₀_K` reduces to relative Frobenius `F_p` on all `K`-points
(via its non-canonical dual `ψ = φ₀.dual` reducing to `V_p` and `p`-divisibility of `W_K(K)`),
forcing its denominator and numerator polynomials to lift to `O[X]` with `IsUnit (F_O.eval 0)`,
`F_O ≡ 1`, `N_{x,O} ≡ X^p`, and `N_{y1,O} Y + N_{y0,O} ≡ Y^p` in `W_k.toAffine.CoordinateRing`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

open scoped BigOperators WeierstrassCurve

namespace PaperLib.NumberTheory.Iwasawa.VeluSmoothCover

/-! ### Section 1: Canonical Characteristic-`p` Frobenius Branch Integrality -/

section CanonicalValuationIntegrality

/-- **Canonical Frobenius-branch valuation integrality & mod-`𝔪_O` congruence**:
over an algebraically closed characteristic-zero valued field `K` with valuation subring `O` and
algebraically closed residue field `k` of characteristic `p`, suppose `W_O = tateNormalForm aO bO`
and `E₀_O = tateNormalForm a₀O b₀O` are good-reduction curves (`IsUnit bO`, `IsUnit b₀O`) with
ordinary reduction `W_k`, Frobenius-twisted reduction `π a₀O = (π aO)^p`, `π b₀O = (π bO)^p`, and
exact `L`-torsion marked points (`4 ≤ L`, `Nat.Coprime L p`). If `C ≤ W_K[p]` is the canonical
subgroup (`C ⊆ ker red`), `V_K` puts `(veluCurve W_K C, φ_velu(P_K))` into Tate normal form
`(E₀_K, (0, 0))`, and the dual isogeny `φ.dual` has non-canonical kernel (mapping bijectively onto
`E₀_k[p]`), then `(F_C, N_x, N_{y,1}, N_{y,0})` lifts to `O[X]` with `IsUnit (F_O.eval 0)`,
`F_O ≡ 1`, `N_{x,O} ≡ X^p`, and `N_{y1,O} Y + N_{y0,O} ≡ Y^p` in `W_k.toAffine.CoordinateRing`. -/
theorem velu_integral_canonical {K Γ₀ : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    {L p : ℕ} [NeZero L] (h4 : 4 ≤ L) [hp : Fact p.Prime] (hcop : Nat.Coprime L p)
    [CharP (ResidueField v.valuationSubring) p]
    (aO bO a₀O b₀O : v.valuationSubring)
    (hWO : (WeierstrassCurve.tateNormalForm aO bO).IsElliptic)
    (hE₀O : (WeierstrassCurve.tateNormalForm a₀O b₀O).IsElliptic)
    (hbO : IsUnit bO) (hb₀O : IsUnit b₀O)
    (hE₀k_frob : residue v.valuationSubring a₀O = residue v.valuationSubring aO ^ p ∧
      residue v.valuationSubring b₀O = residue v.valuationSubring bO ^ p)
    (hWk_ord : ((WeierstrassCurve.tateNormalForm aO bO).map
      (residue v.valuationSubring)).IsOrdinary p)
    (C : AddSubgroup
      (((WeierstrassCurve.tateNormalForm aO bO).baseChange K).toAffine⁄K).toAffine.Point)
    [Finite C] (hC_card : Nat.card C = p)
    (hC_can : ∀ Q ∈ C,
      integralReductionHom v (WeierstrassCurve.tateNormalForm aO bO)
        ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
          ((WeierstrassCurve.tateNormalForm aO bO).baseChange K).toAffine).symm Q) = 0)
    (hLP_K :
      let W_O := WeierstrassCurve.tateNormalForm aO bO
      have hbK : (bO : K) ≠ 0 := (hbO.map (algebraMap v.valuationSubring K)).ne_zero
      have hWK_tate : W_O.baseChange K = WeierstrassCurve.tateNormalForm (aO : K) (bO : K) :=
        WeierstrassCurve.map_tateNormalForm aO bO (algebraMap v.valuationSubring K)
      let P_K : (W_O.baseChange K).toAffine.Point :=
        .some 0 0 (hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK)
      L • P_K = 0)
    (hPk_ord :
      let W_O := WeierstrassCurve.tateNormalForm aO bO
      have hbK : (bO : K) ≠ 0 := (hbO.map (algebraMap v.valuationSubring K)).ne_zero
      have hWK_tate : W_O.baseChange K = WeierstrassCurve.tateNormalForm (aO : K) (bO : K) :=
        WeierstrassCurve.map_tateNormalForm aO bO (algebraMap v.valuationSubring K)
      let P_K : (W_O.baseChange K).toAffine.Point :=
        .some 0 0 (hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK)
      addOrderOf (integralReductionHom v W_O P_K) = L)
    (hP₀k_ord :
      let E₀_O := WeierstrassCurve.tateNormalForm a₀O b₀O
      have hb₀K : (b₀O : K) ≠ 0 := (hb₀O.map (algebraMap v.valuationSubring K)).ne_zero
      have hE₀K_tate : E₀_O.baseChange K = WeierstrassCurve.tateNormalForm (a₀O : K) (b₀O : K) :=
        WeierstrassCurve.map_tateNormalForm a₀O b₀O (algebraMap v.valuationSubring K)
      let P₀_K : (E₀_O.baseChange K).toAffine.Point :=
        .some 0 0 (hE₀K_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (a₀O : K) hb₀K)
      addOrderOf (integralReductionHom v E₀_O P₀_K) = L)
    (V_K : VariableChange K)
    (hV_pt :
      let W_O := WeierstrassCurve.tateNormalForm aO bO
      let E₀_O := WeierstrassCurve.tateNormalForm a₀O b₀O
      have hbK : (bO : K) ≠ 0 := (hbO.map (algebraMap v.valuationSubring K)).ne_zero
      have hb₀K : (b₀O : K) ≠ 0 := (hb₀O.map (algebraMap v.valuationSubring K)).ne_zero
      have hWK_tate : W_O.baseChange K = WeierstrassCurve.tateNormalForm (aO : K) (bO : K) :=
        WeierstrassCurve.map_tateNormalForm aO bO (algebraMap v.valuationSubring K)
      have hE₀K_tate : E₀_O.baseChange K = WeierstrassCurve.tateNormalForm (a₀O : K) (b₀O : K) :=
        WeierstrassCurve.map_tateNormalForm a₀O b₀O (algebraMap v.valuationSubring K)
      let P_K : (W_O.baseChange K).toAffine.Point :=
        .some 0 0 (hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK)
      let P₀_K : (E₀_O.baseChange K).toAffine.Point :=
        .some 0 0 (hE₀K_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (a₀O : K) hb₀K)
      V_K • (⟨WeierstrassCurve.Affine.veluCurve (W_O.baseChange K).toAffine C,
          (WeierstrassCurve.Affine.veluIsogeny (W_O.baseChange K).toAffine C).toPointHom P_K⟩ :
        PointedWeierstrassCurve K) = ⟨E₀_O.baseChange K, P₀_K⟩)
    (hψ_bij :
      let W_O := WeierstrassCurve.tateNormalForm aO bO
      let E₀_O := WeierstrassCurve.tateNormalForm a₀O b₀O
      let φ : TauCeti.Isogeny (W_O.baseChange K).toAffine (E₀_O.baseChange K).toAffine :=
        (TauCeti.Isogeny.variableChangeIsogeny V_K
          (congrArg WeierstrassCurve.toAffine (congrArg PointedWeierstrassCurve.curve hV_pt))).comp
          (WeierstrassCurve.Affine.veluIsogeny (W_O.baseChange K).toAffine C)
      let E₀_K := (E₀_O.baseChange K).toAffine
      let E₀_k := ((integralModel v.valuationSubring E₀_K).map
        (residue v.valuationSubring)).toAffine
      Set.BijOn (integralReductionHom v E₀_O)
        ((φ.dual.ker.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf E₀_K).toAddMonoidHom :
          AddSubgroup E₀_K.Point) : Set E₀_K.Point)
        (AddSubgroup.torsionBy E₀_k.Point (p : ℤ) : Set E₀_k.Point))
    (N_x N_y1 N_y0 : K[X])
    (hNx_monic : N_x.Monic) (hNx_deg : N_x.natDegree = p)
    (hNy1_deg : N_y1.natDegree < 2 * p) (hNy0_deg : N_y0.natDegree < 2 * p)
    (hPres :
      let W_O := WeierstrassCurve.tateNormalForm aO bO
      let E₀_O := WeierstrassCurve.tateNormalForm a₀O b₀O
      VeluRationalPres (W_O.baseChange K) (E₀_O.baseChange K) C V_K
        (congrArg PointedWeierstrassCurve.curve hV_pt)
        (veluDenomPoly (W_O.baseChange K) C V_K) N_x N_y1 N_y0) :
    let O := v.valuationSubring
    let π := residue O
    let ι := algebraMap O K
    let W_O := WeierstrassCurve.tateNormalForm aO bO
    let W_k := W_O.map π
    ∃ (F_O N_xO N_y1O N_y0O : Polynomial O),
      F_O.map ι = veluDenomPoly (W_O.baseChange K) C V_K ∧
      IsUnit (F_O.eval 0) ∧
      N_xO.map ι = N_x ∧
      N_y1O.map ι = N_y1 ∧
      N_y0O.map ι = N_y0 ∧
      F_O.map π = 1 ∧
      N_xO.map π = Polynomial.X ^ p ∧
      algebraMap (ResidueField O)[X] W_k.toAffine.CoordinateRing (N_y1O.map π) *
          AdjoinRoot.root W_k.toAffine.polynomial +
        algebraMap (ResidueField O)[X] W_k.toAffine.CoordinateRing (N_y0O.map π) =
          AdjoinRoot.root W_k.toAffine.polynomial ^ p := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  intro O π ι W_O W_k
  let k := ResidueField O
  have _ : ExpChar k p := .prime hp.out
  let E₀_O := WeierstrassCurve.tateNormalForm a₀O b₀O
  let W_K := W_O.baseChange K
  let E₀_K := E₀_O.baseChange K
  have hmodW : integralModel O W_K.toAffine = W_O :=
    integralModel_baseChange_self (R := O) (K := K) W_O
  have hmodE : integralModel O E₀_K.toAffine = E₀_O :=
    integralModel_baseChange_self (R := O) (K := K) E₀_O
  have _ : WeierstrassCurve.IsIntegral O W_K.toAffine := ⟨W_O, rfl⟩
  have _ : WeierstrassCurve.IsIntegral O E₀_K.toAffine := ⟨E₀_O, rfl⟩
  have _ : (integralModel O W_K.toAffine).IsElliptic := hmodW.symm ▸ hWO
  have _ : (integralModel O E₀_K.toAffine).IsElliptic := hmodE.symm ▸ hE₀O
  let W_k' := (integralModel O W_K.toAffine).map π
  let E₀_k' := (integralModel O E₀_K.toAffine).map π
  have hWk'_eq : W_k' = W_k := congrArg (·.map π) hmodW
  have hE₀k'_eq : E₀_k' = E₀_O.map π := congrArg (·.map π) hmodE
  have hE₀k_eq_frob : E₀_k' = W_k'.map (frobenius k p) := by
    rw [hE₀k'_eq, hWk'_eq]
    dsimp only [W_k, W_O, E₀_O]
    rw [WeierstrassCurve.map_tateNormalForm, WeierstrassCurve.map_tateNormalForm,
      WeierstrassCurve.map_tateNormalForm, hE₀k_frob.1, hE₀k_frob.2]
    rfl
  have hbK : (bO : K) ≠ 0 := (hbO.map ι).ne_zero
  have hb₀K : (b₀O : K) ≠ 0 := (hb₀O.map ι).ne_zero
  have hbπ : π bO ≠ 0 := (hbO.map π).ne_zero
  have hb₀π : π b₀O ≠ 0 := (hb₀O.map π).ne_zero
  have hWK_tate : W_K = WeierstrassCurve.tateNormalForm (aO : K) (bO : K) :=
    WeierstrassCurve.map_tateNormalForm aO bO ι
  have hE₀K_tate : E₀_K = WeierstrassCurve.tateNormalForm (a₀O : K) (b₀O : K) :=
    WeierstrassCurve.map_tateNormalForm a₀O b₀O ι
  have hWk'_tate : W_k' = WeierstrassCurve.tateNormalForm (π aO) (π bO) := by
    rw [hWk'_eq]; dsimp only [W_k, W_O]; rw [WeierstrassCurve.map_tateNormalForm]
  have hE₀k'_tate : E₀_k' = WeierstrassCurve.tateNormalForm (π a₀O) (π b₀O) := by
    rw [hE₀k'_eq]; dsimp only [E₀_O]; rw [WeierstrassCurve.map_tateNormalForm]
  let P_K : W_K.toAffine.Point :=
    .some 0 0 (hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK)
  let P₀_K : E₀_K.toAffine.Point :=
    .some 0 0 (hE₀K_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (a₀O : K) hb₀K)
  let P_k : W_k'.toAffine.Point := integralReductionHom v W_O P_K
  let P₀_k : E₀_k'.toAffine.Point := integralReductionHom v E₀_O P₀_K
  have hPk_ord' : addOrderOf P_k = L := hPk_ord
  have hP₀k_ord' : addOrderOf P₀_k = L := hP₀k_ord
  have hLP_K' : L • P_K = 0 := hLP_K
  let eW := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_K.toAffine
  let eE₀ := WeierstrassCurve.Affine.Point.equivBaseChangeSelf E₀_K.toAffine
  let eE₀k := WeierstrassCurve.Affine.Point.equivBaseChangeSelf E₀_k'.toAffine
  -- 1. Identify the dual isogeny `ψ = φ.dual` mod `𝔪_O` with Verschiebung `V_p'`.
  have hV_curve : V_K • WeierstrassCurve.Affine.veluCurve W_K.toAffine C = E₀_K :=
    congrArg PointedWeierstrassCurve.curve hV_pt
  let φ : TauCeti.Isogeny W_K.toAffine E₀_K.toAffine :=
    (TauCeti.Isogeny.variableChangeIsogeny V_K (congrArg WeierstrassCurve.toAffine hV_curve)).comp
      (WeierstrassCurve.Affine.veluIsogeny W_K.toAffine C)
  have _ : CharZero W_K.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap K W_K.toAffine.FunctionField).injective
  have _ : Algebra.IsSeparable φ.fieldPullback.fieldRange W_K.toAffine.FunctionField :=
    inferInstance
  have hφ_deg : φ.degree = p := by
    rw [TauCeti.Isogeny.degree_comp, TauCeti.Isogeny.degree_variableChangeIsogeny, one_mul,
      WeierstrassCurve.Affine.degree_veluIsogeny, hC_card]
  have hφ_pt : (TauCeti.Isogeny.Hom.ofIsogeny φ).pointMap P_K = P₀_K := by
    dsimp only [φ]
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
      pointMap_variableChangeIsogeny V_K hV_curve,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
    have hcast : ∀ {X₁ X₂ : PointedWeierstrassCurve K} (h : X₁ = X₂),
        cast (congrArg (fun E : WeierstrassCurve K ↦ E.toAffine.Point)
          (congrArg PointedWeierstrassCurve.curve h)) X₁.point = X₂.point := by
      rintro _ _ rfl; rfl
    exact hcast hV_pt
  let ψ : TauCeti.Isogeny E₀_K.toAffine W_K.toAffine := φ.dual
  have _ : CharZero E₀_K.toAffine.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap K E₀_K.toAffine.FunctionField).injective
  have _ : Algebra.IsSeparable ψ.fieldPullback.fieldRange E₀_K.toAffine.FunctionField :=
    inferInstance
  have hψ_deg : ψ.degree = p := by rw [TauCeti.Isogeny.degree_dual, hφ_deg]
  have hψ_card : Nat.card ψ.ker = p := by rw [TauCeti.Isogeny.card_ker_eq_degree ψ, hψ_deg]
  have _ : Finite ψ.ker := Nat.finite_of_card_ne_zero (by rw [hψ_card]; exact hp.out.ne_zero)
  let _ : Fintype ψ.ker := Fintype.ofFinite ψ.ker
  obtain ⟨U, ⟨hU_curve, hU_comp⟩, -⟩ :=
    TauCeti.Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
      (φ := WeierstrassCurve.Affine.veluIsogeny E₀_K.toAffine ψ.ker) (ψ := ψ)
      (by rw [WeierstrassCurve.Affine.ker_veluIsogeny, WeierstrassCurve.Affine.degree_veluIsogeny])
      (hψ_card.trans hψ_deg.symm) (WeierstrassCurve.Affine.ker_veluIsogeny _ _)
  let C_k : AddSubgroup (E₀_k'.toAffine⁄k).toAffine.Point :=
    (AddSubgroup.torsionBy E₀_k'.toAffine.Point (p : ℤ)).map eE₀k.toAddMonoidHom
  have hCk_comap : C_k.comap eE₀k.toAddMonoidHom = AddSubgroup.torsionBy E₀_k'.toAffine.Point
      (p : ℤ) := by ext x; simp [C_k]
  have hWk'_ord : W_k'.IsOrdinary p := hWk'_eq.symm ▸ hWk_ord
  have hE₀k'_ord : E₀_k'.IsOrdinary p := by
    rw [WeierstrassCurve.isOrdinary_iff_height_formalGroup_eq_one] at hWk'_ord ⊢
    rw [hE₀k_eq_frob, WeierstrassCurve.map_formalGroup, FormalGroup.height_map]
    exact hWk'_ord
  have hCk_card : Nat.card C_k = p := by
    have h1 := natCard_torsionBy_pow_of_isOrdinary E₀_k' hE₀k'_ord (r := 1) one_ne_zero
    rw [pow_one] at h1
    let e : AddSubgroup.torsionBy E₀_k'.toAffine.Point (p : ℤ) ≃ C_k :=
      { toFun := fun x ↦ ⟨eE₀k x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨eE₀k.symm y.1, by rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (eE₀k.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eE₀k.apply_symm_apply y.1) }
    rw [← Nat.card_congr e, h1]
  have _ : Finite C_k := Nat.finite_of_card_ne_zero (by rw [hCk_card]; exact hp.out.ne_zero)
  let _ : Fintype C_k := Fintype.ofFinite C_k
  have hψ_bij' : Set.BijOn (integralReductionHom v E₀_O)
      ((ψ.ker.comap eE₀.toAddMonoidHom : AddSubgroup E₀_K.toAffine.Point) : Set _)
      ((C_k.comap eE₀k.toAddMonoidHom : AddSubgroup E₀_k'.toAffine.Point) : Set _) := by
    simpa only [hCk_comap] using hψ_bij
  obtain ⟨W'_O, hW'_O_ell, hW'_K, hW'_k⟩ :=
    veluCurve_noncanonical_reduction v E₀_O ψ.ker C_k hψ_bij'
  let m : ℕ := (ZMod.unitOfCoprime p hcop.symm)⁻¹.val.val
  have hm : m * p ≡ 1 [MOD L] := by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast [m]; simp [ZMod.coe_unitOfCoprime]
  have hmp_nsmul : ∀ {G : Type _} [AddCommGroup G] {Q : G}, L • Q = 0 → (m * p) • Q = Q := by
    intro G _ Q hLQ
    obtain ⟨q, hq⟩ := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hm.symm)
    push_cast at hq
    have heq : ((m * p : ℕ) : ℤ) = 1 + (L : ℤ) * q := by push_cast; linarith
    rw [← natCast_zsmul, heq, add_zsmul, one_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hLQ,
      smul_zero, add_zero]
  have hmP₀k_not : eE₀k (integralReductionHom v E₀_O (m • P₀_K)) ∉ C_k := fun hmem ↦ by
    have hpm : p • (m • P₀_k) = 0 := by
      have h1 : p • integralReductionHom v E₀_O (m • P₀_K) = 0 :=
        AddSubgroup.torsionBy.nsmul_iff.mp (hCk_comap ▸ hmem)
      simpa only [map_nsmul] using h1
    rw [smul_smul, mul_comm,
      hmp_nsmul (Q := P₀_k) (by rw [← hP₀k_ord']; exact addOrderOf_nsmul_eq_zero _)] at hpm
    have := hP₀k_ord'; rw [hpm, addOrderOf_zero] at this; omega
  obtain ⟨xMO, yMO, hxMK, hyMK, hxMπ, hyMπ⟩ :=
    veluImage_noncanonical_reduction v E₀_O ψ.ker C_k hψ_bij' (m • P₀_K) hmP₀k_not
  have hU_pt : U • (⟨WeierstrassCurve.Affine.veluCurve E₀_K.toAffine ψ.ker,
      (WeierstrassCurve.Affine.veluIsogeny E₀_K.toAffine ψ.ker).toPointHom (m • P₀_K)⟩ :
        PointedWeierstrassCurve K) = ⟨W_K, P_K⟩ := by
    refine PointedWeierstrassCurve.ext_cast hU_curve ?_
    have h1 := congrArg (fun f : TauCeti.Isogeny E₀_K.toAffine W_K.toAffine ↦
      (TauCeti.Isogeny.Hom.ofIsogeny f).pointMap (m • P₀_K)) hU_comp
    have hψ_pt : (TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap P₀_K = p • P_K := by
      rw [← hφ_pt, TauCeti.Isogeny.pointMap_dual_pointMap, hφ_deg]
    have hψ_m : (TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap (m • P₀_K) = (m * p) • P_K := by
      rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ, map_nsmul,
        ← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ, hψ_pt, smul_smul]
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
      pointMap_variableChangeIsogeny U hU_curve,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom, hψ_m,
      hmp_nsmul (Q := P_K) hLP_K'] at h1
    exact h1
  -- Lift `U` to `U_O : VariableChange O` and match `ψ_k = U_k ∘ veluIsogeny` with `V_p'`.
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hm
    have h01 := Nat.ModEq.eq_of_lt_of_lt hm (by omega) (by omega)
    omega
  have hmP₀k_ord : addOrderOf (integralReductionHom v E₀_O (m • P₀_K)) = L := by
    rw [map_nsmul]
    have hm_cop : Nat.Coprime m L := by
      have h1 : (m * p : ZMod L) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ L).mpr hm
      exact (ZMod.isUnit_iff_coprime m L).mp (IsUnit.of_mul_eq_one (p : ZMod L) h1)
    rw [addOrderOf_nsmul' _ hm_ne, hP₀k_ord', hm_cop.symm.gcd_eq_one, Nat.div_one]
  have hQm_ord : addOrderOf ((WeierstrassCurve.Affine.veluIsogeny E₀_k'.toAffine C_k).toPointHom
      (integralReductionHom v E₀_O (m • P₀_K))) = L := by
    rw [← veluImagePoint_eq_toPointHom]
    exact addOrderOf_veluImagePoint_of_coprime E₀_k' C_k hmP₀k_ord (hCk_card.symm ▸ hcop)
  have h2Qm : 2 • (WeierstrassCurve.Affine.veluIsogeny E₀_k'.toAffine C_k).toPointHom
      (integralReductionHom v E₀_O (m • P₀_K)) ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by omega)
  have h3Qm : 3 • (WeierstrassCurve.Affine.veluIsogeny E₀_k'.toAffine C_k).toPointHom
      (integralReductionHom v E₀_O (m • P₀_K)) ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by omega)
  have hmP₀k_ne : integralReductionHom v E₀_O (m • P₀_K) ≠ 0 := fun h0 ↦ by
    rw [h0, addOrderOf_zero] at hmP₀k_ord; omega
  obtain ⟨xm, ym, hns_m, hm_eq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hmP₀k_ne
  have hns_vMk : (WeierstrassCurve.Affine.veluCurve E₀_k'.toAffine C_k).toAffine.Nonsingular
      (π xMO) (π yMO) := by
    rw [hxMπ, hyMπ, hm_eq]; exact nonsingular_veluImage E₀_k'.toAffine C_k hns_m (hm_eq ▸ hmP₀k_not)
  have hφMk : (WeierstrassCurve.Affine.veluIsogeny E₀_k'.toAffine C_k).toPointHom
      (integralReductionHom v E₀_O (m • P₀_K)) = .some (π xMO) (π yMO) hns_vMk := by
    conv_lhs => rw [hm_eq]
    rw [veluIsogeny_toPointHom_some E₀_k'.toAffine C_k hns_m (hm_eq ▸ hmP₀k_not)]
    simp only [WeierstrassCurve.Affine.Point.some.injEq, ← hm_eq]; exact ⟨hxMπ.symm, hyMπ.symm⟩
  have hψ₂O : IsUnit (W'_O.ψ₂.evalEval xMO yMO) := notMem_maximalIdeal.mp fun hmI ↦
    ((WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero _ hns_vMk).not.mpr
      (hφMk ▸ h2Qm)) <| by
      have h0 : π (W'_O.ψ₂.evalEval xMO yMO) = 0 := (residue_eq_zero_iff _).mpr hmI
      rw [← hW'_k, WeierstrassCurve.map_ψ₂, Polynomial.map_mapRingHom_evalEval]; exact h0
  have hΨ₃O : IsUnit (W'_O.Ψ₃.eval xMO) := notMem_maximalIdeal.mp fun hmI ↦
    ((WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero _ hns_vMk).not.mpr
      (hφMk ▸ h3Qm)) <| by
      have h0 : π (W'_O.Ψ₃.eval xMO) = 0 := (residue_eq_zero_iff _).mpr hmI
      rw [← hW'_k, WeierstrassCurve.map_Ψ₃, Polynomial.eval_map_apply]; exact h0
  let U_O : VariableChange O := W'_O.toTateNormalForm hψ₂O hΨ₃O
  have hU_K_eq : U = U_O.map ι := by
    have hmP₀K_ne : m • P₀_K ≠ 0 := fun h0 ↦ hmP₀k_ne (by rw [h0, map_zero])
    obtain ⟨xMK0, yMK0, hns_mK, hmK_eq⟩ :=
      WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hmP₀K_ne
    have hmP₀K_not : eE₀ (m • P₀_K) ∉ ψ.ker := fun hmem ↦ hmP₀k_not (hψ_bij'.mapsTo hmem)
    have hns_vMK : (WeierstrassCurve.Affine.veluCurve E₀_K.toAffine ψ.ker).toAffine.Nonsingular
        (xMO : K) (yMO : K) := by
      rw [hxMK, hyMK, hmK_eq]
      exact nonsingular_veluImage E₀_K.toAffine ψ.ker hns_mK (hmK_eq ▸ hmP₀K_not)
    have hφMK : (WeierstrassCurve.Affine.veluIsogeny E₀_K.toAffine ψ.ker).toPointHom (m • P₀_K) =
        .some (xMO : K) (yMO : K) hns_vMK := by
      conv_lhs => rw [hmK_eq]
      rw [veluIsogeny_toPointHom_some E₀_K.toAffine ψ.ker hns_mK (hmK_eq ▸ hmP₀K_not)]
      simp only [WeierstrassCurve.Affine.Point.some.injEq, ← hmK_eq]; exact ⟨hxMK.symm, hyMK.symm⟩
    have hU_smul_pt := hU_pt
    rw [hφMK, PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff] at hU_smul_pt
    obtain ⟨hU_c, hr_eq, ht_eq⟩ := hU_smul_pt
    have hU_c' : U • WeierstrassCurve.Affine.veluCurve E₀_K.toAffine ψ.ker =
        WeierstrassCurve.tateNormalForm (aO : K) (bO : K) := hU_c.trans hWK_tate
    simp only [mul_zero, zero_add] at hr_eq ht_eq
    have hψ₂K : IsUnit ((WeierstrassCurve.Affine.veluCurve E₀_K.toAffine ψ.ker).ψ₂.evalEval
        (xMO : K) (yMO : K)) := by
      change IsUnit ((WeierstrassCurve.Affine.veluCurve E₀_K.toAffine ψ.ker).ψ₂.evalEval
        (ι xMO) (ι yMO))
      rw [← hW'_K, WeierstrassCurve.baseChange, WeierstrassCurve.map_ψ₂,
        Polynomial.map_mapRingHom_evalEval]
      exact hψ₂O.map ι
    have hΨ₃K : IsUnit ((WeierstrassCurve.Affine.veluCurve E₀_K.toAffine ψ.ker).Ψ₃.eval
        (xMO : K)) := by
      change IsUnit ((WeierstrassCurve.Affine.veluCurve E₀_K.toAffine ψ.ker).Ψ₃.eval (ι xMO))
      rw [← hW'_K, WeierstrassCurve.baseChange, WeierstrassCurve.map_Ψ₃,
        Polynomial.eval_map_apply]
      exact hΨ₃O.map ι
    have hxyO : W'_O.toAffine.Equation xMO yMO := by
      have hK : (W'_O.baseChange K).toAffine.Equation (xMO : K) (yMO : K) := by
        rw [hW'_K]; exact hns_vMK.1
      rw [WeierstrassCurve.Affine.equation_iff] at hK ⊢
      exact FaithfulSMul.algebraMap_injective O K (by
        simp only [map_add, map_mul, map_pow]
        exact hK)
    have hUO_smul := congrArg (fun E : WeierstrassCurve O ↦ E.map ι)
      (WeierstrassCurve.toTateNormalForm_smul hψ₂O hΨ₃O hxyO)
    rw [← WeierstrassCurve.map_variableChange, WeierstrassCurve.map_tateNormalForm] at hUO_smul
    change (U_O.map ι) • (W'_O.baseChange K) = _ at hUO_smul
    rw [hW'_K] at hUO_smul
    exact (WeierstrassCurve.eq_toTateNormalForm hψ₂K hΨ₃K hr_eq ht_eq hU_c').trans
      (WeierstrassCurve.eq_toTateNormalForm hψ₂K hΨ₃K
        (by change ι U_O.r = ι xMO; rw [WeierstrassCurve.toTateNormalForm_r])
        (by change ι U_O.t = ι yMO; rw [WeierstrassCurve.toTateNormalForm_t]) hUO_smul).symm
  let U_k : VariableChange k := U_O.map π
  have hUk_curve : U_k • WeierstrassCurve.Affine.veluCurve E₀_k'.toAffine C_k = W_k' := by
    have hO_eq : U_O • W'_O = W_O := by
      have hK_eq : (U_O • W'_O).baseChange K = W_O.baseChange K := by
        rw [WeierstrassCurve.baseChange, ← WeierstrassCurve.map_variableChange, ← hU_K_eq]
        change U • (W'_O.baseChange K) = W_K
        rw [hW'_K, hU_curve]
      ext
      · exact congrArg WeierstrassCurve.a₁ hK_eq
      · exact congrArg WeierstrassCurve.a₂ hK_eq
      · exact congrArg WeierstrassCurve.a₃ hK_eq
      · exact congrArg WeierstrassCurve.a₄ hK_eq
      · exact congrArg WeierstrassCurve.a₆ hK_eq
    have hπ_eq := congrArg (fun E : WeierstrassCurve O ↦ E.map π) hO_eq
    rw [← WeierstrassCurve.map_variableChange, hW'_k] at hπ_eq
    exact hπ_eq.trans hWk'_eq.symm
  have hPk_some : P_k = .some 0 0 (by
      rw [hWk'_tate]
      exact WeierstrassCurve.nonsingular_tateNormalForm_zero (π aO) hbπ) :=
    reductionHom_some_zero v aO bO hWO hbO
  have hP₀k_some : P₀_k = .some 0 0 (by
      rw [hE₀k'_tate]
      exact WeierstrassCurve.nonsingular_tateNormalForm_zero (π a₀O) hb₀π) :=
    reductionHom_some_zero v a₀O b₀O hE₀O hb₀O
  have hUk_mP : U_k • (⟨WeierstrassCurve.Affine.veluCurve E₀_k'.toAffine C_k,
      (WeierstrassCurve.Affine.veluIsogeny E₀_k'.toAffine C_k).toPointHom
        (m • .some 0 0 (by
          rw [hE₀k'_tate]
          exact WeierstrassCurve.nonsingular_tateNormalForm_zero (π a₀O) hb₀π))⟩ :
        PointedWeierstrassCurve k) =
      ⟨W_k', .some 0 0 (by
        rw [hWk'_tate]
        exact WeierstrassCurve.nonsingular_tateNormalForm_zero (π aO) hbπ)⟩ := by
    rw [← hP₀k_some, ← hPk_some]
    change U_k • (⟨WeierstrassCurve.Affine.veluCurve E₀_k'.toAffine C_k,
      (WeierstrassCurve.Affine.veluIsogeny E₀_k'.toAffine C_k).toPointHom
        (m • integralReductionHom v E₀_O P₀_K)⟩ : PointedWeierstrassCurve k) = ⟨W_k', P_k⟩
    rw [← map_nsmul, hφMk, hPk_some, PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff]
    refine ⟨hUk_curve, ?_, ?_⟩
    · rw [mul_zero, zero_add]; change π U_O.r = π xMO; rw [WeierstrassCurve.toTateNormalForm_r]
    · rw [mul_zero, zero_add, mul_zero, zero_add]
      change π U_O.t = π yMO; rw [WeierstrassCurve.toTateNormalForm_t]
  obtain ⟨hψk_ker, hVp'_ker, hψk_eq_Vp'_pm⟩ := velu_canonical_match_verschiebung hm hbπ hb₀π W_k'
    E₀_k' hWk'_tate hE₀k'_tate hE₀k_eq_frob hWk'_ord (hPk_some ▸ hPk_ord') C_k hCk_comap hCk_card
    U_k hUk_curve hUk_mP
  -- Show `red (φ R) = F_p (red R)` for ALL `R : W_K.Point`, then deduce polynomial integrality.
  have hU_curve' : (U_O.map ι) • WeierstrassCurve.Affine.veluCurve E₀_K.toAffine φ.dual.ker =
      W_K := hU_K_eq ▸ hU_curve
  have hU_comp' : (TauCeti.Isogeny.variableChangeIsogeny (U_O.map ι)
      (congrArg WeierstrassCurve.toAffine hU_curve')).comp
      (WeierstrassCurve.Affine.veluIsogeny E₀_K.toAffine φ.dual.ker) = φ.dual := by
    have hcongr : ∀ {U₁ U₂ : VariableChange K} (hEq : U₁ = U₂)
        (h₁ : U₁ • WeierstrassCurve.Affine.veluCurve E₀_K.toAffine φ.dual.ker = W_K)
        (h₂ : U₂ • WeierstrassCurve.Affine.veluCurve E₀_K.toAffine φ.dual.ker = W_K),
        (TauCeti.Isogeny.variableChangeIsogeny U₁ (congrArg WeierstrassCurve.toAffine h₁)).comp
          (WeierstrassCurve.Affine.veluIsogeny E₀_K.toAffine φ.dual.ker) =
        (TauCeti.Isogeny.variableChangeIsogeny U₂ (congrArg WeierstrassCurve.toAffine h₂)).comp
          (WeierstrassCurve.Affine.veluIsogeny E₀_K.toAffine φ.dual.ker) := by
      rintro U₁ _ rfl _ _; rfl
    exact (hcongr hU_K_eq.symm hU_curve' hU_curve).trans hU_comp
  have hred_φ := velu_canonical_point_frob_from_dual_red v W_O E₀_O hE₀k_eq_frob φ hφ_deg U_O
    hU_curve' hU_comp' C_k hCk_comap hψ_bij' hUk_curve hψk_ker hψk_eq_Vp'_pm hVp'_ker hWk'_ord
  exact velu_canonical_poly_from_point_frob v W_O E₀_O hE₀k_eq_frob C hC_can V_K hV_curve hred_φ
    N_x N_y1 N_y0 hNx_monic hNx_deg hNy1_deg hNy0_deg hPres

end CanonicalValuationIntegrality

end PaperLib.NumberTheory.Iwasawa.VeluSmoothCover
