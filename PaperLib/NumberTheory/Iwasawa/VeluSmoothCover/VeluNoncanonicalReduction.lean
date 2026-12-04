/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.VeluSmoothCover.VeluIntegralModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm

/-!
# Non-Canonical and Prime-to-`p` Valuation-Ring Velu Integrality

Using the Vandermonde integrality machinery of `VeluIntegralModel` and the generic-fiber rational
presentation of `VeluRationalModel`, this module establishes unified valuation-ring integrality and
residue-field identification (`velu_integral_of_bijOn_reduction`) for any cyclic `p`-isogeny whose
kernel maps bijectively under reduction — covering both prime-to-`p` height-1 places and all `p`
non-canonical characteristic-`p` branches.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

open scoped BigOperators WeierstrassCurve

namespace PaperLib.NumberTheory.Iwasawa.VeluSmoothCover

/-! ### Section 3: Non-Canonical and Prime-to-`p` Valuation-Ring Velu Integrality -/

section NonCanonicalValuationIntegrality

private lemma tateNormalForm_xCoord_eq_zero_iff {F : Type*} [Field F] {a b : F} (hb : b ≠ 0)
    (Q : (WeierstrassCurve.tateNormalForm a b).toAffine.Point) (hQ0 : Q ≠ 0) :
    Q.xCoord = 0 ↔
      Q = .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb) ∨
      Q = -(.some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)) := by
  obtain ⟨x, y, hns, rfl⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hQ0
  rw [WeierstrassCurve.Affine.Point.xCoord_some]
  constructor
  · rintro rfl
    have heq := ((WeierstrassCurve.tateNormalForm a b).toAffine.equation_iff 0 y).mp hns.1
    simp only [tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
      tateNormalForm_a₆, mul_zero, zero_mul, add_zero] at heq
    have hfac : y * (y + b) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with rfl | hyb
    · left; rfl
    · right
      rw [WeierstrassCurve.Affine.Point.neg_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and,
        WeierstrassCurve.Affine.negY, tateNormalForm_a₁, tateNormalForm_a₃, mul_zero, sub_zero,
        neg_zero, zero_sub]
      linear_combination hyb
  · rintro (h | h)
    · simpa [WeierstrassCurve.Affine.Point.xCoord_some] using
        congrArg WeierstrassCurve.Affine.Point.xCoord h
    · have h1 := congrArg WeierstrassCurve.Affine.Point.xCoord h
      simpa [WeierstrassCurve.Affine.Point.neg_some] using h1

/-- Coordinates of `((variableChangeIsogeny V) ∘ (veluIsogeny E₁ G)).toPointHom (.some x y hns)`
expressed in terms of `V⁻¹` and `veluImageX/Y`. -/
theorem velu_variableChange_toPointHom_coords {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
    {E₁ E₂ : WeierstrassCurve F} [E₁.IsElliptic] [E₂.IsElliptic]
    (G : AddSubgroup (E₁.toAffine⁄F).toAffine.Point) [Fintype G]
    (V : VariableChange F) (hVc : V • WeierstrassCurve.Affine.veluCurve E₁.toAffine G = E₂)
    {x y : F} (hns : E₁.toAffine.Nonsingular x y)
    (hnotG : WeierstrassCurve.Affine.Point.equivBaseChangeSelf E₁.toAffine
      (.some x y hns) ∉ G) :
    let φ := (TauCeti.Isogeny.variableChangeIsogeny V
      (congrArg WeierstrassCurve.toAffine hVc)).comp
      (WeierstrassCurve.Affine.veluIsogeny E₁.toAffine G)
    (φ.toPointHom (.some x y hns)).xCoord =
      ((V⁻¹.u : F) ^ 2) * veluImageX E₁.toAffine G (.some x y hns) + V⁻¹.r ∧
    (φ.toPointHom (.some x y hns)).yCoord =
      ((V⁻¹.u : F) ^ 3) * veluImageY E₁.toAffine G (.some x y hns) +
        ((V⁻¹.u : F) ^ 2) * V⁻¹.s * veluImageX E₁.toAffine G (.some x y hns) + V⁻¹.t := by
  intro φ
  have hvc_ins : (TauCeti.Isogeny.variableChangeIsogeny V
      (congrArg WeierstrassCurve.toAffine hVc)).inseparableDegree = 1 := by
    have hmul := (TauCeti.Isogeny.variableChangeIsogeny V
      (congrArg WeierstrassCurve.toAffine hVc)).separableDegree_mul_inseparableDegree
    rw [TauCeti.Isogeny.degree_variableChangeIsogeny] at hmul
    exact Nat.eq_one_of_mul_eq_one_left hmul
  have _ : Algebra.IsSeparable (TauCeti.Isogeny.variableChangeIsogeny V
      (congrArg WeierstrassCurve.toAffine hVc)).fieldPullback.fieldRange
      (WeierstrassCurve.Affine.veluCurve E₁.toAffine G).toAffine.FunctionField :=
    (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mp hvc_ins
  have hvelu_ins : (WeierstrassCurve.Affine.veluIsogeny E₁.toAffine G).inseparableDegree = 1 :=
    (TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable _).mpr inferInstance
  have _ : Algebra.IsSeparable φ.fieldPullback.fieldRange E₁.toAffine.FunctionField := by
    rw [← TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable]
    dsimp only [φ]
    rw [TauCeti.Isogeny.inseparableDegree_comp, hvc_ins, hvelu_ins, one_mul]
  have h1 : φ.toPointHom (.some x y hns) =
      (TauCeti.Isogeny.variableChangeIsogeny V (congrArg WeierstrassCurve.toAffine hVc)).toPointHom
        ((WeierstrassCurve.Affine.veluIsogeny E₁.toAffine G).toPointHom (.some x y hns)) := by
    dsimp only [φ]
    rw [← TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_pointMap,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom,
      TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom]
  rw [h1, veluIsogeny_toPointHom_some E₁.toAffine G hns hnotG]
  have hvc_pt := pointMap_variableChangeIsogeny V hVc
    (.some (veluImageX E₁.toAffine G (.some x y hns))
      (veluImageY E₁.toAffine G (.some x y hns))
      (nonsingular_veluImage E₁.toAffine G hns hnotG))
  rw [TauCeti.Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom] at hvc_pt
  have hx_cast : ∀ {C₁ C₂ : WeierstrassCurve F} (hC : C₁ = C₂) (P : C₁.toAffine.Point),
      (cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hC) P).xCoord = P.xCoord :=
    fun hC P ↦ by subst hC; rfl
  have hy_cast : ∀ {C₁ C₂ : WeierstrassCurve F} (hC : C₁ = C₂) (P : C₁.toAffine.Point),
      (cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) hC) P).yCoord = P.yCoord :=
    fun hC P ↦ by subst hC; rfl
  rw [hvc_pt, hx_cast hVc, hy_cast hVc, WeierstrassCurve.Affine.Point.equivVariableChange_symm_some,
    WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.Point.yCoord_some]
  exact ⟨rfl, rfl⟩

/-- Rational presentation equations `F(x) · φ*(x) = N_x(x)` and
`F(x)² · φ*(y) = N_{y,1}(x) · y + N_{y,0}(x)` in `W.toAffine.FunctionField` for the Velu quotient
followed by `V`. Parameterizing over an abstract field `F` avoids unfolding quotient residue fields
during typeclass synthesis. -/
@[expose]
def VeluRationalPres {F : Type*} [Field F] [DecidableEq F]
    (W W₂ : WeierstrassCurve F) [W.IsElliptic]
    (Φ : AddSubgroup (W.toAffine⁄F).toAffine.Point) [Finite Φ]
    (V : VariableChange F) (hV : V • WeierstrassCurve.Affine.veluCurve W.toAffine Φ = W₂)
    (F_Φ N_x N_y1 N_y0 : F[X]) : Prop :=
  let φ : TauCeti.Isogeny W.toAffine W₂.toAffine :=
    (TauCeti.Isogeny.variableChangeIsogeny V
      (congrArg WeierstrassCurve.toAffine hV)).comp
      (WeierstrassCurve.Affine.veluIsogeny W.toAffine Φ)
  Polynomial.aeval W.toAffine.genericX F_Φ * φ.fieldPullback W₂.toAffine.genericX =
      Polynomial.aeval W.toAffine.genericX N_x ∧
    Polynomial.aeval W.toAffine.genericX (F_Φ ^ 2) * φ.fieldPullback W₂.toAffine.genericY =
      Polynomial.aeval W.toAffine.genericX N_y1 * W.toAffine.genericY +
        Polynomial.aeval W.toAffine.genericX N_y0

private theorem velu_vandermonde_lift_of_bijOn {K Γ₀ : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    {p : ℕ} (hp : p.Prime)
    (W_O E₂_O : WeierstrassCurve v.valuationSubring) [W_O.IsElliptic] [E₂_O.IsElliptic]
    (C : AddSubgroup ((W_O.baseChange K).toAffine⁄K).toAffine.Point) [Finite C]
    (C_k : AddSubgroup
      ((((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)).toAffine)⁄(ResidueField v.valuationSubring)).toAffine.Point)
    [Finite C_k] (hCk_card : Nat.card C_k = p)
    (hC_bij :
      let W := (W_O.baseChange K).toAffine
      let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
      Set.BijOn (integralReductionHom v W_O)
        ((C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom :
          AddSubgroup W.Point) : Set W.Point)
        ((C_k.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k).toAddMonoidHom :
          AddSubgroup W_k.Point) : Set W_k.Point))
    (V_K : VariableChange K) (V_O : VariableChange v.valuationSubring)
    (hV_K_eq : V_K = V_O.map (algebraMap v.valuationSubring K))
    (hV_curve : V_K • WeierstrassCurve.Affine.veluCurve (W_O.baseChange K).toAffine C =
      E₂_O.baseChange K)
    (hVk_curve :
      have _ : WeierstrassCurve.IsIntegral v.valuationSubring (W_O.baseChange K).toAffine :=
        ⟨W_O, rfl⟩
      have _ : (integralModel v.valuationSubring (W_O.baseChange K).toAffine).IsElliptic :=
        (integralModel_baseChange_self (R := v.valuationSubring) (K := K) W_O).symm ▸
          ‹W_O.IsElliptic›
      let W_k := (integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)
      (V_O.map (residue v.valuationSubring)) • WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k =
        E₂_O.map (residue v.valuationSubring))
    (F_O : Polynomial v.valuationSubring)
    (hF_O_map : F_O.map (algebraMap v.valuationSubring K) =
      veluDenomPoly (W_O.baseChange K) C V_K)
    (hF_O_π : F_O.map (residue v.valuationSubring) =
      veluDenomPoly ((integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
        (residue v.valuationSubring)) C_k (V_O.map (residue v.valuationSubring)))
    (N_x N_y1 N_y0 : K[X])
    (hNx_deg : N_x.natDegree = p) (hNy1_deg : N_y1.natDegree < 2 * p)
    (hNy0_deg : N_y0.natDegree < 2 * p)
    (hPres : VeluRationalPres (W_O.baseChange K) (E₂_O.baseChange K) C V_K hV_curve
      (veluDenomPoly (W_O.baseChange K) C V_K) N_x N_y1 N_y0) :
    have _ : WeierstrassCurve.IsIntegral v.valuationSubring (W_O.baseChange K).toAffine :=
      ⟨W_O, rfl⟩
    have _ : (integralModel v.valuationSubring (W_O.baseChange K).toAffine).IsElliptic :=
      (integralModel_baseChange_self (R := v.valuationSubring) (K := K) W_O).symm ▸ ‹W_O.IsElliptic›
    let W_k := (integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
      (residue v.valuationSubring)
    ∃ (N_xO N_y1O N_y0O : Polynomial v.valuationSubring),
      N_xO.map (algebraMap v.valuationSubring K) = N_x ∧
      N_y1O.map (algebraMap v.valuationSubring K) = N_y1 ∧
      N_y0O.map (algebraMap v.valuationSubring K) = N_y0 ∧
      VeluRationalPres W_k (E₂_O.map (residue v.valuationSubring)) C_k
        (V_O.map (residue v.valuationSubring)) hVk_curve
        (F_O.map (residue v.valuationSubring)) (N_xO.map (residue v.valuationSubring))
        (N_y1O.map (residue v.valuationSubring)) (N_y0O.map (residue v.valuationSubring)) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype C_k := Fintype.ofFinite C_k
  intro _ _ W_k
  let O := v.valuationSubring
  let π := residue O
  let ι := algebraMap O K
  let W_K := W_O.baseChange K
  let E₂_K := E₂_O.baseChange K
  let E₂_k := E₂_O.map π
  let V_k := V_O.map π
  let eW := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_K.toAffine
  let eWk := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k.toAffine
  obtain ⟨N_xk', N_y1k', N_y0k', -, hNxk'_deg, hNy1k'_deg, hNy0k'_deg, hFx_k', hFy_k'⟩ :=
    veluRationalPresentation W_k E₂_k C_k hp hCk_card V_k hVk_curve
  let badX : Finset (ResidueField O) := Finset.univ.image fun Q : C_k ↦ Q.1.xCoord
  obtain ⟨xs, y₁, y₂, hxs_inj, hxs_notBad, hy₁_eq, hy₂_def, hdiff_u⟩ :=
    exists_paired_lifts_of_valuationSubring v W_O badX (2 * p)
  have hpair_eval : ∀ (i : Fin (2 * p)),
      (∃ vx : O, (vx : K) = N_x.eval (xs i : K) ∧ π vx = N_xk'.eval (π (xs i))) ∧
      (∃ vy1 : O, (vy1 : K) = N_y1.eval (xs i : K) ∧ π vy1 = N_y1k'.eval (π (xs i))) ∧
      (∃ vy0 : O, (vy0 : K) = N_y0.eval (xs i : K) ∧ π vy0 = N_y0k'.eval (π (xs i))) := fun i ↦ by
    have hpt_val : ∀ (yO : O), W_O.toAffine.Equation (xs i) yO →
        ∃ (zx zy : O),
          (zx : K) = N_x.eval (xs i : K) ∧
          (zy : K) = N_y1.eval (xs i : K) * (yO : K) + N_y0.eval (xs i : K) ∧
          π zx = N_xk'.eval (π (xs i)) ∧
          π zy = N_y1k'.eval (π (xs i)) * π yO + N_y0k'.eval (π (xs i)) := fun yO hyO ↦ by
      have heqK : W_K.toAffine.Equation (xs i : K) (yO : K) := by
        have hm := hyO.map ι
        rw [WeierstrassCurve.Affine.equation_iff] at hm ⊢
        simpa [W_K, WeierstrassCurve.baseChange, ι] using hm
      have hnsK : W_K.toAffine.Nonsingular (xs i : K) (yO : K) :=
        (W_K.toAffine.equation_iff_nonsingular_of_Δ_ne_zero W_K.isUnit_Δ.ne_zero).mp heqK
      have hvx : v (xs i : K) ≤ 1 := (v.mem_valuationSubring_iff _).mp (xs i).2
      have hns_k : W_k.toAffine.Nonsingular (π (xs i)) (π yO) :=
        (WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff v hnsK hvx).mp (by simp)
      have hred_R : integralReductionHom v W_O (.some (xs i : K) (yO : K) hnsK) =
          .some (π (xs i)) (π yO) hns_k :=
        WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hnsK hvx hns_k
      have hnotCk : eWk (integralReductionHom v W_O (.some (xs i : K) (yO : K) hnsK)) ∉ C_k := by
        intro hmem; apply hxs_notBad i
        refine Finset.mem_image.mpr ⟨⟨eWk (integralReductionHom v W_O
          (.some (xs i : K) (yO : K) hnsK)), hmem⟩, Finset.mem_univ _, ?_⟩
        rw [WeierstrassCurve.Affine.Point.xCoord_equivBaseChangeSelf, hred_R,
          WeierstrassCurve.Affine.Point.xCoord_some]
      have hnotC : eW (.some (xs i : K) (yO : K) hnsK) ∉ C := fun hmem ↦
        hnotCk (hC_bij.mapsTo hmem)
      obtain ⟨vxO, vyO, hvxK, hvyK, hvxπ, hvyπ⟩ :=
        veluImage_noncanonical_reduction v W_O C C_k hC_bij (.some (xs i : K) (yO : K) hnsK) hnotCk
      have hev := veluRationalPresentation_eval W_K E₂_K C V_K hV_curve N_x N_y1 N_y0
        hPres.1 hPres.2 hnsK hnotC
      have hev_k := veluRationalPresentation_eval W_k E₂_k C_k V_k hVk_curve N_xk' N_y1k' N_y0k'
        hFx_k' hFy_k' hns_k (hred_R ▸ hnotCk)
      let x2O : O := ((V_O⁻¹.u : O) ^ 2) * vxO + V_O⁻¹.r
      let y2O : O := ((V_O⁻¹.u : O) ^ 3) * vyO + ((V_O⁻¹.u : O) ^ 2) * V_O⁻¹.s * vxO + V_O⁻¹.t
      have hφ_K := velu_variableChange_toPointHom_coords C V_K hV_curve hnsK hnotC
      have hφ_k := velu_variableChange_toPointHom_coords C_k V_k hVk_curve hns_k (hred_R ▸ hnotCk)
      refine ⟨F_O.eval (xs i) * x2O, F_O.eval (xs i) ^ 2 * y2O, ?_, ?_, ?_, ?_⟩
      · have h1 := hev.1
        rw [hφ_K.1, ← hvxK, show V_K⁻¹ = V_O⁻¹.map ι from by rw [hV_K_eq]; rfl] at h1
        change ι (F_O.eval (xs i) * x2O) = _
        rw [map_mul, ← Polynomial.eval_map_apply, hF_O_map]
        simpa [x2O, VariableChange.map, ι] using h1
      · have h2 := hev.2
        rw [hφ_K.2, ← hvxK, ← hvyK, show V_K⁻¹ = V_O⁻¹.map ι from by rw [hV_K_eq]; rfl] at h2
        change ι (F_O.eval (xs i) ^ 2 * y2O) = _
        rw [map_mul, map_pow, ← Polynomial.eval_map_apply, hF_O_map]
        simpa [y2O, VariableChange.map, ι] using h2
      · have h1 := hev_k.1
        rw [hφ_k.1, ← hred_R, ← hvxπ, show V_k⁻¹ = V_O⁻¹.map π from rfl] at h1
        rw [map_mul, ← Polynomial.eval_map_apply, hF_O_π]
        simpa [x2O, W_k, V_k, VariableChange.map, π, O] using h1
      · have h2 := hev_k.2
        rw [hφ_k.2, ← hred_R, ← hvxπ, ← hvyπ, show V_k⁻¹ = V_O⁻¹.map π from rfl] at h2
        rw [map_mul, map_pow, ← Polynomial.eval_map_apply, hF_O_π]
        simpa [y2O, W_k, V_k, VariableChange.map, π, O] using h2
    obtain ⟨zx, zy1, hzx, hzy1, hzxπ, hzy1π⟩ := hpt_val (y₁ i) (hy₁_eq i)
    have hy₂_eq : W_O.toAffine.Equation (xs i) (y₂ i) := by
      rw [hy₂_def i]; exact (W_O.toAffine.equation_neg (xs i) (y₁ i)).mpr (hy₁_eq i)
    obtain ⟨_, zy2, _, hzy2, _, hzy2π⟩ := hpt_val (y₂ i) hy₂_eq
    obtain ⟨u, hu⟩ := hdiff_u i
    have hinv : ((u⁻¹ : Oˣ) : O) * (y₁ i - y₂ i) = 1 := by rw [← hu]; exact u.inv_mul
    let vy1 : O := (zy1 - zy2) * (u⁻¹ : Oˣ)
    have hvy1 : (vy1 : K) = N_y1.eval (xs i : K) := by
      have hdiff_ne : (y₁ i : K) - (y₂ i : K) ≠ 0 := by
        have h1 : ι (y₁ i - y₂ i) ≠ 0 := by rw [← hu]; exact (u.isUnit.map ι).ne_zero
        rwa [map_sub] at h1
      apply mul_right_cancel₀ hdiff_ne
      have hsub : ι (zy1 - zy2) = N_y1.eval (xs i : K) * ((y₁ i : K) - (y₂ i : K)) := by
        rw [map_sub]; change (zy1 : K) - (zy2 : K) = _; rw [hzy1, hzy2]; ring
      rw [← hsub]
      change ι ((zy1 - zy2) * (u⁻¹ : Oˣ)) * (ι (y₁ i) - ι (y₂ i)) = ι (zy1 - zy2)
      rw [map_mul, mul_assoc, ← map_sub ι, ← map_mul, hinv, map_one, mul_one]
    have hvy1π : π vy1 = N_y1k'.eval (π (xs i)) := by
      have hdiff_ne : π (y₁ i) - π (y₂ i) ≠ 0 := by
        have h1 : π (y₁ i - y₂ i) ≠ 0 := by rw [← hu]; exact (u.isUnit.map π).ne_zero
        rwa [map_sub] at h1
      apply mul_right_cancel₀ hdiff_ne
      have hsub : π (zy1 - zy2) = N_y1k'.eval (π (xs i)) * (π (y₁ i) - π (y₂ i)) := by
        rw [map_sub, hzy1π, hzy2π]; ring
      dsimp only [vy1]
      rw [← hsub, map_mul, mul_assoc, ← map_sub π, ← map_mul, hinv, map_one, mul_one]
    let vy0 : O := zy1 - vy1 * y₁ i
    have hvy0 : (vy0 : K) = N_y0.eval (xs i : K) := by
      change (zy1 : K) - (vy1 : K) * (y₁ i : K) = _; rw [hzy1, hvy1]; ring
    have hvy0π : π vy0 = N_y0k'.eval (π (xs i)) := by
      dsimp only [vy0]; rw [map_sub, map_mul, hzy1π, hvy1π]; ring
    exact ⟨⟨zx, hzx, hzxπ⟩, ⟨vy1, hvy1, hvy1π⟩, ⟨vy0, hvy0, hvy0π⟩⟩
  have hp_pos : 0 < p := hp.pos
  obtain ⟨N_xO, hNxO, hNxO_deg, hNxO_ev⟩ := exists_poly_valuationSubring_of_vandermonde v xs hxs_inj
    N_x (by omega) fun i ↦ ⟨(hpair_eval i).1.choose, (hpair_eval i).1.choose_spec.1⟩
  obtain ⟨N_y1O, hNy1O, hNy1O_deg, hNy1O_ev⟩ := exists_poly_valuationSubring_of_vandermonde v xs
    hxs_inj N_y1 hNy1_deg fun i ↦ ⟨(hpair_eval i).2.1.choose, (hpair_eval i).2.1.choose_spec.1⟩
  obtain ⟨N_y0O, hNy0O, hNy0O_deg, hNy0O_ev⟩ := exists_poly_valuationSubring_of_vandermonde v xs
    hxs_inj N_y0 hNy0_deg fun i ↦ ⟨(hpair_eval i).2.2.choose, (hpair_eval i).2.2.choose_spec.1⟩
  have hNx_red : N_xO.map π = N_xk' :=
    poly_eq_of_eval_eq_on_fin (fun i ↦ π (xs i)) hxs_inj
      (lt_of_le_of_lt Polynomial.natDegree_map_le hNxO_deg) (by omega) fun i ↦ by
      rw [Polynomial.eval_map_apply, ← (hpair_eval i).1.choose_spec.2]
      exact congrArg π (Subtype.ext ((hNxO_ev i).trans (hpair_eval i).1.choose_spec.1.symm))
  have hNy1_red : N_y1O.map π = N_y1k' :=
    poly_eq_of_eval_eq_on_fin (fun i ↦ π (xs i)) hxs_inj
      (lt_of_le_of_lt Polynomial.natDegree_map_le hNy1O_deg) hNy1k'_deg fun i ↦ by
      rw [Polynomial.eval_map_apply, ← (hpair_eval i).2.1.choose_spec.2]
      exact congrArg π (Subtype.ext ((hNy1O_ev i).trans (hpair_eval i).2.1.choose_spec.1.symm))
  have hNy0_red : N_y0O.map π = N_y0k' :=
    poly_eq_of_eval_eq_on_fin (fun i ↦ π (xs i)) hxs_inj
      (lt_of_le_of_lt Polynomial.natDegree_map_le hNy0O_deg) hNy0k'_deg fun i ↦ by
      rw [Polynomial.eval_map_apply, ← (hpair_eval i).2.2.choose_spec.2]
      exact congrArg π (Subtype.ext ((hNy0O_ev i).trans (hpair_eval i).2.2.choose_spec.1.symm))
  refine ⟨N_xO, N_y1O, N_y0O, hNxO, hNy1O, hNy0O, ?_⟩
  rw [hF_O_π, hNx_red, hNy1_red, hNy0_red]
  exact ⟨hFx_k', hFy_k'⟩

/-- **Unified non-canonical / prime-to-`p` valuation-ring Velu integrality**: over an algebraically
closed valued field `K` with valuation subring `O = v.valuationSubring` and algebraically closed
residue field `k`, suppose `W_O = tateNormalForm aO bO` and `E₂_O = tateNormalForm a₂O b₂O` are
good-reduction curves (`IsUnit bO`, `IsUnit b₂O`), `P_K = (0, 0)` reduces to an exact `L`-torsion
point on `W_k` (`4 ≤ L`, `Nat.Coprime L p`, `p.Prime`), and `C ≤ W_K[p]` (`Nat.card C = p`) maps
bijectively under reduction onto `C_k ≤ W_k[p]`. If `V_K` puts `(veluCurve W_K C, φ_velu(P_K))`
into Tate normal form `(E₂_K, (0, 0))`, then `(F_C, N_x, N_{y,1}, N_{y,0})` lifts to `O[X]` with
`IsUnit (F_O.eval 0)`. -/
theorem velu_integral_of_bijOn_reduction {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)]
    [IsAlgClosed (ResidueField v.valuationSubring)]
    {L p : ℕ} (h4 : 4 ≤ L) (hp : p.Prime) (hcop : Nat.Coprime L p)
    (aO bO a₂O b₂O : v.valuationSubring)
    (hWO : (WeierstrassCurve.tateNormalForm aO bO).IsElliptic)
    (hE₂O : (WeierstrassCurve.tateNormalForm a₂O b₂O).IsElliptic)
    (hbO : IsUnit bO) (hb₂O : IsUnit b₂O)
    (C : AddSubgroup
      (((WeierstrassCurve.tateNormalForm aO bO).baseChange K).toAffine⁄K).toAffine.Point)
    [Finite C] (hC_card : Nat.card C = p)
    (C_k : AddSubgroup
      ((((integralModel v.valuationSubring
          ((WeierstrassCurve.tateNormalForm aO bO).baseChange K).toAffine).map
        (residue v.valuationSubring)).toAffine)⁄(ResidueField v.valuationSubring)).toAffine.Point)
    [Finite C_k]
    (hCk_tor : ∀ Q ∈ C_k, p • Q = 0)
    (hC_bij :
      let W := ((WeierstrassCurve.tateNormalForm aO bO).baseChange K).toAffine
      let W_k := ((integralModel v.valuationSubring W).map (residue v.valuationSubring)).toAffine
      Set.BijOn (integralReductionHom v (WeierstrassCurve.tateNormalForm aO bO))
        ((C.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W).toAddMonoidHom :
          AddSubgroup W.Point) : Set W.Point)
        ((C_k.comap (WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k).toAddMonoidHom :
          AddSubgroup W_k.Point) : Set W_k.Point))
    (hPk_ord :
      let W_O := WeierstrassCurve.tateNormalForm aO bO
      have hbK : (bO : K) ≠ 0 := (hbO.map (algebraMap v.valuationSubring K)).ne_zero
      have hWK_tate : W_O.baseChange K = WeierstrassCurve.tateNormalForm (aO : K) (bO : K) :=
        WeierstrassCurve.map_tateNormalForm aO bO (algebraMap v.valuationSubring K)
      let P_K : (W_O.baseChange K).toAffine.Point :=
        .some 0 0 (hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK)
      addOrderOf (integralReductionHom v W_O P_K) = L)
    (V_K : VariableChange K)
    (hV_pt :
      let W_O := WeierstrassCurve.tateNormalForm aO bO
      let E₂_O := WeierstrassCurve.tateNormalForm a₂O b₂O
      have hbK : (bO : K) ≠ 0 := (hbO.map (algebraMap v.valuationSubring K)).ne_zero
      have hb₂K : (b₂O : K) ≠ 0 := (hb₂O.map (algebraMap v.valuationSubring K)).ne_zero
      have hWK_tate : W_O.baseChange K = WeierstrassCurve.tateNormalForm (aO : K) (bO : K) :=
        WeierstrassCurve.map_tateNormalForm aO bO (algebraMap v.valuationSubring K)
      have hE₂K_tate : E₂_O.baseChange K = WeierstrassCurve.tateNormalForm (a₂O : K) (b₂O : K) :=
        WeierstrassCurve.map_tateNormalForm a₂O b₂O (algebraMap v.valuationSubring K)
      let P_K : (W_O.baseChange K).toAffine.Point :=
        .some 0 0 (hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK)
      let P₂_K : (E₂_O.baseChange K).toAffine.Point :=
        .some 0 0 (hE₂K_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (a₂O : K) hb₂K)
      V_K • (⟨WeierstrassCurve.Affine.veluCurve (W_O.baseChange K).toAffine C,
          (WeierstrassCurve.Affine.veluIsogeny (W_O.baseChange K).toAffine C).toPointHom P_K⟩ :
        PointedWeierstrassCurve K) = ⟨E₂_O.baseChange K, P₂_K⟩)
    (N_x N_y1 N_y0 : K[X])
    (hNx_deg : N_x.natDegree = p)
    (hNy1_deg : N_y1.natDegree < 2 * p)
    (hNy0_deg : N_y0.natDegree < 2 * p)
    (hPres :
      let W_O := WeierstrassCurve.tateNormalForm aO bO
      let E₂_O := WeierstrassCurve.tateNormalForm a₂O b₂O
      VeluRationalPres (W_O.baseChange K) (E₂_O.baseChange K) C V_K
        (congrArg PointedWeierstrassCurve.curve hV_pt)
        (veluDenomPoly (W_O.baseChange K) C V_K) N_x N_y1 N_y0) :
    let W_O := WeierstrassCurve.tateNormalForm aO bO
    let E₂_O := WeierstrassCurve.tateNormalForm a₂O b₂O
    have _ : WeierstrassCurve.IsIntegral v.valuationSubring (W_O.baseChange K).toAffine :=
      ⟨W_O, rfl⟩
    have _ : (integralModel v.valuationSubring (W_O.baseChange K).toAffine).IsElliptic :=
      (integralModel_baseChange_self (R := v.valuationSubring) (K := K) W_O).symm ▸ hWO
    let W_k := (integralModel v.valuationSubring (W_O.baseChange K).toAffine).map
      (residue v.valuationSubring)
    let E₂_k := E₂_O.map (residue v.valuationSubring)
    ∃ (V_O : VariableChange v.valuationSubring)
      (F_O N_xO N_y1O N_y0O : Polynomial v.valuationSubring)
      (hVk_curve : (V_O.map (residue v.valuationSubring)) •
        WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k = E₂_k),
      V_K = V_O.map (algebraMap v.valuationSubring K) ∧
      F_O.map (algebraMap v.valuationSubring K) = veluDenomPoly (W_O.baseChange K) C V_K ∧
      IsUnit (F_O.eval 0) ∧
      N_xO.map (algebraMap v.valuationSubring K) = N_x ∧
      N_y1O.map (algebraMap v.valuationSubring K) = N_y1 ∧
      N_y0O.map (algebraMap v.valuationSubring K) = N_y0 ∧
      F_O.map (residue v.valuationSubring) =
        veluDenomPoly W_k C_k (V_O.map (residue v.valuationSubring)) ∧
      (have hbK : (bO : K) ≠ 0 := (hbO.map (algebraMap v.valuationSubring K)).ne_zero
       have hb₂π : residue v.valuationSubring b₂O ≠ 0 :=
         (hb₂O.map (residue v.valuationSubring)).ne_zero
       have hWK_tate : W_O.baseChange K = WeierstrassCurve.tateNormalForm (aO : K) (bO : K) :=
         WeierstrassCurve.map_tateNormalForm aO bO (algebraMap v.valuationSubring K)
       have hE₂k_tate : E₂_k = WeierstrassCurve.tateNormalForm
           (residue v.valuationSubring a₂O) (residue v.valuationSubring b₂O) :=
         WeierstrassCurve.map_tateNormalForm a₂O b₂O (residue v.valuationSubring)
       let P_K : (W_O.baseChange K).toAffine.Point :=
         .some 0 0 (hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK)
       let P₂_k : E₂_k.toAffine.Point :=
         .some 0 0 (hE₂k_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero
           (residue v.valuationSubring a₂O) hb₂π)
       (V_O.map (residue v.valuationSubring)) •
         (⟨WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k,
           (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom
             (integralReductionHom v W_O P_K)⟩ :
           PointedWeierstrassCurve (ResidueField v.valuationSubring)) = ⟨E₂_k, P₂_k⟩) ∧
      VeluRationalPres W_k E₂_k C_k (V_O.map (residue v.valuationSubring)) hVk_curve
        (F_O.map (residue v.valuationSubring)) (N_xO.map (residue v.valuationSubring))
        (N_y1O.map (residue v.valuationSubring)) (N_y0O.map (residue v.valuationSubring)) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  intro W_O E₂_O _ _ W_k E₂_k
  let _ : Fintype C_k := Fintype.ofFinite C_k
  let O := v.valuationSubring
  let π := residue O
  let ι := algebraMap O K
  let W_K := W_O.baseChange K
  let E₂_K := E₂_O.baseChange K
  have hmod : integralModel O W_K.toAffine = W_O := integralModel_baseChange_self (R := O) W_O
  have hWk_tate : W_k = WeierstrassCurve.tateNormalForm (π aO) (π bO) := by
    rw [show W_k = W_O.map π from congrArg (·.map π) hmod, WeierstrassCurve.map_tateNormalForm]
  have hbK : (bO : K) ≠ 0 := (hbO.map ι).ne_zero
  have hb₂K : (b₂O : K) ≠ 0 := (hb₂O.map ι).ne_zero
  have hbπ : π bO ≠ 0 := (hbO.map π).ne_zero
  have hWK_tate : W_K = WeierstrassCurve.tateNormalForm (aO : K) (bO : K) :=
    WeierstrassCurve.map_tateNormalForm aO bO ι
  have hE₂K_tate : E₂_K = WeierstrassCurve.tateNormalForm (a₂O : K) (b₂O : K) :=
    WeierstrassCurve.map_tateNormalForm a₂O b₂O ι
  let P_K : W_K.toAffine.Point :=
    .some 0 0 (hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK)
  let P₂_K : E₂_K.toAffine.Point :=
    .some 0 0 (hE₂K_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (a₂O : K) hb₂K)
  let P_k : W_k.toAffine.Point := integralReductionHom v W_O P_K
  let eW := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_K.toAffine
  let eWk := WeierstrassCurve.Affine.Point.equivBaseChangeSelf W_k.toAffine
  -- 1. Integral Velu curve `W'_O` and integral Tate normal form `V_O : VariableChange O`.
  obtain ⟨W'_O, hW'_O_ell, hW'_K, hW'_k⟩ := veluCurve_noncanonical_reduction v W_O C C_k hC_bij
  have hPk_not : eWk P_k ∉ C_k := fun hmem ↦ by
    have hpP : p • P_k = 0 := eWk.injective (by rw [map_nsmul, map_zero]; exact hCk_tor _ hmem)
    have hdvd : L ∣ p := hPk_ord ▸ addOrderOf_dvd_of_nsmul_eq_zero hpP
    have h1 : L ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hdvd)
    exact absurd (Nat.le_of_dvd one_pos h1) (by omega)
  obtain ⟨xPO, yPO, hxPK, hyPK, hxPπ, hyPπ⟩ :=
    veluImage_noncanonical_reduction v W_O C C_k hC_bij P_K hPk_not
  have hCk_card : Nat.card C_k = p := by
    let eC : C ≃ C_k := Equiv.ofBijective
      (fun Q ↦ ⟨eWk (integralReductionHom v W_O (eW.symm Q.1)),
        hC_bij.mapsTo (by change eW (eW.symm Q.1) ∈ C; simp [Q.2])⟩)
      ⟨fun Q₁ Q₂ hQ ↦ Subtype.ext <| eW.symm.injective <|
          hC_bij.injOn (by change eW (eW.symm Q₁.1) ∈ C; simp [Q₁.2])
            (by change eW (eW.symm Q₂.1) ∈ C; simp [Q₂.2])
            (eWk.injective (congrArg Subtype.val hQ)),
        fun Qk ↦ by
          obtain ⟨R, hR, hRred⟩ := hC_bij.surjOn (by change eWk (eWk.symm Qk.1) ∈ C_k; simp [Qk.2])
          refine ⟨⟨eW R, hR⟩, Subtype.ext ?_⟩
          change eWk (integralReductionHom v W_O (eW.symm (eW R))) = Qk.1
          rw [AddEquiv.symm_apply_apply, hRred, AddEquiv.apply_symm_apply]⟩
    exact (Nat.card_congr eC.symm).trans hC_card
  have hQ_k_ord :
      addOrderOf ((WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k) = L := by
    rw [← veluImagePoint_eq_toPointHom]
    exact addOrderOf_veluImagePoint_of_coprime W_k C_k hPk_ord (hCk_card.symm ▸ hcop)
  have h2Qk : 2 • (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by omega)
  have h3Qk : 3 • (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by omega)
  have hPk_ne : P_k ≠ 0 := fun h0 ↦ hPk_not (by rw [h0, map_zero]; exact C_k.zero_mem)
  obtain ⟨xPk, yPk, hnsPk, hPkeq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hPk_ne
  have hxPπ' : π xPO = veluImageX W_k.toAffine C_k P_k := hxPπ
  have hyPπ' : π yPO = veluImageY W_k.toAffine C_k P_k := hyPπ
  have hns_vPk : (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).toAffine.Nonsingular
      (π xPO) (π yPO) := by
    rw [hxPπ', hyPπ', hPkeq]
    exact nonsingular_veluImage W_k.toAffine C_k hnsPk (hPkeq ▸ hPk_not)
  have hφPk : (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k =
      .some (π xPO) (π yPO) hns_vPk := by
    conv_lhs => rw [hPkeq]
    rw [veluIsogeny_toPointHom_some W_k.toAffine C_k hnsPk (hPkeq ▸ hPk_not)]
    simp only [WeierstrassCurve.Affine.Point.some.injEq, ← hPkeq]
    exact ⟨hxPπ'.symm, hyPπ'.symm⟩
  have hψ₂_k : (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).ψ₂.evalEval (π xPO) (π yPO) ≠
      0 := (WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero _ hns_vPk).not.mpr
    (hφPk ▸ h2Qk)
  have hΨ₃_k : (WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k).Ψ₃.eval (π xPO) ≠ 0 :=
    (WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero _ hns_vPk).not.mpr (hφPk ▸ h3Qk)
  have hψ₂O : IsUnit (W'_O.ψ₂.evalEval xPO yPO) := notMem_maximalIdeal.mp fun hm ↦ hψ₂_k <| by
    have h0 := (residue_eq_zero_iff _).mpr hm
    rw [← hW'_k, WeierstrassCurve.map_ψ₂, Polynomial.map_mapRingHom_evalEval]
    exact h0
  have hΨ₃O : IsUnit (W'_O.Ψ₃.eval xPO) := notMem_maximalIdeal.mp fun hm ↦ hΨ₃_k <| by
    have h0 := (residue_eq_zero_iff _).mpr hm
    rw [← hW'_k, WeierstrassCurve.map_Ψ₃, Polynomial.eval_map_apply]
    exact h0
  let V_O : VariableChange O := W'_O.toTateNormalForm hψ₂O hΨ₃O
  have hV_K_eq : V_K = V_O.map ι := by
    have hP_notC : eW P_K ∉ C := fun hmem ↦ hPk_not (hC_bij.mapsTo hmem)
    have hnsP_K : W_K.toAffine.Nonsingular 0 0 :=
      hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK
    have hns_vPK : (WeierstrassCurve.Affine.veluCurve W_K.toAffine C).toAffine.Nonsingular
        (xPO : K) (yPO : K) := by
      rw [hxPK, hyPK]
      exact nonsingular_veluImage W_K.toAffine C hnsP_K hP_notC
    have hφPK : (WeierstrassCurve.Affine.veluIsogeny W_K.toAffine C).toPointHom P_K =
        .some (xPO : K) (yPO : K) hns_vPK := by
      dsimp only [P_K]
      rw [veluIsogeny_toPointHom_some W_K.toAffine C hnsP_K hP_notC]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hxPK.symm, hyPK.symm⟩
    have hV_pt' : V_K • (⟨WeierstrassCurve.Affine.veluCurve W_K.toAffine C,
          .some (xPO : K) (yPO : K) hns_vPK⟩ : PointedWeierstrassCurve K) =
        ⟨WeierstrassCurve.tateNormalForm (a₂O : K) (b₂O : K),
          .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero (a₂O : K) hb₂K)⟩ := by
      rw [← hφPK, hV_pt]
      have hcast0 : ∀ {E₁ E₂ : WeierstrassCurve K} (hE : E₁ = E₂)
          (h₁ : E₁.toAffine.Nonsingular 0 0) (h₂ : E₂.toAffine.Nonsingular 0 0),
          cast (congrArg (fun E : WeierstrassCurve K ↦ E.toAffine.Point) hE) (.some 0 0 h₁) =
            .some 0 0 h₂ := fun hE _ _ ↦ by subst hE; rfl
      exact PointedWeierstrassCurve.ext_cast hE₂K_tate (hcast0 hE₂K_tate _ _)
    rw [PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff] at hV_pt'
    obtain ⟨hV_smul, hr_eq, ht_eq⟩ := hV_pt'
    simp only [mul_zero, zero_add] at hr_eq ht_eq
    have hψ₂K : IsUnit ((WeierstrassCurve.Affine.veluCurve W_K.toAffine C).ψ₂.evalEval
        (xPO : K) (yPO : K)) := by
      change IsUnit ((WeierstrassCurve.Affine.veluCurve W_K.toAffine C).ψ₂.evalEval (ι xPO) (ι yPO))
      rw [← hW'_K, WeierstrassCurve.baseChange, WeierstrassCurve.map_ψ₂,
        Polynomial.map_mapRingHom_evalEval]
      exact hψ₂O.map ι
    have hΨ₃K : IsUnit ((WeierstrassCurve.Affine.veluCurve W_K.toAffine C).Ψ₃.eval (xPO : K)) := by
      change IsUnit ((WeierstrassCurve.Affine.veluCurve W_K.toAffine C).Ψ₃.eval (ι xPO))
      rw [← hW'_K, WeierstrassCurve.baseChange, WeierstrassCurve.map_Ψ₃,
        Polynomial.eval_map_apply]
      exact hΨ₃O.map ι
    have h1 : V_K = (WeierstrassCurve.Affine.veluCurve W_K.toAffine C).toTateNormalForm hψ₂K hΨ₃K :=
      WeierstrassCurve.eq_toTateNormalForm hψ₂K hΨ₃K hr_eq ht_eq hV_smul
    have hxyO : W'_O.toAffine.Equation xPO yPO := by
      have hK : (W'_O.baseChange K).toAffine.Equation (xPO : K) (yPO : K) := by
        rw [hW'_K]; exact hns_vPK.1
      rw [WeierstrassCurve.Affine.equation_iff] at hK ⊢
      apply Subtype.val_injective
      simpa [WeierstrassCurve.baseChange] using hK
    have hVO_smul := congrArg (fun E : WeierstrassCurve O ↦ E.map ι)
      (WeierstrassCurve.toTateNormalForm_smul hψ₂O hΨ₃O hxyO)
    rw [← WeierstrassCurve.map_variableChange, WeierstrassCurve.map_tateNormalForm] at hVO_smul
    change (V_O.map ι) • (W'_O.baseChange K) = _ at hVO_smul
    rw [hW'_K] at hVO_smul
    have h2 : V_O.map ι =
        (WeierstrassCurve.Affine.veluCurve W_K.toAffine C).toTateNormalForm hψ₂K hΨ₃K :=
      WeierstrassCurve.eq_toTateNormalForm hψ₂K hΨ₃K
        (by simp [V_O, VariableChange.map, ι]) (by simp [V_O, VariableChange.map, ι]) hVO_smul
    exact h1.trans h2.symm
  let V_k : VariableChange (ResidueField O) := V_O.map π
  have hVk_curve : V_k • WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k = E₂_k := by
    have hV_curve : V_K • WeierstrassCurve.Affine.veluCurve W_K.toAffine C = E₂_K :=
      congrArg PointedWeierstrassCurve.curve hV_pt
    have hO_eq : V_O • W'_O = E₂_O := by
      have hK_eq : (V_O • W'_O).baseChange K = E₂_O.baseChange K := by
        rw [WeierstrassCurve.baseChange, ← WeierstrassCurve.map_variableChange, ← hV_K_eq]
        change V_K • (W'_O.baseChange K) = E₂_K
        rw [hW'_K, hV_curve]
      ext
      · simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₁ hK_eq
      · simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₂ hK_eq
      · simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₃ hK_eq
      · simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₄ hK_eq
      · simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₆ hK_eq
    have hπ_eq := congrArg (fun E : WeierstrassCurve O ↦ E.map π) hO_eq
    rw [← WeierstrassCurve.map_variableChange, hW'_k] at hπ_eq
    exact hπ_eq
  have hE₂k_tate : E₂_k = WeierstrassCurve.tateNormalForm (π a₂O) (π b₂O) :=
    WeierstrassCurve.map_tateNormalForm a₂O b₂O π
  have hVk_pt :
      V_k • (⟨WeierstrassCurve.Affine.veluCurve W_k.toAffine C_k,
        (WeierstrassCurve.Affine.veluIsogeny W_k.toAffine C_k).toPointHom P_k⟩ :
          PointedWeierstrassCurve (ResidueField O)) =
        ⟨E₂_k, .some 0 0 (hE₂k_tate.symm ▸
          WeierstrassCurve.nonsingular_tateNormalForm_zero (π a₂O) (hb₂O.map π).ne_zero)⟩ := by
    rw [hφPk, PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff]
    refine ⟨hVk_curve, ?_, ?_⟩
    · simp [V_k, V_O, VariableChange.map]
    · simp [V_k, V_O, VariableChange.map]
  -- 2. Integrality and reduction of `F_O`, plus `IsUnit (F_O.eval 0)`.
  have hQx_unit : ∀ Q : {Q : C // Q.1 ≠ 0},
      ∃ xQ : O, (xQ : K) = Q.1.1.xCoord ∧ IsUnit xQ ∧
        π xQ = (eWk (integralReductionHom v W_O (eW.symm Q.1.1))).xCoord := fun Q ↦ by
    have hQred_ne : integralReductionHom v W_O (eW.symm Q.1.1) ≠ 0 := fun h0 ↦ Q.2 <| by
      have h0mem : (0 : W_K.toAffine.Point) ∈
          ((C.comap eW.toAddMonoidHom : AddSubgroup W_K.toAffine.Point) : Set _) := by
        change eW 0 ∈ C; rw [map_zero]; exact C.zero_mem
      have hQmem : eW.symm Q.1.1 ∈
          ((C.comap eW.toAddMonoidHom : AddSubgroup W_K.toAffine.Point) : Set _) := by
        change eW (eW.symm Q.1.1) ∈ C; simp [Q.1.2]
      have h1 := hC_bij.injOn hQmem h0mem (h0.trans (map_zero _).symm)
      have h2 := congrArg eW h1
      simpa using h2
    have hnot : ¬ (eW.symm Q.1.1 = 0 ∨ 1 < v (eW.symm Q.1.1).xCoord) :=
      (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff v (eW.symm Q.1.1)).not.mp hQred_ne
    push Not at hnot
    have hQx_eq : (eW.symm Q.1.1).xCoord = Q.1.1.xCoord := by
      have h := WeierstrassCurve.Affine.Point.xCoord_equivBaseChangeSelf W_K.toAffine
        (eW.symm Q.1.1)
      rw [AddEquiv.apply_symm_apply] at h
      exact h.symm
    have hvx : v Q.1.1.xCoord ≤ 1 := hQx_eq ▸ hnot.2
    let xQ : O := ⟨Q.1.1.xCoord, (v.mem_valuationSubring_iff _).mpr hvx⟩
    obtain ⟨qx, qy, hqns, hQeq⟩ :=
      WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero hnot.1
    have hqx_eq : qx = Q.1.1.xCoord := by
      rw [← hQx_eq, hQeq, WeierstrassCurve.Affine.Point.xCoord_some]
    have hns_red : W_k.toAffine.Nonsingular (π ⟨qx, (v.mem_valuationSubring_iff _).mpr
        (hqx_eq.symm ▸ hvx)⟩) (π ⟨qy, (v.mem_valuationSubring_iff _).mpr
        (WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hqns.1
          (hqx_eq.symm ▸ hvx))⟩) := by
      have hmem : (WeierstrassCurve.Affine.Point.some qx qy hqns : W_K.toAffine.Point) ∈
          W_K.toAffine.nonsingularReduction v := by simp
      exact (WeierstrassCurve.Affine.some_mem_nonsingularReduction_iff v hqns
        (hqx_eq.symm ▸ hvx)).mp hmem
    have hred_eq : integralReductionHom v W_O (eW.symm Q.1.1) =
        .some (π ⟨qx, (v.mem_valuationSubring_iff _).mpr (hqx_eq.symm ▸ hvx)⟩)
          (π ⟨qy, (v.mem_valuationSubring_iff _).mpr
            (WeierstrassCurve.Affine.valuation_y_le_one_of_valuation_x_le_one v hqns.1
              (hqx_eq.symm ▸ hvx))⟩) hns_red := by
      change WeierstrassCurve.Affine.Point.reductionHom v (eW.symm Q.1.1) = _
      rw [hQeq]
      exact WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v hqns
        (hqx_eq.symm ▸ hvx) hns_red
    have hπxQ : π xQ = (eWk (integralReductionHom v W_O (eW.symm Q.1.1))).xCoord := by
      rw [WeierstrassCurve.Affine.Point.xCoord_equivBaseChangeSelf, hred_eq,
        WeierstrassCurve.Affine.Point.xCoord_some]
      exact congrArg π (Subtype.ext hqx_eq.symm)
    refine ⟨xQ, rfl, notMem_maximalIdeal.mp fun hm ↦ ?_, hπxQ⟩
    have hxπ0 : π xQ = 0 := (residue_eq_zero_iff _).mpr hm
    have hred_x0 : (integralReductionHom v W_O (eW.symm Q.1.1)).xCoord = 0 := by
      rw [← WeierstrassCurve.Affine.Point.xCoord_equivBaseChangeSelf W_k.toAffine, ← hπxQ, hxπ0]
    have hPk_some : P_k = .some 0 0 (hWk_tate.symm ▸
        WeierstrassCurve.nonsingular_tateNormalForm_zero (π aO) hbπ) := by
      have hns0 : W_K.toAffine.Nonsingular 0 0 :=
        hWK_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (aO : K) hbK
      have hns0_k : W_k.toAffine.Nonsingular 0 0 :=
        hWk_tate.symm ▸ WeierstrassCurve.nonsingular_tateNormalForm_zero (π aO) hbπ
      have h0 : π (⟨0, by simp⟩ : O) = 0 := map_zero π
      have hred0 := WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one v
        (W := W_K.toAffine) hns0 (by simp) (by
          change W_k.toAffine.Nonsingular (π ⟨0, by simp⟩) (π ⟨0, by simp⟩)
          rw [h0]; exact hns0_k)
      change WeierstrassCurve.Affine.Point.reductionHom v P_K = _
      rw [show P_K = .some 0 0 hns0 from rfl, hred0]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨map_zero π, map_zero π⟩
    have hQ_pm : integralReductionHom v W_O (eW.symm Q.1.1) = P_k ∨
        integralReductionHom v W_O (eW.symm Q.1.1) = -P_k := by
      have hcast : ∀ {E₁ E₂ : WeierstrassCurve (ResidueField O)} (hE : E₁ = E₂)
          (R : E₁.toAffine.Point) (hR0 : R ≠ 0) (hRx : R.xCoord = 0)
          (h0₁ : E₁.toAffine.Nonsingular 0 0) (h0₂ : E₂.toAffine.Nonsingular 0 0)
          (hb2 : E₂ = WeierstrassCurve.tateNormalForm (π aO) (π bO)),
          R = .some 0 0 h0₁ ∨ R = -(.some 0 0 h0₁) := by
        intro E₁ E₂ hE R hR0 hRx h0₁ _ hb2
        subst hE; subst hb2
        exact (tateNormalForm_xCoord_eq_zero_iff hbπ R hR0).mp hRx
      rw [hPk_some]
      exact hcast hWk_tate _ hQred_ne hred_x0 _
        (WeierstrassCurve.nonsingular_tateNormalForm_zero (π aO) hbπ) rfl
    apply hPk_not
    rcases hQ_pm with h | h
    · rw [← h]; exact hC_bij.mapsTo (by change eW (eW.symm Q.1.1) ∈ C; simp [Q.1.2])
    · have hneg : P_k = -integralReductionHom v W_O (eW.symm Q.1.1) := by rw [h, neg_neg]
      rw [hneg, map_neg]
      exact C_k.neg_mem (hC_bij.mapsTo (by change eW (eW.symm Q.1.1) ∈ C; simp [Q.1.2]))
  choose xQ hxQ_K hxQ_u hxQ_π using hQx_unit
  let F_O : Polynomial O := Polynomial.C ((V_O.u : O) ^ 2) *
    ∏ Q : {Q : C // Q.1 ≠ 0}, (Polynomial.X - Polynomial.C (xQ Q))
  have hF_O_map : F_O.map ι = veluDenomPoly W_K C V_K := by
    rw [veluDenomPoly_def]
    dsimp only [F_O]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, hV_K_eq]
    congr 1
    · refine Finset.prod_congr rfl fun Q _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (Polynomial.X - Polynomial.C ·) (hxQ_K Q)
  have hF_O_ev0 : IsUnit (F_O.eval 0) := by
    dsimp only [F_O]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine (V_O.u.isUnit.pow 2).mul (IsUnit.prod_univ_iff.mpr fun Q ↦ ?_)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    exact (hxQ_u Q).neg
  have hF_O_π : F_O.map π = veluDenomPoly W_k C_k V_k := by
    let eC : {Q : C // Q.1 ≠ 0} ≃ {Q : C_k // Q.1 ≠ 0} :=
      Equiv.ofBijective (fun Q ↦ ⟨⟨eWk (integralReductionHom v W_O (eW.symm Q.1.1)),
          hC_bij.mapsTo (by change eW (eW.symm Q.1.1) ∈ C; simp [Q.1.2])⟩, fun h0 ↦ Q.2 <| by
        have h0' : integralReductionHom v W_O (eW.symm Q.1.1) = 0 :=
          eWk.injective (h0.trans (map_zero eWk).symm)
        have h1 := hC_bij.injOn (by change eW (eW.symm Q.1.1) ∈ C; simp [Q.1.2])
          (by change eW 0 ∈ C; rw [map_zero]; exact C.zero_mem) (h0'.trans (map_zero _).symm)
        have h2 := congrArg eW h1
        simpa using h2⟩) <| by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun Q₁ Q₂ hQ ↦ ?_, ?_⟩
        · have h1 : integralReductionHom v W_O (eW.symm Q₁.1.1) =
              integralReductionHom v W_O (eW.symm Q₂.1.1) :=
            eWk.injective (congrArg (fun x : {Q : C_k // Q.1 ≠ 0} ↦ x.1.1) hQ)
          have h2 := hC_bij.injOn (by change eW (eW.symm Q₁.1.1) ∈ C; simp [Q₁.1.2])
            (by change eW (eW.symm Q₂.1.1) ∈ C; simp [Q₂.1.2]) h1
          exact Subtype.ext (Subtype.ext (by simpa using congrArg eW h2))
        · let e₁ : {Q : C // Q.1 ≠ 0} ≃ {Q : C // Q ≠ 0} := Equiv.subtypeEquivRight fun Q ↦
            ⟨fun h h0 ↦ h (congrArg Subtype.val h0), fun h h0 ↦ h (Subtype.ext h0)⟩
          let e₂ : {Q : C_k // Q.1 ≠ 0} ≃ {Q : C_k // Q ≠ 0} := Equiv.subtypeEquivRight fun Q ↦
            ⟨fun h h0 ↦ h (congrArg Subtype.val h0), fun h h0 ↦ h (Subtype.ext h0)⟩
          rw [Fintype.card_congr e₁, Fintype.card_congr e₂, Fintype.card_subtype_compl,
            Fintype.card_subtype_compl, Fintype.card_subtype_eq (0 : C),
            Fintype.card_subtype_eq (0 : C_k), ← Nat.card_eq_fintype_card,
            ← Nat.card_eq_fintype_card, hC_card, hCk_card]
    rw [veluDenomPoly_def]
    dsimp only [F_O]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    congr 1
    refine Finset.prod_equiv eC (by simp) fun Q _ ↦ ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hxQ_π Q]
    rfl
  -- 3. Paired Vandermonde integrality and residue-field identification for `N_x, N_y1, N_y0`.
  obtain ⟨N_xO, N_y1O, N_y0O, hNxO, hNy1O, hNy0O, hPres_k⟩ :=
    velu_vandermonde_lift_of_bijOn v hp W_O E₂_O C C_k hCk_card hC_bij V_K V_O hV_K_eq
      (congrArg PointedWeierstrassCurve.curve hV_pt) hVk_curve F_O hF_O_map hF_O_π
      N_x N_y1 N_y0 hNx_deg hNy1_deg hNy0_deg hPres
  exact ⟨V_O, F_O, N_xO, N_y1O, N_y0O, hVk_curve, hV_K_eq, hF_O_map, hF_O_ev0, hNxO, hNy1O,
    hNy0O, hF_O_π, hVk_pt, hPres_k⟩

end NonCanonicalValuationIntegrality

end PaperLib.NumberTheory.Iwasawa.VeluSmoothCover
