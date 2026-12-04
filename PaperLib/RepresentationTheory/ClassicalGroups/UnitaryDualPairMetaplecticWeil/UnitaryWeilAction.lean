/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.UnitaryDualPair
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.RaoPerrinCocycle
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.KudlaUnitarySplitting
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DoubledSpace
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DiagonalLagrangian
public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Split Unitary Weil Representations, Doubling Seesaw Duality, and the Rallis Projection

Split metaplectic Weil representations for unitary dual pairs $(U(V, h_V), U(W, h_W))$, explicit
doubled-space Siegel parabolic Schrödinger–Weil actions, doubling seesaw duality via contragredient
representations and partial Fourier transforms, degenerate Siegel principal series $I(s, \chi_V)$,
and the Rallis projection map at $s_0 = (m - n)/2$, proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.UnitaryDualPairWeil.splitWeilRep`, `dualPairSplitWeilRep`, `doubledTensorEquiv`,
  `doubledTensorPairing`, `tensorEquivF`, `doubledSiegelLeviAct`, `doubledUnipQuadForm`,
  `doubledSiegelUnipAct`, `doubledSiegelParabolicWeil`, `doubledSiegelParabolicSymp`,
  `leftWeilAct`: split Weil representations and Siegel parabolic Schrödinger–Weil action.
* `PaperLib.UnitaryDualPairWeil.contragredientRep`, `conjugateLinearRep`, `stdDualEquiv`,
  `kernelTensorEquiv`, `kernelRepAction`, `prodPolarizedPairing`, `doublingHeisenbergEquiv`,
  `doublingPartialFourier`, `doublingSeesawEquiv`, `EquivLinearMap`, `commutingLeftAction`,
  `seesawHomEquiv`: doubling seesaw realizations and adjunction.
* `PaperLib.UnitaryDualPairWeil.siegelInducingChar`, `SiegelInducedRep`, `siegelInducedAction`,
  `rallisProjection`, `doubledSiegelParabolicRallis`: degenerate principal series and Rallis
  projection.

## Main results

* `PaperLib.UnitaryDualPairWeil.splitWeilRep_mul_twist`, `commute_dualPairSplitWeilRep_inl_inr`,
  `dualPairSplitWeilRep_mul_twist`, `traceSympForm_doubledTensorEquiv_symm`,
  `doubledSiegelLeviAct_conj_unip`, `doubledSiegelParabolicWeil_apply_zero`,
  `doubledSiegelParabolicWeil_intertwines`, `commute_leftWeilAct_doubledSiegelParabolicWeil`.
* `PaperLib.UnitaryDualPairWeil.kudlaSplitFactor_doubledIsometryEmbed`,
  `kudlaSplitFactor_diagUnitaryEmbed`, `doubledSeesawSplitting_eq`,
  `stdDualEquiv_intertwines_contragredient`, `conjugateLinearRep_schrodingerRepUnits`,
  `kernelTensorEquiv_intertwines`, `doublingPartialFourier_intertwines_heisenberg`,
  `doublingPartialFourier_intertwines_diagLevi`, `doublingSeesawEquiv_intertwines_diagLevi`.
* `PaperLib.UnitaryDualPairWeil.rallisProjection_mem`, `rallisProjection_equivariant`,
  `rallisProjection_left_invariant`, `rallisProjection_apply_one`,
  `rallisProjection_ne_zero_of_apply_zero_ne_zero`,
  `doubledSiegelParabolicRallis_equivariant_and_invariant`.

## References

* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994),
  361–401; S. S. Kudla, S. Rallis, Ann. of Math. (2) 140 (1994), 1–80.
* A. Ichino, Math. Z. 247 (2004), 241–277; E. M. Lapid, S. Rallis, de Gruyter (2005), 309–359;
  W. T. Gan, Y. Qiu, S. Takeda, Invent. Math. 198 (2014), 739–831;
  S. Yamana, Invent. Math. 196 (2014), 651–732.
-/

public section

namespace PaperLib

open PaperLib
open scoped BigOperators TensorProduct

namespace UnitaryDualPairWeil

/-! ### 1. Split Weil Representations and Doubled Siegel Parabolic Action -/

section SplitWeilRep

variable {F E V W S : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W] [AddCommGroup S] [Module ℂ S]
  (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) {ωEF : Fˣ →* ℂˣ}

/-- Split Weil representation of `U(W, hW)` via Kudla's canonical splitting `kudlaSplittingHom`. -/
noncomputable def splitWeilRep {m : ℕ} {χV : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF m χV)
    {hW : W →ₗ⋆[E] W →ₗ[E] E} (hndW : hW.Nondegenerate)
    (ωMp : MetaplecticExt (unitaryRaoCocycle Q h2 ωEF m hndW) →* (S ≃ₗ[ℂ] S)) :
    hW.unitaryIsometrySubgroup →* (S ≃ₗ[ℂ] S) :=
  ωMp.comp (kudlaSplittingHom Q h2 hχ hndW)

/-- Character-twist covariance of `splitWeilRep`. -/
theorem splitWeilRep_mul_twist {m : ℕ} {χV μ : Eˣ →* ℂˣ}
    (hχ : IsSplittingChar ωEF m χV) (hμ : IsBaseTrivialChar F μ)
    {hW : W →ₗ⋆[E] W →ₗ[E] E} (hndW : hW.Nondegenerate)
    (ωMp : MetaplecticExt (unitaryRaoCocycle Q h2 ωEF m hndW) →* (S ≃ₗ[ℂ] S))
    (g : hW.unitaryIsometrySubgroup) :
    splitWeilRep Q h2 (isSplittingChar_mul_of_baseTrivial hχ hμ) hndW ωMp g =
      ωMp (mpPhaseIncl _ (descendBaseTrivialChar Q h2 μ hμ (unitaryDetHom hndW g))⁻¹) *
        splitWeilRep Q h2 hχ hndW ωMp g := by
  change ωMp (kudlaSplittingHom Q h2 (isSplittingChar_mul_of_baseTrivial hχ hμ) hndW g) = _
  rw [kudlaSplittingHom_mul_twist Q h2 hχ hμ hndW g, map_mul]; rfl

/-- Joint split Weil representation of `U(V, hV) × U(W, hW)` via `dualPairKudlaSplittingHom`. -/
noncomputable def dualPairSplitWeilRep {χV χW : Eˣ →* ℂˣ}
    (hχV : IsSplittingChar ωEF (Module.finrank E V) χV)
    (hχW : IsSplittingChar ωEF (Module.finrank E W) χW)
    {hV : V →ₗ⋆[E] V →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
    (ωMp : MetaplecticExt (dualPairRaoCocycle Q h2 ωEF hndV hndW) →* (S ≃ₗ[ℂ] S)) :
    (hV.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup) →* (S ≃ₗ[ℂ] S) :=
  ωMp.comp (dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW)

/-- The `U(V)` and `U(W)` actions in `dualPairSplitWeilRep` commute. -/
theorem commute_dualPairSplitWeilRep_inl_inr {χV χW : Eˣ →* ℂˣ}
    (hχV : IsSplittingChar ωEF (Module.finrank E V) χV)
    (hχW : IsSplittingChar ωEF (Module.finrank E W) χW)
    {hV : V →ₗ⋆[E] V →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
    (ωMp : MetaplecticExt (dualPairRaoCocycle Q h2 ωEF hndV hndW) →* (S ≃ₗ[ℂ] S))
    (g : hV.unitaryIsometrySubgroup) (h : hW.unitaryIsometrySubgroup) :
    Commute (dualPairSplitWeilRep Q h2 hχV hχW hndV hndW ωMp (g, 1))
      (dualPairSplitWeilRep Q h2 hχV hχW hndV hndW ωMp (1, h)) :=
  (commute_dualPairKudlaSplittingHom_inl_inr Q h2 hχV hχW hndV hndW g h).map ωMp

/-- Character-twist covariance of `dualPairSplitWeilRep`. -/
theorem dualPairSplitWeilRep_mul_twist {χV χW μV μW : Eˣ →* ℂˣ}
    (hχV : IsSplittingChar ωEF (Module.finrank E V) χV)
    (hχW : IsSplittingChar ωEF (Module.finrank E W) χW)
    (hμV : IsBaseTrivialChar F μV) (hμW : IsBaseTrivialChar F μW)
    {hV : V →ₗ⋆[E] V →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
    (ωMp : MetaplecticExt (dualPairRaoCocycle Q h2 ωEF hndV hndW) →* (S ≃ₗ[ℂ] S))
    (g : hV.unitaryIsometrySubgroup) (h : hW.unitaryIsometrySubgroup) :
    dualPairSplitWeilRep Q h2 (isSplittingChar_mul_of_baseTrivial hχV hμV)
        (isSplittingChar_mul_of_baseTrivial hχW hμW) hndV hndW ωMp (g, h) =
      ωMp (mpPhaseIncl _ ((descendBaseTrivialChar Q h2 μW hμW (unitaryDetHom hndV g))⁻¹ *
        (descendBaseTrivialChar Q h2 μV hμV (unitaryDetHom hndW h))⁻¹)) *
        dualPairSplitWeilRep Q h2 hχV hχW hndV hndW ωMp (g, h) := by
  change ωMp (dualPairKudlaSplittingHom Q h2 _ _ hndV hndW (g, h)) = _
  rw [dualPairKudlaSplittingHom_mul_twist Q h2 hχV hχW hμV hμW hndV hndW g h, map_mul]; rfl

end SplitWeilRep

section DoubledSiegelWeil

variable {F E V W : Type*}

/-- Canonical `E`-linear polarization identification of `V ⊗[E] (W × W)` with
`(V ⊗[E] W) × (V ⊗[E] W)`. -/
def doubledTensorEquiv (E V W : Type*) [CommRing E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] [Invertible (2 : E)] :
    (V ⊗[E] (W × W)) ≃ₗ[E] ((V ⊗[E] W) × (V ⊗[E] W)) :=
  (TensorProduct.congr (LinearEquiv.refl E V)
    (DoubledUnitary.doubledPolarizationEquiv E W).symm).trans (TensorProduct.prodRight E E V W W)

/-- Evaluation of `doubledTensorEquiv` on a pure tensor. -/
@[simp] theorem doubledTensorEquiv_tmul [CommRing E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] [Invertible (2 : E)] (v : V) (w₁ w₂ : W) :
    doubledTensorEquiv E V W (v ⊗ₜ[E] (w₁, w₂)) =
      (v ⊗ₜ[E] (⅟(2 : E) • (w₁ + w₂)), v ⊗ₜ[E] (w₁ - w₂)) := by
  simp [doubledTensorEquiv, DoubledUnitary.doubledPolarizationEquiv_symm_apply]

/-- The `F`-bilinear duality pairing between `V ⊗[E] W^Δ` and `V ⊗[E] W^∇`. -/
def doubledTensorPairing [CommRing F] [CommRing E] [Algebra F E] [StarRing E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    [AddCommGroup W] [Module E W] (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E) :
    (V ⊗[E] W) →ₗ[F] (V ⊗[E] W) →ₗ[F] F :=
  traceSympForm tr hstar hV hW

/-- Exact symplectic isometry under `doubledTensorEquiv`. -/
theorem traceSympForm_doubledTensorEquiv_symm [CommRing F] [CommRing E] [Algebra F E]
    [StarRing E] [Invertible (2 : E)]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [AddCommGroup W] [Module E W]
    (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV : V →ₗ⋆[E] V →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (hskew : (tensorSesqForm hV hW).IsSkewHermitian) (htr_skew : ∀ z : E, star z = -z → tr z = 0)
    (u v : (V ⊗[E] W) × (V ⊗[E] W)) :
    traceSympForm tr hstar hV (DoubledUnitary.doubledForm hW)
        ((doubledTensorEquiv E V W).symm u) ((doubledTensorEquiv E V W).symm v) =
      polarizedSympForm (doubledTensorPairing tr hstar hV hW) u v := by
  have hts : ∀ x y : V ⊗[E] (W × W),
      tensorSesqForm hV (DoubledUnitary.doubledForm hW) x y =
        tensorSesqForm hV hW (doubledTensorEquiv E V W x).1 (doubledTensorEquiv E V W y).2 +
        tensorSesqForm hV hW (doubledTensorEquiv E V W x).2 (doubledTensorEquiv E V W y).1 := by
    intro x y; induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]; ring
    | tmul v₁ p₁ =>
      induction y using TensorProduct.inductionOn with
      | add a b ha hb => simp [map_add, ha, hb]; ring
      | tmul v₂ p₂ =>
        rcases p₁ with ⟨w₁, w₁'⟩; rcases p₂ with ⟨w₂, w₂'⟩
        rw [doubledTensorEquiv_tmul, doubledTensorEquiv_tmul, tensorSesqForm_tmul,
          tensorSesqForm_tmul, tensorSesqForm_tmul, ← mul_add]; congr 1
        have hpol := DoubledUnitary.doubledForm_doubledPolarizationEquiv hW
          ((DoubledUnitary.doubledPolarizationEquiv E W).symm (w₁, w₁'))
          ((DoubledUnitary.doubledPolarizationEquiv E W).symm (w₂, w₂'))
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          DoubledUnitary.doubledHyperbolicForm_apply,
          DoubledUnitary.doubledPolarizationEquiv_symm_apply,
          DoubledUnitary.doubledPolarizationEquiv_symm_apply] at hpol
        exact hpol
  have hxy := hts ((doubledTensorEquiv E V W).symm u) ((doubledTensorEquiv E V W).symm v)
  simp only [LinearEquiv.apply_symm_apply] at hxy
  rw [traceSympForm_apply, hxy, map_add, polarizedSympForm_apply,
    ← traceSympForm_apply tr hstar hV hW u.1 v.2, ← traceSympForm_apply tr hstar hV hW u.2 v.1,
    traceSympForm_skew (tr := tr) (hstar := hstar) hskew htr_skew v.1 u.2, ← sub_eq_add_neg]; rfl

section ExplicitSiegelParabolicAction

variable [Field F] [Field E] [Algebra F E] [StarRing E] [Invertible (2 : F)] [Invertible (2 : E)]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]

/-- Restrict an `E`-linear equivalence on `V ⊗[E] W` to an `F`-linear equivalence. -/
def tensorEquivF {V' W' : Type*} [AddCommGroup V'] [Module F V'] [Module E V']
    [IsScalarTower F E V'] [AddCommGroup W'] [Module E W']
    (e : (V' ⊗[E] W') ≃ₗ[E] (V' ⊗[E] W')) : (V' ⊗[E] W') ≃ₗ[F] (V' ⊗[E] W') where
  toFun := e; invFun := e.symm; map_add' := e.map_add; left_inv := e.left_inv
  right_inv := e.right_inv
  map_smul' c x := by
    change e (c • x) = c • e x; rw [← algebraMap_smul E c x, ← algebraMap_smul E c (e x), map_smul]

variable (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
  (hV : V →ₗ⋆[E] V →ₗ[E] E) {hW : W →ₗ⋆[E] W →ₗ[E] E} (hsep : hW.SeparatingRight) {ε : E}
  (hW_eps : ∀ x y : W, star (hW x y) = ε * hW y x) (hε : star ε * ε = 1)
  (ψ : AddChar F ℂ) (χV : Eˣ →* ℂˣ) (absE : Eˣ →* NNReal) (mDim : ℕ)

omit [StarRing E] [Invertible (2 : E)] in
private lemma absE_coe_pos (z : Eˣ) : (0 : ℝ) < (absE z : ℝ) :=
  NNReal.coe_pos.mpr <| pos_iff_ne_zero.mpr fun h0 ↦ one_ne_zero <| by
    have h1 : absE (z * z⁻¹) = 1 := by rw [mul_inv_cancel, map_one]
    rw [map_mul, h0, zero_mul] at h1; exact h1.symm

private noncomputable def absECpowHom (c : ℂ) : Eˣ →* ℂ where
  toFun z := ((absE z : ℝ) : ℂ) ^ c
  map_one' := by simp
  map_mul' z₁ z₂ := by
    simp only [map_mul, NNReal.coe_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) c

omit [Invertible (2 : E)] in
private lemma hypLeviHom_fst_zero (m : W ≃ₗ[E] W) (w : W) :
    (((DoubledUnitary.hypLeviHom hsep hW_eps hε m : (W × W) ≃ₗ[E] (W × W)) (w, 0)).1, (0 : W)) =
      (DoubledUnitary.hypLeviHom hsep hW_eps hε m : (W × W) ≃ₗ[E] (W × W)) (w, 0) :=
  Prod.ext rfl (by rw [DoubledUnitary.hypLeviHom_apply_snd]; simp)

private noncomputable def hypLeviFst : (W ≃ₗ[E] W) →* (W ≃ₗ[E] W) where
  toFun m :=
    { toFun := fun w ↦
        ((DoubledUnitary.hypLeviHom hsep hW_eps hε m : (W × W) ≃ₗ[E] (W × W)) (w, 0)).1
      invFun := fun w ↦
        ((DoubledUnitary.hypLeviHom hsep hW_eps hε m⁻¹ : (W × W) ≃ₗ[E] (W × W)) (w, 0)).1
      map_add' := fun x y ↦ by rw [show (x + y, (0 : W)) = (x, 0) + (y, 0) by simp, map_add]; rfl
      map_smul' := fun c x ↦ by rw [show (c • x, (0 : W)) = c • (x, 0) by simp, map_smul]; rfl
      left_inv := fun w ↦ by
        dsimp only; rw [hypLeviHom_fst_zero]
        exact congrArg Prod.fst (show ((DoubledUnitary.hypLeviHom hsep hW_eps hε m⁻¹ *
          DoubledUnitary.hypLeviHom hsep hW_eps hε m :
          (DoubledUnitary.doubledHyperbolicForm hW).unitaryIsometrySubgroup) :
            (W × W) ≃ₗ[E] (W × W)) (w, 0) = (w, 0) by rw [← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun w ↦ by
        dsimp only; rw [hypLeviHom_fst_zero]
        exact congrArg Prod.fst (show ((DoubledUnitary.hypLeviHom hsep hW_eps hε m *
          DoubledUnitary.hypLeviHom hsep hW_eps hε m⁻¹ :
          (DoubledUnitary.doubledHyperbolicForm hW).unitaryIsometrySubgroup) :
            (W × W) ≃ₗ[E] (W × W)) (w, 0) = (w, 0) by
          rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
  map_one' := LinearEquiv.ext fun w ↦ by
    change ((DoubledUnitary.hypLeviHom hsep hW_eps hε 1 : (W × W) ≃ₗ[E] (W × W)) (w, 0)).1 = w
    rw [map_one]; rfl
  map_mul' m₁ m₂ := LinearEquiv.ext fun w ↦ by
    change ((DoubledUnitary.hypLeviHom hsep hW_eps hε (m₁ * m₂) :
        (W × W) ≃ₗ[E] (W × W)) (w, 0)).1 =
      ((DoubledUnitary.hypLeviHom hsep hW_eps hε m₁ : (W × W) ≃ₗ[E] (W × W))
        (((DoubledUnitary.hypLeviHom hsep hW_eps hε m₂ : (W × W) ≃ₗ[E] (W × W)) (w, 0)).1, 0)).1
    rw [hypLeviHom_fst_zero, map_mul]; rfl

omit [Invertible (2 : E)] in
private lemma hypLeviFst_conj_skew (m : W ≃ₗ[E] W)
    (T : Multiplicative (DoubledUnitary.skewAdjointEnd hW)) (x : W) :
    m ((Multiplicative.toAdd T).1 ((hypLeviFst hsep hW_eps hε m).symm x)) =
      (Multiplicative.toAdd (DoubledUnitary.siegelLeviAction hsep hW_eps hε m T)).1 x := by
  have hconj := congrArg
    (fun g : (DoubledUnitary.doubledHyperbolicForm hW).unitaryIsometrySubgroup ↦
      ((g : (W × W) ≃ₗ[E] (W × W)) (x, 0)).2)
    (DoubledUnitary.hypLeviHom_conj_hypUnipotentHom hsep hW_eps hε m T)
  have hinv : ((DoubledUnitary.hypLeviHom hsep hW_eps hε m : (W × W) ≃ₗ[E] (W × W)).symm) (x, 0) =
      ((hypLeviFst hsep hW_eps hε m).symm x, 0) := by
    rw [show (DoubledUnitary.hypLeviHom hsep hW_eps hε m : (W × W) ≃ₗ[E] (W × W)).symm =
      (DoubledUnitary.hypLeviHom hsep hW_eps hε m⁻¹ : (W × W) ≃ₗ[E] (W × W)) by rw [map_inv]; rfl]
    exact Prod.ext rfl (by rw [DoubledUnitary.hypLeviHom_apply_snd]; simp)
  have hstep : (((DoubledUnitary.hypLeviHom hsep hW_eps hε m * DoubledUnitary.hypUnipotentHom T *
      (DoubledUnitary.hypLeviHom hsep hW_eps hε m)⁻¹ :
        (DoubledUnitary.doubledHyperbolicForm hW).unitaryIsometrySubgroup) :
        (W × W) ≃ₗ[E] (W × W)) (x, 0)).2 =
      m ((Multiplicative.toAdd T).1 ((hypLeviFst hsep hW_eps hε m).symm x)) := by
    change ((DoubledUnitary.hypLeviHom hsep hW_eps hε m : (W × W) ≃ₗ[E] (W × W))
      ((DoubledUnitary.hypUnipotentHom T : (W × W) ≃ₗ[E] (W × W))
        ((DoubledUnitary.hypLeviHom hsep hW_eps hε m :
          (W × W) ≃ₗ[E] (W × W)).symm (x, 0)))).2 = _
    rw [hinv, DoubledUnitary.hypUnipotentHom_apply, DoubledUnitary.hypLeviHom_apply_snd, zero_add]
  rw [hstep, DoubledUnitary.hypUnipotentHom_apply, zero_add] at hconj; exact hconj

private def tensorRightEndF (T : Module.End E W) : (V ⊗[E] W) →ₗ[F] (V ⊗[E] W) :=
  (TensorProduct.map (LinearMap.id : V →ₗ[E] V) T).restrictScalars F

private noncomputable def siegelHypResidual (p : DoubledUnitary.siegelParabolic hW hsep) :
    (DoubledUnitary.doubledHyperbolicForm hW).unitaryIsometrySubgroup :=
  (DoubledUnitary.unitaryIsometrySubgroupCongr (DoubledUnitary.doubledPolarizationEquiv E W)
    (DoubledUnitary.doubledForm_doubledPolarizationEquiv hW)).symm p.1 *
    (DoubledUnitary.hypLeviHom hsep hW_eps hε (DoubledUnitary.siegelLeviProj hW hsep p))⁻¹

private lemma siegelHypResidual_props (p : DoubledUnitary.siegelParabolic hW hsep) :
    (∀ y : W, (siegelHypResidual hsep hW_eps hε p : (W × W) ≃ₗ[E] (W × W)) (0, y) = (0, y)) ∧
    (∀ x : W, ((siegelHypResidual hsep hW_eps hε p : (W × W) ≃ₗ[E] (W × W)) (x, 0)).1 = x) := by
  let φ := DoubledUnitary.doubledPolarizationEquiv E W
  let hφ := DoubledUnitary.doubledForm_doubledPolarizationEquiv hW
  let m := DoubledUnitary.siegelLeviProj hW hsep p
  have hsepL : hW.SeparatingLeft := fun x hx ↦ hsep x fun y ↦ by
    have hst := congrArg star (hx y); rw [hW_eps, star_zero] at hst
    exact (mul_eq_zero.mp hst).resolve_left (fun h0 ↦ one_ne_zero (by rw [← hε, h0, mul_zero]))
  have h0 : ∀ y : W, (siegelHypResidual hsep hW_eps hε p :
      (W × W) ≃ₗ[E] (W × W)) (0, y) = (0, y) := fun y ↦ by
    have hright : ∀ z : W, ((DoubledUnitary.unitaryIsometrySubgroupCongr φ hφ).symm p.1 :
        (W × W) ≃ₗ[E] (W × W)) (0, z) = (0, m z) := fun z ↦ by
      have hmem : (p.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, z)) ∈
          DoubledUnitary.antiDiagLagr hW hsep := by
        rw [← (DoubledUnitary.mem_siegelParabolic_iff hW hsep).mp p.2,
          DoubledUnitary.LagrSubmodule.mem_smul_iff, LinearEquiv.symm_apply_apply]
        exact DoubledUnitary.mem_antiDiagSubmodule_iff.mpr (by simp [φ])
      have hfst : ((p.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, z))).1 = m (⅟(2 : E) • z) := by
        rw [show φ (0, z) = (⅟(2 : E) • z, -(⅟(2 : E) • z)) by simp [φ]]
        exact (DoubledUnitary.siegelLeviProj_apply hW hsep p _).symm
      have hsnd : ((p.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, z))).2 = -m (⅟(2 : E) • z) := by
        rw [← hfst, DoubledUnitary.mem_antiDiagSubmodule_iff.mp hmem, neg_neg]
      change φ.symm ((p.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, z))) = (0, m z)
      rw [DoubledUnitary.doubledPolarizationEquiv_symm_apply, hfst, hsnd]
      exact Prod.ext (by simp) (by
        rw [sub_neg_eq_add, ← map_add, ← two_smul E (⅟(2 : E) • z), smul_smul, mul_invOf_self,
          one_smul])
    have hinv : (DoubledUnitary.hypLeviHom hsep hW_eps hε m⁻¹ : (W × W) ≃ₗ[E] (W × W)) (0, y) =
        (0, m.symm y) :=
      Prod.ext (hsepL _ fun z ↦ by
        simpa using DoubledUnitary.apply_hypLeviHom_fst hsep hW_eps hε m⁻¹ (0, y) (m z))
        (by rw [DoubledUnitary.hypLeviHom_apply_snd]; rfl)
    have h1 : (siegelHypResidual hsep hW_eps hε p : (W × W) ≃ₗ[E] (W × W)) (0, y) =
        ((DoubledUnitary.unitaryIsometrySubgroupCongr φ hφ).symm p.1 : (W × W) ≃ₗ[E] (W × W))
          ((DoubledUnitary.hypLeviHom hsep hW_eps hε m⁻¹ : (W × W) ≃ₗ[E] (W × W)) (0, y)) := by
      rw [siegelHypResidual, ← map_inv]; rfl
    rw [h1, hinv, hright, m.apply_symm_apply]
  refine ⟨h0, fun x ↦ sub_eq_zero.mp (hsepL _ fun y ↦ ?_)⟩
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have hpres := (siegelHypResidual hsep hW_eps hε p).2 (x, 0) (0, y)
  rw [h0 y] at hpres; simpa [DoubledUnitary.doubledHyperbolicForm_apply] using hpres

private noncomputable def siegelUnipPart (p : DoubledUnitary.siegelParabolic hW hsep) :
    Multiplicative (DoubledUnitary.skewAdjointEnd hW) :=
  Multiplicative.ofAdd ⟨
    { toFun := fun x ↦ ((siegelHypResidual hsep hW_eps hε p : (W × W) ≃ₗ[E] (W × W)) (x, 0)).2
      map_add' := fun x₁ x₂ ↦ by
        rw [show (x₁ + x₂, (0 : W)) = (x₁, 0) + (x₂, 0) by simp, map_add]; rfl
      map_smul' := fun c x ↦ by
        rw [show (c • x, (0 : W)) = c • (x, 0) by simp, map_smul]; rfl },
    fun x₁ x₂ ↦ by
      have h1 := (siegelHypResidual_props hsep hW_eps hε p).2
      have hpres := (siegelHypResidual hsep hW_eps hε p).2 (x₁, 0) (x₂, 0)
      rw [show (siegelHypResidual hsep hW_eps hε p : (W × W) ≃ₗ[E] (W × W)) (x₁, 0) =
          (x₁, ((siegelHypResidual hsep hW_eps hε p : (W × W) ≃ₗ[E] (W × W)) (x₁, 0)).2)
          from Prod.ext (h1 x₁) rfl,
        show (siegelHypResidual hsep hW_eps hε p : (W × W) ≃ₗ[E] (W × W)) (x₂, 0) =
          (x₂, ((siegelHypResidual hsep hW_eps hε p : (W × W) ≃ₗ[E] (W × W)) (x₂, 0)).2)
          from Prod.ext (h1 x₂) rfl] at hpres
      simp only [DoubledUnitary.doubledHyperbolicForm_apply, map_zero, LinearMap.zero_apply,
        add_zero] at hpres
      exact eq_neg_of_add_eq_zero_right hpres⟩

private lemma siegelUnipPart_mul (p₁ p₂ : DoubledUnitary.siegelParabolic hW hsep) :
    siegelUnipPart hsep hW_eps hε (p₁ * p₂) =
      siegelUnipPart hsep hW_eps hε p₁ * DoubledUnitary.siegelLeviAction hsep hW_eps hε
        (DoubledUnitary.siegelLeviProj hW hsep p₁) (siegelUnipPart hsep hW_eps hε p₂) := by
  have hfac : ∀ p : DoubledUnitary.siegelParabolic hW hsep,
      (DoubledUnitary.unitaryIsometrySubgroupCongr (DoubledUnitary.doubledPolarizationEquiv E W)
        (DoubledUnitary.doubledForm_doubledPolarizationEquiv hW)).symm p.1 =
      DoubledUnitary.hypUnipotentHom (siegelUnipPart hsep hW_eps hε p) *
        DoubledUnitary.hypLeviHom hsep hW_eps hε (DoubledUnitary.siegelLeviProj hW hsep p) := by
    intro p
    have hres : siegelHypResidual hsep hW_eps hε p =
        DoubledUnitary.hypUnipotentHom (siegelUnipPart hsep hW_eps hε p) := by
      obtain ⟨h0, h1⟩ := siegelHypResidual_props hsep hW_eps hε p
      apply Subtype.ext; apply LinearEquiv.ext; rintro ⟨x, y⟩
      rw [DoubledUnitary.hypUnipotentHom_apply]
      conv_lhs => rw [show (x, y) = (x, (0 : W)) + ((0 : W), y) by ext <;> simp, map_add, h0 y]
      exact Prod.ext (by rw [Prod.fst_add, h1 x, add_zero]) (by rw [Prod.snd_add, add_comm]; rfl)
    rw [← hres, siegelHypResidual, inv_mul_cancel_right]
  have h12 := hfac (p₁ * p₂)
  rw [Subgroup.coe_mul, map_mul, hfac p₁, hfac p₂, map_mul (DoubledUnitary.siegelLeviProj hW hsep),
    map_mul (DoubledUnitary.hypLeviHom hsep hW_eps hε)] at h12
  have hc := DoubledUnitary.hypLeviHom_conj_hypUnipotentHom hsep hW_eps hε
    (DoubledUnitary.siegelLeviProj hW hsep p₁) (siegelUnipPart hsep hW_eps hε p₂)
  rw [mul_inv_eq_iff_eq_mul] at hc
  have hU : DoubledUnitary.hypUnipotentHom (siegelUnipPart hsep hW_eps hε (p₁ * p₂)) =
      DoubledUnitary.hypUnipotentHom (siegelUnipPart hsep hW_eps hε p₁ *
        DoubledUnitary.siegelLeviAction hsep hW_eps hε
          (DoubledUnitary.siegelLeviProj hW hsep p₁) (siegelUnipPart hsep hW_eps hε p₂)) := by
    apply mul_right_cancel (b := DoubledUnitary.hypLeviHom hsep hW_eps hε
      (DoubledUnitary.siegelLeviProj hW hsep p₁) * DoubledUnitary.hypLeviHom hsep hW_eps hε
      (DoubledUnitary.siegelLeviProj hW hsep p₂))
    rw [← h12, map_mul]
    calc _ = DoubledUnitary.hypUnipotentHom (siegelUnipPart hsep hW_eps hε p₁) *
          (DoubledUnitary.hypLeviHom hsep hW_eps hε (DoubledUnitary.siegelLeviProj hW hsep p₁) *
            DoubledUnitary.hypUnipotentHom (siegelUnipPart hsep hW_eps hε p₂)) *
          DoubledUnitary.hypLeviHom hsep hW_eps hε (DoubledUnitary.siegelLeviProj hW hsep p₂) := by
          group
      _ = _ := by rw [hc]; group
  apply Multiplicative.toAdd.injective; apply Subtype.ext; ext x
  simpa [DoubledUnitary.hypUnipotentHom_apply, add_comm] using congrArg
    (fun g : (DoubledUnitary.doubledHyperbolicForm hW).unitaryIsometrySubgroup ↦
      ((g : (W × W) ≃ₗ[E] (W × W)) (x, 0)).2) hU

/-- Explicit Siegel Levi Schrödinger–Weil action on `V ⊗[E] W → ℂ`. -/
noncomputable def doubledSiegelLeviAct :
    (W ≃ₗ[E] W) →* ((V ⊗[E] W → ℂ) ≃ₗ[ℂ] (V ⊗[E] W → ℂ)) where
  toFun m :=
    let s : ℂ :=
      (χV (LinearEquiv.det m) : ℂ) * absECpowHom absE ((mDim : ℂ) / 2) (LinearEquiv.det m)
    let hs : s ≠ 0 := mul_ne_zero (Units.ne_zero _) (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr (absE_coe_pos absE _).ne')))
    let a := tensorEquivF (F := F) (TensorProduct.congr (LinearEquiv.refl E V)
      (hypLeviFst hsep hW_eps hε m))
    { toLinearMap := weilSiegelLevi a s, invFun := weilSiegelLevi a.symm s⁻¹
      left_inv := fun f ↦ funext fun x ↦ by
        simp [weilSiegelLevi_apply, ← mul_assoc, inv_mul_cancel₀ hs]
      right_inv := fun f ↦ funext fun x ↦ by
        simp [weilSiegelLevi_apply, ← mul_assoc, mul_inv_cancel₀ hs] }
  map_one' := LinearEquiv.ext fun f ↦ funext fun x ↦ by
    change weilSiegelLevi _ _ f x = f x; rw [weilSiegelLevi_apply]
    simp only [map_one, Units.val_one, one_mul, tensorEquivF, LinearEquiv.coe_symm_mk]
    congr 1; induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, ha, hb] | tmul v w => rfl
  map_mul' m₁ m₂ := LinearEquiv.ext fun f ↦ funext fun x ↦ by
    change weilSiegelLevi _ _ f x = weilSiegelLevi _ _ (weilSiegelLevi _ _ f) x
    rw [weilSiegelLevi_apply, weilSiegelLevi_apply, weilSiegelLevi_apply]
    have hact : (tensorEquivF (F := F) (TensorProduct.congr (LinearEquiv.refl E V)
        (hypLeviFst hsep hW_eps hε (m₁ * m₂)))).symm x =
        (tensorEquivF (F := F) (TensorProduct.congr (LinearEquiv.refl E V)
          (hypLeviFst hsep hW_eps hε m₂))).symm
          ((tensorEquivF (F := F) (TensorProduct.congr (LinearEquiv.refl E V)
            (hypLeviFst hsep hW_eps hε m₁))).symm x) := by
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | tmul v w =>
        simp only [tensorEquivF, LinearEquiv.coe_symm_mk, TensorProduct.congr_symm,
          TensorProduct.congr_tmul, LinearEquiv.refl_symm, LinearEquiv.refl_apply, map_mul]; rfl
    rw [hact, map_mul LinearEquiv.det, map_mul χV, Units.val_mul, map_mul (absECpowHom absE _)]
    ring

omit [Invertible (2 : F)] [Invertible (2 : E)] in
/-- Evaluation of `doubledSiegelLeviAct` at `0`. -/
@[simp] theorem doubledSiegelLeviAct_apply_zero (m : W ≃ₗ[E] W) (φ : V ⊗[E] W → ℂ) :
    doubledSiegelLeviAct (F := F) (V := V) hsep hW_eps hε χV absE mDim m φ 0 =
      (χV (LinearEquiv.det m) : ℂ) * ((absE (LinearEquiv.det m) : ℝ) : ℂ) ^ ((mDim : ℂ) / 2) *
        φ 0 := by
  change weilSiegelLevi _ _ φ 0 = _; rw [weilSiegelLevi_apply, map_zero]; rfl

/-- Quadratic phase value for a skew-adjoint endomorphism `T ∈ skewAdjointEnd hW`. -/
def doubledUnipQuadForm (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (T : DoubledUnitary.skewAdjointEnd hW) (x : V ⊗[E] W) : F :=
  -doubledTensorPairing tr hstar hV hW x (TensorProduct.map (LinearMap.id : V →ₗ[E] V) T.1 x)

/-- Explicit Siegel unipotent Schrödinger–Weil action on `V ⊗[E] W → ℂ`. -/
def doubledSiegelUnipAct (hW : W →ₗ⋆[E] W →ₗ[E] E) :
    Multiplicative (DoubledUnitary.skewAdjointEnd hW) →*
      ((V ⊗[E] W → ℂ) ≃ₗ[ℂ] (V ⊗[E] W → ℂ)) where
  toFun T :=
    let β := doubledTensorPairing tr hstar hV hW
    let b := -(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T).1)
    { toLinearMap := weilSiegelUnipotent β ψ b, invFun := weilSiegelUnipotent β ψ (-b)
      left_inv := fun f ↦ by
        have h := LinearMap.congr_fun (weilSiegelUnipotent_add β ψ (-b) b) f
        rw [neg_add_cancel, weilSiegelUnipotent_zero] at h; exact h.symm
      right_inv := fun f ↦ by
        have h := LinearMap.congr_fun (weilSiegelUnipotent_add β ψ b (-b)) f
        rw [add_neg_cancel, weilSiegelUnipotent_zero] at h; exact h.symm }
  map_one' := LinearEquiv.ext fun f ↦ funext fun x ↦ by
    change weilSiegelUnipotent _ _ _ f x = f x; rw [weilSiegelUnipotent_apply]
    have hz : tensorRightEndF (F := F) (V := V) (0 : Module.End E W) x = 0 := by
      simp [tensorRightEndF]
    change ψ (⅟(2 : F) * doubledTensorPairing tr hstar hV hW x
      (-(tensorRightEndF (F := F) (V := V) (0 : Module.End E W) x))) * f x = f x
    rw [hz, neg_zero, map_zero, mul_zero, AddChar.map_zero_eq_one, one_mul]
  map_mul' T₁ T₂ := LinearEquiv.ext fun f ↦ funext fun x ↦ by
    change weilSiegelUnipotent (doubledTensorPairing tr hstar hV hW) ψ
        (-(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd (T₁ * T₂)).1)) f x =
      weilSiegelUnipotent (doubledTensorPairing tr hstar hV hW) ψ
        (-(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T₁).1))
        (weilSiegelUnipotent (doubledTensorPairing tr hstar hV hW) ψ
          (-(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T₂).1)) f) x
    have hadd : -(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd (T₁ * T₂)).1) =
        -(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T₁).1) +
          -(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T₂).1) := by
      ext y; simp only [LinearMap.neg_apply, LinearMap.add_apply, toAdd_mul, AddSubgroup.coe_add,
        tensorRightEndF, LinearMap.coe_restrictScalars, TensorProduct.map_add_right, neg_add]
    rw [hadd, weilSiegelUnipotent_add]; rfl

omit [Invertible (2 : E)] [FiniteDimensional E W] in
/-- Pointwise evaluation of `doubledSiegelUnipAct`. -/
theorem doubledSiegelUnipAct_apply (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (T : Multiplicative (DoubledUnitary.skewAdjointEnd hW)) (φ : V ⊗[E] W → ℂ) (x : V ⊗[E] W) :
    doubledSiegelUnipAct tr hstar hV ψ hW T φ x =
      ψ (⅟(2 : F) * doubledUnipQuadForm tr hstar hV hW (Multiplicative.toAdd T) x) * φ x := by
  change weilSiegelUnipotent _ _ _ φ x = _; rw [weilSiegelUnipotent_apply]
  simp [doubledUnipQuadForm, tensorRightEndF]

omit [Invertible (2 : E)] [FiniteDimensional E W] in
/-- Evaluation of `doubledSiegelUnipAct` at `0` fixes `φ 0`. -/
@[simp] theorem doubledSiegelUnipAct_apply_zero (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (T : Multiplicative (DoubledUnitary.skewAdjointEnd hW)) (φ : V ⊗[E] W → ℂ) :
    doubledSiegelUnipAct tr hstar hV ψ hW T φ 0 = φ 0 := by
  simp [doubledSiegelUnipAct_apply, doubledUnipQuadForm]

omit [Invertible (2 : F)] [Invertible (2 : E)] in
private lemma doubledTensorPairing_hypLevi (m : W ≃ₗ[E] W) (x y : V ⊗[E] W) :
    doubledTensorPairing tr hstar hV hW
        (tensorEquivF (F := F) (TensorProduct.congr (LinearEquiv.refl E V)
          (hypLeviFst hsep hW_eps hε m)) x)
        (tensorEquivF (F := F) (TensorProduct.congr (LinearEquiv.refl E V) m) y) =
      doubledTensorPairing tr hstar hV hW x y := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp [map_add, ha, hb]
  | tmul v₁ w₁ =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul v₂ w₂ =>
      change traceSympForm tr hstar hV hW
        (v₁ ⊗ₜ[E] (hypLeviFst hsep hW_eps hε m w₁)) (v₂ ⊗ₜ[E] (m w₂)) =
        traceSympForm tr hstar hV hW (v₁ ⊗ₜ[E] w₁) (v₂ ⊗ₜ[E] w₂)
      rw [traceSympForm_tmul, traceSympForm_tmul]
      exact congrArg (fun z ↦ tr (hV v₁ v₂ * z))
        (DoubledUnitary.apply_hypLeviHom_fst hsep hW_eps hε m (w₁, 0) w₂)

omit [Invertible (2 : F)] [Invertible (2 : E)] [FiniteDimensional E W] in
private lemma doubledTensorPairing_skew_symm
    (hskew : (tensorSesqForm hV hW).IsSkewHermitian) (htr_skew : ∀ z : E, star z = -z → tr z = 0)
    (T : DoubledUnitary.skewAdjointEnd hW) (x₁ x₂ : V ⊗[E] W) :
    doubledTensorPairing tr hstar hV hW x₁ (tensorRightEndF (F := F) (V := V) T.1 x₂) =
      doubledTensorPairing tr hstar hV hW x₂ (tensorRightEndF (F := F) (V := V) T.1 x₁) := by
  have h1 : ∀ a b : V ⊗[E] W,
      doubledTensorPairing tr hstar hV hW (tensorRightEndF (F := F) (V := V) T.1 a) b =
        -doubledTensorPairing tr hstar hV hW a (tensorRightEndF (F := F) (V := V) T.1 b) := by
    intro a b; induction a using TensorProduct.inductionOn with
    | add p q hp hq => simp [map_add, hp, hq]; ring
    | tmul v₁ w₁ =>
      induction b using TensorProduct.inductionOn with
      | add p q hp hq => simp [map_add, hp, hq]; ring
      | tmul v₂ w₂ =>
        simp only [tensorRightEndF, LinearMap.coe_restrictScalars, TensorProduct.map_tmul,
          LinearMap.id_coe, id_eq, doubledTensorPairing, traceSympForm_tmul]
        rw [DoubledUnitary.apply_mem_skewAdjointEnd T.2 w₁ w₂, mul_neg, map_neg]
  rw [doubledTensorPairing, traceSympForm_skew (tr := tr) (hstar := hstar) hskew htr_skew
    (tensorRightEndF (F := F) (V := V) T.1 x₂) x₁, ← doubledTensorPairing, h1 x₂ x₁, neg_neg]

omit [Invertible (2 : E)] in
/-- Exact Levi–unipotent conjugation covariance of `doubledSiegelLeviAct` and
`doubledSiegelUnipAct`. -/
theorem doubledSiegelLeviAct_conj_unip (m : W ≃ₗ[E] W)
    (T : Multiplicative (DoubledUnitary.skewAdjointEnd hW)) :
    doubledSiegelLeviAct (F := F) (V := V) hsep hW_eps hε χV absE mDim m *
        doubledSiegelUnipAct tr hstar hV ψ hW T *
        (doubledSiegelLeviAct (F := F) (V := V) hsep hW_eps hε χV absE mDim m)⁻¹ =
      doubledSiegelUnipAct tr hstar hV ψ hW
        (DoubledUnitary.siegelLeviAction hsep hW_eps hε m T) := by
  have hcomp := weilSiegelLevi_comp_unipotent (doubledTensorPairing tr hstar hV hW) ψ
    (tensorEquivF (TensorProduct.congr (LinearEquiv.refl E V) (hypLeviFst hsep hW_eps hε m)))
    (tensorEquivF (TensorProduct.congr (LinearEquiv.refl E V) m))
    (doubledTensorPairing_hypLevi tr hstar hV hsep hW_eps hε m)
    ((χV (LinearEquiv.det m) : ℂ) * absECpowHom absE ((mDim : ℂ) / 2) (LinearEquiv.det m))
    (-(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T).1))
  have hconj : (tensorEquivF (F := F)
      (TensorProduct.congr (LinearEquiv.refl E V) m)).toLinearMap.comp
      ((-(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T).1)).comp
        (tensorEquivF (TensorProduct.congr (LinearEquiv.refl E V)
          (hypLeviFst hsep hW_eps hε m))).symm.toLinearMap) =
      -(tensorRightEndF (F := F) (V := V)
        (Multiplicative.toAdd (DoubledUnitary.siegelLeviAction hsep hW_eps hε m T)).1) := by
    ext x; induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul v w =>
      change -(TensorProduct.congr (LinearEquiv.refl E V) m
        (v ⊗ₜ[E] (Multiplicative.toAdd T).1 ((hypLeviFst hsep hW_eps hε m).symm w))) =
        -(v ⊗ₜ[E] (Multiplicative.toAdd (DoubledUnitary.siegelLeviAction hsep hW_eps hε m T)).1 w)
      simp [hypLeviFst_conj_skew]
  rw [hconj] at hcomp; rw [mul_inv_eq_iff_eq_mul]
  exact LinearEquiv.ext fun f ↦ funext fun x ↦ congrFun (LinearMap.congr_fun hcomp f) x

/-- Full Siegel parabolic Schrödinger–Weil representation on `V ⊗[E] W → ℂ`. -/
noncomputable def doubledSiegelParabolicWeil :
    DoubledUnitary.siegelParabolic hW hsep →* ((V ⊗[E] W → ℂ) ≃ₗ[ℂ] (V ⊗[E] W → ℂ)) where
  toFun p := doubledSiegelUnipAct tr hstar hV ψ hW (siegelUnipPart hsep hW_eps hε p) *
    doubledSiegelLeviAct (F := F) (V := V) hsep hW_eps hε χV absE mDim
      (DoubledUnitary.siegelLeviProj hW hsep p)
  map_one' := by
    have h1 : siegelUnipPart hsep hW_eps hε 1 = 1 := by
      apply Multiplicative.toAdd.injective; apply Subtype.ext; ext x
      simp [siegelUnipPart, siegelHypResidual]
    rw [h1, map_one, map_one, map_one, mul_one]
  map_mul' p₁ p₂ := by
    rw [siegelUnipPart_mul, map_mul (DoubledUnitary.siegelLeviProj hW hsep), map_mul, map_mul]
    have hc := doubledSiegelLeviAct_conj_unip tr hstar hV hsep hW_eps hε ψ χV absE mDim
      (DoubledUnitary.siegelLeviProj hW hsep p₁) (siegelUnipPart hsep hW_eps hε p₂)
    rw [mul_inv_eq_iff_eq_mul] at hc
    calc _ = doubledSiegelUnipAct tr hstar hV ψ hW (siegelUnipPart hsep hW_eps hε p₁) *
          (doubledSiegelUnipAct tr hstar hV ψ hW (DoubledUnitary.siegelLeviAction hsep hW_eps hε
            (DoubledUnitary.siegelLeviProj hW hsep p₁) (siegelUnipPart hsep hW_eps hε p₂)) *
            doubledSiegelLeviAct (F := F) (V := V) hsep hW_eps hε χV absE mDim
              (DoubledUnitary.siegelLeviProj hW hsep p₁)) *
          doubledSiegelLeviAct (F := F) (V := V) hsep hW_eps hε χV absE mDim
            (DoubledUnitary.siegelLeviProj hW hsep p₂) := by group
      _ = _ := by rw [← hc]; group

/-- **Evaluation at zero on the Siegel parabolic**. -/
@[simp] theorem doubledSiegelParabolicWeil_apply_zero
    (p : DoubledUnitary.siegelParabolic hW hsep) (φ : V ⊗[E] W → ℂ) :
    doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE mDim p φ 0 =
      (χV (LinearEquiv.det (DoubledUnitary.siegelLeviProj hW hsep p)) : ℂ) *
        ((absE (LinearEquiv.det (DoubledUnitary.siegelLeviProj hW hsep p)) : ℝ) : ℂ) ^
          ((mDim : ℂ) / 2) * φ 0 := by
  change doubledSiegelUnipAct tr hstar hV ψ hW _
    (doubledSiegelLeviAct (F := F) (V := V) hsep hW_eps hε χV absE mDim _ φ) 0 = _
  rw [doubledSiegelUnipAct_apply_zero, doubledSiegelLeviAct_apply_zero]

/-- Symplectic action of `p ∈ siegelParabolic hW hsep` on the polarized Heisenberg group. -/
noncomputable def doubledSiegelParabolicSymp
    (hskew : (tensorSesqForm hV hW).IsSkewHermitian) (htr_skew : ∀ z : E, star z = -z → tr z = 0)
    (p : DoubledUnitary.siegelParabolic hW hsep) :
    HeisenbergGroup (polarizedSympForm (doubledTensorPairing tr hstar hV hW)) ≃*
      HeisenbergGroup (polarizedSympForm (doubledTensorPairing tr hstar hV hW)) :=
  (siegelLeviSymp (doubledTensorPairing tr hstar hV hW)
    (tensorEquivF (TensorProduct.congr (LinearEquiv.refl E V)
      (hypLeviFst hsep hW_eps hε (DoubledUnitary.siegelLeviProj hW hsep p))))
    (tensorEquivF (TensorProduct.congr (LinearEquiv.refl E V)
      (DoubledUnitary.siegelLeviProj hW hsep p)))
    (doubledTensorPairing_hypLevi tr hstar hV hsep hW_eps hε _)).trans
    (siegelUnipSymp (doubledTensorPairing tr hstar hV hW)
      (tensorRightEndF (F := F) (V := V)
        (Multiplicative.toAdd (siegelUnipPart hsep hW_eps hε p)).1)
      (doubledTensorPairing_skew_symm tr hstar hV hskew htr_skew _))

/-- **Exact Heisenberg intertwining** for `doubledSiegelParabolicWeil` with `schrodingerRep`. -/
theorem doubledSiegelParabolicWeil_intertwines
    (hskew : (tensorSesqForm hV hW).IsSkewHermitian) (htr_skew : ∀ z : E, star z = -z → tr z = 0)
    (p : DoubledUnitary.siegelParabolic hW hsep)
    (h : HeisenbergGroup (polarizedSympForm (doubledTensorPairing tr hstar hV hW))) :
    (doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE mDim p).toLinearMap.comp
        (schrodingerRep (doubledTensorPairing tr hstar hV hW) ψ h) =
      (schrodingerRep (doubledTensorPairing tr hstar hV hW) ψ
          (doubledSiegelParabolicSymp tr hstar hV hsep hW_eps hε hskew htr_skew p h)).comp
        (doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE mDim p).toLinearMap := by
  let β := doubledTensorPairing tr hstar hV hW
  let m := DoubledUnitary.siegelLeviProj hW hsep p
  let T := siegelUnipPart hsep hW_eps hε p
  have hrep : (doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE mDim p).toLinearMap =
      (weilSiegelUnipotent β ψ (-(tensorRightEndF (F := F) (V := V)
        (Multiplicative.toAdd T).1))).comp
        (weilSiegelLevi (tensorEquivF (TensorProduct.congr (LinearEquiv.refl E V)
          (hypLeviFst hsep hW_eps hε m))) ((χV (LinearEquiv.det m) : ℂ) *
            absECpowHom absE ((mDim : ℂ) / 2) (LinearEquiv.det m))) := rfl
  rw [hrep, LinearMap.comp_assoc,
    weilSiegelLevi_intertwines β ψ _ (tensorEquivF (TensorProduct.congr (LinearEquiv.refl E V) m))
      (doubledTensorPairing_hypLevi tr hstar hV hsep hW_eps hε m), ← LinearMap.comp_assoc]
  have hunip := weilSiegelUnipotent_intertwines β ψ
    (-(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T).1))
    (fun x₁ x₂ ↦ by
      simp only [LinearMap.neg_apply, map_neg, neg_inj]
      exact doubledTensorPairing_skew_symm tr hstar hV hskew htr_skew _ x₁ x₂)
    (siegelLeviSymp β _ _ (doubledTensorPairing_hypLevi tr hstar hV hsep hW_eps hε m) h)
  have hneg : -(-(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T).1)) =
      tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T).1 := neg_neg _
  rw [show (weilSiegelUnipotent β ψ
      (-(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T).1))).comp
      (schrodingerRep β ψ (siegelLeviSymp β _ _
        (doubledTensorPairing_hypLevi tr hstar hV hsep hW_eps hε m) h)) =
      (schrodingerRep β ψ
        (doubledSiegelParabolicSymp tr hstar hV hsep hW_eps hε hskew htr_skew p h)).comp
        (weilSiegelUnipotent β ψ
          (-(tensorRightEndF (F := F) (V := V) (Multiplicative.toAdd T).1))) by
    simpa only [doubledSiegelParabolicSymp, MulEquiv.trans_apply, m, T, β, hneg] using hunip,
    LinearMap.comp_assoc]

/-- Left `U(V, hV)` geometric action `(L_{gV} φ)(x) = φ((gV⁻¹ ⊗ 1)(x))` on `V ⊗[E] W → ℂ`. -/
def leftWeilAct (W' : Type*) [AddCommGroup W'] [Module E W'] :
    hV.unitaryIsometrySubgroup →* ((V ⊗[E] W' → ℂ) ≃ₗ[ℂ] (V ⊗[E] W' → ℂ)) where
  toFun gV :=
    { toFun := fun φ x ↦ φ (TensorProduct.congr gV.1.symm (LinearEquiv.refl E W') x)
      invFun := fun φ x ↦ φ (TensorProduct.congr gV.1 (LinearEquiv.refl E W') x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun φ ↦ funext fun x ↦ by
        dsimp only; congr 1; induction x using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add, ha, hb] | tmul v w => simp
      right_inv := fun φ ↦ funext fun x ↦ by
        dsimp only; congr 1; induction x using TensorProduct.inductionOn with
        | add a b ha hb => rw [map_add, map_add, ha, hb] | tmul v w => simp }
  map_one' := LinearEquiv.ext fun φ ↦ funext fun x ↦ by
    change φ (TensorProduct.congr (LinearEquiv.refl E V).symm (LinearEquiv.refl E W') x) = _; simp
  map_mul' g₁ g₂ := LinearEquiv.ext fun φ ↦ funext fun x ↦ by
    change φ (TensorProduct.congr (g₁.1 * g₂.1).symm (LinearEquiv.refl E W') x) =
      φ (TensorProduct.congr g₂.1.symm (LinearEquiv.refl E W')
        (TensorProduct.congr g₁.1.symm (LinearEquiv.refl E W') x))
    congr 1; induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb] | tmul v w => rfl

omit [Invertible (2 : F)] [Invertible (2 : E)] in
/-- `leftWeilAct` fixes evaluation at `0`. -/
@[simp] theorem leftWeilAct_apply_zero (W' : Type*) [AddCommGroup W'] [Module E W']
    (gV : hV.unitaryIsometrySubgroup) (φ : V ⊗[E] W' → ℂ) :
    leftWeilAct hV W' gV φ 0 = φ 0 := by
  change φ (TensorProduct.congr gV.1.symm (LinearEquiv.refl E W') 0) = φ 0; simp

/-- **`U(V)`-commutativity**: `leftWeilAct` commutes with `doubledSiegelParabolicWeil`. -/
theorem commute_leftWeilAct_doubledSiegelParabolicWeil
    (gV : hV.unitaryIsometrySubgroup) (p : DoubledUnitary.siegelParabolic hW hsep) :
    Commute (leftWeilAct hV W gV)
      (doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE mDim p) := by
  have hlevi : ∀ m : W ≃ₗ[E] W, Commute (leftWeilAct hV W gV)
      (doubledSiegelLeviAct (F := F) (V := V) hsep hW_eps hε χV absE mDim m) := fun m ↦
    LinearEquiv.ext fun φ ↦ funext fun x ↦ by
      change weilSiegelLevi _ _ φ (TensorProduct.congr gV.1.symm (LinearEquiv.refl E W) x) =
        weilSiegelLevi _ _ (leftWeilAct hV W gV φ) x
      rw [weilSiegelLevi_apply, weilSiegelLevi_apply]; congr 2
      change (tensorEquivF (F := F) _).symm _ = TensorProduct.congr gV.1.symm _ _
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | tmul v w => simp [tensorEquivF]
  have hunip : ∀ T : Multiplicative (DoubledUnitary.skewAdjointEnd hW),
      Commute (leftWeilAct hV W gV) (doubledSiegelUnipAct tr hstar hV ψ hW T) := fun T ↦
    LinearEquiv.ext fun φ ↦ funext fun x ↦ by
      change doubledSiegelUnipAct tr hstar hV ψ hW T φ
          (TensorProduct.congr gV.1.symm (LinearEquiv.refl E W) x) =
        doubledSiegelUnipAct tr hstar hV ψ hW T (leftWeilAct hV W gV φ) x
      rw [doubledSiegelUnipAct_apply, doubledSiegelUnipAct_apply]; congr 2; congr 1
      have hcommT : TensorProduct.map (LinearMap.id : V →ₗ[E] V) (Multiplicative.toAdd T).1
          (TensorProduct.congr gV.1.symm (LinearEquiv.refl E W) x) =
          TensorProduct.congr gV.1.symm (LinearEquiv.refl E W)
            (TensorProduct.map (LinearMap.id : V →ₗ[E] V) (Multiplicative.toAdd T).1 x) := by
        induction x using TensorProduct.inductionOn with
        | add a b ha hb => simp [map_add, ha, hb] | tmul v w => simp
      simp only [doubledUnipQuadForm, doubledTensorPairing, traceSympForm_apply, hcommT]
      exact congrArg (fun z ↦ -tr z) (tensorSesqForm_congr (hV := hV) (hW := hW) gV⁻¹ 1 x
        (TensorProduct.map (LinearMap.id : V →ₗ[E] V) (Multiplicative.toAdd T).1 x))
  exact (hunip _).mul_right (hlevi _)

end ExplicitSiegelParabolicAction

end DoubledSiegelWeil

/-! ### 2. Doubling Seesaw Compatibility, Contragredient Realization, and Partial Fourier -/

section SplittingSeesaw

variable {F E W : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]

/-- **Splitting-level doubling seesaw identity** on `U(W) × U(W) ↪ U(W ⊕ (-W))`. -/
theorem kudlaSplitFactor_doubledIsometryEmbed (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF m χV)
    {hW : W →ₗ⋆[E] W →ₗ[E] E} (hndW : hW.Nondegenerate) (g₁ g₂ : hW.unitaryIsometrySubgroup) :
    kudlaSplitFactor Q χV (DoubledUnitary.nondegenerate_doubledForm hndW)
        (DoubledUnitary.doubledIsometryEmbed hW (g₁, g₂)) =
      kudlaSplitFactor Q χV (DoubledUnitary.nondegenerate_doubledForm hndW)
          (DoubledUnitary.doubledIsometryEmbed hW (g₁, 1)) *
        kudlaSplitFactor Q χV (DoubledUnitary.nondegenerate_doubledForm hndW)
          (DoubledUnitary.doubledIsometryEmbed hW (1, g₂)) *
        (unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂)⁻¹ := by
  have hcoc : unitaryRaoCocycle Q h2 ωEF m (DoubledUnitary.nondegenerate_doubledForm hndW)
      (DoubledUnitary.doubledIsometryEmbed hW (g₁, 1))
      (DoubledUnitary.doubledIsometryEmbed hW (1, g₂)) =
      unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂ := by
    rw [unitaryRaoCocycle_apply, unitaryRaoCocycle_apply,
      unitaryDetHom_doubledIsometryEmbed hndW (g₁, 1),
      unitaryDetHom_doubledIsometryEmbed hndW (1, g₂), map_one, mul_one, one_mul]
  rw [show DoubledUnitary.doubledIsometryEmbed hW (g₁, g₂) =
      DoubledUnitary.doubledIsometryEmbed hW (g₁, 1) *
        DoubledUnitary.doubledIsometryEmbed hW (1, g₂) by rw [← map_mul]; simp,
    kudlaSplitFactor_mul Q h2 hχ (DoubledUnitary.nondegenerate_doubledForm hndW), hcoc]

/-- **Splitting-homomorphism seesaw phase identity** for `kudlaSplittingHom`. -/
theorem doubledSeesawSplitting_eq (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF m χV)
    {hW : W →ₗ⋆[E] W →ₗ[E] E} (hndW : hW.Nondegenerate) (g₁ g₂ : hW.unitaryIsometrySubgroup) :
    (kudlaSplittingHom Q h2 hχ (DoubledUnitary.nondegenerate_doubledForm hndW)
        (DoubledUnitary.doubledIsometryEmbed hW (g₁, g₂))).phase =
      (kudlaSplittingHom Q h2 hχ (DoubledUnitary.nondegenerate_doubledForm hndW)
          (DoubledUnitary.doubledIsometryEmbed hW (g₁, 1))).phase *
        (kudlaSplittingHom Q h2 hχ (DoubledUnitary.nondegenerate_doubledForm hndW)
          (DoubledUnitary.doubledIsometryEmbed hW (1, g₂))).phase *
        unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂ := by
  simp only [kudlaSplittingHom_apply, kudlaSplitFactor_doubledIsometryEmbed Q h2 hχ hndW g₁ g₂,
    mul_inv_rev, inv_inv]; ac_rfl

/-- Diagonal seesaw evaluation: `diagUnitaryEmbed hW g` lies in `siegelParabolic hW hndW.2`. -/
theorem kudlaSplitFactor_diagUnitaryEmbed [Invertible (2 : E)] (Q : QuadraticStarExtension F E)
    (h2 : (2 : F) ≠ 0) {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF m χV)
    {hW : W →ₗ⋆[E] W →ₗ[E] E} (hndW : hW.Nondegenerate) (g : hW.unitaryIsometrySubgroup) :
    let p : DoubledUnitary.siegelParabolic hW hndW.2 :=
      ⟨DoubledUnitary.diagUnitaryEmbed hW g,
        (DoubledUnitary.mem_siegelParabolic_iff hW hndW.2).mpr
          ((DoubledUnitary.doubledIsometryEmbed_smul_antiDiagLagr_eq_self_iff hW hndW.2 g g).mpr
            rfl)⟩
    kudlaSplitFactor Q χV (DoubledUnitary.nondegenerate_doubledForm hndW)
        (DoubledUnitary.diagUnitaryEmbed hW g) =
      χV (siegelLeviDetHom hW hndW.2 p) *
        (ωEF (hilbert90SectionRatioBaseUnit Q h2 (siegelLeviDetHom hW hndW.2 p))) ^ m := by
  intro p; exact kudlaSplitFactor_siegelParabolic Q h2 hχ hndW hndW.2 p

end SplittingSeesaw

section ContragredientAndKernel

variable {G S A : Type*} [Group G] [AddCommGroup S] [Module ℂ S]

private lemma pi_eq_sum_single [Fintype A] [DecidableEq A] (f : A → ℂ) :
    f = ∑ a : A, f a • Pi.single a (1 : ℂ) :=
  funext fun b ↦ by simp [Finset.sum_apply, Pi.single_apply]

/-- Contragredient (dual) linear representation `g ↦ (ρ g⁻¹).dualMap` on `Module.Dual ℂ S`. -/
def contragredientRep (ρ : G →* (S ≃ₗ[ℂ] S)) :
    G →* (Module.Dual ℂ S ≃ₗ[ℂ] Module.Dual ℂ S) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := LinearEquiv.ext fun ℓ ↦ LinearMap.ext fun v ↦ by change ℓ (ρ 1⁻¹ v) = ℓ v; simp
  map_mul' g₁ g₂ := LinearEquiv.ext fun ℓ ↦ LinearMap.ext fun v ↦ by
    change ℓ (ρ (g₁ * g₂)⁻¹ v) = ℓ (ρ g₂⁻¹ (ρ g₁⁻¹ v)); rw [mul_inv_rev, map_mul]; rfl

/-- Complex-conjugate linear representation on `A → ℂ`. -/
def conjugateLinearRep (ρ : G →* ((A → ℂ) ≃ₗ[ℂ] (A → ℂ))) :
    G →* ((A → ℂ) ≃ₗ[ℂ] (A → ℂ)) where
  toFun g :=
    { toFun := fun f a ↦ star (ρ g (fun x ↦ star (f x)) a)
      invFun := fun f a ↦ star (ρ g⁻¹ (fun x ↦ star (f x)) a)
      map_add' := fun f₁ f₂ ↦ funext fun _ ↦ by
        rw [show (fun x ↦ star ((f₁ + f₂) x)) = (fun x ↦ star (f₁ x)) + fun x ↦ star (f₂ x) from
          funext fun _ ↦ star_add _ _, map_add]; simp
      map_smul' := fun c f ↦ funext fun _ ↦ by
        rw [show (fun x ↦ star ((c • f) x)) = star c • fun x ↦ star (f x) from
          funext fun _ ↦ by simp [star_mul'], map_smul]; simp [star_mul']
      left_inv := fun f ↦ funext fun a ↦ by
        dsimp only; rw [show (fun x ↦ star (star (ρ g (fun y ↦ star (f y)) x))) =
          ρ g (fun y ↦ star (f y)) from funext fun _ ↦ star_star _]
        change star ((ρ g⁻¹ * ρ g) (fun y ↦ star (f y)) a) = f a
        rw [← map_mul, inv_mul_cancel, map_one]; exact star_star (f a)
      right_inv := fun f ↦ funext fun a ↦ by
        dsimp only; rw [show (fun x ↦ star (star (ρ g⁻¹ (fun y ↦ star (f y)) x))) =
          ρ g⁻¹ (fun y ↦ star (f y)) from funext fun _ ↦ star_star _]
        change star ((ρ g * ρ g⁻¹) (fun y ↦ star (f y)) a) = f a
        rw [← map_mul, mul_inv_cancel, map_one]; exact star_star (f a) }
  map_one' := LinearEquiv.ext fun f ↦ funext fun a ↦ by
    change star (ρ 1 (fun x ↦ star (f x)) a) = f a; rw [map_one]; exact star_star (f a)
  map_mul' g₁ g₂ := LinearEquiv.ext fun f ↦ funext fun a ↦ by
    change star (ρ (g₁ * g₂) (fun x ↦ star (f x)) a) =
      star (ρ g₁ (fun x ↦ star (star (ρ g₂ (fun y ↦ star (f y)) x))) a)
    rw [show (fun x ↦ star (star (ρ g₂ (fun y ↦ star (f y)) x))) = ρ g₂ (fun y ↦ star (f y))
      from funext fun _ ↦ star_star _, map_mul]; rfl

/-- Canonical `ℂ`-linear duality equivalence `(A → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (A → ℂ)` on finite `A`. -/
def stdDualEquiv [Fintype A] [DecidableEq A] : (A → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (A → ℂ) where
  toFun f :=
    { toFun := fun h ↦ ∑ a : A, f a * h a
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  invFun ℓ a := ℓ (Pi.single a (1 : ℂ))
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  left_inv f := funext fun a ↦ by
    change ∑ b : A, f b * (Pi.single a (1 : ℂ) : A → ℂ) b = f a
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  right_inv ℓ := LinearMap.ext fun h ↦ by
    change ∑ a : A, ℓ (Pi.single a (1 : ℂ)) * h a = ℓ h
    conv_rhs => rw [pi_eq_sum_single h, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_smul, mul_comm]

/-- For a unitary representation `ρ` on `(A → ℂ)`, `stdDualEquiv` intertwines
`conjugateLinearRep ρ` with `contragredientRep ρ`. -/
theorem stdDualEquiv_intertwines_contragredient [Fintype A] [DecidableEq A]
    (ρ : G →* ((A → ℂ) ≃ₗ[ℂ] (A → ℂ)))
    (hunit : ∀ (g : G) (f₁ f₂ : A → ℂ),
      ∑ a : A, star (ρ g f₁ a) * ρ g f₂ a = ∑ a : A, star (f₁ a) * f₂ a)
    (g : G) (f : A → ℂ) :
    stdDualEquiv (conjugateLinearRep ρ g f) = contragredientRep ρ g (stdDualEquiv f) := by
  apply LinearMap.ext; intro h
  change ∑ a : A, star (ρ g (fun x ↦ star (f x)) a) * h a = ∑ a : A, f a * ρ g⁻¹ h a
  conv_lhs => rw [show h = ρ g (ρ g⁻¹ h) by
    change h = (ρ g * ρ g⁻¹) h; rw [← map_mul, mul_inv_cancel, map_one]; rfl]
  rw [hunit g (fun x ↦ star (f x)) (ρ g⁻¹ h)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [star_star]

/-- For a unitary additive character `ψ`, the complex-conjugate Schrödinger representation
equals the Schrödinger representation for `-β` and negated center. -/
theorem conjugateLinearRep_schrodingerRepUnits {F X Y : Type*} [CommRing F] [Invertible (2 : F)]
    [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ) (hψ : ∀ t : F, star (ψ t) = ψ (-t))
    (h : HeisenbergGroup (polarizedSympForm β)) (f : X → ℂ) (x : X) :
    conjugateLinearRep (schrodingerRepUnits β ψ) h f x =
      schrodingerRepUnits (-β) ψ ⟨h.vec, -h.center⟩ f x := by
  have h1 : schrodingerRepUnits β ψ h (fun y ↦ star (f y)) x =
      schrodingerRep β ψ h (fun y ↦ star (f y)) x := by
    rw [← LinearEquiv.coe_toLinearMap, schrodingerRepUnits_toLinearMap]
  have h2 : schrodingerRepUnits (-β) ψ ⟨h.vec, -h.center⟩ f x =
      schrodingerRep (-β) ψ ⟨h.vec, -h.center⟩ f x := by
    rw [← LinearEquiv.coe_toLinearMap, schrodingerRepUnits_toLinearMap]
  change star (schrodingerRepUnits β ψ h (fun y ↦ star (f y)) x) = _
  rw [h1, h2, schrodingerRep_apply, schrodingerRep_apply, star_mul', star_star, hψ]
  congr 2; simp [LinearMap.neg_apply]; ring

/-- Canonical kernel–tensor equivalence `(A × A → ℂ) ≃ₗ[ℂ] (A → ℂ) ⊗[ℂ] Module.Dual ℂ (A → ℂ)`. -/
def kernelTensorEquiv (A : Type*) [Fintype A] [DecidableEq A] :
    (A × A → ℂ) ≃ₗ[ℂ] ((A → ℂ) ⊗[ℂ] Module.Dual ℂ (A → ℂ)) :=
  let fwd : (A × A → ℂ) →ₗ[ℂ] ((A → ℂ) ⊗[ℂ] Module.Dual ℂ (A → ℂ)) :=
    { toFun := fun K ↦ ∑ a₁ : A, ∑ a₂ : A,
        K (a₁, a₂) • (Pi.single a₁ (1 : ℂ) ⊗ₜ[ℂ] (LinearMap.proj a₂ : Module.Dual ℂ (A → ℂ)))
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let inv : ((A → ℂ) ⊗[ℂ] Module.Dual ℂ (A → ℂ)) →ₗ[ℂ] (A × A → ℂ) :=
    TensorProduct.lift
      { toFun := fun f ↦
          { toFun := fun ℓ p ↦ f p.1 * ℓ (Pi.single p.2 (1 : ℂ))
            map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add]
            map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [add_mul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [mul_assoc] }
  { toLinearMap := fwd, invFun := inv
    left_inv := fun K ↦ funext fun ⟨x₁, x₂⟩ ↦ by
      simp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        TensorProduct.lift.tmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.proj_apply]
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₂]
        · simp
        · intro a₂ _ ha₂; simp [Pi.single_eq_of_ne ha₂]
        · intro h; exact absurd (Finset.mem_univ x₂) h
      · intro a₁ _ ha₁
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm ha₁)]
      · intro h; exact absurd (Finset.mem_univ x₁) h
    right_inv := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy =>
        change fwd (inv (x + y)) = x + y; rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy
      | tmul f ℓ =>
        change ∑ a₁ : A, ∑ a₂ : A, (f a₁ * ℓ (Pi.single a₂ (1 : ℂ))) •
            (Pi.single a₁ (1 : ℂ) ⊗ₜ[ℂ] (LinearMap.proj a₂ : Module.Dual ℂ (A → ℂ))) = f ⊗ₜ[ℂ] ℓ
        have hℓ : ℓ = ∑ a₂ : A, ℓ (Pi.single a₂ (1 : ℂ)) •
            (LinearMap.proj a₂ : Module.Dual ℂ (A → ℂ)) := LinearMap.ext fun v ↦ by
          conv_lhs => rw [pi_eq_sum_single v, map_sum]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
            smul_eq_mul, map_smul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        conv_rhs => rw [pi_eq_sum_single f, hℓ, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_; rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          smul_smul, mul_comm] }

/-- Doubled `(G × G)`-action on kernels `A × A → ℂ` corresponding to `ρ ⊗ ρ^\vee`. -/
def kernelRepAction [Fintype A] [DecidableEq A] (ρ : G →* ((A → ℂ) ≃ₗ[ℂ] (A → ℂ))) :
    (G × G) →* ((A × A → ℂ) ≃ₗ[ℂ] (A × A → ℂ)) where
  toFun p := (kernelTensorEquiv A).trans
    ((TensorProduct.congr (ρ p.1) (contragredientRep ρ p.2)).trans (kernelTensorEquiv A).symm)
  map_one' := LinearEquiv.ext fun K ↦ by
    simp only [Prod.fst_one, Prod.snd_one, map_one, LinearEquiv.trans_apply]
    change (kernelTensorEquiv A).symm (TensorProduct.congr (LinearEquiv.refl ℂ _)
      (LinearEquiv.refl ℂ _) (kernelTensorEquiv A K)) = K; simp
  map_mul' p₁ p₂ := LinearEquiv.ext fun K ↦ by
    simp only [Prod.fst_mul, Prod.snd_mul, mul_apply_eq_comp, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    congr 1; set t := kernelTensorEquiv A K
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb] | tmul f ℓ => simp [map_mul]

/-- **`kernelTensorEquiv` intertwining theorem**. -/
theorem kernelTensorEquiv_intertwines [Fintype A] [DecidableEq A]
    (ρ : G →* ((A → ℂ) ≃ₗ[ℂ] (A → ℂ))) (g₁ g₂ : G) (K : A × A → ℂ) :
    kernelTensorEquiv A (kernelRepAction ρ (g₁, g₂) K) =
      TensorProduct.congr (ρ g₁) (contragredientRep ρ g₂) (kernelTensorEquiv A K) :=
  (kernelTensorEquiv A).apply_symm_apply _

end ContragredientAndKernel

section DoublingPartialFourier

variable {F A B : Type*} [CommRing F] [Invertible (2 : F)]
  [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

private lemma invOf_two_smul_add_smul {M : Type*} [AddCommGroup M] [Module F M] (x : M) :
    ⅟(2 : F) • x + ⅟(2 : F) • x = x := by
  rw [← add_smul, show ⅟(2 : F) + ⅟(2 : F) = (2 : F) * ⅟(2 : F) by ring, mul_invOf_self, one_smul]

private lemma half_sum_add_half_diff {M : Type*} [AddCommGroup M] [Module F M] (x y : M) :
    ⅟(2 : F) • (x + y) + ⅟(2 : F) • (x - y) = x := by
  rw [smul_add, smul_sub, show ⅟(2 : F) • x + ⅟(2 : F) • y + (⅟(2 : F) • x - ⅟(2 : F) • y) =
    ⅟(2 : F) • x + ⅟(2 : F) • x by abel]; exact invOf_two_smul_add_smul (F := F) x

private lemma half_sum_sub_half_diff {M : Type*} [AddCommGroup M] [Module F M] (x y : M) :
    ⅟(2 : F) • (x + y) - ⅟(2 : F) • (x - y) = y := by
  rw [smul_add, smul_sub, show ⅟(2 : F) • x + ⅟(2 : F) • y - (⅟(2 : F) • x - ⅟(2 : F) • y) =
    ⅟(2 : F) • y + ⅟(2 : F) • y by abel]; exact invOf_two_smul_add_smul (F := F) y

private lemma inv_sqrt_card_sq {C : Type*} [Fintype C] [Nonempty C] :
    ((Real.sqrt (Fintype.card C) : ℂ)⁻¹) *
      ((Real.sqrt (Fintype.card C) : ℂ)⁻¹ * (Fintype.card C : ℂ)) = 1 := by
  have hpos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ((Real.sqrt (Fintype.card C) : ℂ)) ^ 2 = (Fintype.card C : ℂ) := by
    exact_mod_cast Real.sq_sqrt hpos.le
  rw [← hsq]; field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)]

/-- Product-polarization pairing on `(A × A) × (B × B)` for `M ⊕ (-M)`. -/
def prodPolarizedPairing (β : A →ₗ[F] B →ₗ[F] F) : (A × A) →ₗ[F] (B × B) →ₗ[F] F :=
  LinearMap.mk₂ F (fun a b ↦ β a.1 b.1 - β a.2 b.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

/-- Canonical Heisenberg isomorphism between product and diagonal polarizations of `M ⊕ (-M)`. -/
def doublingHeisenbergEquiv (β : A →ₗ[F] B →ₗ[F] F) :
    HeisenbergGroup (polarizedSympForm (prodPolarizedPairing β)) ≃*
      HeisenbergGroup (polarizedSympForm (polarizedSympForm β)) where
  toFun h := ⟨((⅟(2 : F) • (h.vec.1.1 + h.vec.1.2), ⅟(2 : F) • (h.vec.2.1 + h.vec.2.2)),
    (h.vec.1.1 - h.vec.1.2, h.vec.2.1 - h.vec.2.2)), h.center⟩
  invFun h := ⟨((h.vec.1.1 + ⅟(2 : F) • h.vec.2.1, h.vec.1.1 - ⅟(2 : F) • h.vec.2.1),
    (h.vec.1.2 + ⅟(2 : F) • h.vec.2.2, h.vec.1.2 - ⅟(2 : F) • h.vec.2.2)), h.center⟩
  left_inv h := HeisenbergGroup.ext (by
    rcases h with ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, t⟩
    exact Prod.ext (Prod.ext (half_sum_add_half_diff a₁ a₂) (half_sum_sub_half_diff a₁ a₂))
      (Prod.ext (half_sum_add_half_diff b₁ b₂) (half_sum_sub_half_diff b₁ b₂))) rfl
  right_inv h := HeisenbergGroup.ext (by
    rcases h with ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩, t⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · dsimp only; rw [show x₁ + ⅟(2 : F) • x₂ + (x₁ - ⅟(2 : F) • x₂) = x₁ + x₁ by abel, smul_add]
      exact invOf_two_smul_add_smul (F := F) x₁
    · dsimp only; rw [show y₁ + ⅟(2 : F) • y₂ + (y₁ - ⅟(2 : F) • y₂) = y₁ + y₁ by abel, smul_add]
      exact invOf_two_smul_add_smul (F := F) y₁
    · dsimp only
      exact (show _ = ⅟(2 : F) • x₂ + ⅟(2 : F) • x₂ by abel).trans
        (invOf_two_smul_add_smul (F := F) x₂)
    · dsimp only
      exact (show _ = ⅟(2 : F) • y₂ + ⅟(2 : F) • y₂ by abel).trans
        (invOf_two_smul_add_smul (F := F) y₂)) rfl
  map_mul' h₁ h₂ := HeisenbergGroup.ext (by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [heisenbergGroup_mul_vec, Prod.fst_add, Prod.snd_add, smul_add] <;> abel) (by
    dsimp only; rw [heisenbergGroup_mul_center, heisenbergGroup_mul_center]
    simp only [polarizedSympForm_apply, prodPolarizedPairing, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    change h₁.center + h₂.center + ⅟(2 : F) * ((β h₁.vec.1.1 h₂.vec.2.1 - β h₁.vec.1.2 h₂.vec.2.2) -
      (β h₂.vec.1.1 h₁.vec.2.1 - β h₂.vec.1.2 h₁.vec.2.2)) = _
    have h2 : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
    linear_combination -⅟(2 : F) * (β h₁.vec.1.1 h₂.vec.2.1 - β h₁.vec.1.2 h₂.vec.2.2 -
      β h₂.vec.1.1 h₁.vec.2.1 + β h₂.vec.1.2 h₁.vec.2.2) * h2)

/-- **Explicit partial Fourier transform** `(A × B → ℂ) ≃ₗ[ℂ] (A × A → ℂ)`. -/
noncomputable def doublingPartialFourier [Fintype A] [Fintype B]
    (β : A →ₗ[F] B →ₗ[F] F) (ψ : AddChar F ℂ) (hcard : Fintype.card A = Fintype.card B)
    (hL : ∀ x : A, x ≠ 0 → ∃ y : B, ψ (β x y) ≠ 1)
    (hR : ∀ y : B, y ≠ 0 → ∃ x : A, ψ (β x y) ≠ 1) :
    (A × B → ℂ) ≃ₗ[ℂ] (A × A → ℂ) where
  toFun Φ p := (Real.sqrt (Fintype.card B) : ℂ)⁻¹ *
    ∑ y : B, ψ (-β (p.1 - p.2) y) * Φ (⅟(2 : F) • (p.1 + p.2), y)
  invFun G q := (Real.sqrt (Fintype.card B) : ℂ)⁻¹ *
    ∑ u : A, ψ (β u q.2) * G (q.1 + ⅟(2 : F) • u, q.1 - ⅟(2 : F) • u)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c Φ := funext fun p ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show ∑ y : B, ψ (-β (p.1 - p.2) y) * (c * Φ (⅟(2 : F) • (p.1 + p.2), y)) =
      c * ∑ y : B, ψ (-β (p.1 - p.2) y) * Φ (⅟(2 : F) • (p.1 + p.2), y) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  left_inv Φ := by
    classical
    funext ⟨x, y⟩; dsimp only
    have hsum : ∑ u : A, ψ (β u y) * ((Real.sqrt (Fintype.card B) : ℂ)⁻¹ *
          ∑ y' : B, ψ (-β ((x + ⅟(2 : F) • u) - (x - ⅟(2 : F) • u)) y') *
            Φ (⅟(2 : F) • ((x + ⅟(2 : F) • u) + (x - ⅟(2 : F) • u)), y')) =
        (Real.sqrt (Fintype.card B) : ℂ)⁻¹ * ∑ y' : B, (∑ u : A, ψ (β u (y - y'))) * Φ (x, y') := by
      rw [Finset.mul_sum]; conv_rhs => arg 2; ext y'; rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ ↦ ?_
      have hsub : (x + ⅟(2 : F) • u) - (x - ⅟(2 : F) • u) = u :=
        (show _ = ⅟(2 : F) • u + ⅟(2 : F) • u by abel).trans (invOf_two_smul_add_smul (F := F) u)
      have hadd : ⅟(2 : F) • ((x + ⅟(2 : F) • u) + (x - ⅟(2 : F) • u)) = x := by
        rw [show (x + ⅟(2 : F) • u) + (x - ⅟(2 : F) • u) = x + x by abel, smul_add]
        exact invOf_two_smul_add_smul (F := F) x
      have hexp : ψ (β u y) * ψ (-β u y') = ψ (β u (y - y')) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; simp [map_sub]; ring
      rw [hsub, hadd, ← hexp]; ring
    rw [hsum]; simp_rw [show ∀ y' : B, ∑ u : A, ψ (β u (y - y')) =
      if y - y' = 0 then (Fintype.card A : ℂ) else 0 from fun y' ↦ by
      simpa [LinearMap.flip_apply] using sum_addChar_pairing_eq β.flip ψ hR (y - y')]
    rw [Finset.sum_eq_single y]
    · simp only [sub_self, ↓reduceIte, hcard]
      linear_combination Φ (x, y) * inv_sqrt_card_sq (C := B)
    · intro y' _ hy'; simp [sub_ne_zero.mpr hy'.symm]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  right_inv G := by
    classical
    funext ⟨x₁, x₂⟩; dsimp only
    have hsum : ∑ y : B, ψ (-β (x₁ - x₂) y) * ((Real.sqrt (Fintype.card B) : ℂ)⁻¹ *
          ∑ u : A, ψ (β u y) * G (⅟(2 : F) • (x₁ + x₂) + ⅟(2 : F) • u,
            ⅟(2 : F) • (x₁ + x₂) - ⅟(2 : F) • u)) =
        (Real.sqrt (Fintype.card B) : ℂ)⁻¹ * ∑ u : A, (∑ y : B, ψ (β (u - (x₁ - x₂)) y)) *
            G (⅟(2 : F) • (x₁ + x₂) + ⅟(2 : F) • u, ⅟(2 : F) • (x₁ + x₂) - ⅟(2 : F) • u) := by
      rw [Finset.mul_sum]; conv_rhs => arg 2; ext u; rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hexp : ψ (-β (x₁ - x₂) y) * ψ (β u y) = ψ (β (u - (x₁ - x₂)) y) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; simp [map_sub]; ring
      rw [← hexp]; ring
    rw [hsum]; simp_rw [sum_addChar_pairing_eq β ψ hL]
    rw [Finset.sum_eq_single (x₁ - x₂)]
    · simp only [sub_self, ↓reduceIte, half_sum_add_half_diff, half_sum_sub_half_diff]
      linear_combination G (x₁, x₂) * inv_sqrt_card_sq (C := B)
    · intro u _ hu; simp [sub_ne_zero.mpr hu]
    · intro h; exact absurd (Finset.mem_univ (x₁ - x₂)) h

/-- **Exact Heisenberg intertwining of `doublingPartialFourier`**. -/
theorem doublingPartialFourier_intertwines_heisenberg [Fintype A] [Fintype B]
    (β : A →ₗ[F] B →ₗ[F] F) (ψ : AddChar F ℂ) (hcard : Fintype.card A = Fintype.card B)
    (hL : ∀ x : A, x ≠ 0 → ∃ y : B, ψ (β x y) ≠ 1)
    (hR : ∀ y : B, y ≠ 0 → ∃ x : A, ψ (β x y) ≠ 1)
    (h : HeisenbergGroup (polarizedSympForm (prodPolarizedPairing β))) :
    (doublingPartialFourier β ψ hcard hL hR).toLinearMap.comp
        (schrodingerRep (polarizedSympForm β) ψ (doublingHeisenbergEquiv β h)) =
      (schrodingerRep (prodPolarizedPairing β) ψ h).comp
        (doublingPartialFourier β ψ hcard hL hR).toLinearMap := by
  apply LinearMap.ext; intro Φ; funext ⟨x₁, x₂⟩
  rcases h with ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, t⟩
  have hheis : doublingHeisenbergEquiv β ⟨((a₁, a₂), (b₁, b₂)), t⟩ =
      ⟨((⅟(2 : F) • (a₁ + a₂), ⅟(2 : F) • (b₁ + b₂)), (a₁ - a₂, b₁ - b₂)), t⟩ := rfl
  have hprod : ∀ (u : A × A) (v : B × B), prodPolarizedPairing β u v = β u.1 v.1 - β u.2 v.2 :=
    fun _ _ ↦ rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hheis]
  rw [schrodingerRep_apply]
  change (Real.sqrt (Fintype.card B) : ℂ)⁻¹ * ∑ y : B, ψ (-β (x₁ - x₂) y) *
      (schrodingerRep (polarizedSympForm β) ψ _ Φ (⅟(2 : F) • (x₁ + x₂), y)) =
    ψ _ * ((Real.sqrt (Fintype.card B) : ℂ)⁻¹ * ∑ y' : B, ψ (-β ((x₁ + a₁) - (x₂ + a₂)) y') *
      Φ (⅟(2 : F) • ((x₁ + a₁) + (x₂ + a₂)), y'))
  simp_rw [schrodingerRep_apply, polarizedSympForm_apply, hprod, Prod.mk_add_mk]
  rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (⅟(2 : F) • (b₁ + b₂))) _ _ fun y ↦ ?_
  dsimp only [Equiv.coe_addRight]
  rw [show ⅟(2 : F) • (x₁ + x₂) + ⅟(2 : F) • (a₁ + a₂) = ⅟(2 : F) • ((x₁ + a₁) + (x₂ + a₂)) by
    rw [← smul_add, show (x₁ + x₂) + (a₁ + a₂) = (x₁ + a₁) + (x₂ + a₂) by abel],
    ← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2; simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have h2 : (2 : F) * ⅟(2 : F) = 1 := mul_invOf_self 2
  linear_combination (β x₁ b₁ - β x₂ b₂) * h2 + ⅟(2 : F) * (β a₂ b₁ - β a₁ b₂) * h2

/-- **Diagonal Levi intertwining of `doublingPartialFourier`**. -/
theorem doublingPartialFourier_intertwines_diagLevi [Fintype A] [Fintype B]
    (β : A →ₗ[F] B →ₗ[F] F) (ψ : AddChar F ℂ) (hcard : Fintype.card A = Fintype.card B)
    (hL : ∀ x : A, x ≠ 0 → ∃ y : B, ψ (β x y) ≠ 1)
    (hR : ∀ y : B, y ≠ 0 → ∃ x : A, ψ (β x y) ≠ 1)
    (a : A ≃ₗ[F] A) (aAdj : B ≃ₗ[F] B) (ha : ∀ x y, β (a x) (aAdj y) = β x y)
    (Φ : A × B → ℂ) (x₁ x₂ : A) :
    doublingPartialFourier β ψ hcard hL hR (fun p ↦ Φ (a.symm p.1, aAdj.symm p.2)) (x₁, x₂) =
      doublingPartialFourier β ψ hcard hL hR Φ (a.symm x₁, a.symm x₂) := by
  change (Real.sqrt (Fintype.card B) : ℂ)⁻¹ * _ = (Real.sqrt (Fintype.card B) : ℂ)⁻¹ * _
  congr 1; refine Fintype.sum_equiv aAdj.symm.toEquiv _ _ fun y ↦ ?_
  have hβ : β (x₁ - x₂) y = β (a.symm x₁ - a.symm x₂) (aAdj.symm y) := by
    rw [← ha (a.symm x₁ - a.symm x₂) (aAdj.symm y)]; simp [map_sub]
  simp only [LinearEquiv.coe_toEquiv, hβ, map_smul, map_add]

/-- **Doubling seesaw equivalence** `(A × B → ℂ) ≃ₗ[ℂ] (A → ℂ) ⊗[ℂ] Module.Dual ℂ (A → ℂ)`. -/
noncomputable def doublingSeesawEquiv [Fintype A] [DecidableEq A] [Fintype B]
    (β : A →ₗ[F] B →ₗ[F] F) (ψ : AddChar F ℂ) (hcard : Fintype.card A = Fintype.card B)
    (hL : ∀ x : A, x ≠ 0 → ∃ y : B, ψ (β x y) ≠ 1)
    (hR : ∀ y : B, y ≠ 0 → ∃ x : A, ψ (β x y) ≠ 1) :
    (A × B → ℂ) ≃ₗ[ℂ] ((A → ℂ) ⊗[ℂ] Module.Dual ℂ (A → ℂ)) :=
  (doublingPartialFourier β ψ hcard hL hR).trans (kernelTensorEquiv A)

/-- **Representation-level doubling seesaw intertwining** for any diagonal Levi action. -/
theorem doublingSeesawEquiv_intertwines_diagLevi [Fintype A] [DecidableEq A] [Fintype B]
    (β : A →ₗ[F] B →ₗ[F] F) (ψ : AddChar F ℂ) (hcard : Fintype.card A = Fintype.card B)
    (hL : ∀ x : A, x ≠ 0 → ∃ y : B, ψ (β x y) ≠ 1)
    (hR : ∀ y : B, y ≠ 0 → ∃ x : A, ψ (β x y) ≠ 1)
    (a : A ≃ₗ[F] A) (aAdj : B ≃ₗ[F] B) (ha : ∀ x y, β (a x) (aAdj y) = β x y)
    (s : ℂˣ) (Φ : A × B → ℂ) :
    let L : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
      { toLinearMap := weilSiegelLevi a (s : ℂ), invFun := weilSiegelLevi a.symm ((s⁻¹ : ℂˣ) : ℂ)
        left_inv := fun f ↦ funext fun x ↦ by simp [weilSiegelLevi_apply]
        right_inv := fun f ↦ funext fun x ↦ by simp [weilSiegelLevi_apply] }
    doublingSeesawEquiv β ψ hcard hL hR (fun p ↦ Φ (a.symm p.1, aAdj.symm p.2)) =
      TensorProduct.congr L L.symm.dualMap (doublingSeesawEquiv β ψ hcard hL hR Φ) := by
  intro L; apply (kernelTensorEquiv A).symm.injective; funext ⟨x₁, x₂⟩
  have hLhs : (kernelTensorEquiv A).symm
      (doublingSeesawEquiv β ψ hcard hL hR (fun p ↦ Φ (a.symm p.1, aAdj.symm p.2))) (x₁, x₂) =
      doublingPartialFourier β ψ hcard hL hR (fun p ↦ Φ (a.symm p.1, aAdj.symm p.2)) (x₁, x₂) :=
    congrFun ((kernelTensorEquiv A).symm_apply_apply _) (x₁, x₂)
  rw [hLhs, doublingPartialFourier_intertwines_diagLevi β ψ hcard hL hR a aAdj ha Φ x₁ x₂]
  set t := doublingSeesawEquiv β ψ hcard hL hR Φ
  rw [show doublingPartialFourier β ψ hcard hL hR Φ = (kernelTensorEquiv A).symm t from
    ((kernelTensorEquiv A).symm_apply_apply _).symm]
  induction t using TensorProduct.inductionOn with
  | add u v hu hv => simp [map_add, hu, hv]
  | tmul f ℓ =>
    rw [TensorProduct.congr_tmul]
    change f (a.symm x₁) * ℓ (Pi.single (a.symm x₂) (1 : ℂ)) =
      weilSiegelLevi a (s : ℂ) f x₁ * ℓ (weilSiegelLevi a.symm ((s⁻¹ : ℂˣ) : ℂ) (Pi.single x₂ 1))
    rw [weilSiegelLevi_apply, show weilSiegelLevi a.symm ((s⁻¹ : ℂˣ) : ℂ) (Pi.single x₂ (1 : ℂ)) =
        ((s⁻¹ : ℂˣ) : ℂ) • Pi.single (a.symm x₂) (1 : ℂ) from funext fun y ↦ by
      rw [weilSiegelLevi_apply]; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        LinearEquiv.symm_symm]
      by_cases hy : y = a.symm x₂
      · subst hy; simp
      · have hay : a y ≠ x₂ := fun he ↦ hy (a.injective (he.trans (a.apply_symm_apply x₂).symm))
        simp [hy, hay], map_smul, smul_eq_mul]
    calc f (a.symm x₁) * ℓ (Pi.single (a.symm x₂) (1 : ℂ))
        = ((s : ℂ) * ((s⁻¹ : ℂˣ) : ℂ)) *
            (f (a.symm x₁) * ℓ (Pi.single (a.symm x₂) (1 : ℂ))) := by simp
      _ = _ := by ring

end DoublingPartialFourier

section SeesawHomAdjunction

variable {G H Ω U₁ U₂ : Type*} [Group G] [Group H]

/-- Submodule of `G`-equivariant `ℂ`-linear intertwiners between representations `ρ₁` and `ρ₂`. -/
def EquivLinearMap [AddCommMonoid U₁] [Module ℂ U₁] [AddCommMonoid U₂] [Module ℂ U₂]
    (ρ₁ : G →* (U₁ ≃ₗ[ℂ] U₁)) (ρ₂ : G →* (U₂ ≃ₗ[ℂ] U₂)) :
    Submodule ℂ (U₁ →ₗ[ℂ] U₂) where
  carrier := {T | ∀ (g : G) (v : U₁), T (ρ₁ g v) = ρ₂ g (T v)}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ g v := by simp [h₁ g v, h₂ g v]
  smul_mem' _ _ hT g v := by simp [hT g v]

/-- Canonical `G`-action on `EquivLinearMap ρH ρσ` induced by a commuting action `ρG` on `Ω`. -/
def commutingLeftAction [AddCommMonoid Ω] [Module ℂ Ω] [AddCommMonoid U₂] [Module ℂ U₂]
    (ρG : G →* (Ω ≃ₗ[ℂ] Ω)) (ρH : H →* (Ω ≃ₗ[ℂ] Ω))
    (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h)) (ρσ : H →* (U₂ ≃ₗ[ℂ] U₂)) :
    G →* (EquivLinearMap ρH ρσ ≃ₗ[ℂ] EquivLinearMap ρH ρσ) where
  toFun g :=
    { toFun := fun T ↦ ⟨T.1.comp (ρG g⁻¹).toLinearMap, fun h ω ↦ by
        change T.1 (ρG g⁻¹ (ρH h ω)) = ρσ h (T.1 (ρG g⁻¹ ω))
        rw [show ρG g⁻¹ (ρH h ω) = ρH h (ρG g⁻¹ ω) from
          congrArg (fun e : Ω ≃ₗ[ℂ] Ω ↦ e ω) (hcomm g⁻¹ h).eq, T.2 h]⟩
      invFun := fun T ↦ ⟨T.1.comp (ρG g).toLinearMap, fun h ω ↦ by
        change T.1 (ρG g (ρH h ω)) = ρσ h (T.1 (ρG g ω))
        rw [show ρG g (ρH h ω) = ρH h (ρG g ω) from
          congrArg (fun e : Ω ≃ₗ[ℂ] Ω ↦ e ω) (hcomm g h).eq, T.2 h]⟩
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
      left_inv := fun T ↦ Subtype.ext (LinearMap.ext fun ω ↦ by
        change T.1 ((ρG g⁻¹ * ρG g) ω) = T.1 ω; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun T ↦ Subtype.ext (LinearMap.ext fun ω ↦ by
        change T.1 ((ρG g * ρG g⁻¹) ω) = T.1 ω; rw [← map_mul, mul_inv_cancel, map_one]; rfl) }
  map_one' := LinearEquiv.ext fun T ↦ Subtype.ext (LinearMap.ext fun ω ↦ by
    change T.1 (ρG 1⁻¹ ω) = T.1 ω; simp)
  map_mul' g₁ g₂ := LinearEquiv.ext fun T ↦ Subtype.ext (LinearMap.ext fun ω ↦ by
    change T.1 (ρG (g₁ * g₂)⁻¹ ω) = T.1 (ρG g₂⁻¹ (ρG g₁⁻¹ ω)); rw [mul_inv_rev, map_mul]; rfl)

private def seesawHomMap {G' H' U₁' U₂' : Type*} [Group G'] [Group H']
    [AddCommGroup Ω] [Module ℂ Ω]
    [AddCommGroup U₁'] [Module ℂ U₁'] [AddCommGroup U₂'] [Module ℂ U₂']
    (ρG : G' →* (Ω ≃ₗ[ℂ] Ω)) (ρH : H' →* (Ω ≃ₗ[ℂ] Ω))
    (hcomm : ∀ (g : G') (h : H'), Commute (ρG g) (ρH h))
    (ρπ : G' →* (U₁' ≃ₗ[ℂ] U₁')) (ρσ : H' →* (U₂' ≃ₗ[ℂ] U₂'))
    (L : EquivLinearMap ρπ (commutingLeftAction ρG ρH hcomm (contragredientRep ρσ))) :
    EquivLinearMap ρσ
      (commutingLeftAction ρH ρG (fun h g ↦ (hcomm g h).symm) (contragredientRep ρπ)) :=
  ⟨{ toFun := fun w ↦
       ⟨{ toFun := fun ω ↦
            { toFun := fun v ↦ (L.1 v).1 ω w
              map_add' := fun _ _ ↦ by simp [map_add]
              map_smul' := fun _ _ ↦ by simp [map_smul] }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add]
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] },
        fun g ω ↦ LinearMap.ext fun v ↦ by
          have hev : (L.1 (ρπ g (ρπ g⁻¹ v))).1 (ρG g ω) w =
              (L.1 (ρπ g⁻¹ v)).1 (ρG g⁻¹ (ρG g ω)) w :=
            congrArg (fun T : EquivLinearMap ρH (contragredientRep ρσ) ↦
              T.1 (ρG g ω) w) (L.2 g (ρπ g⁻¹ v))
          have h1 : ρπ g (ρπ g⁻¹ v) = v := by
            change (ρπ g * ρπ g⁻¹) v = v; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          have h2 : ρG g⁻¹ (ρG g ω) = ω := by
            change (ρG g⁻¹ * ρG g) ω = ω; rw [← map_mul, inv_mul_cancel, map_one]; rfl
          rw [h1, h2] at hev; exact hev⟩
     map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
     map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp) },
   fun h w ↦ Subtype.ext (LinearMap.ext fun ω ↦ LinearMap.ext fun v ↦ by
     change (L.1 v).1 ω (ρσ h w) = (L.1 v).1 (ρH h⁻¹ ω) w
     have h2 := congrArg (fun ℓ : Module.Dual ℂ U₂' ↦ ℓ w) ((L.1 v).2 h⁻¹ ω)
     change (L.1 v).1 (ρH h⁻¹ ω) w = (L.1 v).1 ω (ρσ h⁻¹⁻¹ w) at h2
     rw [inv_inv] at h2; exact h2.symm)⟩

/-- **Kudla seesaw Hom-space adjunction**:
`Hom_G(U₁, Hom_H(Ω, U₂^\vee)) ≃ₗ[ℂ] Hom_H(U₂, Hom_G(Ω, U₁^\vee))`. -/
def seesawHomEquiv [AddCommGroup Ω] [Module ℂ Ω] [AddCommGroup U₁] [Module ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] (ρG : G →* (Ω ≃ₗ[ℂ] Ω)) (ρH : H →* (Ω ≃ₗ[ℂ] Ω))
    (hcomm : ∀ (g : G) (h : H), Commute (ρG g) (ρH h))
    (ρπ : G →* (U₁ ≃ₗ[ℂ] U₁)) (ρσ : H →* (U₂ ≃ₗ[ℂ] U₂)) :
    EquivLinearMap ρπ (commutingLeftAction ρG ρH hcomm (contragredientRep ρσ)) ≃ₗ[ℂ]
      EquivLinearMap ρσ
        (commutingLeftAction ρH ρG (fun h g ↦ (hcomm g h).symm) (contragredientRep ρπ)) where
  toFun := seesawHomMap ρG ρH hcomm ρπ ρσ
  invFun := seesawHomMap ρH ρG (fun h g ↦ (hcomm g h).symm) ρσ ρπ
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

end SeesawHomAdjunction

/-! ### 3. Siegel Degenerate Principal Series `I(s, χ_V)` and the Rallis Projection Map -/

section SiegelInducedAndRallis

variable {E W G X : Type*} [Field E] [AddCommGroup W] [Module E W] [Group G]

/-- Siegel inducing character `p ↦ χV (det (leviProj p)) * |det (leviProj p)|_E^{s + n/2}`. -/
noncomputable def siegelInducingChar {P : Subgroup G} (χV : Eˣ →* ℂˣ) (absE : Eˣ →* NNReal)
    (leviProj : P →* (W ≃ₗ[E] W)) (n : ℕ) (s : ℂ) : P →* ℂ where
  toFun p := (χV (LinearEquiv.det (leviProj p)) : ℂ) *
    ((absE (LinearEquiv.det (leviProj p)) : ℝ) : ℂ) ^ (s + (n : ℂ) / 2)
  map_one' := by simp
  map_mul' p₁ p₂ := by
    simp only [map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]; ring

/-- Degenerate Siegel principal series `I(s, χ_V)`. -/
def SiegelInducedRep (G' : Type*) [Group G'] (P : Subgroup G') (χ : P →* ℂ) :
    Submodule ℂ (G' → ℂ) where
  carrier := {F | ∀ (p : P) (g : G'), F ((p : G') * g) = χ p * F g}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ p g := by simp [h₁ p g, h₂ p g, mul_add]
  smul_mem' _ _ hF p g := by simp [hF p g]; ring

/-- Canonical right-translation action of `G` on `SiegelInducedRep G P χ`. -/
def siegelInducedAction (G' : Type*) [Group G'] (P : Subgroup G') (χ : P →* ℂ) :
    G' →* (SiegelInducedRep G' P χ ≃ₗ[ℂ] SiegelInducedRep G' P χ) where
  toFun g :=
    { toFun := fun F ↦ ⟨fun h ↦ F.1 (h * g), fun p h ↦ by dsimp only; rw [mul_assoc, F.2 p (h * g)]⟩
      invFun := fun F ↦ ⟨fun h ↦ F.1 (h * g⁻¹), fun p h ↦ by
        dsimp only; rw [mul_assoc, F.2 p (h * g⁻¹)]⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      left_inv := fun F ↦ Subtype.ext (funext fun h ↦ by simp [mul_assoc])
      right_inv := fun F ↦ Subtype.ext (funext fun h ↦ by simp [mul_assoc]) }
  map_one' := LinearEquiv.ext fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
  map_mul' g₁ g₂ := LinearEquiv.ext fun F ↦ Subtype.ext (funext fun h ↦ by
    change F.1 (h * (g₁ * g₂)) = F.1 ((h * g₁) * g₂); rw [mul_assoc])

section RallisMap

variable [Zero X] {P : Subgroup G} (χV : Eˣ →* ℂˣ) (absE : Eˣ →* NNReal)
  (leviProj : P →* (W ≃ₗ[E] W)) (m n : ℕ) (ω : G →* ((X → ℂ) ≃ₗ[ℂ] (X → ℂ)))
  (hP : ∀ (p : P) (φ : X → ℂ), (ω p.1 φ) 0 =
    (χV (LinearEquiv.det (leviProj p)) : ℂ) *
      ((absE (LinearEquiv.det (leviProj p)) : ℝ) : ℂ) ^ ((m : ℂ) / 2) * φ 0)

include hP in
/-- Membership theorem for the Rallis projection at `s₀ = (m - n)/2`. -/
theorem rallisProjection_mem (φ : X → ℂ) :
    (fun g : G ↦ (ω g φ) 0) ∈
      SiegelInducedRep G P (siegelInducingChar χV absE leviProj n (((m : ℂ) - n) / 2)) := by
  intro p g; change (ω ((p : G) * g) φ) 0 = _
  rw [map_mul ω, mul_apply_eq_comp, hP p (ω g φ)]
  change _ = ((χV (LinearEquiv.det (leviProj p)) : ℂ) *
    ((absE (LinearEquiv.det (leviProj p)) : ℝ) : ℂ) ^ ((((m : ℂ) - n) / 2) + (n : ℂ) / 2)) * _
  rw [show (((m : ℂ) - n) / 2) + (n : ℂ) / 2 = (m : ℂ) / 2 by ring]

/-- **The Rallis projection map** `φ ↦ (g ↦ (ω g φ) 0)` at `s₀ = (m - n)/2`. -/
noncomputable def rallisProjection :
    (X → ℂ) →ₗ[ℂ]
      SiegelInducedRep G P (siegelInducingChar χV absE leviProj n (((m : ℂ) - n) / 2)) where
  toFun φ := ⟨fun g ↦ (ω g φ) 0, rallisProjection_mem χV absE leviProj m n ω hP φ⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by simp)

/-- Pointwise evaluation of `rallisProjection`. -/
theorem rallisProjection_apply (φ : X → ℂ) (g : G) :
    (rallisProjection χV absE leviProj m n ω hP φ : G → ℂ) g = (ω g φ) 0 := by rfl

/-- **Rallis map equivariance**. -/
theorem rallisProjection_equivariant (h : G) (φ : X → ℂ) :
    rallisProjection χV absE leviProj m n ω hP (ω h φ) =
      siegelInducedAction G P _ h (rallisProjection χV absE leviProj m n ω hP φ) := by
  apply Subtype.ext; funext g
  change (ω g (ω h φ)) 0 = (ω (g * h) φ) 0; rw [map_mul ω]; rfl

/-- **`U(V)`-invariance of the Rallis map**. -/
theorem rallisProjection_left_invariant {GV : Type*} [Group GV]
    (ωV : GV →* ((X → ℂ) ≃ₗ[ℂ] (X → ℂ)))
    (hcomm : ∀ (gV : GV) (g : G), Commute (ωV gV) (ω g))
    (hzero : ∀ (gV : GV) (φ : X → ℂ), (ωV gV φ) 0 = φ 0) (gV : GV) (φ : X → ℂ) :
    rallisProjection χV absE leviProj m n ω hP (ωV gV φ) =
      rallisProjection χV absE leviProj m n ω hP φ := by
  apply Subtype.ext; funext g; rw [rallisProjection_apply, rallisProjection_apply]
  have hc : ω g (ωV gV φ) = ωV gV (ω g φ) :=
    congrArg (fun e : (X → ℂ) ≃ₗ[ℂ] (X → ℂ) ↦ e φ) (hcomm gV g).eq.symm
  rw [hc, hzero gV (ω g φ)]

/-- Evaluation of `rallisProjection φ` at `1` equals `φ 0`. -/
@[simp] theorem rallisProjection_apply_one (φ : X → ℂ) :
    (rallisProjection χV absE leviProj m n ω hP φ : G → ℂ) 1 = φ 0 := by
  rw [rallisProjection_apply, map_one]; rfl

/-- Nonvanishing of `rallisProjection φ` whenever `φ 0 ≠ 0`. -/
theorem rallisProjection_ne_zero_of_apply_zero_ne_zero {φ : X → ℂ} (hφ : φ 0 ≠ 0) :
    rallisProjection χV absE leviProj m n ω hP φ ≠ 0 := fun h0 ↦ hφ <| by
  rw [← rallisProjection_apply_one χV absE leviProj m n ω hP φ, h0]; rfl

end RallisMap

section DoubledParabolicRallis

variable {F V : Type*} [Field F] [Algebra F E] [StarRing E] [Invertible (2 : F)]
  [Invertible (2 : E)] [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [FiniteDimensional E W]
  (tr : E →ₗ[F] F) (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
  (hV : V →ₗ⋆[E] V →ₗ[E] E) {hW : W →ₗ⋆[E] W →ₗ[E] E} (hsep : hW.SeparatingRight) {ε : E}
  (hW_eps : ∀ x y : W, star (hW x y) = ε * hW y x) (hε : star ε * ε = 1)
  (ψ : AddChar F ℂ) (χV : Eˣ →* ℂˣ) (absE : Eˣ →* NNReal) (mDim nDim : ℕ)

/-- Concrete Siegel parabolic Rallis projection map for `doubledSiegelParabolicWeil`. -/
noncomputable def doubledSiegelParabolicRallis :
    (V ⊗[E] W → ℂ) →ₗ[ℂ]
      SiegelInducedRep (DoubledUnitary.siegelParabolic hW hsep) ⊤
        (siegelInducingChar χV absE
          ((DoubledUnitary.siegelLeviProj hW hsep).comp (⊤ : Subgroup _).subtype) nDim
          (((mDim : ℂ) - nDim) / 2)) :=
  rallisProjection χV absE
    ((DoubledUnitary.siegelLeviProj hW hsep).comp (⊤ : Subgroup _).subtype) mDim nDim
    (doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE mDim)
    (fun p φ ↦ doubledSiegelParabolicWeil_apply_zero tr hstar hV hsep hW_eps hε ψ χV absE mDim
      p.1 φ)

/-- Equivariance and `U(V)`-invariance of `doubledSiegelParabolicRallis`. -/
theorem doubledSiegelParabolicRallis_equivariant_and_invariant
    (p : DoubledUnitary.siegelParabolic hW hsep) (gV : hV.unitaryIsometrySubgroup)
    (φ : V ⊗[E] W → ℂ) :
    doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE mDim nDim
        (doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE mDim p φ) =
      siegelInducedAction _ ⊤ _ p
        (doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE mDim nDim φ) ∧
    doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE mDim nDim
        (leftWeilAct hV W gV φ) =
      doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE mDim nDim φ :=
  ⟨rallisProjection_equivariant _ _ _ _ _ _ _ p φ,
   rallisProjection_left_invariant _ _ _ _ _ _ _ (leftWeilAct hV W)
     (commute_leftWeilAct_doubledSiegelParabolicWeil tr hstar hV hsep hW_eps hε ψ χV absE mDim)
     (leftWeilAct_apply_zero hV W) gV φ⟩

/-- Evaluation of `doubledSiegelParabolicRallis φ` at `1` equals `φ 0`. -/
@[simp] theorem doubledSiegelParabolicRallis_apply_one (φ : V ⊗[E] W → ℂ) :
    (doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE mDim nDim φ :
      DoubledUnitary.siegelParabolic hW hsep → ℂ) 1 = φ 0 :=
  rallisProjection_apply_one _ _ _ _ _ _ _ φ

/-- Nonvanishing of `doubledSiegelParabolicRallis φ` whenever `φ 0 ≠ 0`. -/
theorem doubledSiegelParabolicRallis_ne_zero_of_apply_zero_ne_zero {φ : V ⊗[E] W → ℂ}
    (hφ : φ 0 ≠ 0) :
    doubledSiegelParabolicRallis tr hstar hV hsep hW_eps hε ψ χV absE mDim nDim φ ≠ 0 :=
  rallisProjection_ne_zero_of_apply_zero_ne_zero _ _ _ _ _ _ _ hφ

end DoubledParabolicRallis

end SiegelInducedAndRallis

end UnitaryDualPairWeil

end PaperLib
