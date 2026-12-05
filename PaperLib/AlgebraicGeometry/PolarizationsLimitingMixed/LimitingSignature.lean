module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.LimitingMixed
public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.NodalCurve
public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.SteenbrinkSignature
public import PaperLib.Geometry.Hodge.MixedNumber

import TauCeti.LinearAlgebra.BilinearForm.QuotientDual

/-!
# Steenbrink's Limiting Mixed Hodge Signature Formulas

This module defines the monodromy-twisted real bilinear form `monodromyTwistedRealForm`
(`(x, y) ↦ Q_ℝ(x, N_ℝ y)`) and the primitive graded Kähler signature sum
`IsPolarizedLimitingMHS.primitiveKaehlerSignature`, establishes parity symmetry and alternating
vanishing of `untwistedRealForm` and `monodromyTwistedRealForm` on polarized limiting mixed Hodge
structures (`TauCeti.Hodge.IsPolarizedLimitingMHS` and `TauCeti.Hodge.PolarizedLimitingMHS`), proves
Steenbrink's limiting mixed Hodge signature formulas in both even and odd central weights, and
evaluates them on the degenerating weight-one nodal elliptic curve witness
`nodalCurvePolarizedLimitingMHS`.

## Main declarations

* `TauCeti.Hodge.monodromyTwistedRealForm`, `TauCeti.Hodge.isSymm_monodromyTwistedRealForm_of_odd`,
  `TauCeti.Hodge.monodromyTwistedRealForm_self_eq_zero_of_even`: monodromy-twisted real bilinear
  form `(x, y) ↦ S_ℝ(x, N_ℝ y)` on `RatRealification Vℚ` and its weight-`(w + 1)` symmetry and
  even-weight alternating vanishing.
* `TauCeti.Hodge.IsPolarizedLimitingMHS.bilinSignature_untwistedRealForm_of_odd`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isSymm_monodromyTwistedRealForm_of_odd`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isSymm_untwistedRealForm_of_even`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.bilinSignature_monodromyTwistedRealForm_of_even`: parity
  symmetry and alternating signature vanishing for polarized limiting mixed Hodge structures.
* `TauCeti.Hodge.IsPolarizedLimitingMHS.primitiveKaehlerSignature`,
  `TauCeti.Hodge.PolarizedLimitingMHS.primitiveKaehlerSignature`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.signedBilinSignature_gradedWeilForm_of_even`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.primitiveKaehlerSignature_of_even`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.primitiveKaehlerSignature_of_odd`: primitive graded Kähler
  signature sum and graded Weil signature formula in even graded weights.
* `TauCeti.Hodge.IsPolarizedLimitingMHS.signedBilinSignature_kaehlerRealForm_of_even`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.signedBilinSignature_monodromyTwistedRealForm_of_odd`,
  `TauCeti.Hodge.PolarizedLimitingMHS.signedBilinSignature_kaehlerRealForm_of_even`,
  `TauCeti.Hodge.PolarizedLimitingMHS.signedBilinSignature_monodromyTwistedRealForm_of_odd`:
  Steenbrink's limiting mixed Hodge signature theorems in even and odd central weights.
* `TauCeti.Hodge.nodalCurveMHS_hodgeNumber`, `TauCeti.Hodge.nodalCurveMHS_hodgeSupport`,
  `TauCeti.Hodge.signedBilinSignature_nodalCurve`: mixed Hodge numbers and Steenbrink signature
  evaluation on `nodalCurvePolarizedLimitingMHS τ` for every `τ : ℂ`.
-/

public section

open scoped DirectSum TensorProduct

namespace TauCeti.Hodge

open IsBaseChange

universe u v t

/-! ### 1. Monodromy-Twisted Real Form and Weight-Parity Symmetry / Alternating Vanishing -/

section MonodromyTwistedRealForm

variable {Vℚ : Type v} [AddCommGroup Vℚ] [Module ℚ Vℚ]

/-- The **monodromy-twisted real bilinear form** `(x, y) ↦ S_ℝ(x, N_ℝ y)` on
`RatRealification Vℚ`. -/
noncomputable def monodromyTwistedRealForm (S : LinearMap.BilinForm ℚ Vℚ)
    (N : Module.End ℚ Vℚ) : LinearMap.BilinForm ℝ (RatRealification Vℚ) :=
  (untwistedRealForm S).comp LinearMap.id (N.baseChange ℝ)

theorem monodromyTwistedRealForm_def (S : LinearMap.BilinForm ℚ Vℚ) (N : Module.End ℚ Vℚ) :
    monodromyTwistedRealForm S N = (untwistedRealForm S).comp LinearMap.id (N.baseChange ℝ) := by
  unfold monodromyTwistedRealForm; rfl

@[simp, grind =]
theorem monodromyTwistedRealForm_apply (S : LinearMap.BilinForm ℚ Vℚ) (N : Module.End ℚ Vℚ)
    (x y : RatRealification Vℚ) :
    monodromyTwistedRealForm S N x y = untwistedRealForm S x (N.baseChange ℝ y) := by
  unfold monodromyTwistedRealForm; rfl

/-- On pure tensors `r₁ ⊗ₜ[ℚ] x` and `r₂ ⊗ₜ[ℚ] y`, `monodromyTwistedRealForm S N` evaluates to
`r₁ * r₂ * (S x (N y) : ℝ)`. -/
theorem monodromyTwistedRealForm_tmul (S : LinearMap.BilinForm ℚ Vℚ) (N : Module.End ℚ Vℚ)
    (r₁ r₂ : ℝ) (x y : Vℚ) :
    monodromyTwistedRealForm S N (r₁ ⊗ₜ[ℚ] x) (r₂ ⊗ₜ[ℚ] y) = r₁ * r₂ * (S x (N y) : ℝ) := by
  simp

/-- `monodromyTwistedRealForm S N` agrees with the untwisted realification of the rational form
`S.compl₂ N` (`(x, y) ↦ S x (N y)`). -/
theorem monodromyTwistedRealForm_eq_untwistedRealForm (S : LinearMap.BilinForm ℚ Vℚ)
    (N : Module.End ℚ Vℚ) :
    monodromyTwistedRealForm S N = untwistedRealForm (S.compl₂ N) := by
  refine LinearMap.BilinForm.ext fun x y ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul r₁ u =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul r₂ v => simp

private theorem compl₂_symm_weight {S : LinearMap.BilinForm ℚ Vℚ} {N : Module.End ℚ Vℚ} {w : ℤ}
    (hS : ∀ x y, S y x = (w.negOnePow : ℚ) * S x y) (hN : S.IsInfinitesimalIsometry N)
    (x y : Vℚ) :
    S.compl₂ N y x = ((w + 1).negOnePow : ℚ) * S.compl₂ N x y := by
  change S y (N x) = ((w + 1).negOnePow : ℚ) * S x (N y)
  rw [hS (N x) y, hN.apply_left x y, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
    Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
  ring

/-- If `S` has weight-`w` symmetry and `N` is an infinitesimal isometry of `S`, then
`monodromyTwistedRealForm S N` has weight-`(w + 1)` symmetry on `RatRealification Vℚ`. -/
theorem monodromyTwistedRealForm_symm_weight {S : LinearMap.BilinForm ℚ Vℚ} {N : Module.End ℚ Vℚ}
    {w : ℤ} (hS : ∀ x y, S y x = (w.negOnePow : ℚ) * S x y) (hN : S.IsInfinitesimalIsometry N)
    (x y : RatRealification Vℚ) :
    monodromyTwistedRealForm S N y x =
      ((w + 1).negOnePow : ℝ) * monodromyTwistedRealForm S N x y := by
  rw [monodromyTwistedRealForm_eq_untwistedRealForm]
  exact untwistedRealForm_symm_weight (compl₂_symm_weight hS hN) x y

/-- In odd central weight `Odd w`, `monodromyTwistedRealForm S N` is symmetric whenever `S` has
`(-1)^w`-symmetry and `N` is an infinitesimal isometry of `S`. -/
theorem isSymm_monodromyTwistedRealForm_of_odd {S : LinearMap.BilinForm ℚ Vℚ}
    {N : Module.End ℚ Vℚ} {w : ℤ} (hS : ∀ x y, S y x = (w.negOnePow : ℚ) * S x y)
    (hN : S.IsInfinitesimalIsometry N) (hw : Odd w) :
    (monodromyTwistedRealForm S N).IsSymm := by
  rw [monodromyTwistedRealForm_eq_untwistedRealForm]
  exact isSymm_untwistedRealForm_of_even (compl₂_symm_weight hS hN) (hw.add_odd odd_one)

/-- In even central weight `Even w`, `monodromyTwistedRealForm S N` is alternating (`x ↦ 0`)
whenever `S` has `(-1)^w`-symmetry and `N` is an infinitesimal isometry of `S`. -/
theorem monodromyTwistedRealForm_self_eq_zero_of_even {S : LinearMap.BilinForm ℚ Vℚ}
    {N : Module.End ℚ Vℚ} {w : ℤ} (hS : ∀ x y, S y x = (w.negOnePow : ℚ) * S x y)
    (hN : S.IsInfinitesimalIsometry N) (hw : Even w) (x : RatRealification Vℚ) :
    monodromyTwistedRealForm S N x x = 0 := by
  rw [monodromyTwistedRealForm_eq_untwistedRealForm]
  exact untwistedRealForm_self_eq_zero_of_odd (compl₂_symm_weight hS hN) (hw.add_odd odd_one) x

end MonodromyTwistedRealForm

section ParityProperties
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type t}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

namespace IsPolarizedLimitingMHS
variable {w : ℤ} {mhs : MixedHodgeStructure hℚ hℂ} {Q : LinearMap.BilinForm ℚ Vℚ}
variable {N : Module.End ℚ Vℚ}

/-- When `Odd w`, `untwistedRealForm Q` is alternating on `RatRealification Vℚ`. -/
theorem untwistedRealForm_self_eq_zero_of_odd (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (hw : Odd w) (x : RatRealification Vℚ) : untwistedRealForm Q x x = 0 :=
  TauCeti.Hodge.untwistedRealForm_self_eq_zero_of_odd hL.symm_weight hw x

/-- When `Odd w`, `untwistedRealForm Q` has inertia signature `(0, 0)`. -/
theorem bilinSignature_untwistedRealForm_of_odd (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (hw : Odd w) : bilinSignature (untwistedRealForm Q) = (0, 0) :=
  bilinSignature_eq_zero_of_diag_eq_zero (hL.untwistedRealForm_self_eq_zero_of_odd hw)

/-- When `Odd w`, `untwistedRealForm Q` has signed signature `0`. -/
theorem signedBilinSignature_untwistedRealForm_of_odd
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Odd w) :
    signedBilinSignature (untwistedRealForm Q) = 0 :=
  signedBilinSignature_eq_zero_of_diag_eq_zero (hL.untwistedRealForm_self_eq_zero_of_odd hw)

/-- When `Odd w`, `monodromyTwistedRealForm Q N` is symmetric on `RatRealification Vℚ`. -/
theorem isSymm_monodromyTwistedRealForm_of_odd (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (hw : Odd w) : (monodromyTwistedRealForm Q N).IsSymm :=
  TauCeti.Hodge.isSymm_monodromyTwistedRealForm_of_odd hL.symm_weight hL.infinitesimal_isometry hw

/-- When `Even w`, `untwistedRealForm Q` is symmetric on `RatRealification Vℚ`. -/
theorem isSymm_untwistedRealForm_of_even (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    (hw : Even w) : (untwistedRealForm Q).IsSymm :=
  TauCeti.Hodge.isSymm_untwistedRealForm_of_even hL.symm_weight hw

/-- When `Even w`, `monodromyTwistedRealForm Q N` is alternating on `RatRealification Vℚ`. -/
theorem monodromyTwistedRealForm_self_eq_zero_of_even
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Even w) (x : RatRealification Vℚ) :
    monodromyTwistedRealForm Q N x x = 0 :=
  TauCeti.Hodge.monodromyTwistedRealForm_self_eq_zero_of_even hL.symm_weight
    hL.infinitesimal_isometry hw x

/-- When `Even w`, `monodromyTwistedRealForm Q N` has inertia signature `(0, 0)`. -/
theorem bilinSignature_monodromyTwistedRealForm_of_even
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Even w) :
    bilinSignature (monodromyTwistedRealForm Q N) = (0, 0) :=
  bilinSignature_eq_zero_of_diag_eq_zero (hL.monodromyTwistedRealForm_self_eq_zero_of_even hw)

/-- When `Even w`, `monodromyTwistedRealForm Q N` has signed signature `0`. -/
theorem signedBilinSignature_monodromyTwistedRealForm_of_even
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Even w) :
    signedBilinSignature (monodromyTwistedRealForm Q N) = 0 :=
  signedBilinSignature_eq_zero_of_diag_eq_zero
    (hL.monodromyTwistedRealForm_self_eq_zero_of_even hw)
end IsPolarizedLimitingMHS

namespace PolarizedLimitingMHS
variable {w : ℤ}
/-- Bundled odd-weight vanishing of `bilinSignature (untwistedRealForm L.Q)`. -/
theorem bilinSignature_untwistedRealForm_of_odd (L : PolarizedLimitingMHS hℚ hℂ w) (hw : Odd w) :
    bilinSignature (untwistedRealForm L.Q) = (0, 0) :=
  L.isPolarizedLimitingMHS.bilinSignature_untwistedRealForm_of_odd hw

/-- Bundled odd-weight vanishing of `signedBilinSignature (untwistedRealForm L.Q)`. -/
theorem signedBilinSignature_untwistedRealForm_of_odd (L : PolarizedLimitingMHS hℚ hℂ w)
    (hw : Odd w) : signedBilinSignature (untwistedRealForm L.Q) = 0 :=
  L.isPolarizedLimitingMHS.signedBilinSignature_untwistedRealForm_of_odd hw

/-- Bundled odd-weight symmetry of `monodromyTwistedRealForm L.Q L.N`. -/
theorem isSymm_monodromyTwistedRealForm_of_odd (L : PolarizedLimitingMHS hℚ hℂ w) (hw : Odd w) :
    (monodromyTwistedRealForm L.Q L.N).IsSymm :=
  L.isPolarizedLimitingMHS.isSymm_monodromyTwistedRealForm_of_odd hw

/-- Bundled even-weight symmetry of `untwistedRealForm L.Q`. -/
theorem isSymm_untwistedRealForm_of_even (L : PolarizedLimitingMHS hℚ hℂ w) (hw : Even w) :
    (untwistedRealForm L.Q).IsSymm :=
  L.isPolarizedLimitingMHS.isSymm_untwistedRealForm_of_even hw

/-- Bundled even-weight vanishing of `bilinSignature (monodromyTwistedRealForm L.Q L.N)`. -/
theorem bilinSignature_monodromyTwistedRealForm_of_even (L : PolarizedLimitingMHS hℚ hℂ w)
    (hw : Even w) : bilinSignature (monodromyTwistedRealForm L.Q L.N) = (0, 0) :=
  L.isPolarizedLimitingMHS.bilinSignature_monodromyTwistedRealForm_of_even hw

/-- Bundled even-weight vanishing of `signedBilinSignature (monodromyTwistedRealForm L.Q L.N)`. -/
theorem signedBilinSignature_monodromyTwistedRealForm_of_even (L : PolarizedLimitingMHS hℚ hℂ w)
    (hw : Even w) : signedBilinSignature (monodromyTwistedRealForm L.Q L.N) = 0 :=
  L.isPolarizedLimitingMHS.signedBilinSignature_monodromyTwistedRealForm_of_even hw
end PolarizedLimitingMHS
end ParityProperties

/-! ### 2. Rational-to-Real Signature Reduction Helpers -/

section RationalSignatureReduction

private theorem subsingleton_tensor_right {R M : Type*} [CommSemiring R] [AddCommGroup M]
    [Module ℚ M] [Algebra ℚ R] [Subsingleton M] : Subsingleton (R ⊗[ℚ] M) :=
  ⟨fun x y ↦ by
    have hz : ∀ t : R ⊗[ℚ] M, t = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    exact (hz x).trans (hz y).symm⟩

private theorem untwistedRealForm_smul {U : Type*} [AddCommGroup U] [Module ℚ U]
    (q : ℚ) (B : LinearMap.BilinForm ℚ U) :
    untwistedRealForm (q • B) = (q : ℝ) • untwistedRealForm B := by
  refine LinearMap.BilinForm.ext fun x y ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, hb]
  | tmul r₁ u =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul r₂ v =>
      simp only [LinearMap.smul_apply, untwistedRealForm_tmul, smul_eq_mul, Rat.cast_mul]; ring

private theorem untwistedRealForm_congr_baseChange {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℚ U₁]
    [AddCommGroup U₂] [Module ℚ U₂] {B₁ : LinearMap.BilinForm ℚ U₁}
    {B₂ : LinearMap.BilinForm ℚ U₂} (e : U₁ ≃ₗ[ℚ] U₂) (he : ∀ x y, B₁ x y = B₂ (e x) (e y))
    (x y : RatRealification U₁) :
    untwistedRealForm B₁ x y =
      untwistedRealForm B₂ (LinearEquiv.baseChange ℚ ℝ U₁ U₂ e x)
        (LinearEquiv.baseChange ℚ ℝ U₁ U₂ e y) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul r₁ u =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul r₂ v =>
      rw [LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, untwistedRealForm_tmul,
        untwistedRealForm_tmul, he u v]

private theorem signedBilinSignature_smul_untwistedRealForm_congr {U₁ U₂ : Type*}
    [AddCommGroup U₁] [Module ℚ U₁] [AddCommGroup U₂] [Module ℚ U₂]
    {B₁ : LinearMap.BilinForm ℚ U₁} {B₂ : LinearMap.BilinForm ℚ U₂} (c : ℝ) (e : U₁ ≃ₗ[ℚ] U₂)
    (he : ∀ x y, B₁ x y = B₂ (e x) (e y)) :
    signedBilinSignature (c • untwistedRealForm B₁) =
      signedBilinSignature (c • untwistedRealForm B₂) :=
  signedBilinSignature_congr (LinearEquiv.baseChange ℚ ℝ U₁ U₂ e) fun x y ↦ by
    simp only [LinearMap.smul_apply, smul_eq_mul, untwistedRealForm_congr_baseChange e he x y]

private theorem signedBilinSignature_smul_untwistedRealForm_restrict {U : Type*} [AddCommGroup U]
    [Module ℚ U] (B : LinearMap.BilinForm ℚ U) (M : Submodule ℚ U) (c : ℝ) :
    signedBilinSignature ((c • untwistedRealForm B).restrict (M.baseChange ℝ)) =
      signedBilinSignature (c • untwistedRealForm (B.restrict M)) := by
  let e : RatRealification M ≃ₗ[ℝ] M.baseChange ℝ := Submodule.toBaseChange.toLinearEquiv ℝ M
  refine (signedBilinSignature_congr e fun x y ↦ ?_).symm
  change c * untwistedRealForm (B.restrict M) x y = c * untwistedRealForm B (e x).1 (e y).1
  congr 1
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      ha, hb]
  | tmul r₁ u =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, Submodule.coe_add, map_add, ha, hb]
    | tmul r₂ v =>
      have hu : (e (r₁ ⊗ₜ[ℚ] u)).1 = r₁ ⊗ₜ[ℚ] u.1 := rfl
      have hv : (e (r₂ ⊗ₜ[ℚ] v)).1 = r₂ ⊗ₜ[ℚ] v.1 := rfl
      rw [hu, hv, untwistedRealForm_tmul, untwistedRealForm_tmul]; rfl

private theorem nondegenerate_untwistedRealForm_of_nondegenerate {U : Type*} [AddCommGroup U]
    [Module ℚ U] {B : LinearMap.BilinForm ℚ U} (hB : B.Nondegenerate) :
    (untwistedRealForm B).Nondegenerate := by rw [untwistedRealForm_def]; exact hB.baseChange ℝ

private theorem finrank_add_finrank_orthogonal_field {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (M : Submodule K V) :
    Module.finrank K M + Module.finrank K (B.orthogonal M) = Module.finrank K V := by
  have hq := Submodule.finrank_quotient_add_finrank (B.orthogonal M)
  have hd := (B.quotientOrthogonalEquivDual hB M).finrank_eq.trans Subspace.dual_finrank_eq
  omega

private theorem finrank_baseChange_real {U : Type*} [AddCommGroup U] [Module ℚ U]
    (M : Submodule ℚ U) : Module.finrank ℝ (M.baseChange ℝ) = Module.finrank ℚ M :=
  (Submodule.toBaseChange.toLinearEquiv ℝ M).finrank_eq.symm.trans Module.finrank_baseChange

private theorem baseChange_real_orthogonal_eq {U : Type*} [AddCommGroup U] [Module ℚ U]
    [FiniteDimensional ℚ U] (B : LinearMap.BilinForm ℚ U) (hB : B.Nondegenerate)
    (I : Submodule ℚ U) :
    (untwistedRealForm B).orthogonal (I.baseChange ℝ) = (B.orthogonal I).baseChange ℝ := by
  have hle : (B.orthogonal I).baseChange ℝ ≤ (untwistedRealForm B).orthogonal (I.baseChange ℝ) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    change (1 : ℝ) ⊗ₜ[ℚ] y ∈ (untwistedRealForm B).orthogonal (I.baseChange ℝ)
    have hker : I.baseChange ℝ ≤ LinearMap.ker ((untwistedRealForm B).flip (1 ⊗ₜ[ℚ] y)) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      change untwistedRealForm B (1 ⊗ₜ[ℚ] x) (1 ⊗ₜ[ℚ] y) = 0; simp [hy x hx]
    exact fun w hw ↦ hker hw
  have hfinU : Module.finrank ℝ (RatRealification U) = Module.finrank ℚ U :=
    Module.finrank_baseChange
  have h1 := finrank_add_finrank_orthogonal_field B hB I
  have h2 := finrank_add_finrank_orthogonal_field (untwistedRealForm B)
    (nondegenerate_untwistedRealForm_of_nondegenerate hB) (I.baseChange ℝ)
  rw [finrank_baseChange_real, hfinU, ← h1] at h2
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_baseChange_real]
  exact Nat.add_left_cancel h2.symm

private theorem isSymm_untwistedRealForm {U : Type*} [AddCommGroup U] [Module ℚ U]
    {B : LinearMap.BilinForm ℚ U} (hSymm : B.IsSymm) : (untwistedRealForm B).IsSymm :=
  isSymm_untwistedRealForm_of_even (n := 0) (fun x y ↦ by simp [hSymm.eq y x]) Even.zero

private theorem signedBilinSignature_untwistedRealForm_of_isotropic {U : Type*} [AddCommGroup U]
    [Module ℚ U] [FiniteDimensional ℚ U] (B : LinearMap.BilinForm ℚ U) (hSymm : B.IsSymm)
    (hB : B.Nondegenerate) {I : Submodule ℚ U} (hIso : I ≤ B.orthogonal I) :
    signedBilinSignature (untwistedRealForm B) =
      signedBilinSignature (untwistedRealForm (B.restrict (B.orthogonal I))) := by
  have hIsoℝ : I.baseChange ℝ ≤ (untwistedRealForm B).orthogonal (I.baseChange ℝ) := by
    rw [baseChange_real_orthogonal_eq B hB I]; exact Submodule.baseChange_mono ℝ hIso
  rw [signedBilinSignature_of_isotropic (untwistedRealForm B) (isSymm_untwistedRealForm hSymm)
      (nondegenerate_untwistedRealForm_of_nondegenerate hB) hIsoℝ,
    baseChange_real_orthogonal_eq B hB I]
  simpa only [one_smul] using
    signedBilinSignature_smul_untwistedRealForm_restrict B (B.orthogonal I) 1

private theorem isCompl_baseChange_real {U : Type*} [AddCommGroup U] [Module ℚ U]
    [FiniteDimensional ℚ U] {A B : Submodule ℚ U} (hAB : IsCompl A B) :
    IsCompl (A.baseChange ℝ) (B.baseChange ℝ) := by
  have hsup : A.baseChange ℝ ⊔ B.baseChange ℝ = ⊤ := by
    rw [← Submodule.baseChange_sup, hAB.sup_eq_top, Submodule.baseChange_top]
  have htopR : Module.finrank ℝ (ℝ ⊗[ℚ] U) = Module.finrank ℚ U := Module.finrank_baseChange
  have hdimQ := Submodule.finrank_add_eq_of_isCompl hAB
  have hdimR := Submodule.finrank_sup_add_finrank_inf_eq (A.baseChange ℝ) (B.baseChange ℝ)
  rw [hsup, finrank_top, htopR, ← hdimQ, finrank_baseChange_real, finrank_baseChange_real] at hdimR
  have hinf0 : Module.finrank ℝ ↥(A.baseChange ℝ ⊓ B.baseChange ℝ) = 0 := by omega
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf0), codisjoint_iff.mpr hsup⟩

private theorem untwistedRealForm_eq_zero_of_baseChange {U : Type*} [AddCommGroup U] [Module ℚ U]
    {B : LinearMap.BilinForm ℚ U} {M₁ M₂ : Submodule ℚ U}
    (h0 : ∀ u ∈ M₁, ∀ v ∈ M₂, B u v = 0) :
    ∀ x ∈ M₁.baseChange ℝ, ∀ y ∈ M₂.baseChange ℝ, untwistedRealForm B x y = 0 := by
  let P : Submodule ℝ (RatRealification U) :=
    { carrier := {x | ∀ y ∈ M₂.baseChange ℝ, untwistedRealForm B x y = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun ha hb y hy ↦ by simp [ha y hy, hb y hy]
      smul_mem' := fun c _ hx y hy ↦ by simp [hx y hy] }
  have hle : M₁.baseChange ℝ ≤ P := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    change ∀ y ∈ M₂.baseChange ℝ, untwistedRealForm B (1 ⊗ₜ[ℚ] u) y = 0
    have hker : M₂.baseChange ℝ ≤ LinearMap.ker (untwistedRealForm B (1 ⊗ₜ[ℚ] u)) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      change untwistedRealForm B (1 ⊗ₜ[ℚ] u) (1 ⊗ₜ[ℚ] v) = 0; simp [h0 u hu v hv]
    exact fun y hy ↦ hker hy
  exact fun x hx y hy ↦ hle hx y hy

private theorem signedBilinSignature_untwistedRealForm_liftQ₂_univ {U : Type*} [AddCommGroup U]
    [Module ℚ U] [FiniteDimensional ℚ U] (B : LinearMap.BilinForm ℚ U) (hSymm : B.IsSymm)
    {K : Submodule ℚ U} (hOrth : ∀ k ∈ K, ∀ u, B k u = 0) :
    signedBilinSignature (untwistedRealForm (LinearMap.liftQ₂ K K B
      (fun x hx ↦ LinearMap.ext fun y ↦ hOrth x hx y)
      (fun y hy ↦ LinearMap.ext fun x ↦ hSymm.eq x y ▸ hOrth y hy x))) =
      signedBilinSignature (untwistedRealForm B) := by
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  let eQ : C ≃ₗ[ℚ] (U ⧸ K) := (K.quotientEquivOfIsCompl C hKC).symm
  have heQ : signedBilinSignature (untwistedRealForm (LinearMap.liftQ₂ K K B
        (fun x hx ↦ LinearMap.ext fun y ↦ hOrth x hx y)
        (fun y hy ↦ LinearMap.ext fun x ↦ hSymm.eq x y ▸ hOrth y hy x))) =
      signedBilinSignature (untwistedRealForm (B.restrict C)) := by
    simpa only [one_smul] using
      (signedBilinSignature_smul_untwistedRealForm_congr 1 eQ fun _ _ ↦ rfl).symm
  have hSplit := signedBilinSignature_of_isCompl_orthogonal (untwistedRealForm B)
    (isSymm_untwistedRealForm hSymm) (isCompl_baseChange_real hKC)
    (untwistedRealForm_eq_zero_of_baseChange fun u hu v _ ↦ hOrth u hu v)
  have hK0 : signedBilinSignature ((untwistedRealForm B).restrict (K.baseChange ℝ)) = 0 :=
    signedBilinSignature_eq_zero_of_diag_eq_zero fun x ↦
      untwistedRealForm_eq_zero_of_baseChange (fun u hu v _ ↦ hOrth u hu v) x.1 x.2 x.1 x.2
  have hC_eq : signedBilinSignature ((untwistedRealForm B).restrict (C.baseChange ℝ)) =
      signedBilinSignature (untwistedRealForm (B.restrict C)) := by
    simpa only [one_smul] using signedBilinSignature_smul_untwistedRealForm_restrict B C 1
  rw [heQ, hSplit, hK0, zero_add, hC_eq]

private theorem signedBilinSignature_untwistedRealForm_liftQ₂ {U : Type*} [AddCommGroup U]
    [Module ℚ U] [FiniteDimensional ℚ U] (B : LinearMap.BilinForm ℚ U) (hSymm : B.IsSymm)
    {K W : Submodule ℚ U} (hOrth : ∀ k ∈ K, ∀ w ∈ W, B k w = 0) :
    let K' : Submodule ℚ W := K.submoduleOf W
    signedBilinSignature (untwistedRealForm (LinearMap.liftQ₂ K' K' (B.restrict W)
      (fun x hx ↦ LinearMap.ext fun y ↦ hOrth x.1 hx y.1 y.2)
      (fun y hy ↦ LinearMap.ext fun x ↦ hSymm.eq x.1 y.1 ▸ hOrth y.1 hy x.1 x.2))) =
      signedBilinSignature (untwistedRealForm (B.restrict W)) :=
  signedBilinSignature_untwistedRealForm_liftQ₂_univ (B.restrict W) ⟨fun x y ↦ hSymm.eq x.1 y.1⟩
    fun k hk u ↦ hOrth k.1 hk u.1 u.2

private theorem isInternal_of_iSupIndep_of_iSup_eq_top {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {S : ι → Submodule ℝ V} (hIndep : iSupIndep S) (hTop : (⨆ i, S i) = ⊤) :
    (by classical exact DirectSum.IsInternal S) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]; exact ⟨hIndep, hTop⟩

private theorem signedBilinSignature_smul_untwistedRealForm_of_isInternal {U ι : Type*}
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] [DecidableEq ι]
    (B : LinearMap.BilinForm ℚ U) (hSymm : B.IsSymm) {S : ι → Submodule ℚ U}
    (hInt : DirectSum.IsInternal S)
    (horth : ∀ {i j}, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, B u v = 0)
    (s : Finset ι) (hs : ∀ i, i ∉ s → S i = ⊥) (c : ℝ) :
    signedBilinSignature (c • untwistedRealForm B) =
      ∑ i ∈ s, signedBilinSignature (c • untwistedRealForm (B.restrict (S i))) := by
  have hQ_span : (⨆ i ∈ s, S i) = ⊤ := by
    rw [← hInt.submodule_iSup_eq_top]
    refine le_antisymm (iSup₂_le fun i _ ↦ le_iSup S i) (iSup_le fun i ↦ ?_)
    by_cases hi : i ∈ s
    · exact le_iSup₂_of_le i hi le_rfl
    · rw [hs i hi]; exact bot_le
  let Sℝ : ι → Submodule ℝ (RatRealification U) := fun i ↦ (S i).baseChange ℝ
  have hSpan : (⨆ i ∈ s, Sℝ i) = ⊤ := by
    calc (⨆ i ∈ s, Sℝ i)
        = (⨆ i, (⨆ (_ : i ∈ s), S i).baseChange ℝ) :=
            iSup_congr fun i ↦ by by_cases hi : i ∈ s <;> simp [Sℝ, hi]
      _ = (⨆ i ∈ s, S i).baseChange ℝ := (Submodule.baseChange_iSup ℝ _).symm
      _ = ⊤ := by rw [hQ_span, Submodule.baseChange_top]
  have hDimSum : Module.finrank ℝ (RatRealification U) =
      ∑ i ∈ s, Module.finrank ℝ (Sℝ i) := by
    have hfinU : Module.finrank ℝ (RatRealification U) = Module.finrank ℚ U :=
      Module.finrank_baseChange
    have hInd : ∀ t : Finset ι,
        Module.finrank ℚ ↥(⨆ i ∈ t, S i) = ∑ i ∈ t, Module.finrank ℚ (S i) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        have hSup : (⨆ i ∈ insert a t, S i) = S a ⊔ (⨆ i ∈ t, S i) := by
          simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
        have hDisj : Disjoint (S a) (⨆ i ∈ t, S i) :=
          (iSupIndep_def.mp hInt.submodule_iSupIndep a).mono_right (iSup₂_le fun i hi ↦
            le_iSup₂_of_le i (fun hia : i = a ↦ hat (hia ▸ hi)) le_rfl)
        have hd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ t, S i)
        rw [hDisj.eq_bot, finrank_bot, add_zero] at hd
        rw [hSup, hd, ih, Finset.sum_insert hat]
    have htopQ := hInd s
    rw [hQ_span, finrank_top] at htopQ
    rw [hfinU, htopQ]
    exact Finset.sum_congr rfl fun i _ ↦ (finrank_baseChange_real (S i)).symm
  have hTopℝ : (⨆ i, Sℝ i) = ⊤ :=
    top_unique (hSpan ▸ iSup₂_le fun i _ ↦ le_iSup Sℝ i)
  have hIndepℝ : iSupIndep Sℝ := by
    refine iSupIndep_def.mpr fun i ↦ ?_
    by_cases hi : i ∈ s
    · let rest := ⨆ j ∈ s.erase i, Sℝ j
      have hRestEq : (⨆ j, ⨆ (_ : j ≠ i), Sℝ j) = rest := by
        refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
          (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.mem_erase.mp hj).1 le_rfl)
        by_cases hjs : j ∈ s
        · exact le_iSup₂_of_le j (Finset.mem_erase.mpr ⟨hj, hjs⟩) le_rfl
        · change (S j).baseChange ℝ ≤ rest
          rw [hs j hjs, Submodule.baseChange_bot]; exact bot_le
      rw [hRestEq]
      have hSupRest : Sℝ i ⊔ rest = ⊤ := by
        rw [← hSpan]
        refine le_antisymm (sup_le (le_iSup₂_of_le i hi le_rfl)
            (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.mem_erase.mp hj).2 le_rfl))
          (iSup₂_le fun j hj ↦ ?_)
        by_cases hji : j = i
        · subst hji; exact le_sup_left
        · exact le_trans (le_iSup₂_of_le j (Finset.mem_erase.mpr ⟨hji, hj⟩) le_rfl) le_sup_right
      have hLeRest : ∀ t : Finset ι, Module.finrank ℝ ↥(⨆ j ∈ t, Sℝ j) ≤
          ∑ j ∈ t, Module.finrank ℝ (Sℝ j) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          have hSup : (⨆ j ∈ insert a t, Sℝ j) = Sℝ a ⊔ (⨆ j ∈ t, Sℝ j) := by
            simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
          have hd := Submodule.finrank_sup_add_finrank_inf_eq (Sℝ a) (⨆ j ∈ t, Sℝ j)
          rw [hSup, Finset.sum_insert hat]
          exact (Nat.le_add_right _ _).trans (hd ▸ Nat.add_le_add_left ih _)
      have hd := Submodule.finrank_sup_add_finrank_inf_eq (Sℝ i) rest
      rw [hSupRest, finrank_top, hDimSum, ← Finset.add_sum_erase s _ hi] at hd
      have hle_er : Module.finrank ℝ rest ≤ ∑ j ∈ s.erase i, Module.finrank ℝ (Sℝ j) :=
        hLeRest (s.erase i)
      have hinf0 : Module.finrank ℝ ↥(Sℝ i ⊓ rest) = 0 := by omega
      exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf0)
    · change Disjoint ((S i).baseChange ℝ) _
      rw [hs i hi, Submodule.baseChange_bot]; exact disjoint_bot_left
  have hSymmC : (c • untwistedRealForm B).IsSymm :=
    ⟨fun x y ↦ by simp [(isSymm_untwistedRealForm hSymm).eq x y]⟩
  rw [signedBilinSignature_of_isInternal (S := Sℝ)
      (c • untwistedRealForm B) hSymmC (isInternal_of_iSupIndep_of_iSup_eq_top hIndepℝ hTopℝ)
      (fun {i j} hij x hx y hy ↦ by
        simp [untwistedRealForm_eq_zero_of_baseChange (horth hij) x hx y hy])
      s (fun i hi ↦ by change (S i).baseChange ℝ = ⊥; rw [hs i hi, Submodule.baseChange_bot])]
  exact Finset.sum_congr rfl fun i _ ↦
    signedBilinSignature_smul_untwistedRealForm_restrict B (S i) c

end RationalSignatureReduction

/-! ### 3. Graded Signed Hodge Sums, Primitive Kähler Signature, and Graded Weil Signatures -/

section GradedAndPrimitiveSignature

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type t}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

private noncomputable def weightSignedHodgeSum (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) : ℤ :=
  ∑ pq ∈ mhs.hodgeSupport with pq.1 + pq.2 = k,
    (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ)

private theorem notMem_hodgeSupport_of_subsingleton_graded (mhs : MixedHodgeStructure hℚ hℂ)
    {pq : ℤ × ℤ} (hsub : Subsingleton (weightGradedRat mhs.WQ (pq.1 + pq.2))) :
    pq ∉ mhs.hodgeSupport := by
  have : Subsingleton (ℂ ⊗[ℚ] weightGradedRat mhs.WQ (pq.1 + pq.2)) :=
    @subsingleton_tensor_right ℂ _ _ _ _ _ hsub
  rw [MixedHodgeStructure.mem_hodgeSupport_iff, MixedHodgeStructure.hodgeNumber_def,
    HodgeStructureOn.hodgeNumber_def, not_ne_iff]
  exact Module.finrank_zero_of_subsingleton

private theorem notMem_hodgeSupport_of_WQ_top (mhs : MixedHodgeStructure hℚ hℂ)
    {k₁ : ℤ} (hk₁ : mhs.WQ k₁ = ⊤) {pq : ℤ × ℤ} (hgt : k₁ < pq.1 + pq.2) :
    pq ∉ mhs.hodgeSupport := by
  refine notMem_hodgeSupport_of_subsingleton_graded mhs
    (Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr ?_))
  rw [eq_top_mono (mhs.WQ_monotone (by omega : k₁ ≤ pq.1 + pq.2 - 1)) hk₁]
  exact le_top

private theorem notMem_hodgeSupport_of_WQ_bot (mhs : MixedHodgeStructure hℚ hℂ)
    {k₀ : ℤ} (hk₀ : mhs.WQ k₀ = ⊥) {pq : ℤ × ℤ} (hle : pq.1 + pq.2 ≤ k₀) :
    pq ∉ mhs.hodgeSupport := by
  refine notMem_hodgeSupport_of_subsingleton_graded mhs
    (Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr ?_))
  rw [eq_bot_mono (mhs.WQ_monotone hle) hk₀]
  exact bot_le

private theorem weightSignedHodgeSum_eq_zero_of_WQ_top (mhs : MixedHodgeStructure hℚ hℂ)
    {k₁ : ℤ} (hk₁ : mhs.WQ k₁ = ⊤) {k : ℤ} (hk : k₁ < k) :
    weightSignedHodgeSum mhs k = 0 := by
  rw [weightSignedHodgeSum]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.mem_filter] at hpq
  exact absurd hpq.1 (notMem_hodgeSupport_of_WQ_top mhs hk₁ (hpq.2 ▸ hk))

private theorem weightSignedHodgeSum_eq_zero_of_odd (mhs : MixedHodgeStructure hℚ hℂ) {k : ℤ}
    (hk : Odd k) :
    weightSignedHodgeSum mhs k = 0 := by
  classical
  let s := {pq ∈ mhs.hodgeSupport | pq.1 + pq.2 = k}
  have hneg : ∑ pq ∈ s, (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) =
      -(∑ pq ∈ s, (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun pq _ ↦ pq.swap) (fun pq hpq ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_inj.mp h) (fun pq hpq ↦ ⟨pq.swap, ?_, pq.swap_swap⟩)
      fun pq hpq ↦ ?_
    · rw [Finset.mem_filter] at hpq ⊢
      exact ⟨mhs.swap_mem_hodgeSupport_iff.mpr hpq.1, by dsimp; omega⟩
    · rw [Finset.mem_filter] at hpq ⊢
      exact ⟨mhs.swap_mem_hodgeSupport_iff.mpr hpq.1, by dsimp; omega⟩
    · rw [Finset.mem_filter] at hpq
      have hsymm := mhs.hodgeNumber_symm pq.1 pq.2
      have hsign : (pq.1.negOnePow : ℤ) = -(pq.2.negOnePow : ℤ) := by
        have hsum : ((pq.1 + pq.2).negOnePow : ℤ) = -1 := by
          rw [hpq.2, Int.negOnePow_odd _ hk, Units.val_neg, Units.val_one]
        rw [Int.negOnePow_add, Units.val_mul] at hsum
        rcases Int.units_eq_one_or pq.1.negOnePow with h1 | h1 <;>
          rcases Int.units_eq_one_or pq.2.negOnePow with h2 | h2 <;>
          simp [h1, h2] at hsum ⊢
      dsimp only [Prod.swap]
      rw [hsign, ← hsymm]
      ring
  change ∑ pq ∈ s, (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) = 0
  omega

private theorem weightSignedHodgeSum_eq_graded [FiniteDimensional ℚ Vℚ]
    (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    (∑ p ∈ (mhs.gradedHodgeStructure k).hodgeSupport,
      ((k - p).negOnePow : ℤ) * ((mhs.gradedHodgeStructure k).hodgeNumber p : ℤ)) =
      weightSignedHodgeSum mhs k := by
  classical
  have : FiniteDimensional ℂ (ℂ ⊗[ℚ] weightGradedRat mhs.WQ k) := inferInstance
  refine Finset.sum_bij (fun p _ ↦ (p, k - p)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ (Prod.mk.inj h).1) (fun pq hpq ↦ ?_) fun p _ ↦ ?_
  · rw [Finset.mem_filter, MixedHodgeStructure.mem_hodgeSupport_iff]
    rw [HodgeStructureOn.mem_hodgeSupport_iff, ne_eq,
      ← (mhs.gradedHodgeStructure k).hodgeNumber_eq_zero_iff] at hp
    refine ⟨?_, by omega⟩
    rw [MixedHodgeStructure.hodgeNumber_def, show p + (k - p) = k by omega]
    exact hp
  · rw [Finset.mem_filter, MixedHodgeStructure.mem_hodgeSupport_iff] at hpq
    refine ⟨pq.1, ?_, Prod.ext rfl (by dsimp; omega)⟩
    rw [HodgeStructureOn.mem_hodgeSupport_iff, ne_eq,
      ← (mhs.gradedHodgeStructure k).hodgeNumber_eq_zero_iff]
    rw [MixedHodgeStructure.hodgeNumber_def, hpq.2] at hpq
    exact hpq.1
  · dsimp only
    rw [MixedHodgeStructure.hodgeNumber_def, show p + (k - p) = k by omega]

namespace IsPolarizedLimitingMHS

variable {w : ℤ} {mhs : MixedHodgeStructure hℚ hℂ} {Q : LinearMap.BilinForm ℚ Vℚ}
variable {N : Module.End ℚ Vℚ}

private theorem weight_orth (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {k l : ℤ}
    (hkl : k + l < 2 * w) {x y : Vℚ} (hx : x ∈ mhs.WQ k) (hy : y ∈ mhs.WQ l) : Q x y = 0 :=
  LinearMap.BilinForm.isWeightOrthogonal_iff.mp hL.isWeightOrthogonal k l hkl x hx y hy

/-- **Primitive graded Kähler signature sum**: the sum over all `r : ℕ` with `Even (w + r)` of the
Kähler-normalized real signature `signedBilinSignature ((-1)^((w + r)/2) • (Q_r|_{P_{w + r}})_ℝ)` on
the primitive rational Hodge substructure `P_{w + r}(N, W)`. -/
noncomputable def primitiveKaehlerSignature
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) : ℤ :=
  ∑ᶠ r : {r : ℕ // Even (w + (r : ℤ))},
    signedBilinSignature ((((w + (r.1 : ℤ)) / 2).negOnePow : ℝ) •
      untwistedRealForm ((hL.gradedWeilForm r.1).restrict (hL.primitiveSubstructure r.1).WQ))

theorem primitiveKaehlerSignature_def (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) :
    hL.primitiveKaehlerSignature =
      ∑ᶠ r : {r : ℕ // Even (w + (r : ℤ))},
        signedBilinSignature ((((w + (r.1 : ℤ)) / 2).negOnePow : ℝ) •
          untwistedRealForm ((hL.gradedWeilForm r.1).restrict (hL.primitiveSubstructure r.1).WQ)) :=
  by unfold primitiveKaehlerSignature; rfl

private noncomputable def primSigTerm (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (r : ℕ) : ℤ :=
  signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
    untwistedRealForm ((hL.gradedWeilForm r).restrict (hL.primitiveSubstructure r).WQ))

private theorem primSigTerm_eq_zero_of_odd (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {r : ℕ}
    (hr : Odd (w + (r : ℤ))) :
    hL.primSigTerm r = 0 := by
  rw [primSigTerm, signedBilinSignature_smul_negOnePow, hL.gradedWeilForm_def,
    (hL.primitive_ratPolarization r).signedBilinSignature_untwistedRealForm_of_odd hr, mul_zero]

private theorem primSigTerm_eq_zero_of_WQ_top (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    {k₁ : ℤ} (hk₁ : mhs.WQ k₁ = ⊤) {r : ℕ} (hr : k₁ < w + (r : ℤ)) :
    hL.primSigTerm r = 0 := by
  have hsubG : Subsingleton (weightGradedRat mhs.WQ (w + r)) := by
    refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.submoduleOf_eq_top.mpr ?_)
    rw [eq_top_mono (mhs.WQ_monotone (by omega : k₁ ≤ w + (r : ℤ) - 1)) hk₁]
    exact le_top
  have : Subsingleton (RatRealification (hL.primitiveSubstructure r).WQ) :=
    subsingleton_tensor_right
  exact signedBilinSignature_of_subsingleton _

private theorem support_primSigTerm_subset (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N)
    {k₁ : ℤ} (hk₁ : mhs.WQ k₁ = ⊤) :
    Function.support hL.primSigTerm ⊆ ↑(Finset.range ((k₁ - w).toNat + 2)) := by
  intro r hr
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hge
  exact hr (hL.primSigTerm_eq_zero_of_WQ_top hk₁ (by omega))

/-- Because odd-weight primitive polarizations are alternating, `hL.primitiveKaehlerSignature`
coincides with the unfiltered finite sum over all `r : ℕ`. -/
theorem primitiveKaehlerSignature_eq_finsum_nat (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) :
    hL.primitiveKaehlerSignature =
      ∑ᶠ r : ℕ, signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
        untwistedRealForm ((hL.gradedWeilForm r).restrict (hL.primitiveSubstructure r).WQ)) := by
  classical
  obtain ⟨k₁, hk₁⟩ := mhs.WQ_top
  let R := (k₁ - w).toNat + 2
  have hsuppN := hL.support_primSigTerm_subset hk₁
  let sSub : Finset {r : ℕ // Even (w + (r : ℤ))} :=
    (Finset.range R).subtype (fun r : ℕ ↦ Even (w + (r : ℤ)))
  have hsuppS : Function.support (fun r : {r : ℕ // Even (w + (r : ℤ))} ↦ hL.primSigTerm r.1) ⊆
      ↑sSub := fun _ hr ↦
    Finset.mem_coe.mpr (Finset.mem_subtype.mpr (Finset.mem_coe.mp (hsuppN hr)))
  change (∑ᶠ r : {r : ℕ // Even (w + (r : ℤ))}, hL.primSigTerm r.1) = ∑ᶠ r : ℕ, hL.primSigTerm r
  rw [finsum_eq_sum_of_support_subset _ hsuppS, finsum_eq_sum_of_support_subset _ hsuppN,
    Finset.sum_subtype_eq_sum_filter]
  refine Finset.sum_filter_of_ne fun r _ hne ↦ ?_
  by_contra hnotEven
  exact hne (hL.primSigTerm_eq_zero_of_odd (Int.not_even_iff_odd.mp hnotEven))

private theorem negOnePow_natCast_int (j : ℕ) : ((j : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, Units.val_neg,
      Units.val_one, ih, pow_succ]

private theorem negOnePow_div_two_add_two_mul_int (a : ℤ) (j : ℕ) :
    (((a + 2 * (j : ℤ)) / 2).negOnePow : ℤ) = ((a / 2).negOnePow : ℤ) * (-1 : ℤ) ^ j := by
  rw [show (a + 2 * (j : ℤ)) / 2 = a / 2 + (j : ℤ) by omega, Int.negOnePow_add, Units.val_mul,
    negOnePow_natCast_int]

private theorem signedBilinSignature_pow_neg_one_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (j : ℕ) (B : LinearMap.BilinForm ℝ V) :
    signedBilinSignature ((-1 : ℝ) ^ j • B) = (-1 : ℤ) ^ j * signedBilinSignature B := by
  rcases Nat.even_or_odd j with hj | hj <;> simp [hj.neg_one_pow]

private theorem signedBilinSignature_lefschetzBlock_of_even
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {r : ℕ} (_hr : Even (w + (r : ℤ))) (j : ℕ) :
    signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
        untwistedRealForm ((hL.gradedWeilForm r).restrict (hL.lefschetzSubstructure r j).WQ)) =
      hL.primSigTerm (r + 2 * j) ∧
    signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
        untwistedRealForm
          ((hL.lefschetzAlternatingForm r).restrict (hL.lefschetzSubstructure r j).WQ)) =
      (-1 : ℤ) ^ j * hL.primSigTerm (r + 2 * j) := by
  let Psub := (mhs.primitiveRationalSubstructure N hL.map_WQ_le hL.map_F_le w (r + 2 * j)).WQ
  let Lsub := (mhs.lefschetzRationalSubstructure N hL.map_WQ_le hL.map_F_le w r j).WQ
  let Φ : Psub ≃ₗ[ℚ] Lsub := hL.primitiveLefschetzEquiv r j
  have hpitch := hL.lefschetzForm_comp_primitiveLefschetzEquiv r j
  have hcongrAlt : signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
      untwistedRealForm (((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict Lsub)) =
      signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
        untwistedRealForm ((hL.gradedWeilForm (r + 2 * j)).restrict Psub)) :=
    (signedBilinSignature_smul_untwistedRealForm_congr
      (B₁ := (hL.gradedWeilForm (r + 2 * j)).restrict Psub)
      (B₂ := ((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict Lsub)
      (((w + (r : ℤ)) / 2).negOnePow : ℝ) Φ fun u v ↦ by
        have h := LinearMap.BilinForm.congr_fun hpitch u v
        simpa only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe] using h.symm).symm
  have hscaleAlt : (((w + (r : ℤ)) / 2).negOnePow : ℝ) •
      untwistedRealForm (((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict Lsub) =
      (-1 : ℝ) ^ j • ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
        untwistedRealForm ((hL.gradedWeilForm r).restrict Lsub)) := by
    rw [show ((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict Lsub =
        ((-1 : ℚ) ^ j) • ((hL.gradedWeilForm r).restrict Lsub) from rfl,
      untwistedRealForm_smul, smul_comm, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  have hsign : (((w + ↑(r + 2 * j)) / 2).negOnePow : ℤ) =
      (((w + (r : ℤ)) / 2).negOnePow : ℤ) * (-1 : ℤ) ^ j := by
    rw [show w + ↑(r + 2 * j) = (w + (r : ℤ)) + 2 * (j : ℤ) by push_cast; ring]
    exact negOnePow_div_two_add_two_mul_int (w + (r : ℤ)) j
  have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hprim : signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
      untwistedRealForm ((hL.gradedWeilForm (r + 2 * j)).restrict Psub)) =
      (-1 : ℤ) ^ j * hL.primSigTerm (r + 2 * j) := by
    let S := signedBilinSignature
      (untwistedRealForm ((hL.gradedWeilForm (r + 2 * j)).restrict Psub))
    change signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
        untwistedRealForm ((hL.gradedWeilForm (r + 2 * j)).restrict Psub)) =
      (-1 : ℤ) ^ j * signedBilinSignature ((((w + ↑(r + 2 * j)) / 2).negOnePow : ℝ) •
        untwistedRealForm ((hL.gradedWeilForm (r + 2 * j)).restrict Psub))
    rw [signedBilinSignature_smul_negOnePow, signedBilinSignature_smul_negOnePow, hsign]
    calc (((w + (r : ℤ)) / 2).negOnePow : ℤ) * S
        = (((w + (r : ℤ)) / 2).negOnePow : ℤ) * 1 * S := by rw [mul_one]
      _ = (((w + (r : ℤ)) / 2).negOnePow : ℤ) * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) * S := by rw [hsq]
      _ = (-1 : ℤ) ^ j * ((((w + (r : ℤ)) / 2).negOnePow : ℤ) * (-1 : ℤ) ^ j * S) := by ring
  have h2 : signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
      untwistedRealForm
        ((hL.lefschetzAlternatingForm r).restrict (hL.lefschetzSubstructure r j).WQ)) =
      (-1 : ℤ) ^ j * hL.primSigTerm (r + 2 * j) := by
    rw [hL.lefschetzAlternatingForm_restrict r j]; exact hcongrAlt.trans hprim
  refine ⟨?_, h2⟩
  have h1 := h2
  rw [hL.lefschetzAlternatingForm_restrict r j] at h1
  change signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
      untwistedRealForm (((-1 : ℚ) ^ j • hL.gradedWeilForm r).restrict Lsub)) = _ at h1
  rw [hscaleAlt, signedBilinSignature_pow_neg_one_smul] at h1
  have hm := congrArg ((-1 : ℤ) ^ j * ·) h1
  rwa [← mul_assoc, ← mul_assoc, hsq, one_mul, one_mul] at hm

private theorem gradedWeil_and_alternating_sum [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {r : ℕ} (hr : Even (w + (r : ℤ)))
    {J : ℕ} (hJ : ∀ j ≥ J, (hL.lefschetzSubstructure r j).WQ = ⊥) :
    signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
        untwistedRealForm (hL.gradedWeilForm r)) =
      ∑ j ∈ Finset.range J, hL.primSigTerm (r + 2 * j) ∧
    weightSignedHodgeSum mhs (w + r) =
      ∑ j ∈ Finset.range J, (-1 : ℤ) ^ j * hL.primSigTerm (r + 2 * j) := by
  have hSymmQ : (hL.gradedWeilForm r).IsSymm := ⟨fun u v ↦ by
    rw [hL.gradedWeilForm_def]
    have hs := Q.gradedWeilForm_symm_weight N mhs.WQ hL.map_WQ_le hL.isWeightOrthogonal
      hL.symm_weight hL.infinitesimal_isometry r v u
    rw [Int.negOnePow_even _ hr, Units.val_one, Int.cast_one, one_mul] at hs
    exact hs⟩
  have hSymmAlt : (hL.lefschetzAlternatingForm r).IsSymm := ⟨fun u v ↦ by
    have hs := (hL.isGradedRatPolarization_lefschetzAlternatingForm r).symm_weight v u
    rw [Int.negOnePow_even _ hr, Units.val_one, Int.cast_one, one_mul] at hs
    exact hs⟩
  have hOut : ∀ j, j ∉ Finset.range J → (hL.lefschetzSubstructure r j).WQ = ⊥ := fun j hj ↦
    hJ j (Nat.le_of_not_lt (Finset.mem_range.not.mp hj))
  have h1 := signedBilinSignature_smul_untwistedRealForm_of_isInternal (hL.gradedWeilForm r) hSymmQ
    (hL.isInternal_lefschetzRationalSubstructure_WQ r)
    (fun {i j} hij u hu v hv ↦ by
      rw [hL.gradedWeilForm_def]
      exact Q.gradedWeilForm_eq_zero_of_mem_lefschetzSummandPos N mhs.WQ hL.map_WQ_le
        hL.isWeightOrthogonal hL.infinitesimal_isometry hij
        (by simpa using hu) (by simpa using hv))
    (Finset.range J) hOut (((w + (r : ℤ)) / 2).negOnePow : ℝ)
  have h2 := signedBilinSignature_smul_untwistedRealForm_of_isInternal
    (hL.lefschetzAlternatingForm r) hSymmAlt (hL.isInternal_lefschetzRationalSubstructure_WQ r)
    (fun {i j} hij u hu v hv ↦ hL.lefschetzAlternatingForm_apply_of_mem_ne hij hu hv)
    (Finset.range J) hOut (((w + (r : ℤ)) / 2).negOnePow : ℝ)
  have hPure := (hL.isGradedRatPolarization_lefschetzAlternatingForm r)
    |>.signedBilinSignature_kaehlerRealForm_of_even hr
  rw [weightSignedHodgeSum_eq_graded mhs (w + r)] at hPure
  refine ⟨h1.trans (Finset.sum_congr rfl fun j _ ↦
      (hL.signedBilinSignature_lefschetzBlock_of_even hr j).1),
    hPure.symm.trans (h2.trans (Finset.sum_congr rfl fun j _ ↦
      (hL.signedBilinSignature_lefschetzBlock_of_even hr j).2))⟩

private theorem primSigTerm_eq_add_weightSignedHodgeSum [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {r : ℕ} (hr : Even (w + (r : ℤ))) :
    hL.primSigTerm r =
      weightSignedHodgeSum mhs (w + r) + weightSignedHodgeSum mhs (w + ↑(r + 2)) := by
  obtain ⟨J₁, hJ₁⟩ := hL.isMonodromyWeightFiltration.exists_lefschetzSummandPos_eq_bot r
  obtain ⟨J₂, hJ₂⟩ := hL.isMonodromyWeightFiltration.exists_lefschetzSummandPos_eq_bot (r + 2)
  let J := max J₁ J₂
  have h1 := (hL.gradedWeil_and_alternating_sum hr (J := J + 1) fun j hj ↦ by
    rw [MixedHodgeStructure.lefschetzRationalSubstructure_WQ]
    exact hJ₁ j (by omega)).2
  have hr2 : Even (w + ↑(r + 2)) := by
    obtain ⟨m, hm⟩ := hr
    exact ⟨m + 1, by push_cast; omega⟩
  have h2 := (hL.gradedWeil_and_alternating_sum hr2 (J := J) fun j hj ↦ by
    rw [MixedHodgeStructure.lefschetzRationalSubstructure_WQ]
    exact hJ₂ j (by omega)).2
  rw [Finset.sum_range_succ'] at h1
  have htail : (∑ k ∈ Finset.range J, (-1 : ℤ) ^ (k + 1) * hL.primSigTerm (r + 2 * (k + 1))) +
      (∑ j ∈ Finset.range J, (-1 : ℤ) ^ j * hL.primSigTerm (r + 2 + 2 * j)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show r + 2 * (j + 1) = r + 2 + 2 * j by omega, pow_succ, mul_neg_one, neg_mul,
      neg_add_cancel]
  rw [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero] at h1
  linarith

/-- **Graded Weil Kähler Signature Formula**: for any `r : ℕ` such that `w + r` is even, the
Kähler-normalized real signature of `hL.gradedWeilForm r` on `Gr^W_{w + r} V` equals the weighted
telescoped mixed Hodge sum `S(w + r) + 2 ∑_{k ≥ w + r + 1} S(k)`. -/
theorem signedBilinSignature_gradedWeilForm_of_even [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {r : ℕ} (hr : Even (w + (r : ℤ))) :
    signedBilinSignature ((((w + (r : ℤ)) / 2).negOnePow : ℝ) •
        untwistedRealForm (hL.gradedWeilForm r)) =
      (∑ pq ∈ mhs.hodgeSupport with pq.1 + pq.2 = w + r,
          (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ)) +
        2 * ∑ pq ∈ mhs.hodgeSupport with w + r + 1 ≤ pq.1 + pq.2,
          (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
  classical
  obtain ⟨k₁, hk₁⟩ := mhs.WQ_top
  obtain ⟨J₀, hJ₀⟩ := hL.isMonodromyWeightFiltration.exists_lefschetzSummandPos_eq_bot r
  let J : ℕ := max J₀ ((k₁ - w).toNat + 2) + 1
  have h1 := (hL.gradedWeil_and_alternating_sum hr (J := J) fun j hj ↦ by
    rw [MixedHodgeStructure.lefschetzRationalSubstructure_WQ]
    exact hJ₀ j (by omega)).1
  have htele : (∑ j ∈ Finset.range J, hL.primSigTerm (r + 2 * j)) =
      weightSignedHodgeSum mhs (w + r) +
        2 * ∑ m ∈ Finset.Ico 1 (2 * J), weightSignedHodgeSum mhs (w + (r : ℤ) + m) := by
    have hstep : ∀ n : ℕ,
        (∑ j ∈ Finset.range (n + 1), hL.primSigTerm (r + 2 * j)) =
          weightSignedHodgeSum mhs (w + r) +
            (2 * ∑ j ∈ Finset.Ico 1 (n + 1), weightSignedHodgeSum mhs (w + ↑(r + 2 * j))) +
            weightSignedHodgeSum mhs (w + ↑(r + 2 * (n + 1))) := by
      intro n
      induction n with
      | zero =>
        rw [Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.add_zero,
          Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, Nat.mul_one,
          hL.primSigTerm_eq_add_weightSignedHodgeSum hr]
      | succ n ih =>
        have hr_even : Even (w + ↑(r + 2 * (n + 1))) := by
          obtain ⟨a, ha⟩ := hr
          exact ⟨a + (n + 1), by push_cast; omega⟩
        rw [Finset.sum_range_succ, ih, hL.primSigTerm_eq_add_weightSignedHodgeSum hr_even,
          Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1),
          show r + 2 * (n + 1) + 2 = r + 2 * (n + 2) by omega]
        ring
    let n : ℕ := max J₀ ((k₁ - w).toNat + 2)
    have hn : J = n + 1 := rfl
    have hlast0 : weightSignedHodgeSum mhs (w + ↑(r + 2 * (n + 1))) = 0 :=
      weightSignedHodgeSum_eq_zero_of_WQ_top mhs hk₁ (by dsimp [n]; push_cast; omega)
    rw [hn, hstep n, hlast0, add_zero]
    congr 2
    have hbij : (∑ j ∈ Finset.Ico 1 (n + 1), weightSignedHodgeSum mhs (w + ↑(r + 2 * j))) =
        ∑ m ∈ (Finset.Ico 1 (2 * (n + 1))).filter Even,
          weightSignedHodgeSum mhs (w + (r : ℤ) + m) := by
      refine Finset.sum_bij (fun j _ ↦ 2 * j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ?_) fun j _ ↦ by push_cast; ring_nf
      · rw [Finset.mem_Ico] at hj
        rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, ⟨j, by omega⟩⟩
      · rw [Finset.mem_filter, Finset.mem_Ico] at hm
        obtain ⟨j, rfl⟩ := hm.2
        exact ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hbij]
    refine Finset.sum_filter_of_ne fun m _ hne ↦ ?_
    by_contra hnotEven
    obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hnotEven
    obtain ⟨a, ha⟩ := hr
    exact hne (weightSignedHodgeSum_eq_zero_of_odd mhs ⟨a + u, by omega⟩)
  let upper := {pq ∈ mhs.hodgeSupport | w + (r : ℤ) + 1 ≤ pq.1 + pq.2}
  have hpart : (∑ m ∈ Finset.Ico 1 (2 * J), weightSignedHodgeSum mhs (w + (r : ℤ) + m)) =
      ∑ pq ∈ upper, (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun pq : ℤ × ℤ ↦ (pq.1 + pq.2 - (w + (r : ℤ))).toNat)
      (t := Finset.Ico 1 (2 * J))
      (s := {pq ∈ upper | pq.1 + pq.2 ≤ k₁})
      (f := fun pq ↦ (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ))
      fun pq hpq ↦ by
        rw [Finset.mem_filter, Finset.mem_filter] at hpq
        rw [Finset.mem_Ico]; omega
    have hhigh : (∑ pq ∈ {pq ∈ upper | pq.1 + pq.2 ≤ k₁},
        (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ)) =
        ∑ pq ∈ upper, (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
      refine Finset.sum_filter_of_ne fun pq hpq _ ↦ ?_
      by_contra! hgt
      rw [Finset.mem_filter] at hpq
      exact notMem_hodgeSupport_of_WQ_top mhs hk₁ hgt hpq.1
    rw [← hhigh, ← hfib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    by_cases hmk : w + (r : ℤ) + (m : ℤ) ≤ k₁
    · rw [weightSignedHodgeSum]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext pq
      simp only [Finset.mem_filter, upper, and_assoc]
      exact and_congr_right fun _ ↦ by omega
    · rw [weightSignedHodgeSum_eq_zero_of_WQ_top mhs hk₁ (not_le.mp hmk)]
      symm
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hpq
      omega
  rw [h1, htele, hpart]
  rfl

private theorem weightSignedHodgeSum_sub_two_mul_of_even [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Even w) (m : ℕ) :
    weightSignedHodgeSum mhs (w - ↑(2 * m)) = weightSignedHodgeSum mhs (w + ↑(2 * m)) := by
  have hEvenPlus : Even (w + ↑(2 * m)) := by
    obtain ⟨a, rfl⟩ := hw; exact ⟨a + m, by push_cast; omega⟩
  have hEvenMinus : Even (w - ↑(2 * m)) := by
    obtain ⟨a, rfl⟩ := hw; exact ⟨a - m, by push_cast; omega⟩
  have hSign : (((w - ↑(2 * m)) / 2).negOnePow : ℤ) =
      (((w + ↑(2 * m)) / 2).negOnePow : ℤ) := by
    have hdiff : (w + ↑(2 * m)) / 2 = (w - ↑(2 * m)) / 2 + 2 * (m : ℤ) := by
      obtain ⟨a, rfl⟩ := hw; push_cast; omega
    rw [hdiff, Int.negOnePow_add, Int.negOnePow_even (2 * (m : ℤ)) ⟨m, by ring⟩, mul_one]
  have hSub := (hL.isGradedRatPolarization_sub_nat (2 * m))
    |>.signedBilinSignature_kaehlerRealForm_of_even hEvenMinus
  have hAdd := (hL.isGradedRatPolarization_lefschetzAlternatingForm (2 * m))
    |>.signedBilinSignature_kaehlerRealForm_of_even hEvenPlus
  rw [weightSignedHodgeSum_eq_graded mhs (w - ↑(2 * m)),
    signedBilinSignature_smul_negOnePow] at hSub
  rw [weightSignedHodgeSum_eq_graded mhs (w + ↑(2 * m)),
    signedBilinSignature_smul_negOnePow] at hAdd
  let e := (hL.lefschetzGradedEquiv (2 * m)).symm
  let B₂ := hL.lefschetzAlternatingForm (2 * m)
  have hCongr : signedBilinSignature
        (untwistedRealForm (B₂.comp e.toLinearMap e.toLinearMap)) =
      signedBilinSignature (untwistedRealForm B₂) := by
    simpa only [one_smul] using
      signedBilinSignature_smul_untwistedRealForm_congr
        (B₁ := B₂.comp e.toLinearMap e.toLinearMap) (B₂ := B₂) 1 e
        fun u v ↦ by simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
  rw [← hSub, hSign, hCongr, hAdd]

private theorem primitiveKaehlerSignature_eq_gradedWeilForm_of_even [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {δ : ℕ} (hδ : δ ≤ 1)
    (hrδ : Even (w + (δ : ℤ))) :
    hL.primitiveKaehlerSignature =
      signedBilinSignature ((((w + (δ : ℤ)) / 2).negOnePow : ℝ) •
        untwistedRealForm (hL.gradedWeilForm δ)) := by
  classical
  obtain ⟨k₁, hk₁⟩ := mhs.WQ_top
  obtain ⟨J₀, hJ₀⟩ := hL.isMonodromyWeightFiltration.exists_lefschetzSummandPos_eq_bot δ
  let J : ℕ := max J₀ ((k₁ - w).toNat + 2) + 1
  have hGradEq := (hL.gradedWeil_and_alternating_sum hrδ (J := J) fun j hj ↦ by
    rw [MixedHodgeStructure.lefschetzRationalSubstructure_WQ]
    exact hJ₀ j (by omega)).1
  rw [hGradEq, hL.primitiveKaehlerSignature_eq_finsum_nat]
  change (∑ᶠ r : ℕ, hL.primSigTerm r) = _
  have hsub : Function.support hL.primSigTerm ⊆ ↑(Finset.range (2 * J + δ)) :=
    (hL.support_primSigTerm_subset hk₁).trans fun r hr ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hr ⊢; omega
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hbij : (∑ j ∈ Finset.range J, hL.primSigTerm (δ + 2 * j)) =
      ∑ r ∈ (Finset.range (2 * J + δ)).filter (fun r : ℕ ↦ Even (w + (r : ℤ))),
        hL.primSigTerm r := by
    refine Finset.sum_bij (fun j _ ↦ δ + 2 * j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ ?_) fun _ _ ↦ rfl
    · rw [Finset.mem_range] at hj
      obtain ⟨a, ha⟩ := hrδ
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨a + j, by push_cast; omega⟩⟩
    · rw [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨a, ha⟩ := hrδ
      obtain ⟨b, hb⟩ := hr.2
      have hdiv : 2 * (b - a) = (r : ℤ) - (δ : ℤ) := by omega
      have hge : 0 ≤ b - a := by omega
      refine ⟨(b - a).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hbij]
  symm
  refine Finset.sum_filter_of_ne fun r _ hne ↦ ?_
  by_contra hnotEven
  exact hne (hL.primSigTerm_eq_zero_of_odd (Int.not_even_iff_odd.mp hnotEven))

/-- **Primitive Kähler Signature Theorem (`Even w`)**: in even central weight, the primitive Kähler
signature sum equals `∑_{(p, q)} (-1)^q h^{p, q}` over `mhs.hodgeSupport`, and agrees with the
`r = 0` graded Weil Kähler signature. -/
theorem primitiveKaehlerSignature_of_even [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Even w) :
    hL.primitiveKaehlerSignature =
      ∑ pq ∈ mhs.hodgeSupport, (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
  classical
  have hr0 : Even (w + ((0 : ℕ) : ℤ)) := by simpa using hw
  rw [hL.primitiveKaehlerSignature_eq_gradedWeilForm_of_even (Nat.zero_le 1) hr0,
    hL.signedBilinSignature_gradedWeilForm_of_even hr0]
  push_cast
  rw [add_zero]
  obtain ⟨k₁, hk₁⟩ := mhs.WQ_top
  obtain ⟨k₀, hk₀⟩ := mhs.WQ_bot
  let M : ℕ := max (k₁ - w).toNat (w - k₀).toNat + 2
  have hlow_eq_high : (∑ pq ∈ mhs.hodgeSupport with pq.1 + pq.2 ≤ w - 1,
        (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ)) =
      ∑ pq ∈ mhs.hodgeSupport with w + 1 ≤ pq.1 + pq.2,
        (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
    have hfibL := Finset.sum_fiberwise_of_maps_to
      (g := fun pq : ℤ × ℤ ↦ (w - (pq.1 + pq.2)).toNat)
      (t := Finset.Ico 1 (2 * M))
      (s := {pq ∈ mhs.hodgeSupport | pq.1 + pq.2 ≤ w - 1})
      (f := fun pq ↦ (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ))
      fun pq hpq ↦ by
        rw [Finset.mem_filter] at hpq
        have hgt : k₀ < pq.1 + pq.2 := by
          by_contra! hle
          exact notMem_hodgeSupport_of_WQ_bot mhs hk₀ hle hpq.1
        rw [Finset.mem_Ico]; omega
    have hfibR := Finset.sum_fiberwise_of_maps_to
      (g := fun pq : ℤ × ℤ ↦ (pq.1 + pq.2 - w).toNat)
      (t := Finset.Ico 1 (2 * M))
      (s := {pq ∈ mhs.hodgeSupport | w + 1 ≤ pq.1 + pq.2})
      (f := fun pq ↦ (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ))
      fun pq hpq ↦ by
        rw [Finset.mem_filter] at hpq
        have hle : pq.1 + pq.2 ≤ k₁ := by
          by_contra! hgt
          exact notMem_hodgeSupport_of_WQ_top mhs hk₁ hgt hpq.1
        rw [Finset.mem_Ico]; omega
    rw [← hfibL, ← hfibR]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hLf : ({pq ∈ {pq ∈ mhs.hodgeSupport | pq.1 + pq.2 ≤ w - 1} |
          (w - (pq.1 + pq.2)).toNat = r}) =
        {pq ∈ mhs.hodgeSupport | pq.1 + pq.2 = w - r} := by
      ext pq; simp only [Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ ↦ by omega
    have hRf : ({pq ∈ {pq ∈ mhs.hodgeSupport | w + 1 ≤ pq.1 + pq.2} |
          (pq.1 + pq.2 - w).toNat = r}) =
        {pq ∈ mhs.hodgeSupport | pq.1 + pq.2 = w + r} := by
      ext pq; simp only [Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ ↦ by omega
    rw [hLf, hRf]
    change weightSignedHodgeSum mhs (w - r) = weightSignedHodgeSum mhs (w + r)
    rcases Nat.even_or_odd r with hrE | hrO
    · obtain ⟨m, rfl⟩ := hrE
      simpa [two_mul] using hL.weightSignedHodgeSum_sub_two_mul_of_even hw m
    · obtain ⟨m, rfl⟩ := hrO
      obtain ⟨a, ha⟩ := hw
      rw [weightSignedHodgeSum_eq_zero_of_odd mhs ⟨a - m - 1, by push_cast; omega⟩,
        weightSignedHodgeSum_eq_zero_of_odd mhs ⟨a + m, by push_cast; omega⟩]
  have hsplit1 := Finset.sum_filter_add_sum_filter_not mhs.hodgeSupport
    (fun pq : ℤ × ℤ ↦ pq.1 + pq.2 = w)
    (fun pq ↦ (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ({pq ∈ mhs.hodgeSupport | ¬pq.1 + pq.2 = w})
    (fun pq : ℤ × ℤ ↦ w + 1 ≤ pq.1 + pq.2)
    (fun pq ↦ (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ))
  have hf1 : ({pq ∈ {pq ∈ mhs.hodgeSupport | ¬pq.1 + pq.2 = w} | w + 1 ≤ pq.1 + pq.2}) =
      {pq ∈ mhs.hodgeSupport | w + 1 ≤ pq.1 + pq.2} := by
    ext pq; simp only [Finset.mem_filter, and_assoc]
    exact and_congr_right fun _ ↦ by omega
  have hf2 : ({pq ∈ {pq ∈ mhs.hodgeSupport | ¬pq.1 + pq.2 = w} | ¬w + 1 ≤ pq.1 + pq.2}) =
      {pq ∈ mhs.hodgeSupport | pq.1 + pq.2 ≤ w - 1} := by
    ext pq; simp only [Finset.mem_filter, and_assoc]
    exact and_congr_right fun _ ↦ by omega
  rw [hf1, hf2, hlow_eq_high] at hsplit2
  linarith

/-- **Primitive Kähler Signature Theorem (`Odd w`)**: in odd central weight, the primitive Kähler
signature sum equals `∑_{p + q = w + 1} (-1)^q h^{p, q} + 2 ∑_{p + q ≥ w + 2} (-1)^q h^{p, q}`. -/
theorem primitiveKaehlerSignature_of_odd [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Odd w) :
    hL.primitiveKaehlerSignature =
      (∑ pq ∈ mhs.hodgeSupport with pq.1 + pq.2 = w + 1,
          (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ)) +
        2 * ∑ pq ∈ mhs.hodgeSupport with w + 2 ≤ pq.1 + pq.2,
          (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
  have hr1 : Even (w + ((1 : ℕ) : ℤ)) := hw.add_odd odd_one
  rw [hL.primitiveKaehlerSignature_eq_gradedWeilForm_of_even le_rfl hr1,
    hL.signedBilinSignature_gradedWeilForm_of_even hr1]
  push_cast
  have h12 : w + 1 + 1 = w + 2 := by ring
  rw [h12]

/-! ### 4. Ambient Steenbrink Signature Theorems (Even and Odd Central Weights) -/

/-- In even central weight `Even w`, the Kähler-normalized signature of `untwistedRealForm Q` equals
`hL.primitiveKaehlerSignature`. -/
theorem signedBilinSignature_kaehler_eq_primitive_of_even
    [FiniteDimensional ℚ Vℚ] (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Even w) :
    signedBilinSignature (((w / 2).negOnePow : ℝ) • untwistedRealForm Q) =
      hL.primitiveKaehlerSignature := by
  have hSymmQ : Q.IsSymm := ⟨fun x y ↦ by
    have hs := hL.symm_weight y x
    rw [Int.negOnePow_even _ hw, Units.val_one, Int.cast_one, one_mul] at hs
    exact hs⟩
  let W0 := mhs.WQ (w + (0 : ℕ))
  let K0 := mhs.WQ (w + (0 : ℕ) - 1)
  have hIso : K0 ≤ Q.orthogonal K0 := fun _ hx _ hy ↦ hL.weight_orth (by omega) hy hx
  have hOrthEq : Q.orthogonal K0 = W0 := by
    change Q.orthogonal (mhs.WQ (w + (0 : ℕ) - 1)) = mhs.WQ (w + (0 : ℕ))
    have hIsom := LinearMap.BilinForm.isInfinitesimalIsometry_iff.mp hL.infinitesimal_isometry
    rw [hL.WQ_eq, Module.End.orthogonal_monodromyWeightFiltration_eq hL.isNilpotent_N
      hL.nondegenerate hIsom w (w + (0 : ℕ) - 1)]
    exact congrArg (N.monodromyWeightFiltration w) (by omega)
  have hRed1 := signedBilinSignature_untwistedRealForm_of_isotropic Q hSymmQ hL.nondegenerate hIso
  rw [hOrthEq] at hRed1
  have hRed2 := signedBilinSignature_untwistedRealForm_liftQ₂ Q hSymmQ
    (K := K0) (W := W0) (fun _ hk _ hy ↦ hL.weight_orth (by omega) hk hy)
  have hEq0 : LinearMap.liftQ₂ (K0.submoduleOf W0) (K0.submoduleOf W0) (Q.restrict W0)
      (fun x hx ↦ LinearMap.ext fun y ↦ hL.weight_orth (by omega) hx y.2)
      (fun y hy ↦ LinearMap.ext fun x ↦ hSymmQ.eq x.1 y.1 ▸ hL.weight_orth (by omega) hy x.2) =
      hL.gradedWeilForm 0 := by
    refine LinearMap.BilinForm.ext fun u v ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change Q x.1 y.1 = hL.gradedWeilForm 0 (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
    rw [hL.gradedWeilForm_mk_mk, pow_zero, Module.End.one_eq_id, LinearMap.id_apply]
  have hr0 : Even (w + ((0 : ℕ) : ℤ)) := by simpa using hw
  rw [hL.primitiveKaehlerSignature_eq_gradedWeilForm_of_even (Nat.zero_le 1) hr0,
    signedBilinSignature_smul_negOnePow, signedBilinSignature_smul_negOnePow, hRed1, ← hRed2, hEq0,
    show (w / 2 : ℤ) = (w + ((0 : ℕ) : ℤ)) / 2 by simp]

/-- **Steenbrink's Limiting Mixed Hodge Signature Theorem (`Even w`)**: for an even-weight polarized
limiting mixed Hodge structure on `[FiniteDimensional ℚ Vℚ]`, the Kähler-normalized signature of
`untwistedRealForm Q` equals `∑_{(p, q)} (-1)^q h^{p, q}` over `mhs.hodgeSupport`. -/
theorem signedBilinSignature_kaehlerRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Even w) :
    signedBilinSignature (((w / 2).negOnePow : ℝ) • untwistedRealForm Q) =
      ∑ pq ∈ mhs.hodgeSupport, (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) :=
  (hL.signedBilinSignature_kaehler_eq_primitive_of_even hw).trans
    (hL.primitiveKaehlerSignature_of_even hw)

/-- Unnormalized signed signature of `untwistedRealForm Q` in even central weight `Even w`. -/
theorem signedBilinSignature_untwistedRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Even w) :
    signedBilinSignature (untwistedRealForm Q) =
      ((w / 2).negOnePow : ℤ) *
        ∑ pq ∈ mhs.hodgeSupport, (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) := by
  rw [← hL.signedBilinSignature_kaehlerRealForm_of_even hw, signedBilinSignature_smul_negOnePow,
    ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

private theorem mem_WQ_add_one_of_map_mem_WQ_sub_one
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) {z : Vℚ} (hz : N z ∈ mhs.WQ (w - 1)) :
    z ∈ mhs.WQ (w + 1) := by
  obtain ⟨k₁, hk₁⟩ := mhs.WQ_top
  suffices ∀ (d : ℕ) (m : ℤ), (m - (w + 1)).toNat ≤ d → z ∈ mhs.WQ m → z ∈ mhs.WQ (w + 1) from
    this (k₁ - (w + 1)).toNat k₁ le_rfl (hk₁ ▸ Submodule.mem_top)
  intro d
  induction d with
  | zero => exact fun m hm hzm ↦ mhs.WQ_monotone (by omega) hzm
  | succ d ih =>
    intro m hm hzm
    by_cases hle : m ≤ w + 1
    · exact mhs.WQ_monotone hle hzm
    · let r : ℕ := (m - w).toNat
      have hr_eq : w + (r : ℤ) = m := by omega
      have hzr : z ∈ mhs.WQ (w + r) := hr_eq.symm ▸ hzm
      have hr2 : 2 ≤ r := by omega
      have hpow_eq : (N ^ r) z = (N ^ (r - 1)) (N z) := by
        have hr1 : r = r - 1 + 1 := by omega
        conv_lhs => rw [hr1, pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
      have hpow_mem : (N ^ r) z ∈ mhs.WQ (w - r - 1) := by
        rw [hpow_eq]
        exact mhs.WQ_monotone (show w - 1 - 2 * ↑(r - 1) ≤ w - (r : ℤ) - 1 by omega)
          (Module.End.map_pow_le_of_map_sub_two_le hL.map_WQ_le (r - 1) rfl ⟨N z, hz, rfl⟩)
      have hmk0 : LinearMap.monodromyGradedMap mhs.WQ N hL.isMonodromyWeightFiltration.map_mem w r
            (Submodule.Quotient.mk ⟨z, hzr⟩) =
          LinearMap.monodromyGradedMap mhs.WQ N hL.isMonodromyWeightFiltration.map_mem w r 0 := by
        rw [map_zero, LinearMap.monodromyGradedMap_mk, Submodule.Quotient.mk_eq_zero]
        exact hpow_mem
      have hzero := (hL.isMonodromyWeightFiltration.bijective_graded r).1 hmk0
      rw [Submodule.Quotient.mk_eq_zero] at hzero
      exact ih (m - 1) (by omega) (by
        simpa only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
          hr_eq] using hzero)

/-- In odd central weight `Odd w`, the Kähler-normalized signature of
`monodromyTwistedRealForm Q N` equals `hL.primitiveKaehlerSignature`. -/
theorem signedBilinSignature_monodromy_eq_primitive_of_odd
    [FiniteDimensional ℚ Vℚ] (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Odd w) :
    signedBilinSignature ((((w + 1) / 2).negOnePow : ℝ) • monodromyTwistedRealForm Q N) =
      hL.primitiveKaehlerSignature := by
  let IQ : LinearMap.BilinForm ℚ Vℚ := Q.compl₂ N
  have hSymmIQ : IQ.IsSymm := ⟨fun x y ↦ by
    have hs := compl₂_symm_weight hL.symm_weight hL.infinitesimal_isometry y x
    rw [Int.negOnePow_even _ (hw.add_odd odd_one), Units.val_one, Int.cast_one, one_mul] at hs
    exact hs⟩
  let K : Submodule ℚ Vℚ := LinearMap.ker N
  have hOrthK : ∀ k ∈ K, ∀ v, IQ k v = 0 := fun k hk v ↦ by
    rw [hSymmIQ.eq k v]; change Q v (N k) = 0; rw [LinearMap.mem_ker.mp hk, map_zero]
  let Ibar : LinearMap.BilinForm ℚ (Vℚ ⧸ K) :=
    LinearMap.liftQ₂ K K IQ
      (fun x hx ↦ LinearMap.ext fun y ↦ hOrthK x hx y)
      (fun y hy ↦ LinearMap.ext fun x ↦ hSymmIQ.eq x y ▸ hOrthK y hy x)
  have hStep1 := (signedBilinSignature_untwistedRealForm_liftQ₂_univ IQ hSymmIQ hOrthK).symm
  have hSymmIbar : Ibar.IsSymm := ⟨fun u v ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact hSymmIQ.eq x y⟩
  have hNondegenIbar : Ibar.Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hSymmIbar.isRefl).mpr fun u hu ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    refine hL.nondegenerate.2 (N x) fun y ↦ ?_
    have hy := hu (Submodule.Quotient.mk y)
    rwa [hSymmIbar.eq] at hy
  let W1 := mhs.WQ (w + (1 : ℕ))
  let W0 := mhs.WQ (w + (1 : ℕ) - 1)
  let Ubar : Submodule ℚ (Vℚ ⧸ K) := W0.map K.mkQ
  have hIsoUbar : Ubar ≤ Ibar.orthogonal Ubar := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    change Q x (N y) = 0
    exact hL.weight_orth (by omega) hx (hL.map_WQ_le _ ⟨y, hy, rfl⟩)
  have hOrthUbar : Ibar.orthogonal Ubar = W1.map K.mkQ := by
    have hW0 : W0 = mhs.WQ w := congrArg mhs.WQ (by simp)
    have hW1 : W1 = mhs.WQ (w + 1) := congrArg mhs.WQ (by simp)
    apply le_antisymm
    · intro q hq
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hNz : N z ∈ Q.orthogonal (mhs.WQ w) := fun x hx ↦
        hq (K.mkQ x) ⟨x, hW0 ▸ hx, rfl⟩
      have hIsom := LinearMap.BilinForm.isInfinitesimalIsometry_iff.mp hL.infinitesimal_isometry
      rw [hL.WQ_eq, Module.End.orthogonal_monodromyWeightFiltration_eq hL.isNilpotent_N
        hL.nondegenerate hIsom w w, show 2 * w - 1 - w = w - 1 by omega, ← hL.WQ_eq] at hNz
      exact ⟨z, hW1 ▸ hL.mem_WQ_add_one_of_map_mem_WQ_sub_one hNz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩
      change Q x (N z) = 0
      exact hL.weight_orth (by omega) hx (hL.map_WQ_le _ ⟨z, hz, rfl⟩)
  have hStep2 := signedBilinSignature_untwistedRealForm_of_isotropic Ibar hSymmIbar
    hNondegenIbar hIsoUbar
  rw [hOrthUbar] at hStep2
  let KW1 : Submodule ℚ W1 := K.submoduleOf W1
  have hOrthKW1 : ∀ k ∈ K, ∀ y ∈ W1, IQ k y = 0 := fun k hk y _ ↦ hOrthK k hk y
  have hStep3 := signedBilinSignature_untwistedRealForm_liftQ₂ IQ hSymmIQ hOrthKW1
  let fMap : W1 →ₗ[ℚ] (W1.map K.mkQ) :=
    LinearMap.codRestrict (W1.map K.mkQ) (K.mkQ.comp W1.subtype) fun x ↦ ⟨x.1, x.2, rfl⟩
  have hfKer : LinearMap.ker fMap = KW1 := by
    ext x; rw [LinearMap.mem_ker, Subtype.ext_iff]
    change K.mkQ x.1 = 0 ↔ x.1 ∈ K
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hfSurj : Function.Surjective fMap := fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  let eW1 : (W1 ⧸ KW1) ≃ₗ[ℚ] (W1.map K.mkQ) :=
    (Submodule.quotEquivOfEq KW1 (LinearMap.ker fMap) hfKer.symm).trans
      (fMap.quotKerEquivOfSurjective hfSurj)
  have hCongrW1 : signedBilinSignature (untwistedRealForm (LinearMap.liftQ₂ KW1 KW1
        (IQ.restrict W1)
        (fun x hx ↦ LinearMap.ext fun y ↦ hOrthKW1 x.1 hx y.1 y.2)
        (fun y hy ↦ LinearMap.ext fun x ↦ hSymmIQ.eq x.1 y.1 ▸ hOrthKW1 y.1 hy x.1 x.2))) =
      signedBilinSignature (untwistedRealForm (Ibar.restrict (W1.map K.mkQ))) := by
    simpa only [one_smul] using
      signedBilinSignature_smul_untwistedRealForm_congr 1 eW1 fun u v ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        rfl
  have hOrthWW1 : ∀ u ∈ W0, ∀ v ∈ W1, IQ u v = 0 := fun u hu v hv ↦ by
    change Q u (N v) = 0
    exact hL.weight_orth (by omega) hu (hL.map_WQ_le _ ⟨v, hv, rfl⟩)
  have hStep4 := signedBilinSignature_untwistedRealForm_liftQ₂ IQ hSymmIQ hOrthWW1
  have hEq1 : LinearMap.liftQ₂ (W0.submoduleOf W1) (W0.submoduleOf W1) (IQ.restrict W1)
      (fun x hx ↦ LinearMap.ext fun y ↦ hOrthWW1 x.1 hx y.1 y.2)
      (fun y hy ↦ LinearMap.ext fun x ↦ hSymmIQ.eq x.1 y.1 ▸ hOrthWW1 y.1 hy x.1 x.2) =
      hL.gradedWeilForm 1 := by
    refine LinearMap.BilinForm.ext fun u v ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change Q x.1 (N y.1) = hL.gradedWeilForm 1 (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
    rw [hL.gradedWeilForm_mk_mk, pow_one]
  have hUnnorm : signedBilinSignature (monodromyTwistedRealForm Q N) =
      signedBilinSignature (untwistedRealForm (hL.gradedWeilForm 1)) := by
    rw [monodromyTwistedRealForm_eq_untwistedRealForm]
    exact hStep1.trans
      (hStep2.trans (hCongrW1.symm.trans (hStep3.trans (hStep4.symm.trans (by rw [hEq1])))))
  have hr1 : Even (w + ((1 : ℕ) : ℤ)) := hw.add_odd odd_one
  rw [hL.primitiveKaehlerSignature_eq_gradedWeilForm_of_even le_rfl hr1,
    signedBilinSignature_smul_negOnePow, signedBilinSignature_smul_negOnePow, hUnnorm,
    show ((w + 1) / 2 : ℤ) = (w + ((1 : ℕ) : ℤ)) / 2 by simp]

/-- **Steenbrink's Limiting Mixed Hodge Signature Theorem (`Odd w`)**: for an odd-weight polarized
limiting mixed Hodge structure on `[FiniteDimensional ℚ Vℚ]`, the Kähler-normalized signature of
`monodromyTwistedRealForm Q N` equals
`∑_{p + q = w + 1} (-1)^q h^{p, q} + 2 ∑_{p + q ≥ w + 2} (-1)^q h^{p, q}`. -/
theorem signedBilinSignature_monodromyTwistedRealForm_of_odd [FiniteDimensional ℚ Vℚ]
    (hL : IsPolarizedLimitingMHS hℚ hℂ w mhs Q N) (hw : Odd w) :
    signedBilinSignature ((((w + 1) / 2).negOnePow : ℝ) • monodromyTwistedRealForm Q N) =
      (∑ pq ∈ mhs.hodgeSupport with pq.1 + pq.2 = w + 1,
          (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ)) +
        2 * ∑ pq ∈ mhs.hodgeSupport with w + 2 ≤ pq.1 + pq.2,
          (pq.2.negOnePow : ℤ) * (mhs.hodgeNumber pq.1 pq.2 : ℤ) :=
  (hL.signedBilinSignature_monodromy_eq_primitive_of_odd hw).trans
    (hL.primitiveKaehlerSignature_of_odd hw)

end IsPolarizedLimitingMHS

namespace PolarizedLimitingMHS
variable {w : ℤ}
/-- Bundled primitive graded Kähler signature sum of `L : PolarizedLimitingMHS hℚ hℂ w`. -/
noncomputable def primitiveKaehlerSignature (L : PolarizedLimitingMHS hℚ hℂ w) : ℤ :=
  L.isPolarizedLimitingMHS.primitiveKaehlerSignature

theorem primitiveKaehlerSignature_def (L : PolarizedLimitingMHS hℚ hℂ w) :
    L.primitiveKaehlerSignature = L.isPolarizedLimitingMHS.primitiveKaehlerSignature := by
  unfold primitiveKaehlerSignature; rfl

/-- Bundled primitive Kähler signature formula in even central weight `Even w`. -/
theorem primitiveKaehlerSignature_of_even [FiniteDimensional ℚ Vℚ]
    (L : PolarizedLimitingMHS hℚ hℂ w) (hw : Even w) :
    L.primitiveKaehlerSignature =
      ∑ pq ∈ L.mhs.hodgeSupport, (pq.2.negOnePow : ℤ) * (L.mhs.hodgeNumber pq.1 pq.2 : ℤ) :=
  L.isPolarizedLimitingMHS.primitiveKaehlerSignature_of_even hw

/-- Bundled primitive Kähler signature formula in odd central weight `Odd w`. -/
theorem primitiveKaehlerSignature_of_odd [FiniteDimensional ℚ Vℚ]
    (L : PolarizedLimitingMHS hℚ hℂ w) (hw : Odd w) :
    L.primitiveKaehlerSignature =
      (∑ pq ∈ L.mhs.hodgeSupport with pq.1 + pq.2 = w + 1,
          (pq.2.negOnePow : ℤ) * (L.mhs.hodgeNumber pq.1 pq.2 : ℤ)) +
        2 * ∑ pq ∈ L.mhs.hodgeSupport with w + 2 ≤ pq.1 + pq.2,
          (pq.2.negOnePow : ℤ) * (L.mhs.hodgeNumber pq.1 pq.2 : ℤ) :=
  L.isPolarizedLimitingMHS.primitiveKaehlerSignature_of_odd hw

/-- **Bundled Steenbrink Limiting Hodge Signature Theorem (`Even w`)**. -/
theorem signedBilinSignature_kaehlerRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (L : PolarizedLimitingMHS hℚ hℂ w) (hw : Even w) :
    signedBilinSignature (((w / 2).negOnePow : ℝ) • untwistedRealForm L.Q) =
      ∑ pq ∈ L.mhs.hodgeSupport, (pq.2.negOnePow : ℤ) * (L.mhs.hodgeNumber pq.1 pq.2 : ℤ) :=
  L.isPolarizedLimitingMHS.signedBilinSignature_kaehlerRealForm_of_even hw

/-- Bundled unnormalized signed signature of `untwistedRealForm L.Q` when `Even w`. -/
theorem signedBilinSignature_untwistedRealForm_of_even [FiniteDimensional ℚ Vℚ]
    (L : PolarizedLimitingMHS hℚ hℂ w) (hw : Even w) :
    signedBilinSignature (untwistedRealForm L.Q) =
      ((w / 2).negOnePow : ℤ) *
        ∑ pq ∈ L.mhs.hodgeSupport, (pq.2.negOnePow : ℤ) * (L.mhs.hodgeNumber pq.1 pq.2 : ℤ) :=
  L.isPolarizedLimitingMHS.signedBilinSignature_untwistedRealForm_of_even hw

/-- **Bundled Steenbrink Limiting Hodge Signature Theorem (`Odd w`)**. -/
theorem signedBilinSignature_monodromyTwistedRealForm_of_odd [FiniteDimensional ℚ Vℚ]
    (L : PolarizedLimitingMHS hℚ hℂ w) (hw : Odd w) :
    signedBilinSignature ((((w + 1) / 2).negOnePow : ℝ) • monodromyTwistedRealForm L.Q L.N) =
      (∑ pq ∈ L.mhs.hodgeSupport with pq.1 + pq.2 = w + 1,
          (pq.2.negOnePow : ℤ) * (L.mhs.hodgeNumber pq.1 pq.2 : ℤ)) +
        2 * ∑ pq ∈ L.mhs.hodgeSupport with w + 2 ≤ pq.1 + pq.2,
          (pq.2.negOnePow : ℤ) * (L.mhs.hodgeNumber pq.1 pq.2 : ℤ) :=
  L.isPolarizedLimitingMHS.signedBilinSignature_monodromyTwistedRealForm_of_odd hw
end PolarizedLimitingMHS
end GradedAndPrimitiveSignature

/-! ### 5. Concrete Non-Vacuity Witness on the Degenerating Weight-One Nodal Curve -/

section NodalCurveWitness

/-- Mixed Hodge numbers of `nodalCurveMHS τ` (`τ : ℂ`): `1` at `(0, 0)` and `(1, 1)`, and `0`
elsewhere. -/
theorem nodalCurveMHS_hodgeNumber (τ : ℂ) (p q : ℤ) :
    (nodalCurveMHS τ).hodgeNumber p q = if (p, q) = (0, 0) ∨ (p, q) = (1, 1) then 1 else 0 := by
  rw [← (nodalCurveMHS τ).finrank_deligneSplitting p q]
  by_cases h00 : (p, q) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h00
    simp only [true_or, ↓reduceIte]
    rw [deligneSplitting_nodalCurveMHS_zero_zero]
    exact finrank_span_singleton fun h ↦ one_ne_zero (congrArg Prod.fst h)
  · by_cases h11 : (p, q) = (1, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h11
      simp only [or_true, ↓reduceIte]
      rw [deligneSplitting_nodalCurveMHS_one_one]
      exact finrank_span_singleton fun h ↦ one_ne_zero (congrArg Prod.snd h)
    · simp only [h00, h11, or_self, ↓reduceIte]
      rw [deligneSplitting_nodalCurveMHS_eq_bot τ h00 h11, finrank_bot]

/-- Active bidegree support of `nodalCurveMHS τ`: `{(0, 0), (1, 1)}` for every `τ : ℂ`. -/
@[simp]
theorem nodalCurveMHS_hodgeSupport (τ : ℂ) :
    (nodalCurveMHS τ).hodgeSupport = {(0, 0), (1, 1)} := by
  ext pq
  rw [MixedHodgeStructure.mem_hodgeSupport_iff, nodalCurveMHS_hodgeNumber,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h : pq = (0, 0) ∨ pq = (1, 1) <;> simp [h]

/-- **Concrete odd-weight limiting mixed signature witness (`nodalCurvePolarizedLimitingMHS τ`)**:
for every `τ : ℂ` (both the `ℝ`-split limit `τ = 0` and the non-`ℝ`-split extension `τ = i`),
`w = 1` has `untwistedRealForm` signature `(0, 0)` whereas `monodromyTwistedRealForm` is nonzero
with Kähler-normalized signed signature `-1` (`= (-1)^1 h^{1, 1}`), unnormalized signed signature
`+1`, and primitive Kähler signature `-1`. -/
theorem signedBilinSignature_nodalCurve (τ : ℂ) :
    let L := nodalCurvePolarizedLimitingMHS τ
    monodromyTwistedRealForm L.Q L.N ≠ 0 ∧
      bilinSignature (untwistedRealForm L.Q) = (0, 0) ∧
      signedBilinSignature
          (((((1 : ℤ) + 1) / 2).negOnePow : ℝ) • monodromyTwistedRealForm L.Q L.N) = -1 ∧
      signedBilinSignature (monodromyTwistedRealForm L.Q L.N) = 1 ∧
      L.primitiveKaehlerSignature = -1 := by
  intro L
  have hodd : Odd (1 : ℤ) := odd_one
  have huntw := L.bilinSignature_untwistedRealForm_of_odd hodd
  have hnorm := L.signedBilinSignature_monodromyTwistedRealForm_of_odd hodd
  have hprim := L.primitiveKaehlerSignature_of_odd hodd
  have hrhs : (∑ pq ∈ L.mhs.hodgeSupport with pq.1 + pq.2 = 1 + 1,
        (pq.2.negOnePow : ℤ) * (L.mhs.hodgeNumber pq.1 pq.2 : ℤ)) +
      2 * ∑ pq ∈ L.mhs.hodgeSupport with 1 + 2 ≤ pq.1 + pq.2,
        (pq.2.negOnePow : ℤ) * (L.mhs.hodgeNumber pq.1 pq.2 : ℤ) = -1 := by
    rw [nodalCurvePolarizedLimitingMHS_mhs, nodalCurveMHS_hodgeSupport]
    have hf1 : ({pq ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) | pq.1 + pq.2 = 1 + 1}) =
        {(1, 1)} := by decide
    have hf2 : ({pq ∈ ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) | 1 + 2 ≤ pq.1 + pq.2}) =
        ∅ := by decide
    rw [hf1, hf2, Finset.sum_singleton, Finset.sum_empty, nodalCurveMHS_hodgeNumber]
    norm_num
  rw [hrhs] at hnorm hprim
  have hunnorm : signedBilinSignature (monodromyTwistedRealForm L.Q L.N) = 1 := by
    have hsign := hnorm
    rw [show (((1 : ℤ) + 1) / 2 : ℤ) = 1 by omega, Int.negOnePow_one, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_smul, signedBilinSignature_neg] at hsign
    omega
  have hne : monodromyTwistedRealForm L.Q L.N ≠ 0 := fun h0 ↦ by
    have hz := hunnorm
    rw [h0, signedBilinSignature_eq_zero_of_diag_eq_zero fun _ ↦ rfl] at hz
    omega
  exact ⟨hne, huntw, hnorm, hunnorm, hprim⟩

end NodalCurveWitness

end TauCeti.Hodge
