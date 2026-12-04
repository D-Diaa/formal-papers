/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Manifold.CourantAlgebroid.Basic

import Mathlib.Tactic.Abel

/-!
# Courant Bracket, Magic Formula, Metric Invariance, and `B`-Field Gauge Covariance

Building on `PaperLib.Geometry.Manifold.CourantAlgebroid.Basic`, this module develops the
skew-symmetric Courant bracket and the fundamental structural identities of exact Courant
algebroids on smooth finite-dimensional real manifolds under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Symmetric part of the Dorfman bracket and anchor derivation**:
   `CourantGeometry.ofFunction_courantPairing`,
   `CourantGeometry.twistedDorfmanBracket_add_swap`,
   `CourantGeometry.dorfmanBracket_add_swap`, and
   `CourantGeometry.twistedDorfmanBracket_self`.
2. **`H`-twisted and untwisted Courant brackets**:
   `CourantGeometry.twistedCourantBracket`, `CourantGeometry.courantBracket`, skew-symmetry,
   diagonal vanishing, anchor homomorphism, the Courant magic formula
   `⟦e₁, e₂⟧_H = [e₁, e₂]_{Cou, H} + (1/2) 𝓓⟨e₁, e₂⟩`, Courant's explicit skew-symmetric one-form
   expression, and the equivalence between Dorfman closure and Courant closure on isotropic
   `C^∞(M, ℝ)`-submodules (`CourantGeometry.isTwistedDiracSubalgebra_iff_twistedCourantBracket`).
3. **Metric invariance (`O(TM ⊕ T*M)` Leibniz compatibility)**:
   `CourantGeometry.vectorFieldDerivation_courantPairing_eq`, proving
   `ρ(e₁)⟨e₂, e₃⟩ = ⟨⟦e₁, e₂⟧_H, e₃⟩ + ⟨e₂, ⟦e₁, e₃⟧_H⟩` for every `3`-form `H` (closed or not).
4. **`B`-field gauge covariance and twisted two-form graphs**:
   `CourantGeometry.twistedDorfmanBracket_bFieldGauge`
   (`⟦e^B e₁, e^B e₂⟧_H = e^B ⟦e₁, e₂⟧_{H + dB}`),
   `CourantGeometry.twistedCourantBracket_bFieldGauge`, closed `B`-field automorphisms, and the
   criterion `CourantGeometry.isTwistedDiracSubalgebra_twoFormGraph_of_add_mextDeriv_eq_zero`.

## Main definitions

* `CourantGeometry.twistedCourantBracket`: `H`-twisted skew-symmetric Courant bracket on
  `GeneralizedTangentSection I M`.
* `CourantGeometry.courantBracket`: untwisted skew-symmetric Courant bracket.

## Main results

* `CourantGeometry.twistedDorfmanBracket_add_swap`, `CourantGeometry.dorfmanBracket_add_swap`,
  `CourantGeometry.twistedDorfmanBracket_self`: symmetric part and diagonal evaluation of the
  Dorfman bracket.
* `CourantGeometry.twistedCourantBracket_swap`, `CourantGeometry.twistedCourantBracket_self`,
  `CourantGeometry.twistedDorfmanBracket_eq_twistedCourantBracket_add`,
  `CourantGeometry.twistedCourantBracket_snd_courant_form`,
  `CourantGeometry.isTwistedDiracSubalgebra_iff_twistedCourantBracket`,
  `CourantGeometry.isDiracSubalgebra_iff_courantBracket`: Courant magic formula and Dirac
  subalgebra equivalence.
* `CourantGeometry.vectorFieldDerivation_courantPairing_eq`: metric invariance of the Dorfman
  bracket.
* `CourantGeometry.twistedDorfmanBracket_bFieldGauge`,
  `CourantGeometry.dorfmanBracket_bFieldGauge_of_isClosed`,
  `CourantGeometry.twistedCourantBracket_bFieldGauge`,
  `CourantGeometry.isTwistedDiracSubalgebra_twoFormGraph_of_add_mextDeriv_eq_zero`: `B`-field gauge
  covariance and twisted two-form graphs.

## References

* T. J. Courant, *Dirac manifolds*, Trans. Amer. Math. Soc. 319 (1990), 631–661.
* Z.-J. Liu, A. Weinstein, and P. Xu, *Manin triples for Lie bialgebroids*, J. Differential Geom.
  45 (1997), 547–574.
* P. Ševera and A. Weinstein, *Poisson geometry with a 3-form background*, Progr. Theoret. Phys.
  Suppl. 144 (2001), 145–154.
* M. Gualtieri, *Generalized complex geometry*, Ann. of Math. (2) 174 (2011), 75–123.
-/

public section

noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold Topology

namespace CourantGeometry

private lemma vecCons_fin_zero {α : Type*} (a : α) (v : Fin 0 → α) :
    Matrix.vecCons a v = ![a] :=
  funext fun i ↦ by fin_cases i; rfl

/-! ### Zero-form identifications for one-form contractions and `courantPairing` -/

section ZeroFormIdentities

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Viewing the pairing function `evalVectorField α Y` as a smooth `0`-form recovers the interior
contraction `α.interior Y`. -/
theorem ofFunction_evalVectorField (α : SmoothForm I M ℝ 1)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm.ofFunction (SmoothForm.evalVectorField α Y) = α.interior Y := by
  ext x v
  rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.interior_apply,
    vecCons_fin_zero (Y x) v]

/-- Viewing `courantPairing e₁ e₂` as a smooth `0`-form yields `ι_{Y} α + ι_{X} β`. -/
theorem ofFunction_courantPairing (e₁ e₂ : GeneralizedTangentSection I M) :
    SmoothForm.ofFunction (courantPairing e₁ e₂) =
      e₁.2.interior e₂.1 + e₂.2.interior e₁.1 := by
  ext x v
  rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, courantPairing_apply,
    SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.interior_apply, SmoothForm.interior_apply,
    vecCons_fin_zero (e₂.1 x) v, vecCons_fin_zero (e₁.1 x) v]

end ZeroFormIdentities

/-! ### Courant bracket, symmetric part of Dorfman bracket, and the magic formula -/

section CourantBracket

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]

private lemma tangent_bracket_swap
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (LieAlgebroid.tangent I M).bracket Y X = -(LieAlgebroid.tangent I M).bracket X Y := by
  have h0 := (LieAlgebroid.tangent I M).bracket_self (X + Y)
  simp only [map_add, LinearMap.add_apply, (LieAlgebroid.tangent I M).bracket_self,
    zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Symmetric part of the `H`-twisted Dorfman bracket:
`⟦e₁, e₂⟧_H + ⟦e₂, e₁⟧_H = 𝓓⟨e₁, e₂⟩`. -/
theorem twistedDorfmanBracket_add_swap (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux e₁ e₂ + twistedDorfmanBracket H_flux e₂ e₁ =
      courantDiffLift (courantPairing e₁ e₂) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, twistedDorfmanBracket_fst, twistedDorfmanBracket_fst,
      tangent_bracket_swap e₁.1 e₂.1, add_neg_cancel, courantDiffLift_fst]
  · rw [Prod.snd_add, twistedDorfmanBracket_snd, twistedDorfmanBracket_snd,
      courantDiffLift_snd, ofFunction_courantPairing, map_add,
      SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₁.1 e₂.2,
      SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₂.1 e₁.2,
      SmoothForm.interior_swap H_flux e₁.1 e₂.1]
    abel

/-- Symmetric part of the untwisted Dorfman bracket: `⟦e₁, e₂⟧ + ⟦e₂, e₁⟧ = 𝓓⟨e₁, e₂⟩`. -/
theorem dorfmanBracket_add_swap (e₁ e₂ : GeneralizedTangentSection I M) :
    dorfmanBracket e₁ e₂ + dorfmanBracket e₂ e₁ = courantDiffLift (courantPairing e₁ e₂) := by
  rw [dorfmanBracket_def]
  exact twistedDorfmanBracket_add_swap 0 e₁ e₂

/-- Diagonal evaluation of the `H`-twisted Dorfman bracket:
`⟦e, e⟧_H = (1 / 2) • 𝓓⟨e, e⟩`. -/
theorem twistedDorfmanBracket_self (H_flux : SmoothForm I M ℝ 3)
    (e : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux e e = (1 / 2 : ℝ) • courantDiffLift (courantPairing e e) := by
  have h := twistedDorfmanBracket_add_swap H_flux e e
  rw [← two_smul ℝ (twistedDorfmanBracket H_flux e e)] at h
  rw [← h, smul_smul]
  norm_num

/-- Skew-symmetrized `H`-twisted Courant bracket
`[e₁, e₂]_{Cou, H} = (1 / 2) (⟦e₁, e₂⟧_H - ⟦e₂, e₁⟧_H)` on `GeneralizedTangentSection I M`. -/
def twistedCourantBracket (H_flux : SmoothForm I M ℝ 3) :
    GeneralizedTangentSection I M →ₗ[ℝ]
      GeneralizedTangentSection I M →ₗ[ℝ] GeneralizedTangentSection I M :=
  LinearMap.mk₂ ℝ
    (fun e₁ e₂ ↦
      (1 / 2 : ℝ) • (twistedDorfmanBracket H_flux e₁ e₂ - twistedDorfmanBracket H_flux e₂ e₁))
    (fun e₁ e₂ e₃ ↦ by simp only [map_add, LinearMap.add_apply]; module)
    (fun c e₁ e₂ ↦ by simp only [map_smul, LinearMap.smul_apply]; module)
    (fun e₁ e₂ e₃ ↦ by simp only [map_add, LinearMap.add_apply]; module)
    (fun c e₁ e₂ ↦ by simp only [map_smul, LinearMap.smul_apply]; module)

/-- Definitional formula for `twistedCourantBracket`. -/
theorem twistedCourantBracket_def (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedCourantBracket H_flux e₁ e₂ =
      (1 / 2 : ℝ) •
        (twistedDorfmanBracket H_flux e₁ e₂ - twistedDorfmanBracket H_flux e₂ e₁) := by rfl

/-- Untwisted skew-symmetric Courant bracket `[·, ·]_Cou = [·, ·]_{Cou, 0}`. -/
def courantBracket :
    GeneralizedTangentSection I M →ₗ[ℝ]
      GeneralizedTangentSection I M →ₗ[ℝ] GeneralizedTangentSection I M :=
  twistedCourantBracket (0 : SmoothForm I M ℝ 3)

/-- Definitional identity `courantBracket = twistedCourantBracket 0`. -/
theorem courantBracket_def :
    courantBracket (I := I) (M := M) = twistedCourantBracket (0 : SmoothForm I M ℝ 3) := by rfl

/-- Skew-symmetry `[e₁, e₂]_{Cou, H} = -[e₂, e₁]_{Cou, H}` of the `H`-twisted Courant bracket. -/
theorem twistedCourantBracket_swap (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedCourantBracket H_flux e₁ e₂ = -twistedCourantBracket H_flux e₂ e₁ := by
  rw [twistedCourantBracket_def, twistedCourantBracket_def]
  module

/-- Diagonal vanishing `[e, e]_{Cou, H} = 0` of the `H`-twisted Courant bracket. -/
@[simp, grind =]
theorem twistedCourantBracket_self (H_flux : SmoothForm I M ℝ 3)
    (e : GeneralizedTangentSection I M) :
    twistedCourantBracket H_flux e e = 0 := by
  rw [twistedCourantBracket_def, sub_self, smul_zero]

/-- Vector-field component of `twistedCourantBracket H_flux e₁ e₂` is `[X, Y]`. -/
@[simp, grind =]
theorem twistedCourantBracket_fst (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    (twistedCourantBracket H_flux e₁ e₂).1 =
      (LieAlgebroid.tangent I M).bracket e₁.1 e₂.1 := by
  rw [twistedCourantBracket_def, Prod.smul_fst, Prod.fst_sub, twistedDorfmanBracket_fst,
    twistedDorfmanBracket_fst, tangent_bracket_swap e₁.1 e₂.1]
  module

/-- `courantAnchor` intertwines `twistedCourantBracket H_flux` with the tangent Lie bracket. -/
@[grind =]
theorem courantAnchor_twistedCourantBracket (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    courantAnchor (twistedCourantBracket H_flux e₁ e₂) =
      (LieAlgebroid.tangent I M).bracket (courantAnchor e₁) (courantAnchor e₂) := by
  rw [courantAnchor_apply, courantAnchor_apply, courantAnchor_apply]
  exact twistedCourantBracket_fst H_flux e₁ e₂

/-- **Courant magic formula**: the `H`-twisted Dorfman bracket decomposes into the skew-symmetric
Courant bracket plus one-half the differential lift of `courantPairing`:
`⟦e₁, e₂⟧_H = [e₁, e₂]_{Cou, H} + (1 / 2) • 𝓓⟨e₁, e₂⟩`. -/
theorem twistedDorfmanBracket_eq_twistedCourantBracket_add (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux e₁ e₂ =
      twistedCourantBracket H_flux e₁ e₂ +
        (1 / 2 : ℝ) • courantDiffLift (courantPairing e₁ e₂) := by
  rw [twistedCourantBracket_def, ← twistedDorfmanBracket_add_swap H_flux e₁ e₂]
  module

/-- Untwisted Courant magic formula `⟦e₁, e₂⟧ = [e₁, e₂]_Cou + (1 / 2) • 𝓓⟨e₁, e₂⟩`. -/
theorem dorfmanBracket_eq_courantBracket_add (e₁ e₂ : GeneralizedTangentSection I M) :
    dorfmanBracket e₁ e₂ =
      courantBracket e₁ e₂ + (1 / 2 : ℝ) • courantDiffLift (courantPairing e₁ e₂) := by
  rw [dorfmanBracket_def, courantBracket_def]
  exact twistedDorfmanBracket_eq_twistedCourantBracket_add 0 e₁ e₂

/-- Explicit skew-symmetric Courant one-form formula:
`([e₁, e₂]_{Cou, H}).2 = L_X β - L_Y α - (1 / 2) d(ι_X β - ι_Y α) + ι_Y ι_X H`. -/
theorem twistedCourantBracket_snd_courant_form (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    (twistedCourantBracket H_flux e₁ e₂).2 =
      SmoothForm.lieDeriv e₁.1 e₂.2 - SmoothForm.lieDeriv e₂.1 e₁.2 -
        (1 / 2 : ℝ) • mextDerivₗ I 0 (e₂.2.interior e₁.1 - e₁.2.interior e₂.1) +
        (H_flux.interior e₁.1).interior e₂.1 := by
  rw [twistedCourantBracket_def, Prod.smul_snd, Prod.snd_sub, twistedDorfmanBracket_snd,
    twistedDorfmanBracket_snd,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₁.1 e₂.2,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₂.1 e₁.2,
    SmoothForm.interior_swap H_flux e₁.1 e₂.1, map_sub]
  module

/-- An isotropic `C^∞(M, ℝ)`-submodule `L ⊆ Γ(𝕋M)` is an `H`-twisted Dirac subalgebra (closed
under `twistedDorfmanBracket H_flux`) if and only if it is closed under the skew-symmetric
`twistedCourantBracket H_flux`. -/
theorem isTwistedDiracSubalgebra_iff_twistedCourantBracket (H_flux : SmoothForm I M ℝ 3)
    (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) :
    IsTwistedDiracSubalgebra H_flux L ↔
      IsCourantIsotropic L ∧
        ∀ ⦃e₁⦄, e₁ ∈ L → ∀ ⦃e₂⦄, e₂ ∈ L → twistedCourantBracket H_flux e₁ e₂ ∈ L := by
  rw [isTwistedDiracSubalgebra_iff, ← isCourantIsotropic_iff]
  refine ⟨fun ⟨hiso, hclosed⟩ ↦ ⟨hiso, fun e₁ he₁ e₂ he₂ ↦ ?_⟩,
    fun ⟨hiso, hclosed⟩ ↦ ⟨hiso, fun e₁ he₁ e₂ he₂ ↦ ?_⟩⟩
  · rw [twistedCourantBracket_def, ← algebraMap_smul C^∞⟮I, M; ℝ⟯]
    exact L.smul_mem (algebraMap ℝ C^∞⟮I, M; ℝ⟯ (1 / 2))
      (L.sub_mem (hclosed e₁ he₁ e₂ he₂) (hclosed e₂ he₂ e₁ he₁))
  · rw [twistedDorfmanBracket_eq_twistedCourantBracket_add,
      (isCourantIsotropic_iff L).mp hiso e₁ he₁ e₂ he₂, map_zero, smul_zero, add_zero]
    exact hclosed he₁ he₂

/-- Untwisted specialization: an isotropic submodule is closed under `dorfmanBracket` iff it is
closed under `courantBracket`. -/
theorem isDiracSubalgebra_iff_courantBracket
    (L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)) :
    IsDiracSubalgebra L ↔
      IsCourantIsotropic L ∧ ∀ ⦃e₁⦄, e₁ ∈ L → ∀ ⦃e₂⦄, e₂ ∈ L → courantBracket e₁ e₂ ∈ L := by
  rw [isDiracSubalgebra_def, courantBracket_def]
  exact isTwistedDiracSubalgebra_iff_twistedCourantBracket 0 L

/-! ### Metric invariance of the Dorfman bracket -/

omit [FiniteDimensional ℝ E] in
private lemma ofFunction_vectorFieldDerivation (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.ofFunction (vectorFieldDerivation X f) =
      SmoothForm.lieDeriv X (SmoothForm.ofFunction f) := by
  ext x v
  rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, SmoothForm.interior_apply,
    vecCons_fin_zero (X x) v, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

/-- **Metric invariance (`O(TM ⊕ T*M)` compatibility) of the `H`-twisted Dorfman bracket**:
`ρ(e₁)⟨e₂, e₃⟩ = ⟨⟦e₁, e₂⟧_H, e₃⟩ + ⟨e₂, ⟦e₁, e₃⟧_H⟩` for every smooth `3`-form `H_flux`. -/
theorem vectorFieldDerivation_courantPairing_eq (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ e₃ : GeneralizedTangentSection I M) :
    vectorFieldDerivation (courantAnchor e₁) (courantPairing e₂ e₃) =
      courantPairing (twistedDorfmanBracket H_flux e₁ e₂) e₃ +
        courantPairing e₂ (twistedDorfmanBracket H_flux e₁ e₃) := by
  have hform : SmoothForm.ofFunction (I := I)
        (vectorFieldDerivation (courantAnchor e₁) (courantPairing e₂ e₃)) =
      SmoothForm.ofFunction (I := I)
        (courantPairing (twistedDorfmanBracket H_flux e₁ e₂) e₃ +
          courantPairing e₂ (twistedDorfmanBracket H_flux e₁ e₃)) := by
    rw [courantAnchor_apply, ofFunction_vectorFieldDerivation, ofFunction_courantPairing e₂ e₃,
      map_add, SmoothForm.lieDeriv_interior e₁.1 e₃.1 e₂.2,
      SmoothForm.lieDeriv_interior e₁.1 e₂.1 e₃.2,
      ← SmoothForm.ofFunctionLinearMap_apply, map_add,
      SmoothForm.ofFunctionLinearMap_apply, SmoothForm.ofFunctionLinearMap_apply,
      ofFunction_courantPairing, ofFunction_courantPairing]
    simp only [twistedDorfmanBracket_fst, twistedDorfmanBracket_snd,
      SmoothForm.interior_add, SmoothForm.interior_sub,
      SmoothForm.interior_swap (mextDerivₗ I 1 e₁.2) e₂.1 e₃.1,
      SmoothForm.interior_swap (H_flux.interior e₁.1) e₂.1 e₃.1]
    abel
  ext x
  have hx := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.1 x ![]) hform
  simpa [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] using hx

/-- Untwisted metric invariance `ρ(e₁)⟨e₂, e₃⟩ = ⟨⟦e₁, e₂⟧, e₃⟩ + ⟨e₂, ⟦e₁, e₃⟧⟩`. -/
theorem vectorFieldDerivation_courantPairing_dorfmanBracket
    (e₁ e₂ e₃ : GeneralizedTangentSection I M) :
    vectorFieldDerivation (courantAnchor e₁) (courantPairing e₂ e₃) =
      courantPairing (dorfmanBracket e₁ e₂) e₃ + courantPairing e₂ (dorfmanBracket e₁ e₃) := by
  rw [dorfmanBracket_def]
  exact vectorFieldDerivation_courantPairing_eq 0 e₁ e₂ e₃

/-! ### `B`-field gauge covariance and twisted two-form graphs -/

/-- **`B`-field gauge covariance of the `H`-twisted Dorfman bracket**:
`⟦e^B e₁, e^B e₂⟧_H = e^B ⟦e₁, e₂⟧_{H + dB}`. -/
theorem twistedDorfmanBracket_bFieldGauge (H_flux : SmoothForm I M ℝ 3)
    (B : SmoothForm I M ℝ 2) (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux (bFieldGauge B e₁) (bFieldGauge B e₂) =
      bFieldGauge B (twistedDorfmanBracket (H_flux + mextDerivₗ I 2 B) e₁ e₂) := by
  refine Prod.ext (by simp) ?_
  rw [twistedDorfmanBracket_snd, bFieldGauge_fst, bFieldGauge_fst, bFieldGauge_snd,
    bFieldGauge_snd, bFieldGauge_snd, twistedDorfmanBracket_fst, twistedDorfmanBracket_snd,
    map_add, map_add, SmoothForm.interior_add, SmoothForm.interior_add, SmoothForm.interior_add,
    SmoothForm.lieDeriv_interior e₁.1 e₂.1 B,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₁.1 B, SmoothForm.interior_add]
  abel

/-- Specialization of `B`-field gauge covariance to the untwisted Dorfman bracket:
`⟦e^B e₁, e^B e₂⟧ = e^B ⟦e₁, e₂⟧_{dB}`. -/
theorem dorfmanBracket_bFieldGauge (B : SmoothForm I M ℝ 2)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    dorfmanBracket (bFieldGauge B e₁) (bFieldGauge B e₂) =
      bFieldGauge B (twistedDorfmanBracket (mextDerivₗ I 2 B) e₁ e₂) := by
  simpa [dorfmanBracket_def] using twistedDorfmanBracket_bFieldGauge 0 B e₁ e₂

/-- Every closed smooth two-form `B` (`dB = 0`) induces an orthogonal automorphism `bFieldGauge B`
of the untwisted Dorfman bracket. -/
theorem dorfmanBracket_bFieldGauge_of_isClosed {B : SmoothForm I M ℝ 2} (hB : B.IsClosed)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    dorfmanBracket (bFieldGauge B e₁) (bFieldGauge B e₂) =
      bFieldGauge B (dorfmanBracket e₁ e₂) := by
  rw [dorfmanBracket_bFieldGauge, (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero B).mp hB,
    dorfmanBracket_def]

/-- **`B`-field gauge covariance of the `H`-twisted Courant bracket**:
`[e^B e₁, e^B e₂]_{Cou, H} = e^B [e₁, e₂]_{Cou, H + dB}`. -/
theorem twistedCourantBracket_bFieldGauge (H_flux : SmoothForm I M ℝ 3)
    (B : SmoothForm I M ℝ 2) (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedCourantBracket H_flux (bFieldGauge B e₁) (bFieldGauge B e₂) =
      bFieldGauge B (twistedCourantBracket (H_flux + mextDerivₗ I 2 B) e₁ e₂) := by
  rw [twistedCourantBracket_def, twistedCourantBracket_def,
    twistedDorfmanBracket_bFieldGauge, twistedDorfmanBracket_bFieldGauge,
    ← LinearMap.map_sub, ← LinearMap.map_smul_of_tower]

/-- If `H_flux + dσ = 0`, then the graph `twoFormGraph σ` is an `H_flux`-twisted Dirac subalgebra
of `Γ(𝕋M)`. -/
theorem isTwistedDiracSubalgebra_twoFormGraph_of_add_mextDeriv_eq_zero
    {H_flux : SmoothForm I M ℝ 3} {σ : SmoothForm I M ℝ 2}
    (hHσ : H_flux + mextDerivₗ I 2 σ = 0) :
    IsTwistedDiracSubalgebra H_flux (twoFormGraph σ) := by
  rw [isTwistedDiracSubalgebra_iff, ← isCourantIsotropic_iff]
  refine ⟨isCourantIsotropic_twoFormGraph σ, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
  have h1 : e₁ = bFieldGauge σ (e₁.1, 0) :=
    Prod.ext (by simp) (by simp [(mem_twoFormGraph_iff σ e₁).mp he₁])
  have h2 : e₂ = bFieldGauge σ (e₂.1, 0) :=
    Prod.ext (by simp) (by simp [(mem_twoFormGraph_iff σ e₂).mp he₂])
  rw [h1, h2, twistedDorfmanBracket_bFieldGauge, hHσ, mem_twoFormGraph_iff, bFieldGauge_fst,
    bFieldGauge_snd, twistedDorfmanBracket_fst, twistedDorfmanBracket_snd]
  simp

/-- The graph `twoFormGraph σ` of a closed smooth two-form `σ` is an untwisted Dirac subalgebra. -/
theorem isDiracSubalgebra_twoFormGraph_of_isClosed {σ : SmoothForm I M ℝ 2} (hσ : σ.IsClosed) :
    IsDiracSubalgebra (twoFormGraph σ) := by
  rw [isDiracSubalgebra_def]
  exact isTwistedDiracSubalgebra_twoFormGraph_of_add_mextDeriv_eq_zero <| by
    rw [zero_add, (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).mp hσ]

end CourantBracket

end CourantGeometry
