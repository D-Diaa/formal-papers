/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.EinsteinTensor
public import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.Discriminant
public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.SelfDual

import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Four-Dimensional Indefinite Hodge Star and Anti-Self-Dual Weyl Curvature

Four-dimensional Hodge duality on bivectors and lowered `(0, 4)` Weyl curvature tensors for
arbitrary nondegenerate symmetric bilinear forms (including Lorentzian `(3, 1)`, Riemannian
`(4, 0)`, and neutral `(2, 2)` signature), together with coordinate-jet characterizations on open
coordinate domains `U : TopologicalSpace.Opens (Fin 4 → ℝ)`.

## Main declarations

- `PseudoRiemannian.leviCivita4`: four-dimensional Levi-Civita permutation symbol, antisymmetry
  identities, and skew-contraction evaluation formulas.
- `PseudoRiemannian.metricVolumeEquiv`: normalized top-degree volume equivalence induced by a basis
  and a nondegenerate bilinear form, with `volumeDiscriminant_metricVolumeEquiv` (`+1` for
  positive Gram determinant, `-1` for negative Gram determinant).
- `PseudoRiemannian.bivectorHodgeStar`, `PseudoRiemannian.weylHodgeLeft`,
  `PseudoRiemannian.hodgeLeftJet`: left Hodge dual on bivectors, `(0, 4)` tensors, and
  coordinate-jet arrays, together with `weylHodgeLeft_basis_eq_hodgeLeftJet` and involution /
  skew-involution laws.
- `PseudoRiemannian.IsSelfDualWeyl`, `PseudoRiemannian.IsAntiSelfDualWeyl`,
  `PseudoRiemannian.isAntiSelfDualWeyl_trans_neg_iff`,
  `PseudoRiemannian.weylSelfDualPart`, `PseudoRiemannian.weylAntiSelfDualPart`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsSelfDualWeylAt`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsAntiSelfDualWeylAt`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isAntiSelfDualWeylAt_trans_neg_iff`,
  `TopologicalSpace.Opens.coordWeylOfJet`,
  `TopologicalSpace.Opens.isAntiSelfDualWeylAt_contMDiffNondegenerateMetricOfMatrix_iff`,
  `TopologicalSpace.Opens.isSelfDualWeylAt_contMDiffNondegenerateMetricOfMatrix_iff`.
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap Module exteriorPower
open scoped ContDiff Manifold Matrix

noncomputable section

namespace PseudoRiemannian

/-! ### 1. Four-Dimensional Levi-Civita Symbol -/

section LeviCivita4

/-- **Four-dimensional Levi-Civita symbol** `ε_{ijkl}` as the determinant of the standard basis
indicator matrix. -/
@[expose] def leviCivita4 (i j k l : Fin 4) : ℝ :=
  Matrix.det (Matrix.of fun r c : Fin 4 ↦ if ![i, j, k, l] c = r then 1 else 0)

/-- Definitional unfolding of `PseudoRiemannian.leviCivita4`. -/
theorem leviCivita4_def (i j k l : Fin 4) :
    leviCivita4 i j k l =
      Matrix.det (Matrix.of fun r c : Fin 4 ↦ if ![i, j, k, l] c = r then 1 else 0) :=
  rfl

/-- `leviCivita4` agrees with the top-degree basis wedge pairing on `⋀[R]^2 M`. -/
theorem exteriorPowerTopEquiv_wedge_bivector {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (i j k l : Fin 4) :
    b.exteriorPowerTopEquiv (wedge ℝ V 2 2 (b.bivector i j) (b.bivector k l)) =
      leviCivita4 i j k l := by
  rw [Module.Basis.bivector_def, Module.Basis.bivector_def, wedge_ιMulti,
    b.exteriorPowerTopEquiv_apply_ιMulti, b.det_apply, leviCivita4_def]
  refine congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)
  have hvec : Fin.append ![b i, b j] ![b k, b l] c = b (![i, j, k, l] c) := by
    fin_cases c <;> rfl
  rw [Matrix.of_apply, Module.Basis.toMatrix_apply, hvec, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- Swapping the last two indices negates `leviCivita4`. -/
theorem leviCivita4_swap_34 (i j a b : Fin 4) :
    leviCivita4 i j b a = -leviCivita4 i j a b := by
  rw [← exteriorPowerTopEquiv_wedge_bivector (Pi.basisFun ℝ (Fin 4)),
    ← exteriorPowerTopEquiv_wedge_bivector (Pi.basisFun ℝ (Fin 4)),
    Module.Basis.bivector_swap (Pi.basisFun ℝ (Fin 4)) a b, map_neg, map_neg]

/-- Swapping the first two indices negates `leviCivita4`. -/
theorem leviCivita4_swap_12 (i j a b : Fin 4) :
    leviCivita4 j i a b = -leviCivita4 i j a b := by
  rw [← exteriorPowerTopEquiv_wedge_bivector (Pi.basisFun ℝ (Fin 4)),
    ← exteriorPowerTopEquiv_wedge_bivector (Pi.basisFun ℝ (Fin 4)),
    Module.Basis.bivector_swap (Pi.basisFun ℝ (Fin 4)) i j, map_neg, LinearMap.neg_apply, map_neg]

/-- Repeated first two indices make `leviCivita4` vanish. -/
@[simp]
theorem leviCivita4_self_12 (i a b : Fin 4) : leviCivita4 i i a b = 0 := by
  rw [← exteriorPowerTopEquiv_wedge_bivector (Pi.basisFun ℝ (Fin 4)),
    Module.Basis.bivector_self, LinearMap.map_zero₂, map_zero]

/-- Repeated last two indices make `leviCivita4` vanish. -/
@[simp]
theorem leviCivita4_self_34 (i j a : Fin 4) : leviCivita4 i j a a = 0 := by
  rw [← exteriorPowerTopEquiv_wedge_bivector (Pi.basisFun ℝ (Fin 4)),
    Module.Basis.bivector_self, map_zero, map_zero]

private lemma bivectorCoord_sum_helper (b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ))
    (k l : Fin 4) (c01 c02 c03 c12 c13 c23 : ℝ) :
    c01 * b.bivectorCoord 2 3 (by decide) (b.bivector k l) -
      c02 * b.bivectorCoord 1 3 (by decide) (b.bivector k l) +
      c03 * b.bivectorCoord 1 2 (by decide) (b.bivector k l) +
      c12 * b.bivectorCoord 0 3 (by decide) (b.bivector k l) -
      c13 * b.bivectorCoord 0 2 (by decide) (b.bivector k l) +
      c23 * b.bivectorCoord 0 1 (by decide) (b.bivector k l) =
      if k = 2 ∧ l = 3 then c01 else if k = 3 ∧ l = 2 then -c01
      else if k = 1 ∧ l = 3 then -c02 else if k = 3 ∧ l = 1 then c02
      else if k = 1 ∧ l = 2 then c03 else if k = 2 ∧ l = 1 then -c03
      else if k = 0 ∧ l = 3 then c12 else if k = 3 ∧ l = 0 then -c12
      else if k = 0 ∧ l = 2 then -c13 else if k = 2 ∧ l = 0 then c13
      else if k = 0 ∧ l = 1 then c23 else if k = 1 ∧ l = 0 then -c23
      else 0 := by
  fin_cases k <;> fin_cases l <;> simp [Module.Basis.bivectorCoord_bivector]

/-- Explicit evaluation of `leviCivita4` via `bivectorCoord`. -/
theorem leviCivita4_eq_bivectorCoord (i j a b : Fin 4) :
    leviCivita4 i j a b =
      (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 1 (by decide)
          ((Pi.basisFun ℝ (Fin 4)).bivector i j) *
          (Pi.basisFun ℝ (Fin 4)).bivectorCoord 2 3 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector a b) -
        (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 2 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector i j) *
          (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 3 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector a b) +
        (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 3 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector i j) *
          (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 2 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector a b) +
        (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 2 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector i j) *
          (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 3 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector a b) -
        (Pi.basisFun ℝ (Fin 4)).bivectorCoord 1 3 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector i j) *
          (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 2 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector a b) +
        (Pi.basisFun ℝ (Fin 4)).bivectorCoord 2 3 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector i j) *
          (Pi.basisFun ℝ (Fin 4)).bivectorCoord 0 1 (by decide)
            ((Pi.basisFun ℝ (Fin 4)).bivector a b) := by
  rw [← exteriorPowerTopEquiv_wedge_bivector (Pi.basisFun ℝ (Fin 4)),
    Module.Basis.exteriorPowerTopEquiv_wedge]

/-- Contraction of `leviCivita4` against a skew-symmetric array `F` (`F a b = -F b a`) at fixed
`(i, j)` evaluates to the complementary pair entry. -/
theorem sum_leviCivita4_mul_skew {F : Fin 4 → Fin 4 → ℝ} (hF : ∀ a b, F a b = -F b a) :
    (∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 0 1 a b * F a b = 2 * F 2 3) ∧
    (∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 0 2 a b * F a b = -2 * F 1 3) ∧
    (∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 0 3 a b * F a b = 2 * F 1 2) ∧
    (∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 1 2 a b * F a b = 2 * F 0 3) ∧
    (∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 1 3 a b * F a b = -2 * F 0 2) ∧
    (∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 2 3 a b * F a b = 2 * F 0 1) := by
  have h32 : F 3 2 = -F 2 3 := hF 3 2
  have h31 : F 3 1 = -F 1 3 := hF 3 1
  have h21 : F 2 1 = -F 1 2 := hF 2 1
  have h30 : F 3 0 = -F 0 3 := hF 3 0
  have h20 : F 2 0 = -F 0 2 := hF 2 0
  have h10 : F 1 0 = -F 0 1 := hF 1 0
  simp only [leviCivita4_eq_bivectorCoord, Module.Basis.bivectorCoord_bivector,
    Fin.isValue, Fin.reduceEq, Fin.sum_univ_four, and_self, and_false, false_and, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

end LeviCivita4

/-! ### 2. Normalized Metric Volume Equivalence and Discriminant -/

section MetricVolume

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma unitVolumeEquiv_wedge (b : Module.Basis (Fin 4) ℝ V)
    (h22 : 2 + 2 = Module.finrank ℝ V) (x y : ⋀[ℝ]^2 V) :
    wedgePairing ((LinearEquiv.ofEq _ _ (by simp [Module.finrank_eq_card_basis b])).trans
        b.exteriorPowerTopEquiv) h22 x y =
      b.exteriorPowerTopEquiv (wedge ℝ V 2 2 x y) := by
  let z : ⋀[ℝ]^(Module.finrank ℝ V) V :=
    ⟨(x : ExteriorAlgebra ℝ V) * y, h22 ▸ SetLike.mul_mem_graded x.2 y.2⟩
  rw [wedgePairing_apply_eq_of_coe_mul_eq _ h22 x y z rfl]
  dsimp
  congr 1

/-- **Normalized metric volume equivalence** `vol_{B, b} : ⋀[ℝ]^(finrank ℝ V) V ≃ₗ[ℝ] ℝ`
associated to a nondegenerate bilinear form `B` and a basis `b : Basis (Fin 4) ℝ V`, scaled so
that `vol(b₀ ∧ b₁ ∧ b₂ ∧ b₃) = √|det G|` where `G = B.toMatrix b`. -/
@[expose] def metricVolumeEquiv (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (b : Module.Basis (Fin 4) ℝ V) : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ :=
  let hdet : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB
  ((LinearEquiv.ofEq _ _ (by simp [Module.finrank_eq_card_basis b])).trans
    b.exteriorPowerTopEquiv).trans
    (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|)
      (Real.sqrt_ne_zero'.2 (abs_pos.2 hdet)))

/-- Definitional unfolding of `PseudoRiemannian.metricVolumeEquiv`. -/
theorem metricVolumeEquiv_def (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (b : Module.Basis (Fin 4) ℝ V) :
    metricVolumeEquiv B hB b =
      ((LinearEquiv.ofEq _ _ (by simp [Module.finrank_eq_card_basis b])).trans
        b.exteriorPowerTopEquiv).trans
        (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|)
          (Real.sqrt_ne_zero'.2
            (abs_pos.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB)))) :=
  rfl

/-- Evaluating `wedgePairing (metricVolumeEquiv B hB b)` on bivectors `x, y : ⋀[ℝ]^2 V` equals
`√|det G| * b.exteriorPowerTopEquiv (x ∧ y)`. -/
theorem wedgePairing_metricVolumeEquiv (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (b : Module.Basis (Fin 4) ℝ V) (h22 : 2 + 2 = Module.finrank ℝ V) (x y : ⋀[ℝ]^2 V) :
    wedgePairing (metricVolumeEquiv B hB b) h22 x y =
      Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det| *
        b.exteriorPowerTopEquiv (wedge ℝ V 2 2 x y) := by
  let u : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ :=
    (LinearEquiv.ofEq _ _ (by simp [Module.finrank_eq_card_basis b])).trans b.exteriorPowerTopEquiv
  let z : ⋀[ℝ]^(Module.finrank ℝ V) V :=
    ⟨(x : ExteriorAlgebra ℝ V) * y, h22 ▸ SetLike.mul_mem_graded x.2 y.2⟩
  rw [wedgePairing_apply_eq_of_coe_mul_eq (metricVolumeEquiv B hB b) h22 x y z rfl,
    ← unitVolumeEquiv_wedge b h22 x y,
    wedgePairing_apply_eq_of_coe_mul_eq u h22 x y z rfl]
  simp only [metricVolumeEquiv_def, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
    smul_eq_mul, u]

/-- The volume discriminant of `metricVolumeEquiv B hB b` is `±1` according to the sign of the
Gram determinant `det(B.toMatrix b)`: `+1` when `det > 0` (Riemannian `(4,0)` or split `(2,2)`
signature) and `-1` when `det < 0` (Lorentzian `(3,1)` or `(1,3)` signature). -/
theorem volumeDiscriminant_metricVolumeEquiv (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (b : Module.Basis (Fin 4) ℝ V) :
    volumeDiscriminant B (metricVolumeEquiv B hB b) =
      if 0 < (LinearMap.BilinForm.toMatrix b B).det then 1 else -1 := by
  have h4 : Module.finrank ℝ V = 4 := by simp [Module.finrank_eq_card_basis b]
  have hdet : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB
  let c : ℝ := Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|
  have hc_pos : 0 < c := Real.sqrt_pos.2 (abs_pos.2 hdet)
  have hc_sq : c * c = |(LinearMap.BilinForm.toMatrix b B).det| := Real.mul_self_sqrt (abs_nonneg _)
  have hsymm1 :
      ((metricVolumeEquiv B hB b).symm 1 : ⋀[ℝ]^(Module.finrank ℝ V) V) =
        c⁻¹ • ιMulti ℝ (Module.finrank ℝ V) (b ∘ finCongr h4) := by
    apply (metricVolumeEquiv B hB b).injective
    rw [LinearEquiv.apply_symm_apply, map_smul]
    have hunit :
        ((LinearEquiv.ofEq _ _ (by simp [Module.finrank_eq_card_basis b])).trans
            b.exteriorPowerTopEquiv)
          (ιMulti ℝ (Module.finrank ℝ V) (b ∘ finCongr h4)) = 1 := by
      have hcast :
          (LinearEquiv.ofEq (⋀[ℝ]^(Module.finrank ℝ V) V) (⋀[ℝ]^4 V)
              (congrArg (fun m ↦ ⋀[ℝ]^m V) h4))
            (ιMulti ℝ (Module.finrank ℝ V) (b ∘ finCongr h4)) =
            ιMulti ℝ 4 ⇑b := by
        apply Subtype.ext
        have hrec : ∀ {d e : ℕ} (h : d = e) (w : ⋀[ℝ]^d V) (w' : ⋀[ℝ]^e V),
            (w : ExteriorAlgebra ℝ V) = w' →
              (LinearEquiv.ofEq (⋀[ℝ]^d V) (⋀[ℝ]^e V) (congrArg (fun m ↦ ⋀[ℝ]^m V) h) w :
                ExteriorAlgebra ℝ V) = w' := by
          rintro d e rfl w w' hww'
          exact hww'
        refine hrec h4 _ _ ?_
        have hcomp : ∀ {d e : ℕ} (h : d = e) (f : Fin d → V) (g : Fin e → V),
            (∀ k, f k = g (finCongr h k)) →
              (ιMulti ℝ d f : ExteriorAlgebra ℝ V) = ιMulti ℝ e g := by
          rintro d e rfl f g hfg
          have hfn : f = g := funext hfg
          rw [hfn]
        exact hcomp h4 (b ∘ finCongr h4) ⇑b fun _ ↦ rfl
      dsimp only [LinearEquiv.trans_apply]
      rw [hcast, b.exteriorPowerTopEquiv_apply_ιMulti, b.det_self]
    simp only [metricVolumeEquiv_def, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
      hunit, smul_eq_mul, mul_one, inv_mul_cancel₀ hc_pos.ne', c]
  simp only [volumeDiscriminant_def, hsymm1, map_smul, LinearMap.smul_apply, smul_eq_mul,
    B.exteriorPower_ιMulti_ιMulti]
  have hmatdet :
      (Matrix.of fun i j : Fin (Module.finrank ℝ V) ↦
          B (b (finCongr h4 i)) (b (finCongr h4 j))).det =
        (LinearMap.BilinForm.toMatrix b B).det := by
    have hre := Matrix.det_reindex_self (finCongr h4).symm (LinearMap.BilinForm.toMatrix b B)
    exact (congrArg Matrix.det (Matrix.ext fun i j ↦ by simp [Matrix.reindex_apply])).trans
      hre
  rw [show (Matrix.of fun i j : Fin (Module.finrank ℝ V) ↦
      B ((b ∘ finCongr h4) i) ((b ∘ finCongr h4) j)) =
      Matrix.of fun i j : Fin (Module.finrank ℝ V) ↦
        B (b (finCongr h4 i)) (b (finCongr h4 j)) from rfl, hmatdet]
  have hmul_inv : c⁻¹ * (c⁻¹ * (LinearMap.BilinForm.toMatrix b B).det) =
      |(LinearMap.BilinForm.toMatrix b B).det|⁻¹ * (LinearMap.BilinForm.toMatrix b B).det := by
    rw [← mul_assoc, ← mul_inv, hc_sq]
  rw [hmul_inv]
  split_ifs with h
  · rw [abs_of_pos h, inv_mul_cancel₀ h.ne']
  · have hneg : (LinearMap.BilinForm.toMatrix b B).det < 0 := lt_of_le_of_ne (not_lt.mp h) hdet
    rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne]

/-- `metricVolumeEquiv B hB b` has unit discriminant `+1` iff `0 < det(B.toMatrix b)`. -/
theorem volumeDiscriminant_metricVolumeEquiv_eq_one_iff (B : LinearMap.BilinForm ℝ V)
    (hB : B.Nondegenerate) (b : Module.Basis (Fin 4) ℝ V) :
    volumeDiscriminant B (metricVolumeEquiv B hB b) = 1 ↔
      0 < (LinearMap.BilinForm.toMatrix b B).det := by
  rw [volumeDiscriminant_metricVolumeEquiv]
  split_ifs with h <;> simp [h]; norm_num

end MetricVolume

/-! ### 3. Left Hodge Star on Bivectors and Weyl `(0, 4)` Tensors -/

section BivectorAndWeylHodge

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

/-- **Bivector Hodge star** `⋆₂ : ⋀[ℝ]^2 V ≃ₗ[ℝ] ⋀[ℝ]^2 V` on a `4`-dimensional space
with nondegenerate bilinear form `B` and top-degree volume equivalence `vol`. -/
@[expose] def bivectorHodgeStar (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4) :
    ⋀[ℝ]^2 V ≃ₗ[ℝ] ⋀[ℝ]^2 V :=
  exteriorPower.hodgeStar B (show Function.Bijective ⇑B from (B.toDual hB).bijective) vol
    ((by decide : 2 + 2 = 4).trans h4.symm)

/-- Definitional unfolding of `PseudoRiemannian.bivectorHodgeStar`. -/
theorem bivectorHodgeStar_def (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4) :
    bivectorHodgeStar B hB vol h4 =
      exteriorPower.hodgeStar B (show Function.Bijective ⇑B from (B.toDual hB).bijective) vol
        ((by decide : 2 + 2 = 4).trans h4.symm) :=
  rfl

/-- Double Hodge star on `⋀[ℝ]^2 V` scaled by `volumeDiscriminant B vol`. -/
theorem volumeDiscriminant_smul_bivectorHodgeStar_bivectorHodgeStar
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (hS : B.IsSymm)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4) (x : ⋀[ℝ]^2 V) :
    volumeDiscriminant B vol •
        bivectorHodgeStar B hB vol h4 (bivectorHodgeStar B hB vol h4 x) = x := by
  have h := volumeDiscriminant_smul_hodgeStar_hodgeStar (B := B)
    (show Function.Bijective ⇑B from (B.toDual hB).bijective)
    (⟨fun u v ↦ hS.eq u v⟩ : LinearMap.IsSymm B) vol
    ((by decide : 2 + 2 = 4).trans h4.symm) ((by decide : 2 + 2 = 4).trans h4.symm) x
  norm_num at h
  exact h

/-- Explicit basis expansion of `bivectorHodgeStar` for `vol = metricVolumeEquiv B hB b`. -/
theorem bivectorHodgeStar_bivector_basis (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (b : Module.Basis (Fin 4) ℝ V) (i j : Fin 4) :
    let h4 : Module.finrank ℝ V = 4 := by simp [Module.finrank_eq_card_basis b]
    bivectorHodgeStar B hB (metricVolumeEquiv B hB b) h4 (b.bivector i j) =
      ((1 / 2 : ℝ) * Real.sqrt |(LinearMap.BilinForm.toMatrix b B).det|) •
        ∑ a : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (leviCivita4 i j a c * (LinearMap.BilinForm.toMatrix b B)⁻¹ a p *
            (LinearMap.BilinForm.toMatrix b B)⁻¹ c q) • b.bivector p q := by
  intro h4
  set G : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.BilinForm.toMatrix b B
  let h22 : 2 + 2 = Module.finrank ℝ V := (by decide : 2 + 2 = 4).trans h4.symm
  have hG_unit : IsUnit G.det :=
    isUnit_iff_ne_zero.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB)
  have hG_inv_mul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_unit
  apply (B.bijective_exteriorPower 2
    (show Function.Bijective ⇑B from (B.toDual hB).bijective)).injective
  rw [bivectorHodgeStar_def]
  refine (b.exteriorPower 2).ext fun s ↦ ?_
  have hs_pair (r s' : Fin 4) :
      B.exteriorPower 2
          (exteriorPower.hodgeStar B (show Function.Bijective ⇑B from (B.toDual hB).bijective)
            (metricVolumeEquiv B hB b) h22 (b.bivector i j))
          (b.bivector r s') =
        B.exteriorPower 2
          (((1 / 2 : ℝ) * Real.sqrt |G.det|) •
            ∑ a : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
              (leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q) • b.bivector p q)
          (b.bivector r s') := by
    rw [exteriorPower_hodgeStar_apply, wedgePairing_metricVolumeEquiv,
      exteriorPowerTopEquiv_wedge_bivector]
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    have hbpq (p q : Fin 4) :
        B.exteriorPower 2 (b.bivector p q) (b.bivector r s') =
          G p r * G q s' - G p s' * G q r := by
      rw [Module.Basis.bivector_def, Module.Basis.bivector_def, B.exteriorPower_ιMulti_ιMulti,
        Matrix.det_fin_two]
      simp [G, LinearMap.BilinForm.toMatrix_apply]
    simp_rw [hbpq, mul_sub]
    have hsum1 :
        (∑ a : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p r * G q s')) =
          leviCivita4 i j r s' := by
      have hp_sum (a c q : Fin 4) :
          (∑ p : Fin 4, leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p r * G q s')) =
            leviCivita4 i j a c * G⁻¹ c q * G q s' * (∑ p : Fin 4, G⁻¹ a p * G p r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      have hInv (u v : Fin 4) : (∑ p : Fin 4, G⁻¹ u p * G p v) = if u = v then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hG_inv_mul u) v
      calc
        (∑ a : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p r * G q s'))
            = ∑ a : Fin 4, ∑ c : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
                leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p r * G q s') := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
                Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ c : Fin 4, ∑ q : Fin 4,
              leviCivita4 i j a c * G⁻¹ c q * G q s' * (if a = r then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
              Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hp_sum, hInv]
        _ = ∑ a : Fin 4, ∑ c : Fin 4,
              leviCivita4 i j a c * (if c = s' then 1 else 0) * (if a = r then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases har : a = r
            · have hmul : (∑ q : Fin 4, leviCivita4 i j a c * G⁻¹ c q * G q s' *
                  (if a = r then 1 else 0)) =
                  leviCivita4 i j a c * ∑ q : Fin 4, G⁻¹ c q * G q s' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ ↦ by simp only [har, ↓reduceIte]; ring
              rw [hmul, hInv]
              simp [har]
            · have hzero : (∑ q : Fin 4, leviCivita4 i j a c * G⁻¹ c q * G q s' *
                  (if a = r then 1 else 0)) = 0 :=
                Finset.sum_eq_zero fun q _ ↦ by simp [har]
              rw [hzero]
              simp [har]
        _ = leviCivita4 i j r s' := by simp
    have hsum2 :
        (∑ a : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p s' * G q r)) =
          -leviCivita4 i j r s' := by
      have hp_sum (a c q : Fin 4) :
          (∑ p : Fin 4, leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p s' * G q r)) =
            leviCivita4 i j a c * G⁻¹ c q * G q r * (∑ p : Fin 4, G⁻¹ a p * G p s') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      have hInv (u v : Fin 4) : (∑ p : Fin 4, G⁻¹ u p * G p v) = if u = v then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hG_inv_mul u) v
      calc
        (∑ a : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p s' * G q r))
            = ∑ a : Fin 4, ∑ c : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
                leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p s' * G q r) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
                Finset.sum_comm
        _ = ∑ a : Fin 4, ∑ c : Fin 4, ∑ q : Fin 4,
              leviCivita4 i j a c * G⁻¹ c q * G q r * (if a = s' then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
              Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hp_sum, hInv]
        _ = ∑ a : Fin 4, ∑ c : Fin 4,
              leviCivita4 i j a c * (if c = r then 1 else 0) * (if a = s' then 1 else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            by_cases has : a = s'
            · have hmul : (∑ q : Fin 4, leviCivita4 i j a c * G⁻¹ c q * G q r *
                  (if a = s' then 1 else 0)) =
                  leviCivita4 i j a c * ∑ q : Fin 4, G⁻¹ c q * G q r := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ ↦ by simp only [has, ↓reduceIte]; ring
              rw [hmul, hInv]
              simp [has]
            · have hzero : (∑ q : Fin 4, leviCivita4 i j a c * G⁻¹ c q * G q r *
                  (if a = s' then 1 else 0)) = 0 :=
                Finset.sum_eq_zero fun q _ ↦ by simp [has]
              rw [hzero]
              simp [has]
        _ = leviCivita4 i j s' r := by simp
        _ = -leviCivita4 i j r s' := leviCivita4_swap_34 i j r s'
    have hsplit :
        (∑ a : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            (leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p r * G q s') -
              leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p s' * G q r))) =
          (∑ a : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p r * G q s')) -
          (∑ a : Fin 4, ∑ c : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            leviCivita4 i j a c * G⁻¹ a p * G⁻¹ c q * (G p s' * G q r)) := by
      simp only [Finset.sum_sub_distrib]
    rw [hsplit, hsum1, hsum2]
    ring
  have hs_mem :
      ∃ r s' : Fin 4, r < s' ∧ b.exteriorPower 2 s = b.bivector r s' := by
    let e := Set.powersetCard.ofFinEmbEquiv.symm s
    have hlt : e 0 < e 1 := e.strictMono (by decide)
    refine ⟨e 0, e 1, hlt, ?_⟩
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Module.Basis.bivector_def]
    congr 1
    ext k
    fin_cases k <;> rfl
  obtain ⟨r, s', _, hrs⟩ := hs_mem
  rw [hrs]
  exact hs_pair r s'

private def skewFirstPair (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    AlternatingMap ℝ V (V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Fin 2) where
  toFun v := (1 / 2 : ℝ) • (W (v 0) (v 1) - W (v 1) (v 0))
  map_update_add' := fun m i x y ↦ by
    fin_cases i
    · ext k l; simp [Function.update]; ring
    · ext k l; simp [Function.update]; ring
  map_update_smul' := fun m i c x ↦ by
    fin_cases i
    · ext k l; simp [Function.update]; ring
    · ext k l; simp [Function.update]; ring
  map_eq_zero_of_eq' := fun v i j hv hij ↦ by
    have hij' : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp_all
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hv]

omit [Module.Finite ℝ V] in
private lemma skewFirstPair_apply (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    skewFirstPair W ![u, v] = (1 / 2 : ℝ) • (W u v - W v u) :=
  rfl

omit [Module.Finite ℝ V] in
private lemma skewFirstPair_apply_of_skew (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hW : ∀ u v k l, W u v k l = -W v u k l) (u v : V) :
    skewFirstPair W ![u, v] = W u v := by
  ext k l
  simp only [skewFirstPair_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    hW v u k l, sub_neg_eq_add]
  ring

private def liftFirstPair (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ⋀[ℝ]^2 V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  alternatingMapLinearEquiv (skewFirstPair W)

omit [Module.Finite ℝ V] in
private lemma liftFirstPair_ιMulti (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) :
    liftFirstPair W (ιMulti ℝ 2 ![u, v]) = (1 / 2 : ℝ) • (W u v - W v u) := by
  rw [liftFirstPair, alternatingMapLinearEquiv_apply_ιMulti, skewFirstPair_apply]

/-- **Left Hodge dual of a `(0, 4)` tensor** `W` in dimension `4`: acts on `(u, v, k, l)` by
applying `bivectorHodgeStar` to `u ∧ v` in the first two slots (after skew-symmetrizing). -/
def weylHodgeLeft (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ liftFirstPair W (bivectorHodgeStar B hB vol h4 (ιMulti ℝ 2 ![u, v])))
    (fun u₁ u₂ v ↦ by
      have hup (x : V) : Function.update ![u₁, v] 0 x = ![x, v] := by
        ext k; fin_cases k <;> rfl
      have hadd : ιMulti ℝ 2 ![u₁ + u₂, v] = ιMulti ℝ 2 ![u₁, v] + ιMulti ℝ 2 ![u₂, v] := by
        simpa [hup] using (ιMulti ℝ 2).map_update_add ![u₁, v] 0 u₁ u₂
      rw [hadd, map_add, map_add])
    (fun c u v ↦ by
      have hup (x : V) : Function.update ![u, v] 0 x = ![x, v] := by
        ext k; fin_cases k <;> rfl
      have hsm : ιMulti ℝ 2 ![c • u, v] = c • ιMulti ℝ 2 ![u, v] := by
        simpa [hup] using (ιMulti ℝ 2).map_update_smul ![u, v] 0 c u
      rw [hsm, map_smul, map_smul])
    (fun u v₁ v₂ ↦ by
      have hup (x : V) : Function.update ![u, v₁] 1 x = ![u, x] := by
        ext k; fin_cases k <;> rfl
      have hadd : ιMulti ℝ 2 ![u, v₁ + v₂] = ιMulti ℝ 2 ![u, v₁] + ιMulti ℝ 2 ![u, v₂] := by
        simpa [hup] using (ιMulti ℝ 2).map_update_add ![u, v₁] 1 v₁ v₂
      rw [hadd, map_add, map_add])
    (fun c u v ↦ by
      have hup (x : V) : Function.update ![u, v] 1 x = ![u, x] := by
        ext k; fin_cases k <;> rfl
      have hsm : ιMulti ℝ 2 ![u, c • v] = c • ιMulti ℝ 2 ![u, v] := by
        simpa [hup] using (ιMulti ℝ 2).map_update_smul ![u, v] 1 c v
      rw [hsm, map_smul, map_smul])

private lemma weylHodgeLeft_apply (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v k l : V) :
    weylHodgeLeft B hB vol h4 W u v k l =
      liftFirstPair W (bivectorHodgeStar B hB vol h4 (ιMulti ℝ 2 ![u, v])) k l :=
  rfl

/-- `weylHodgeLeft` is always antisymmetric in its first two slots. -/
theorem weylHodgeLeft_antisymm_first (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v k l : V) :
    weylHodgeLeft B hB vol h4 W u v k l = -weylHodgeLeft B hB vol h4 W v u k l := by
  have hswap : ιMulti ℝ 2 ![v, u] = -ιMulti ℝ 2 ![u, v] := by
    have hs : (![v, u] : Fin 2 → V) = ![u, v] ∘ Equiv.swap 0 1 := by
      ext m; fin_cases m <;> rfl
    rw [hs, AlternatingMap.map_swap (ιMulti ℝ 2) ![u, v] (by decide)]
  rw [weylHodgeLeft_apply, weylHodgeLeft_apply, hswap, map_neg, map_neg, LinearMap.neg_apply,
    LinearMap.neg_apply, neg_neg]

/-- `weylHodgeLeft` commutes with negation of the `(0, 4)` tensor. -/
@[simp]
theorem weylHodgeLeft_neg (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylHodgeLeft B hB vol h4 (-W) = -weylHodgeLeft B hB vol h4 W := by
  have hskew : skewFirstPair (-W) = -skewFirstPair W := by
    refine AlternatingMap.ext fun v ↦ ?_
    ext k l
    change (1 / 2 : ℝ) * (-W (v 0) (v 1) k l - -W (v 1) (v 0) k l) =
      -((1 / 2 : ℝ) * (W (v 0) (v 1) k l - W (v 1) (v 0) k l))
    ring
  have hlift : liftFirstPair (-W) = -liftFirstPair W := by
    simp only [liftFirstPair, hskew, map_neg]
  ext u v k l
  simp only [weylHodgeLeft_apply, hlift, LinearMap.neg_apply]

/-- **Scaled involution law** for `weylHodgeLeft`: for any `(0, 4)` tensor `W` antisymmetric in
its first two slots, `volumeDiscriminant B vol • ⋆(⋆W) = W`. -/
theorem volumeDiscriminant_smul_weylHodgeLeft_weylHodgeLeft (B : LinearMap.BilinForm ℝ V)
    (hB : B.Nondegenerate) (hS : B.IsSymm) (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (h4 : Module.finrank ℝ V = 4) (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hW : ∀ u v k l, W u v k l = -W v u k l) :
    volumeDiscriminant B vol •
        weylHodgeLeft B hB vol h4 (weylHodgeLeft B hB vol h4 W) = W := by
  ext u v k l
  have hlift : liftFirstPair (weylHodgeLeft B hB vol h4 W) =
      (liftFirstPair W).comp (bivectorHodgeStar B hB vol h4).toLinearMap := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m ↦ ?_)
    have hm : ιMulti ℝ 2 m = ιMulti ℝ 2 ![m 0, m 1] := by
      congr 1; ext i; fin_cases i <;> rfl
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      hm, liftFirstPair_ιMulti]
    ext a b
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      weylHodgeLeft_antisymm_first B hB vol h4 W (m 1) (m 0) a b, sub_neg_eq_add]
    rw [weylHodgeLeft_apply]
    ring
  simp only [LinearMap.smul_apply, smul_eq_mul, weylHodgeLeft_apply, hlift, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [← smul_eq_mul, ← LinearMap.smul_apply, ← LinearMap.smul_apply, ← map_smul,
    volumeDiscriminant_smul_bivectorHodgeStar_bivectorHodgeStar B hB hS vol h4,
    liftFirstPair_ιMulti]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hW v u k l, sub_neg_eq_add]
  ring

/-- When `volumeDiscriminant B vol = 1` (e.g. Riemannian `(4, 0)` or split `(2, 2)` signature),
`weylHodgeLeft` is an involution on first-pair-antisymmetric tensors. -/
theorem weylHodgeLeft_weylHodgeLeft (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (hS : B.IsSymm) (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (h4 : Module.finrank ℝ V = 4) (hΔ : volumeDiscriminant B vol = 1)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hW : ∀ u v k l, W u v k l = -W v u k l) :
    weylHodgeLeft B hB vol h4 (weylHodgeLeft B hB vol h4 W) = W := by
  simpa [hΔ] using
    volumeDiscriminant_smul_weylHodgeLeft_weylHodgeLeft B hB hS vol h4 W hW

/-- A `(0, 4)` tensor `W` is **self-dual** with respect to `(B, vol)` if `⋆W = W`. -/
@[expose] def IsSelfDualWeyl (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  weylHodgeLeft B hB vol h4 W = W

/-- A `(0, 4)` tensor `W` is **anti-self-dual** with respect to `(B, vol)` if `⋆W = -W`. -/
@[expose] def IsAntiSelfDualWeyl (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  weylHodgeLeft B hB vol h4 W = -W

/-- **Self-dual part** `W⁺ = (1 / 2) • (W + ⋆W)` of a `(0, 4)` tensor `W`. -/
@[expose] def weylSelfDualPart (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (W + weylHodgeLeft B hB vol h4 W)

/-- **Anti-self-dual part** `W⁻ = (1 / 2) • (W - ⋆W)` of a `(0, 4)` tensor `W`. -/
@[expose] def weylAntiSelfDualPart (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (W - weylHodgeLeft B hB vol h4 W)

/-- Decomposition `W⁺ + W⁻ = W`. -/
theorem weylSelfDualPart_add_weylAntiSelfDualPart (B : LinearMap.BilinForm ℝ V)
    (hB : B.Nondegenerate) (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (h4 : Module.finrank ℝ V = 4) (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylSelfDualPart B hB vol h4 W + weylAntiSelfDualPart B hB vol h4 W = W := by
  ext u v k l
  simp only [weylSelfDualPart, weylAntiSelfDualPart, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul]
  ring

/-- `W` is anti-self-dual iff its self-dual part `W⁺` vanishes. -/
theorem isAntiSelfDualWeyl_iff_weylSelfDualPart_eq_zero (B : LinearMap.BilinForm ℝ V)
    (hB : B.Nondegenerate) (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (h4 : Module.finrank ℝ V = 4) (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsAntiSelfDualWeyl B hB vol h4 W ↔ weylSelfDualPart B hB vol h4 W = 0 := by
  rw [IsAntiSelfDualWeyl, weylSelfDualPart]
  constructor
  · intro h
    ext u v k l
    have hev := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun h u) v) k) l
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.zero_apply, smul_eq_mul] at hev ⊢
    linarith
  · intro h
    ext u v k l
    have hev := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun h u) v) k) l
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.zero_apply, smul_eq_mul] at hev ⊢
    linarith

/-- `W` is self-dual iff its anti-self-dual part `W⁻` vanishes. -/
theorem isSelfDualWeyl_iff_weylAntiSelfDualPart_eq_zero (B : LinearMap.BilinForm ℝ V)
    (hB : B.Nondegenerate) (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ)
    (h4 : Module.finrank ℝ V = 4) (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsSelfDualWeyl B hB vol h4 W ↔ weylAntiSelfDualPart B hB vol h4 W = 0 := by
  rw [IsSelfDualWeyl, weylAntiSelfDualPart]
  constructor
  · intro h
    ext u v k l
    have hev := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun h u) v) k) l
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      smul_eq_mul] at hev ⊢
    linarith
  · intro h
    ext u v k l
    have hev := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun h u) v) k) l
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      smul_eq_mul] at hev ⊢
    linarith

/-- The zero tensor is both self-dual and anti-self-dual. -/
theorem isAntiSelfDualWeyl_zero (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4) :
    IsAntiSelfDualWeyl B hB vol h4 0 := by
  rw [IsAntiSelfDualWeyl]
  ext u v k l
  rw [weylHodgeLeft_apply]
  have h0 : skewFirstPair (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) = 0 := by
    refine AlternatingMap.ext fun m ↦ ?_
    ext a b
    change (1 / 2 : ℝ) * (0 - 0) = 0
    ring
  simp [liftFirstPair, h0]

/-- Sharpness in Lorentzian `(3, 1)` signature (`volumeDiscriminant = -1`): over `ℝ`, an
anti-self-dual first-pair-skew `(0, 4)` tensor must vanish identically. -/
theorem eq_zero_of_isAntiSelfDualWeyl_of_volumeDiscriminant_eq_neg_one
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (hS : B.IsSymm)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (hΔ : volumeDiscriminant B vol = -1) (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hW : ∀ u v k l, W u v k l = -W v u k l) (hasd : IsAntiSelfDualWeyl B hB vol h4 W) :
    W = 0 := by
  have hsq := volumeDiscriminant_smul_weylHodgeLeft_weylHodgeLeft B hB hS vol h4 W hW
  have hasd' : weylHodgeLeft B hB vol h4 W = -W := hasd
  have hlhs : weylHodgeLeft B hB vol h4 (weylHodgeLeft B hB vol h4 W) = W := by
    rw [hasd', weylHodgeLeft_neg, hasd']
    ext u v k l
    simp
  ext u v k l
  have h0 := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
    (LinearMap.congr_fun hsq u) v) k) l
  rw [hΔ, hlhs] at h0
  simp only [LinearMap.smul_apply, smul_eq_mul] at h0
  simp only [LinearMap.zero_apply]
  linarith

/-- Reversing the orientation of `vol` negates `bivectorHodgeStar`. -/
theorem bivectorHodgeStar_trans_neg (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4) (x : ⋀[ℝ]^2 V) :
    bivectorHodgeStar B hB (vol.trans (LinearEquiv.neg ℝ)) h4 x =
      -bivectorHodgeStar B hB vol h4 x := by
  let h22 : 2 + 2 = Module.finrank ℝ V := (by decide : 2 + 2 = 4).trans h4.symm
  apply (B.bijective_exteriorPower 2
    (show Function.Bijective ⇑B from (B.toDual hB).bijective)).injective
  refine LinearMap.ext fun y ↦ ?_
  have hneg (u v : ⋀[ℝ]^2 V) :
      wedgePairing (vol.trans (LinearEquiv.neg ℝ)) h22 u v = -wedgePairing vol h22 u v := by
    let z : ⋀[ℝ]^(Module.finrank ℝ V) V :=
      ⟨(u : ExteriorAlgebra ℝ V) * v, h22 ▸ SetLike.mul_mem_graded u.2 v.2⟩
    rw [wedgePairing_apply_eq_of_coe_mul_eq (vol.trans (LinearEquiv.neg ℝ)) h22 u v z rfl,
      wedgePairing_apply_eq_of_coe_mul_eq vol h22 u v z rfl]
    rfl
  simp only [bivectorHodgeStar_def, exteriorPower_hodgeStar_apply, hneg, map_neg,
    LinearMap.neg_apply]

/-- Reversing the orientation of `vol` negates `weylHodgeLeft`. -/
theorem weylHodgeLeft_trans_neg (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylHodgeLeft B hB (vol.trans (LinearEquiv.neg ℝ)) h4 W =
      -weylHodgeLeft B hB vol h4 W := by
  ext u v k l
  simp only [weylHodgeLeft_apply, bivectorHodgeStar_trans_neg, map_neg, LinearMap.neg_apply]

/-- Orientation reversal swaps anti-self-duality and self-duality. -/
theorem isAntiSelfDualWeyl_trans_neg_iff (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (vol : ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ) (h4 : Module.finrank ℝ V = 4)
    (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsAntiSelfDualWeyl B hB (vol.trans (LinearEquiv.neg ℝ)) h4 W ↔
      IsSelfDualWeyl B hB vol h4 W := by
  rw [IsAntiSelfDualWeyl, IsSelfDualWeyl, weylHodgeLeft_trans_neg]
  exact ⟨fun h ↦ neg_injective h, fun h ↦ congrArg Neg.neg h⟩

end BivectorAndWeylHodge

/-! ### 4. Coordinate-Jet Left Hodge Dual and Basis Comparison -/

section HodgeLeftJet

/-- **Coordinate-jet left Hodge dual** on `Fin 4`:
`(⋆_g W)_{ijkl} = (1 / 2) √|det g| ∑_{a,b,c,d} ε_{ijab} g^{ac} g^{bd} W_{cdkl}`. -/
@[expose] def hodgeLeftJet (g : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k l : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt |g.det| *
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 i j a b * g⁻¹ a c * g⁻¹ b d * W c d k l

/-- Definitional unfolding of `PseudoRiemannian.hodgeLeftJet`. -/
theorem hodgeLeftJet_def (g : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k l : Fin 4) :
    hodgeLeftJet g W i j k l =
      (1 / 2 : ℝ) * Real.sqrt |g.det| *
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 i j a b * g⁻¹ a c * g⁻¹ b d * W c d k l :=
  rfl

/-- `hodgeLeftJet` is antisymmetric in its first two indices. -/
theorem hodgeLeftJet_swap_12 (g : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k l : Fin 4) :
    hodgeLeftJet g W j i k l = -hodgeLeftJet g W i j k l := by
  rw [hodgeLeftJet_def, hodgeLeftJet_def]
  simp_rw [leviCivita4_swap_12 i j, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- `hodgeLeftJet` vanishes on repeated first two indices. -/
@[simp]
theorem hodgeLeftJet_self_12 (g : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i k l : Fin 4) :
    hodgeLeftJet g W i i k l = 0 := by
  rw [hodgeLeftJet_def]
  simp

/-- Simplified complementary-pair formula for `hodgeLeftJet` when `W` is skew-symmetric in its
first two indices (`∀ c d, W c d k l = -W d c k l`). -/
theorem hodgeLeftJet_eq_paired_of_skew (g : Matrix (Fin 4) (Fin 4) ℝ)
    {W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (k l : Fin 4)
    (hW : ∀ c d : Fin 4, W c d k l = -W d c k l) :
    let F (a b : Fin 4) : ℝ := ∑ c : Fin 4, ∑ d : Fin 4, g⁻¹ a c * g⁻¹ b d * W c d k l
    (hodgeLeftJet g W 0 1 k l = Real.sqrt |g.det| * F 2 3) ∧
    (hodgeLeftJet g W 0 2 k l = -Real.sqrt |g.det| * F 1 3) ∧
    (hodgeLeftJet g W 0 3 k l = Real.sqrt |g.det| * F 1 2) ∧
    (hodgeLeftJet g W 1 2 k l = Real.sqrt |g.det| * F 0 3) ∧
    (hodgeLeftJet g W 1 3 k l = -Real.sqrt |g.det| * F 0 2) ∧
    (hodgeLeftJet g W 2 3 k l = Real.sqrt |g.det| * F 0 1) := by
  intro F
  have hF : ∀ a b : Fin 4, F a b = -F b a := fun a b ↦ by
    dsimp only [F]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hW c d]
    ring
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := sum_leviCivita4_mul_skew hF
  have hrw (i j : Fin 4) :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 i j a b * g⁻¹ a c * g⁻¹ b d * W c d k l) =
        ∑ a : Fin 4, ∑ b : Fin 4, leviCivita4 i j a b * F a b := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  simp only [hodgeLeftJet_def, hrw, h01, h02, h03, h12, h13, h23]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **Basis comparison**: in any `4`-element basis `b`, `(weylHodgeLeft B (metricVolumeEquiv B hB b)
W) (b i) (b j) (b k) (b l)` coincides with `hodgeLeftJet` on the Gram matrix `B.toMatrix b` and
tensor components `W(b _, b _, b _, b _)`, whenever `W` is skew-symmetric in its first two slots. -/
theorem weylHodgeLeft_basis_eq_hodgeLeftJet {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (b : Module.Basis (Fin 4) ℝ V) (W : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hW : ∀ u v k l, W u v k l = -W v u k l) (i j k l : Fin 4) :
    let h4 : Module.finrank ℝ V = 4 := by simp [Module.finrank_eq_card_basis b]
    weylHodgeLeft B hB (metricVolumeEquiv B hB b) h4 W (b i) (b j) (b k) (b l) =
      hodgeLeftJet (LinearMap.BilinForm.toMatrix b B)
        (fun p q r s ↦ W (b p) (b q) (b r) (b s)) i j k l := by
  intro h4
  rw [weylHodgeLeft_apply]
  change liftFirstPair W (bivectorHodgeStar B hB (metricVolumeEquiv B hB b) h4 (b.bivector i j))
      (b k) (b l) = _
  rw [bivectorHodgeStar_bivector_basis B hB b i j]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
    Module.Basis.bivector_def, liftFirstPair_ιMulti]
  have hsk (p q : Fin 4) :
      ((1 / 2 : ℝ) * (W (b p) (b q) (b k) (b l) - W (b q) (b p) (b k) (b l))) =
        W (b p) (b q) (b k) (b l) := by
    rw [hW (b q) (b p) (b k) (b l)]; ring
  rw [hodgeLeftJet_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hsk p q]

/-- Coordinate-jet predicate: `hodgeLeftJet g W = W`. -/
@[expose] def IsSelfDualWeylOfJet (g : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ i j k l : Fin 4, hodgeLeftJet g W i j k l = W i j k l

/-- Coordinate-jet predicate: `hodgeLeftJet g W = -W`. -/
@[expose] def IsAntiSelfDualWeylOfJet (g : Matrix (Fin 4) (Fin 4) ℝ)
    (W : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ i j k l : Fin 4, hodgeLeftJet g W i j k l = -W i j k l

end HodgeLeftJet

end PseudoRiemannian

/-! ### 5. Manifold-Level Anti-Self-Dual Weyl Curvature and Open-Domain Coordinate Bridges -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

open PseudoRiemannian

section ManifoldASD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Pointwise self-dual Weyl curvature** on a `4`-dimensional pseudo-Riemannian manifold `(M, g)`
relative to a top-degree volume equivalence `vol` at `x : M`. -/
@[expose] def IsSelfDualWeylAt (x : M)
    (vol : ⋀[ℝ]^(Module.finrank ℝ (TangentSpace I x)) (TangentSpace I x) ≃ₗ[ℝ] ℝ)
    (h4 : Module.finrank ℝ (TangentSpace I x) = 4) : Prop :=
  PseudoRiemannian.IsSelfDualWeyl (g x).toBilinForm (g.nondegenerate x) vol h4 (g.weylTensor cov x)

/-- **Pointwise anti-self-dual (ASD) Weyl curvature** on a `4`-dimensional pseudo-Riemannian
manifold `(M, g)` relative to a top-degree volume equivalence `vol` at `x : M`. -/
@[expose] def IsAntiSelfDualWeylAt (x : M)
    (vol : ⋀[ℝ]^(Module.finrank ℝ (TangentSpace I x)) (TangentSpace I x) ≃ₗ[ℝ] ℝ)
    (h4 : Module.finrank ℝ (TangentSpace I x) = 4) : Prop :=
  PseudoRiemannian.IsAntiSelfDualWeyl (g x).toBilinForm (g.nondegenerate x) vol h4
    (g.weylTensor cov x)

/-- Reversing the orientation of `vol` swaps pointwise ASD and SD Weyl curvature. -/
theorem isAntiSelfDualWeylAt_trans_neg_iff (x : M)
    (vol : ⋀[ℝ]^(Module.finrank ℝ (TangentSpace I x)) (TangentSpace I x) ≃ₗ[ℝ] ℝ)
    (h4 : Module.finrank ℝ (TangentSpace I x) = 4) :
    g.IsAntiSelfDualWeylAt cov x (vol.trans (LinearEquiv.neg ℝ)) h4 ↔
      g.IsSelfDualWeylAt cov x vol h4 :=
  PseudoRiemannian.isAntiSelfDualWeyl_trans_neg_iff (g x).toBilinForm (g.nondegenerate x) vol h4
    (g.weylTensor cov x)

/-- Every point at which the Weyl tensor vanishes (e.g. flat or conformally flat space) is both
self-dual and anti-self-dual. -/
theorem isAntiSelfDualWeylAt_of_weylTensor_eq_zero (x : M)
    (vol : ⋀[ℝ]^(Module.finrank ℝ (TangentSpace I x)) (TangentSpace I x) ≃ₗ[ℝ] ℝ)
    (h4 : Module.finrank ℝ (TangentSpace I x) = 4) (hw : g.weylTensor cov x = 0) :
    g.IsAntiSelfDualWeylAt cov x vol h4 := by
  rw [IsAntiSelfDualWeylAt, hw]
  exact PseudoRiemannian.isAntiSelfDualWeyl_zero _ _ _ _

end ManifoldASD

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace TopologicalSpace.Opens

open PseudoRiemannian TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

section OpensFourASD

variable {U : Opens (Fin 4 → ℝ)} {M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
  {hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U}
  {hsym : ∀ x ∈ U, (M x).IsSymm} {hdet : ∀ x ∈ U, (M x).det ≠ 0}
  {cov : CovariantDerivative 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ)
    (fun x : U ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Coordinate basis of `TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x` induced by the standard coordinate
frame on `U : Opens (Fin 4 → ℝ)`. -/
def coordTangentBasis (U : Opens (Fin 4 → ℝ)) (x : U) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).basisAt
    (Pi.basisFun ℝ (Fin 4))
    (FiberBundle.mem_baseSet_trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x)

/-- Pointwise evaluation of `coordTangentBasis U x i` as the standard coordinate local frame. -/
theorem coordTangentBasis_apply (U : Opens (Fin 4 → ℝ)) (x : U) (i : Fin 4) :
    coordTangentBasis U x i =
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).localFrame
        (Pi.basisFun ℝ (Fin 4)) i x :=
  ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x).localFrame_apply_of_mem_baseSet
    (Pi.basisFun ℝ (Fin 4))
    (FiberBundle.mem_baseSet_trivializationAt _ _ x)).symm

/-- Coordinate-jet Weyl curvature of a `4 × 4` matrix field `M` at `x : Fin 4 → ℝ`. -/
@[expose] def coordWeylOfJet (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  weylOfJet (M x)
    (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) x (Pi.single c 1))
    (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1))
      x (Pi.single m 1))

/-- Definitional unfolding of `TopologicalSpace.Opens.coordWeylOfJet`. -/
theorem coordWeylOfJet_def (M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) :
    coordWeylOfJet M x =
      weylOfJet (M x)
        (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) x (Pi.single c 1))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1))
          x (Pi.single m 1)) :=
  rfl

private lemma weylTensor_coordTangentBasis_eq
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) (p q r s : Fin 4) :
    (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).weylTensor cov x
        (coordTangentBasis U x p) (coordTangentBasis U x q)
        (coordTangentBasis U x r) (coordTangentBasis U x s) =
      coordWeylOfJet M (x : Fin 4 → ℝ) p q r s := by
  simp only [coordTangentBasis_apply, coordWeylOfJet_def]
  exact weylTensor_contMDiffNondegenerateMetricOfMatrix hcov x p q r s

private lemma weylHodgeLeft_coordTangentBasis_eq
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) (i j k l : Fin 4) :
    let g := contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet
    let b := coordTangentBasis U x
    let h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = 4 := by
      simp [Module.finrank_eq_card_basis b]
    weylHodgeLeft (g x).toBilinForm (g.nondegenerate x)
        (metricVolumeEquiv (g x).toBilinForm (g.nondegenerate x) b) h4
        (g.weylTensor cov x) (b i) (b j) (b k) (b l) =
      hodgeLeftJet (M (x : Fin 4 → ℝ)) (coordWeylOfJet M (x : Fin 4 → ℝ)) i j k l := by
  intro g b h4
  have hGram : LinearMap.BilinForm.toMatrix b (g x).toBilinForm = M (x : Fin 4 → ℝ) := by
    ext p q
    dsimp only [g, b]
    simp only [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
      coordTangentBasis_apply]
    exact contMDiffNondegenerateMetricOfMatrix_localFrame U M hM hsym hdet x p q
  have hL := weylHodgeLeft_basis_eq_hodgeLeftJet (g x).toBilinForm (g.nondegenerate x)
    b (g.weylTensor cov x)
    (fun u v p q ↦ g.weylTensor_antisymm_first cov x u v p q) i j k l
  rw [hGram] at hL
  dsimp only [g, b] at hL
  simp_rw [weylTensor_coordTangentBasis_eq hcov x] at hL
  exact hL

/-- **Four-dimensional open-domain ASD bridge**: for a `4 × 4` smooth metric `M` on
`U : Opens (Fin 4 → ℝ)` with Levi-Civita connection `cov`, pointwise ASD Weyl curvature relative
to the coordinate volume equivalence `metricVolumeEquiv` is equivalent to `IsAntiSelfDualWeylOfJet`
on the matrix jet `(M x, ∂M x, ∂²M x)`. -/
theorem isAntiSelfDualWeylAt_contMDiffNondegenerateMetricOfMatrix_iff
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) :
    let g := contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet
    let b := coordTangentBasis U x
    let h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = 4 := by
      simp [Module.finrank_eq_card_basis b]
    g.IsAntiSelfDualWeylAt cov x (metricVolumeEquiv (g x).toBilinForm (g.nondegenerate x) b) h4 ↔
      IsAntiSelfDualWeylOfJet (M (x : Fin 4 → ℝ)) (coordWeylOfJet M (x : Fin 4 → ℝ)) := by
  intro g b h4
  rw [IsAntiSelfDualWeylAt, IsAntiSelfDualWeyl, IsAntiSelfDualWeylOfJet]
  constructor
  · intro h i j k l
    have hev := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun h (b i)) (b j)) (b k)) (b l)
    have hL := weylHodgeLeft_coordTangentBasis_eq hcov x i j k l
    dsimp only [g, b] at hev
    simp only [LinearMap.neg_apply, weylTensor_coordTangentBasis_eq hcov x] at hev
    linarith
  · intro hjet
    refine b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ b.ext fun l ↦ ?_
    have hL := weylHodgeLeft_coordTangentBasis_eq hcov x i j k l
    dsimp only [g, b]
    simp only [LinearMap.neg_apply, weylTensor_coordTangentBasis_eq hcov x]
    exact hL.trans (hjet i j k l)

/-- **Four-dimensional open-domain SD bridge**: pointwise self-dual Weyl curvature relative to
`metricVolumeEquiv` is equivalent to `IsSelfDualWeylOfJet`. -/
theorem isSelfDualWeylAt_contMDiffNondegenerateMetricOfMatrix_iff
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) :
    let g := contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet
    let b := coordTangentBasis U x
    let h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = 4 := by
      simp [Module.finrank_eq_card_basis b]
    g.IsSelfDualWeylAt cov x (metricVolumeEquiv (g x).toBilinForm (g.nondegenerate x) b) h4 ↔
      IsSelfDualWeylOfJet (M (x : Fin 4 → ℝ)) (coordWeylOfJet M (x : Fin 4 → ℝ)) := by
  intro g b h4
  rw [IsSelfDualWeylAt, IsSelfDualWeyl, IsSelfDualWeylOfJet]
  constructor
  · intro h i j k l
    have hev := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.congr_fun h (b i)) (b j)) (b k)) (b l)
    have hL := weylHodgeLeft_coordTangentBasis_eq hcov x i j k l
    dsimp only [g, b] at hev
    simp only [weylTensor_coordTangentBasis_eq hcov x] at hev
    linarith
  · intro hjet
    refine b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ b.ext fun l ↦ ?_
    have hL := weylHodgeLeft_coordTangentBasis_eq hcov x i j k l
    dsimp only [g, b]
    simp only [weylTensor_coordTangentBasis_eq hcov x]
    exact hL.trans (hjet i j k l)

/-- Pointwise ASD Weyl curvature relative to the reversed coordinate orientation
`(metricVolumeEquiv ...).trans (LinearEquiv.neg ℝ)` is equivalent to `IsSelfDualWeylOfJet`. -/
theorem isAntiSelfDualWeylAt_neg_contMDiffNondegenerateMetricOfMatrix_iff
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) :
    let g := contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet
    let b := coordTangentBasis U x
    let h4 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) = 4 := by
      simp [Module.finrank_eq_card_basis b]
    g.IsAntiSelfDualWeylAt cov x
        ((metricVolumeEquiv (g x).toBilinForm (g.nondegenerate x) b).trans (LinearEquiv.neg ℝ))
        h4 ↔
      IsSelfDualWeylOfJet (M (x : Fin 4 → ℝ)) (coordWeylOfJet M (x : Fin 4 → ℝ)) := by
  intro g b h4
  exact (g.isAntiSelfDualWeylAt_trans_neg_iff cov x _ h4).trans
    (isSelfDualWeylAt_contMDiffNondegenerateMetricOfMatrix_iff hcov x)

end OpensFourASD

end TopologicalSpace.Opens
