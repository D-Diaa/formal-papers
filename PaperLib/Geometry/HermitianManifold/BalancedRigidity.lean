/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HermitianManifold.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Complex

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Balanced–SKT Rigidity in Low Complex Dimension and the Iwasawa Balanced Witness

Establishes under standard Lean axioms the Matsuo–Takahashi / Alexandrov–Ivanov rigidity theorem
for balanced and strong Kähler with torsion (SKT / pluriclosed) metrics on smooth complex manifolds
of complex dimension `n ≤ 3`, together with its sharpness in complex dimension `3` via the
left-invariant Heisenberg / Iwasawa Hermitian `2`-form on `ℂ × (ℂ × ℂ)`:

1. **Pointwise algebraic Hodge–Riemann positivity for primitive `(2, 1)`-forms (`dim_ℂ = 3`)**:
   on a `6`-dimensional real inner product space `(V, J)` carrying an orthogonal complex structure
   `J` and fundamental `2`-form `ω(u, v) = ⟪J u, v⟫_ℝ`, expanding any `ω`-primitive `(2, 1)`-form
   `α : V [⋀^Fin 3]→L[ℝ] ℂ` on an adapted `g`-orthonormal basis
   `(e₀, J e₀, e₁, J e₁, e₂, J e₂)` expresses `(-i) (α ∧ ᾱ)(e₀, J e₀, e₁, J e₁, e₂, J e₂)` as a
   strictly positive-definite sum of squared norms capturing all `20` basis evaluations of `α`
   (`primitiveTwoOneWedgeConj_adaptedBasis`), whence `ω_ℂ ∧ α = 0` and `α ∧ ᾱ = 0` imply `α = 0`
   (`eq_zero_of_isOfType_two_one_of_wedge_eq_zero`, `eq_zero_of_isOfType_two_one_at_point`).
2. **Matsuo–Takahashi / Alexandrov–Ivanov balanced + SKT → Kähler rigidity (`n ≤ 3`)**:
   on any smooth complex manifold `M` modelled without boundary on `E` with `finrank ℂ E = 3`, if
   `σ` is balanced (`d(σ²) = 0`) and SKT (`∂∂̄ σ_ℂ = 0`), then `(3, 2)`-type projection of
   `σ ∧ dσ = 0` yields `σ_ℂ ∧ ∂σ_ℂ = 0`, while the bigraded Leibniz rule on `∂∂̄(σ_ℂ²) = 0` yields
   `∂σ_ℂ ∧ ∂̄σ_ℂ = 0`; pointwise primitive `(2, 1)` positivity forces `∂σ_ℂ = 0`, `∂̄σ_ℂ = 0`,
   `dσ = 0`, and `σ.IsKahler E` (`isKahler_of_isBalanced_of_isSKT_of_finrank_eq_three`). Combining
   with `n = 0, 1, 2` proves `isKahler_of_isBalanced_of_isSKT` and
   `isBalanced_and_isSKT_iff_isKahler` for all `n ≤ 3`, plus the `n = 3` astheno-Kähler corollary
   `isKahler_of_isBalanced_of_isAsthenoKahler_of_finrank_eq_three`.
3. **Heisenberg / Iwasawa balanced non-SKT non-Kähler witness on `ℂ × (ℂ × ℂ)` (`n = 3`)**:
   from the left-invariant `(1, 0)`-coframe `φ₁ = dz₁`, `φ₂ = dz₂`, `φ₃ = dz₃ - z₁ dz₂` satisfying
   the Maurer–Cartan structure equations `dφ₁ = dφ₂ = 0` and `dφ₃ = ∂φ₃ = -φ₁ ∧ φ₂`, the smooth
   `2`-form `iwasawaHermitianForm` representing
   `(i / 2)(dz₁ ∧ dz̄₁ + dz₂ ∧ dz̄₂ + (dz₃ - z₁ dz₂) ∧ (dz̄₃ - z̄₁ dz̄₂))` is proved Hermitian,
   balanced (`d(ω_Iw²) = 0`), and Gauduchon, yet neither SKT (`∂∂̄(ω_Iw)_ℂ ≠ 0`), astheno-Kähler,
   nor Kähler, establishing sharpness of the `IsSKT` hypothesis in Matsuo–Takahashi rigidity.

## Main declarations

- `HermitianManifold.primitiveTwoOneWedgeConj_adaptedBasis`,
  `HermitianManifold.eq_zero_of_isOfType_two_one_of_wedge_eq_zero`,
  `HermitianManifold.eq_zero_of_isOfType_two_one_at_point`.
- `HermitianManifold.wedge_mextDerivₗ_eq_zero_of_wedgePow_two_isClosed`,
  `HermitianManifold.wedge_del_eq_zero_of_isBalanced_of_finrank_eq_three`,
  `HermitianManifold.del_wedge_delBar_eq_zero_of_isBalanced_of_isSKT_of_finrank_eq_three`,
  `HermitianManifold.isKahler_of_isBalanced_of_isSKT_of_finrank_eq_three`,
  `HermitianManifold.isKahler_of_isBalanced_of_isAsthenoKahler_of_finrank_eq_three`,
  `HermitianManifold.isKahler_of_isHermitian_of_finrank_eq_zero`,
  `HermitianManifold.isKahler_of_isBalanced_of_isSKT`,
  `HermitianManifold.isBalanced_and_isSKT_iff_isKahler`.
- `HermitianManifold.iwasawaCoframe₁`, `HermitianManifold.iwasawaCoframe₂`,
  `HermitianManifold.iwasawaCoframe₃`, `HermitianManifold.iwasawaHermitianForm`,
  `HermitianManifold.isHermitian_iwasawaHermitianForm`,
  `HermitianManifold.isBalanced_iwasawaHermitianForm`,
  `HermitianManifold.isGauduchon_iwasawaHermitianForm`,
  `HermitianManifold.not_isSKT_iwasawaHermitianForm`,
  `HermitianManifold.not_isAsthenoKahler_iwasawaHermitianForm`,
  `HermitianManifold.not_isKahler_iwasawaHermitianForm`,
  `HermitianManifold.isBalanced_and_not_isSKT_and_not_isKahler_iwasawaHermitianForm`.
-/

public section
noncomputable section

open Bundle Module Set TauCeti
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold Topology

namespace HermitianManifold

open SmoothAlmostComplexStructure

/-! ### 1. Pointwise Hodge–Riemann Positivity for Primitive `(2, 1)`-Forms in Complex Dimension `3`
-/

section PointwisePrimitiveTwoOne

private abbrev mulC : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

private theorem mulC_smul_left (c a b : ℂ) : mulC (c • a) b = c • mulC a b := by
  simp [mulC, mul_assoc]

private theorem mulC_smul_right (c a b : ℂ) : mulC a (c • b) = c • mulC a b := by
  simp [mulC, mul_left_comm]

private theorem mulC_comm (a b : ℂ) : mulC a b = mulC b a := by
  simp [mulC, mul_comm]

private theorem pairedWedge_mulC_zero_left {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {l : ℕ}
    (φ : W [⋀^Fin 0]→L[ℝ] ℂ) (ψ : W [⋀^Fin l]→L[ℝ] ℂ) (w : Fin (0 + l) → W) :
    ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ w =
      φ 0 * ψ (w ∘ Fin.cast (Nat.zero_add l).symm) := by
  rw [ContinuousAlternatingMap.pairedWedge_comm mulC.continuous₂ mulC_comm φ ψ w,
    ContinuousAlternatingMap.pairedWedge_apply_zero_right]
  simp [mulC, mul_comm]

private theorem pairedWedge_mulC_one_two {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W]
    (φ : W [⋀^Fin 1]→L[ℝ] ℂ) (ψ : W [⋀^Fin 2]→L[ℝ] ℂ) (a b c : W) :
    ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ ![a, b, c] =
      φ ![a] * ψ ![b, c] - φ ![b] * ψ ![a, c] + φ ![c] * ψ ![a, b] := by
  have h := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 0) (l := 1)
    mulC mulC.continuous₂ φ ψ a ![b, c]
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at h
  change ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ
      (Matrix.vecCons a ![b, c]) = _
  have hc1 : (![b, c] : Fin 2 → W) ∘ Fin.cast rfl = ![b, c] := rfl
  have hc2 : (![b, c] : Fin 2 → W) ∘ Fin.cast (Nat.zero_add 2).symm = ![b, c] := by
    funext i; fin_cases i <;> rfl
  have hc0 : ContinuousAlternatingMap.curryLeftTopological (n := 0) φ a 0 = φ ![a] := by
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
    congr 1; funext i; fin_cases i; rfl
  rw [h, hc1, pairedWedge_mulC_zero_left, hc2, hc0,
    ContinuousAlternatingMap.pairedWedge_apply_one_one mulC.continuous₂]
  simp only [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
    show (-1 : ℝ) ^ (0 + 1) = -1 by norm_num, neg_one_smul, ContinuousLinearMap.mul_apply']
  ring

private theorem pairedWedge_mulC_two_two {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W]
    (φ ψ : W [⋀^Fin 2]→L[ℝ] ℂ) (a b c d : W) :
    ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ ![a, b, c, d] =
      φ ![a, b] * ψ ![c, d] - φ ![a, c] * ψ ![b, d] + φ ![a, d] * ψ ![b, c] +
      φ ![b, c] * ψ ![a, d] - φ ![b, d] * ψ ![a, c] + φ ![c, d] * ψ ![a, b] := by
  have h := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 1) (l := 1)
    mulC mulC.continuous₂ φ ψ a ![b, c, d]
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at h
  change ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ
      (Matrix.vecCons a ![b, c, d]) = _
  have hcast : (![b, c, d] : Fin 3 → W) ∘ Fin.cast rfl = ![b, c, d] := rfl
  have h21 : ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ
      (ContinuousAlternatingMap.curryLeftTopological (n := 1) ψ a) ![b, c, d] =
      φ ![b, c] * ψ ![a, d] - φ ![b, d] * ψ ![a, c] + φ ![c, d] * ψ ![a, b] := by
    rw [ContinuousAlternatingMap.pairedWedge_comm mulC.continuous₂ mulC_comm]
    have hc3 : (![b, c, d] : Fin 3 → W) ∘ Fin.cast (Nat.add_comm 1 2) = ![b, c, d] := by
      funext i; fin_cases i <;> rfl
    rw [hc3, pairedWedge_mulC_one_two]
    simp only [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
      show (-1 : ℝ) ^ (1 * 2) = 1 by norm_num, one_smul]
    ring
  rw [h, hcast, pairedWedge_mulC_one_two, h21]
  simp only [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
    show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_smul]
  ring

private theorem pairedWedge_mulC_one_three {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W]
    (φ : W [⋀^Fin 1]→L[ℝ] ℂ) (ψ : W [⋀^Fin 3]→L[ℝ] ℂ) (a b c d : W) :
    ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ ![a, b, c, d] =
      φ ![a] * ψ ![b, c, d] - φ ![b] * ψ ![a, c, d] +
      φ ![c] * ψ ![a, b, d] - φ ![d] * ψ ![a, b, c] := by
  have h := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 0) (l := 2)
    mulC mulC.continuous₂ φ ψ a ![b, c, d]
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at h
  change ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ
      (Matrix.vecCons a ![b, c, d]) = _
  have hc1 : (![b, c, d] : Fin 3 → W) ∘ Fin.cast rfl = ![b, c, d] := rfl
  have hc2 : (![b, c, d] : Fin 3 → W) ∘ Fin.cast (Nat.zero_add 3).symm = ![b, c, d] := by
    funext i; fin_cases i <;> rfl
  have hc0 : ContinuousAlternatingMap.curryLeftTopological (n := 0) φ a 0 = φ ![a] := by
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
    congr 1; funext i; fin_cases i; rfl
  rw [h, hc1, pairedWedge_mulC_zero_left, hc2, hc0, pairedWedge_mulC_one_two]
  simp only [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
    show (-1 : ℝ) ^ (0 + 1) = -1 by norm_num, neg_one_smul]
  ring

private theorem pairedWedge_mulC_two_three {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W]
    (φ : W [⋀^Fin 2]→L[ℝ] ℂ) (ψ : W [⋀^Fin 3]→L[ℝ] ℂ) (a b c d e : W) :
    ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ ![a, b, c, d, e] =
      φ ![a, b] * ψ ![c, d, e] - φ ![a, c] * ψ ![b, d, e] +
      φ ![a, d] * ψ ![b, c, e] - φ ![a, e] * ψ ![b, c, d] +
      φ ![b, c] * ψ ![a, d, e] - φ ![b, d] * ψ ![a, c, e] +
      φ ![b, e] * ψ ![a, c, d] + φ ![c, d] * ψ ![a, b, e] -
      φ ![c, e] * ψ ![a, b, d] + φ ![d, e] * ψ ![a, b, c] := by
  have h := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 1) (l := 2)
    mulC mulC.continuous₂ φ ψ a ![b, c, d, e]
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at h
  change ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ
      (Matrix.vecCons a ![b, c, d, e]) = _
  have hcast : (![b, c, d, e] : Fin 4 → W) ∘ Fin.cast rfl = ![b, c, d, e] := rfl
  rw [h, hcast, pairedWedge_mulC_one_three, pairedWedge_mulC_two_two]
  simp only [ContinuousAlternatingMap.curryLeftTopological_apply_apply,
    show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_smul]
  ring

private theorem pairedWedge_mulC_three_two {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W]
    (φ : W [⋀^Fin 3]→L[ℝ] ℂ) (ψ : W [⋀^Fin 2]→L[ℝ] ℂ) (a b c d e : W) :
    ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ φ ψ ![a, b, c, d, e] =
      ψ ![a, b] * φ ![c, d, e] - ψ ![a, c] * φ ![b, d, e] +
      ψ ![a, d] * φ ![b, c, e] - ψ ![a, e] * φ ![b, c, d] +
      ψ ![b, c] * φ ![a, d, e] - ψ ![b, d] * φ ![a, c, e] +
      ψ ![b, e] * φ ![a, c, d] + ψ ![c, d] * φ ![a, b, e] -
      ψ ![c, e] * φ ![a, b, d] + ψ ![d, e] * φ ![a, b, c] := by
  rw [ContinuousAlternatingMap.pairedWedge_comm mulC.continuous₂ mulC_comm]
  have hc5 : (![a, b, c, d, e] : Fin 5 → W) ∘ Fin.cast (Nat.add_comm 2 3) = ![a, b, c, d, e] := by
    funext i; fin_cases i <;> rfl
  rw [hc5, pairedWedge_mulC_two_three]
  norm_num

private theorem alternatingDerivation_three_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] (J : W →L[ℝ] W) (α : W [⋀^Fin 3]→L[ℝ] ℂ) (x y z : W) :
    J.alternatingDerivation α ![x, y, z] =
      α ![J x, y, z] + α ![x, J y, z] + α ![x, y, J z] := by
  rw [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_three]
  have h0 : Function.update ![x, y, z] 0 (J (![x, y, z] 0)) = ![J x, y, z] := by
    funext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y, z] 1 (J (![x, y, z] 1)) = ![x, J y, z] := by
    funext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y, z] 2 (J (![x, y, z] 2)) = ![x, y, J z] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2]

private theorem map_three_swap01 {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α : W [⋀^Fin 3]→L[ℝ] ℂ) (x y z : W) : α ![y, x, z] = -α ![x, y, z] := by
  have heq : (![y, x, z] : Fin 3 → W) = ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 := by
    funext i; fin_cases i <;> rfl
  rw [heq]; exact α.map_swap ![x, y, z] (by decide)

private theorem map_three_swap12 {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α : W [⋀^Fin 3]→L[ℝ] ℂ) (x y z : W) : α ![x, z, y] = -α ![x, y, z] := by
  have heq : (![x, z, y] : Fin 3 → W) = ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 := by
    funext i; fin_cases i <;> rfl
  rw [heq]; exact α.map_swap ![x, y, z] (by decide)

private theorem map_three_cycle {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α : W [⋀^Fin 3]→L[ℝ] ℂ) (x y z : W) : α ![z, x, y] = α ![x, y, z] := by
  rw [map_three_swap01, map_three_swap12, _root_.neg_neg]

private theorem map_three_neg0 {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α : W [⋀^Fin 3]→L[ℝ] ℂ) (x y z : W) : α ![-x, y, z] = -α ![x, y, z] := by
  simpa [show Function.update ![x, y, z] 0 (-x) = ![-x, y, z] by funext i; fin_cases i <;> rfl,
    show Function.update ![x, y, z] 0 x = ![x, y, z] by funext i; fin_cases i <;> rfl] using
    α.toAlternatingMap.map_update_neg ![x, y, z] 0 x

private theorem map_three_neg1 {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α : W [⋀^Fin 3]→L[ℝ] ℂ) (x y z : W) : α ![x, -y, z] = -α ![x, y, z] := by
  rw [map_three_swap01, map_three_neg0, map_three_swap01, _root_.neg_neg]

private theorem map_three_neg2 {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (α : W [⋀^Fin 3]→L[ℝ] ℂ) (x y z : W) : α ![x, y, -z] = -α ![x, y, z] := by
  rw [← map_three_cycle, map_three_neg0, map_three_cycle]

private theorem isOfType_two_one_pair_J {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {J : W →L[ℝ] W} (hJ : ∀ v, J (J v) = -v)
    {α : W [⋀^Fin 3]→L[ℝ] ℂ} (hα : α.IsOfType J 2 1) (u w : W) :
    α ![u, J u, J w] = Complex.I * α ![u, J u, w] := by
  have hder := congrArg (fun γ : W [⋀^Fin 3]→L[ℝ] ℂ ↦ γ ![u, J u, w])
    (ContinuousAlternatingMap.isOfType_iff.mp hα).2
  rw [alternatingDerivation_three_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hder
  have h00 : α ![J u, J u, w] = 0 :=
    α.map_eq_zero_of_eq ![J u, J u, w] (i := 0) (j := 1) rfl (by decide)
  have h11 : α ![u, J (J u), w] = 0 := by
    rw [hJ u, map_three_neg1,
      α.map_eq_zero_of_eq ![u, u, w] (i := 0) (j := 1) rfl (by decide), neg_zero]
  rw [h00, h11, zero_add, zero_add] at hder
  push_cast at hder; linear_combination hder

private theorem primitiveTwoOne_basis_relations
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {J : V →L[ℝ] V} (hJ_sq : ∀ v, J (J v) = -v)
    {σ : V [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ∀ u v, σ ![u, v] = ⟪J u, v⟫_ℝ)
    (b : OrthonormalBasis (Fin 6) ℝ V)
    (hb0 : b 1 = J (b 0)) (hb2 : b 3 = J (b 2)) (hb4 : b 5 = J (b 4))
    {α : V [⋀^Fin 3]→L[ℝ] ℂ} (hα_type : α.IsOfType J 2 1)
    (hprim : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.mul ℝ ℂ).continuous₂
      (Complex.ofRealCLM.compContinuousAlternatingMap σ) α = 0) :
    α ![b 0, b 1, b 3] = Complex.I * α ![b 0, b 1, b 2] ∧
      α ![b 0, b 1, b 5] = Complex.I * α ![b 0, b 1, b 4] ∧
      α ![b 0, b 2, b 3] = α ![b 2, b 3, b 0] ∧
      α ![b 0, b 3, b 5] = -Complex.I * α ![b 1, b 2, b 4] ∧
      α ![b 0, b 4, b 5] = -α ![b 2, b 3, b 0] ∧
      α ![b 1, b 2, b 3] = Complex.I * α ![b 2, b 3, b 0] ∧
      α ![b 1, b 2, b 5] = -Complex.I * α ![b 0, b 3, b 4] ∧
      α ![b 1, b 3, b 4] = -Complex.I * α ![b 0, b 2, b 5] ∧
      α ![b 1, b 3, b 5] = Complex.I * α ![b 0, b 2, b 4] ∧
      α ![b 1, b 4, b 5] = -Complex.I * α ![b 2, b 3, b 0] ∧
      α ![b 2, b 3, b 4] = -α ![b 0, b 1, b 4] ∧
      α ![b 2, b 3, b 5] = -Complex.I * α ![b 0, b 1, b 4] ∧
      α ![b 2, b 4, b 5] = -α ![b 0, b 1, b 2] ∧
      α ![b 3, b 4, b 5] = -Complex.I * α ![b 0, b 1, b 2] := by
  have hb1 : J (b 1) = -b 0 := by rw [hb0, hJ_sq]
  have hb3 : J (b 3) = -b 2 := by rw [hb2, hJ_sq]
  have hb5 : J (b 5) = -b 4 := by rw [hb4, hJ_sq]
  let σC := Complex.ofRealCLM.compContinuousAlternatingMap σ
  have hω_pair (i j : Fin 6) (hJi : J (b i) = b j) : σC ![b i, b j] = 1 := by
    change ((σ ![b i, b j] : ℝ) : ℂ) = 1
    rw [hσ, hJi, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, Complex.ofReal_one]
  have hω_orth (i j k : Fin 6) (hJi : J (b i) = b k ∨ J (b i) = -b k) (hkj : k ≠ j) :
      σC ![b i, b j] = 0 := by
    change ((σ ![b i, b j] : ℝ) : ℂ) = 0
    rcases hJi with hk | hk
    · rw [hσ, hk, b.orthonormal.2 hkj, Complex.ofReal_zero]
    · rw [hσ, hk, inner_neg_left, b.orthonormal.2 hkj, neg_zero, Complex.ofReal_zero]
  have hzero5 (v : Fin 5 → V) : (0 : V [⋀^Fin 5]→L[ℝ] ℂ) v = 0 := rfl
  have hp01234 := congrArg (fun γ ↦ γ ![b 0, b 1, b 2, b 3, b 4]) hprim
  rw [pairedWedge_mulC_two_three, hzero5,
    hω_pair 0 1 hb0.symm, hω_orth 0 2 1 (Or.inl hb0.symm) (by decide),
    hω_orth 0 3 1 (Or.inl hb0.symm) (by decide), hω_orth 0 4 1 (Or.inl hb0.symm) (by decide),
    hω_orth 1 2 0 (Or.inr hb1) (by decide), hω_orth 1 3 0 (Or.inr hb1) (by decide),
    hω_orth 1 4 0 (Or.inr hb1) (by decide), hω_pair 2 3 hb2.symm,
    hω_orth 2 4 3 (Or.inl hb2.symm) (by decide),
    hω_orth 3 4 2 (Or.inr hb3) (by decide)] at hp01234
  have ht23_4 : α ![b 2, b 3, b 4] = -α ![b 0, b 1, b 4] := by linear_combination hp01234
  have hp01452 := congrArg (fun γ ↦ γ ![b 0, b 1, b 4, b 5, b 2]) hprim
  rw [pairedWedge_mulC_two_three, hzero5,
    hω_pair 0 1 hb0.symm, hω_orth 0 4 1 (Or.inl hb0.symm) (by decide),
    hω_orth 0 5 1 (Or.inl hb0.symm) (by decide), hω_orth 0 2 1 (Or.inl hb0.symm) (by decide),
    hω_orth 1 4 0 (Or.inr hb1) (by decide), hω_orth 1 5 0 (Or.inr hb1) (by decide),
    hω_orth 1 2 0 (Or.inr hb1) (by decide), hω_pair 4 5 hb4.symm,
    hω_orth 4 2 5 (Or.inl hb4.symm) (by decide),
    hω_orth 5 2 4 (Or.inr hb5) (by decide)] at hp01452
  have ht45_2 : α ![b 4, b 5, b 2] = -α ![b 0, b 1, b 2] := by linear_combination hp01452
  have hp23450 := congrArg (fun γ ↦ γ ![b 2, b 3, b 4, b 5, b 0]) hprim
  rw [pairedWedge_mulC_two_three, hzero5,
    hω_pair 2 3 hb2.symm, hω_orth 2 4 3 (Or.inl hb2.symm) (by decide),
    hω_orth 2 5 3 (Or.inl hb2.symm) (by decide), hω_orth 2 0 3 (Or.inl hb2.symm) (by decide),
    hω_orth 3 4 2 (Or.inr hb3) (by decide), hω_orth 3 5 2 (Or.inr hb3) (by decide),
    hω_orth 3 0 2 (Or.inr hb3) (by decide), hω_pair 4 5 hb4.symm,
    hω_orth 4 0 5 (Or.inl hb4.symm) (by decide),
    hω_orth 5 0 4 (Or.inr hb5) (by decide)] at hp23450
  have ht45_0 : α ![b 4, b 5, b 0] = -α ![b 2, b 3, b 0] := by linear_combination hp23450
  have hd_eq (x y z : V) :
      α ![J x, y, z] + α ![x, J y, z] + α ![x, y, J z] = Complex.I * α ![x, y, z] := by
    have h := congrArg (fun γ : V [⋀^Fin 3]→L[ℝ] ℂ ↦ γ ![x, y, z])
      (ContinuousAlternatingMap.isOfType_iff.mp hα_type).2
    rw [alternatingDerivation_three_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h
    push_cast at h; linear_combination h
  have eq000 := hd_eq (b 0) (b 2) (b 4); rw [← hb0, ← hb2, ← hb4] at eq000
  have eq100 := hd_eq (b 1) (b 2) (b 4); rw [hb1, ← hb2, ← hb4, map_three_neg0] at eq100
  have eq010 := hd_eq (b 0) (b 3) (b 4); rw [← hb0, hb3, ← hb4, map_three_neg1] at eq010
  have eq001 := hd_eq (b 0) (b 2) (b 5); rw [← hb0, ← hb2, hb5, map_three_neg2] at eq001
  have eq011 := hd_eq (b 0) (b 3) (b 5)
  rw [← hb0, hb3, hb5, map_three_neg1, map_three_neg2] at eq011
  have eq101 := hd_eq (b 1) (b 2) (b 5)
  rw [hb1, ← hb2, hb5, map_three_neg0, map_three_neg2] at eq101
  have eq110 := hd_eq (b 1) (b 3) (b 4)
  rw [hb1, hb3, ← hb4, map_three_neg0, map_three_neg1] at eq110
  have eq111 := hd_eq (b 1) (b 3) (b 5)
  rw [hb1, hb3, hb5, map_three_neg0, map_three_neg1, map_three_neg2] at eq111
  have hs111 : α ![b 1, b 3, b 5] = Complex.I * α ![b 0, b 2, b 4] := by
    linear_combination
      (Complex.I / 2) * (Complex.I * eq000 + eq100 + eq010 + eq001 + 2 * eq111) +
        (α ![b 1, b 3, b 5] + (Complex.I / 2) * α ![b 0, b 2, b 4]) * Complex.I_sq
  refine ⟨by simpa [← hb0, ← hb2] using isOfType_two_one_pair_J hJ_sq hα_type (b 0) (b 2),
    by simpa [← hb0, ← hb4] using isOfType_two_one_pair_J hJ_sq hα_type (b 0) (b 4),
    map_three_cycle α (b 2) (b 3) (b 0),
    by linear_combination Complex.I * (eq011 + eq000 - hs111) + α ![b 0, b 3, b 5] * Complex.I_sq,
    by rw [map_three_cycle α (b 4) (b 5) (b 0), ht45_0],
    by
      rw [map_three_cycle α (b 2) (b 3) (b 1)]
      simpa [← hb2, ← hb0] using isOfType_two_one_pair_J hJ_sq hα_type (b 2) (b 0),
    by linear_combination Complex.I * (eq101 + eq000 - hs111) + α ![b 1, b 2, b 5] * Complex.I_sq,
    by linear_combination Complex.I * (eq110 + eq000 - hs111) + α ![b 1, b 3, b 4] * Complex.I_sq,
    hs111,
    by
      rw [map_three_cycle α (b 4) (b 5) (b 1)]
      have h := isOfType_two_one_pair_J hJ_sq hα_type (b 4) (b 0)
      rw [← hb4, ← hb0, ht45_0] at h; linear_combination h,
    ht23_4,
    by
      have h := isOfType_two_one_pair_J hJ_sq hα_type (b 2) (b 4)
      rw [← hb2, ← hb4, ht23_4] at h; linear_combination h,
    by rw [map_three_cycle α (b 4) (b 5) (b 2), ht45_2],
    by
      rw [map_three_cycle α (b 4) (b 5) (b 3)]
      have h := isOfType_two_one_pair_J hJ_sq hα_type (b 4) (b 2)
      rw [← hb4, ← hb2, ht45_2] at h; linear_combination h⟩

/-- **Quantitative Hodge–Riemann positivity on an adapted unitary basis (`dim_ℂ = 3`)**:
for an orthogonal complex structure `J` (`J² = -1`, `⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ`) on a `6`-dimensional
real inner product space `V` with fundamental `2`-form `σ(u, v) = ⟪J u, v⟫_ℝ` and an adapted
orthonormal real basis `b` (`b 1 = J (b 0)`, `b 3 = J (b 2)`, `b 5 = J (b 4)`), every `σ`-primitive
`(2, 1)`-form `α : V [⋀^Fin 3]→L[ℝ] ℂ` satisfies the exact sum-of-squares formula
`(-i) * (α ∧ ᾱ)(b) = 4 (‖α(b₀, b₁, b₂)‖² + ‖α(b₀, b₁, b₄)‖² + ‖α(b₂, b₃, b₀)‖²) +
  2 (‖α(b₀, b₂, b₄)‖² + ‖α(b₁, b₂, b₄)‖² + ‖α(b₀, b₃, b₄)‖² + ‖α(b₀, b₂, b₅)‖²)`. -/
theorem primitiveTwoOneWedgeConj_adaptedBasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {J : V →L[ℝ] V} (hJ_sq : ∀ v, J (J v) = -v)
    {σ : V [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ∀ u v, σ ![u, v] = ⟪J u, v⟫_ℝ)
    (b : OrthonormalBasis (Fin 6) ℝ V)
    (hb0 : b 1 = J (b 0)) (hb2 : b 3 = J (b 2)) (hb4 : b 5 = J (b 4))
    {α : V [⋀^Fin 3]→L[ℝ] ℂ} (hα_type : α.IsOfType J 2 1)
    (hprim : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.mul ℝ ℂ).continuous₂
      (Complex.ofRealCLM.compContinuousAlternatingMap σ) α = 0) :
    (-Complex.I) * ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
        (ContinuousLinearMap.mul ℝ ℂ).continuous₂ α
        (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap α) b =
      (((4 * (‖α ![b 0, b 1, b 2]‖ ^ 2 + ‖α ![b 0, b 1, b 4]‖ ^ 2 + ‖α ![b 2, b 3, b 0]‖ ^ 2) +
        2 * (‖α ![b 0, b 2, b 4]‖ ^ 2 + ‖α ![b 1, b 2, b 4]‖ ^ 2 +
          ‖α ![b 0, b 3, b 4]‖ ^ 2 + ‖α ![b 0, b 2, b 5]‖ ^ 2)) : ℝ) : ℂ) := by
  obtain ⟨h013, h015, h231, hs011, h045, h123, hs101, hs110, hs111, h145, ht23_4, h235, h245,
    h345⟩ := primitiveTwoOne_basis_relations hJ_sq hσ b hb0 hb2 hb4 hα_type hprim
  let αBar := Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap α
  have hαBar (w : Fin 3 → V) : αBar w = conj (α w) := rfl
  have hb_eq : (b : Fin 6 → V) = ![b 0, b 1, b 2, b 3, b 4, b 5] := by
    funext i; fin_cases i <;> rfl
  rw [hb_eq]
  have hexp := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 2) (l := 2)
    mulC mulC.continuous₂ α αBar (b 0) ![b 1, b 2, b 3, b 4, b 5]
  rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at hexp
  change (-Complex.I) * ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ α αBar
      (Matrix.vecCons (b 0) ![b 1, b 2, b 3, b 4, b 5]) = _
  have hcast5 : (![b 1, b 2, b 3, b 4, b 5] : Fin 5 → V) ∘ Fin.cast rfl =
      ![b 1, b 2, b 3, b 4, b 5] := rfl
  rw [hexp, hcast5, pairedWedge_mulC_two_three, pairedWedge_mulC_three_two]
  simp only [ContinuousAlternatingMap.curryLeftTopological_apply_apply, hαBar,
    show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num, neg_one_smul]
  rw [h013, h015, h231, hs011, h045, h123, hs101, hs110, hs111, h145, ht23_4, h235, h245, h345]
  have hnorm_mul (z : ℂ) : z * conj z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp only [map_neg, map_mul, Complex.conj_I]
  push_cast
  linear_combination
    4 * hnorm_mul (α ![b 0, b 1, b 2]) -
      4 * α ![b 0, b 1, b 2] * conj (α ![b 0, b 1, b 2]) * Complex.I_sq +
    4 * hnorm_mul (α ![b 0, b 1, b 4]) -
      4 * α ![b 0, b 1, b 4] * conj (α ![b 0, b 1, b 4]) * Complex.I_sq +
    4 * hnorm_mul (α ![b 2, b 3, b 0]) -
      4 * α ![b 2, b 3, b 0] * conj (α ![b 2, b 3, b 0]) * Complex.I_sq +
    2 * hnorm_mul (α ![b 0, b 2, b 4]) -
      2 * α ![b 0, b 2, b 4] * conj (α ![b 0, b 2, b 4]) * Complex.I_sq +
    2 * hnorm_mul (α ![b 1, b 2, b 4]) -
      2 * α ![b 1, b 2, b 4] * conj (α ![b 1, b 2, b 4]) * Complex.I_sq +
    2 * hnorm_mul (α ![b 0, b 3, b 4]) -
      2 * α ![b 0, b 3, b 4] * conj (α ![b 0, b 3, b 4]) * Complex.I_sq +
    2 * hnorm_mul (α ![b 0, b 2, b 5]) -
      2 * α ![b 0, b 2, b 5] * conj (α ![b 0, b 2, b 5]) * Complex.I_sq

private theorem ext_basis_strictMono_fin_three {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (b : Basis (Fin n) ℝ V) {α : V [⋀^Fin 3]→L[ℝ] ℂ}
    (h : ∀ i j k : Fin n, i < j → j < k → α ![b i, b j, b k] = 0) : α = 0 := by
  have hall_idx (idx : Fin 3 → Fin n) : α (b ∘ idx) = 0 := by
    by_cases hinj : Function.Injective idx
    · let σ := Tuple.sort idx
      have hmono : StrictMono (idx ∘ σ) :=
        (Tuple.monotone_sort idx).strictMono_of_injective (hinj.comp σ.injective)
      have hperm := α.toAlternatingMap.map_perm (b ∘ idx) σ
      simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at hperm
      have hvec : (b ∘ idx) ∘ σ = ![b ((idx ∘ σ) 0), b ((idx ∘ σ) 1), b ((idx ∘ σ) 2)] := by
        funext r; fin_cases r <;> rfl
      have h0 : α ((b ∘ idx) ∘ σ) = 0 := by
        rw [hvec]
        exact h ((idx ∘ σ) 0) ((idx ∘ σ) 1) ((idx ∘ σ) 2)
          (hmono (by decide : (0 : Fin 3) < 1)) (hmono (by decide : (1 : Fin 3) < 2))
      rw [h0] at hperm
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simpa [hs] using hperm.symm
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨p, q, hpq_eq, hpq_ne⟩ := hinj
      exact α.map_eq_zero_of_eq (b ∘ idx) (by simp [hpq_eq]) hpq_ne
  ext v
  have hv (r : Fin 3) : v r = ∑ m : Fin n, b.repr (v r) m • b m := (b.sum_repr (v r)).symm
  have hv_eq : v = fun r ↦ ∑ m : Fin n, b.repr (v r) m • b m := funext hv
  rw [hv_eq]
  change α.toMultilinearMap (fun r ↦ ∑ m : Fin n, b.repr (v r) m • b m) = 0
  rw [MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hsmul : (fun r ↦ b.repr (v r) (idx r) • b (idx r)) =
      fun r ↦ (b.repr (v r) (idx r)) • ((b ∘ idx) r) := rfl
  rw [hsmul, MultilinearMap.map_smul_univ]
  change (∏ i : Fin 3, b.repr (v i) (idx i)) • α (b ∘ idx) = 0
  rw [hall_idx idx, smul_zero]

/-- **Pointwise Hodge–Riemann rigidity for primitive `(2, 1)`-forms in complex dimension `3`**:
if `(V, J)` is a `6`-dimensional real inner product space carrying an orthogonal complex structure
`J` (`J² = -1`, `⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ`) with fundamental `2`-form `ω(u, v) = ⟪J u, v⟫_ℝ`, and
`α : V [⋀^Fin 3]→L[ℝ] ℂ` is of bidegree `(2, 1)` (`α.IsOfType J 2 1`), satisfies `ω_ℂ ∧ α = 0`, and
satisfies `α ∧ ᾱ = 0`, then `α = 0`. -/
theorem eq_zero_of_isOfType_two_one_of_wedge_eq_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 6)
    {J : V →L[ℝ] V} (hJ_sq : ∀ v, J (J v) = -v) (hJ_iso : ∀ u v, ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ)
    {σ : V [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ∀ u v, σ ![u, v] = ⟪J u, v⟫_ℝ)
    {α : V [⋀^Fin 3]→L[ℝ] ℂ} (hα_type : α.IsOfType J 2 1)
    (hprim : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.mul ℝ ℂ).continuous₂
      (Complex.ofRealCLM.compContinuousAlternatingMap σ) α = 0)
    (hsq : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.mul ℝ ℂ).continuous₂ α
      (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap α) = 0) :
    α = 0 := by
  let J_acs : AlmostComplexStructure V :=
    { toLinearMap := J.toLinearMap
      square_neg := LinearMap.ext hJ_sq }
  have hJ_norm (v : V) : ‖J_acs v‖ = ‖v‖ := by
    have hsq_n : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ_iso]
    change ‖J v‖ = ‖v‖
    nlinarith [norm_nonneg (J v), norm_nonneg v]
  obtain ⟨b, hbJ⟩ := J_acs.exists_adapted_orthonormalBasis hJ_norm 3 hdim
  have hb0 : b 1 = J (b 0) := hbJ ⟨0, by decide⟩
  have hb2 : b 3 = J (b 2) := hbJ ⟨1, by decide⟩
  have hb4 : b 5 = J (b 4) := hbJ ⟨2, by decide⟩
  have hquad := primitiveTwoOneWedgeConj_adaptedBasis hJ_sq hσ b hb0 hb2 hb4 hα_type hprim
  rw [hsq, show (0 : V [⋀^Fin 6]→L[ℝ] ℂ) b = 0 from rfl, mul_zero] at hquad
  have hreal : 4 * (‖α ![b 0, b 1, b 2]‖ ^ 2 + ‖α ![b 0, b 1, b 4]‖ ^ 2 +
        ‖α ![b 2, b 3, b 0]‖ ^ 2) +
      2 * (‖α ![b 0, b 2, b 4]‖ ^ 2 + ‖α ![b 1, b 2, b 4]‖ ^ 2 +
        ‖α ![b 0, b 3, b 4]‖ ^ 2 + ‖α ![b 0, b 2, b 5]‖ ^ 2) = 0 :=
    Complex.ofReal_eq_zero.mp hquad.symm
  have hs012 := sq_nonneg ‖α ![b 0, b 1, b 2]‖
  have hs014 := sq_nonneg ‖α ![b 0, b 1, b 4]‖
  have hs230 := sq_nonneg ‖α ![b 2, b 3, b 0]‖
  have hs024 := sq_nonneg ‖α ![b 0, b 2, b 4]‖
  have hs124 := sq_nonneg ‖α ![b 1, b 2, b 4]‖
  have hs034 := sq_nonneg ‖α ![b 0, b 3, b 4]‖
  have hs025 := sq_nonneg ‖α ![b 0, b 2, b 5]‖
  have hn012 : α ![b 0, b 1, b 2] = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hn014 : α ![b 0, b 1, b 4] = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hn230 : α ![b 2, b 3, b 0] = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hn024 : α ![b 0, b 2, b 4] = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hn124 : α ![b 1, b 2, b 4] = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hn034 : α ![b 0, b 3, b 4] = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hn025 : α ![b 0, b 2, b 5] = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  obtain ⟨h013, h015, h231, hs011, h045, h123, hs101, hs110, hs111, h145, ht23_4, h235, h245,
    h345⟩ := primitiveTwoOne_basis_relations hJ_sq hσ b hb0 hb2 hb4 hα_type hprim
  have hn013 : α ![b 0, b 1, b 3] = 0 := by rw [h013, hn012, mul_zero]
  have hn015 : α ![b 0, b 1, b 5] = 0 := by rw [h015, hn014, mul_zero]
  have hn023 : α ![b 0, b 2, b 3] = 0 := by rw [h231, hn230]
  have hn035 : α ![b 0, b 3, b 5] = 0 := by rw [hs011, hn124, mul_zero]
  have hn045 : α ![b 0, b 4, b 5] = 0 := by rw [h045, hn230, neg_zero]
  have hn123 : α ![b 1, b 2, b 3] = 0 := by rw [h123, hn230, mul_zero]
  have hn125 : α ![b 1, b 2, b 5] = 0 := by rw [hs101, hn034, mul_zero]
  have hn134 : α ![b 1, b 3, b 4] = 0 := by rw [hs110, hn025, mul_zero]
  have hn135 : α ![b 1, b 3, b 5] = 0 := by rw [hs111, hn024, mul_zero]
  have hn145 : α ![b 1, b 4, b 5] = 0 := by rw [h145, hn230, mul_zero]
  have hn234 : α ![b 2, b 3, b 4] = 0 := by rw [ht23_4, hn014, neg_zero]
  have hn235 : α ![b 2, b 3, b 5] = 0 := by rw [h235, hn014, mul_zero]
  have hn245 : α ![b 2, b 4, b 5] = 0 := by rw [h245, hn012, neg_zero]
  have hn345 : α ![b 3, b 4, b 5] = 0 := by rw [h345, hn012, mul_zero]
  refine ext_basis_strictMono_fin_three b.toBasis fun i j k hij hjk ↦ ?_
  fin_cases i <;> fin_cases j <;> (try (exfalso; revert hij; decide)) <;>
    fin_cases k <;> (try (exfalso; revert hjk; decide)) <;>
    first
    | exact hn012 | exact hn013 | exact hn014 | exact hn015
    | exact hn023 | exact hn024 | exact hn025 | exact hn034 | exact hn035 | exact hn045
    | exact hn123 | exact hn124 | exact hn125 | exact hn134 | exact hn135 | exact hn145
    | exact hn234 | exact hn235 | exact hn245 | exact hn345

/-- **Tangent-fiber primitive `(2, 1)` positivity on a `3`-dimensional Hermitian manifold**:
for any smooth Hermitian `2`-form `σ` on a complex manifold `M` modelled on `E` with
`finrank ℂ E = 3` and any point `x : M`, if `α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ` has
bidegree `(2, 1)` for `J_M` at `x`, satisfies `(σ_x)_ℂ ∧ α = 0`, and satisfies `α ∧ ᾱ = 0`, then
`α = 0`. -/
theorem eq_zero_of_isOfType_two_one_at_point
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (hn : Module.finrank ℂ E = 3) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (x : M) {α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hα_type : α.IsOfType ((ofComplexManifold E M).toEndomorphism x) 2 1)
    (hprim : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.mul ℝ ℂ).continuous₂
      (Complex.ofRealCLM.compContinuousAlternatingMap (σ.1 x)) α = 0)
    (hsq : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.mul ℝ ℂ).continuous₂ α
      (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap α) = 0) :
    α = 0 := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let J := ofComplexManifold E M
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 6 := by
    have hR : Module.finrank ℝ E = 2 * 3 :=
      (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
    exact hR
  have hg (u v : TangentSpace 𝓘(ℝ, E) x) : ⟪u, v⟫_ℝ = σ.eval₂ x u (J x v) :=
    (hσ.toContMDiffRiemannianMetric.inner_eq x u v).trans
      (hσ.toContMDiffRiemannianMetric_inner x u v)
  have hJ_sq (v : TangentSpace 𝓘(ℝ, E) x) : J.toEndomorphism x (J.toEndomorphism x v) = -v :=
    J.apply_apply x v
  have hJ_iso (u v : TangentSpace 𝓘(ℝ, E) x) :
      ⟪J.toEndomorphism x u, J.toEndomorphism x v⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [hg, hg]
    exact SmoothTwoForm.invariant_iff.mp (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) x u
      (J x v)
  have hω_eq (u v : TangentSpace 𝓘(ℝ, E) x) : σ.1 x ![u, v] = ⟪J.toEndomorphism x u, v⟫_ℝ := by
    rw [← SmoothBundleForm.eval₂_apply]
    have hneg : J x (-(J x v)) = v := by
      change J.toEndomorphism x (-(J x v)) = v
      rw [map_neg]; exact neg_eq_iff_eq_neg.mpr (J.apply_apply x v)
    have h1 := hg u (-(J x v))
    rw [hneg, inner_neg_right] at h1
    have h2 := hJ_iso u (J x v)
    change ⟪J x u, J x (J x v)⟫_ℝ = ⟪u, J x v⟫_ℝ at h2
    rw [J.apply_apply, inner_neg_right] at h2
    change σ.eval₂ x u v = ⟪J x u, v⟫_ℝ
    linarith
  exact eq_zero_of_isOfType_two_one_of_wedge_eq_zero hdim hJ_sq hJ_iso hω_eq hα_type hprim hsq

end PointwisePrimitiveTwoOne

/-! ### 2. Matsuo–Takahashi / Alexandrov–Ivanov Balanced + SKT → Kähler Rigidity (`n ≤ 3`) -/

section BalancedSKTRigidity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- For any smooth real `2`-form `σ`, closedness of `σ²` (`d(σ²) = 0`) is equivalent to
`σ ∧ dσ = 0`. -/
theorem wedge_mextDerivₗ_eq_zero_of_wedgePow_two_isClosed {σ : SmoothTwoForm 𝓘(ℝ, E) M} :
    (σ.wedgePow 2).IsClosed ↔ SmoothForm.wedge σ (mextDerivₗ 𝓘(ℝ, E) 2 σ) = 0 := by
  have hw2 : σ.wedgePow 2 = SmoothForm.wedge σ σ := by
    rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_one_twoForm]
  have hcast5 (α : SmoothForm 𝓘(ℝ, E) M ℝ 5) (hc : 5 = 5) :
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, E) M ℝ q) hc α = α := rfl
  have hcomm : SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 2 σ) σ =
      SmoothForm.wedge σ (mextDerivₗ 𝓘(ℝ, E) 2 σ) := by
    ext x v
    rw [SmoothForm.coe_wedge, SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedge_def,
      RoughForm.wedgeWith_apply', RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.pairedWedge_comm (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (fun a b ↦ mul_comm a b)]
    have hc : v ∘ Fin.cast (Nat.add_comm 2 3) = v := by funext i; fin_cases i <;> rfl
    rw [hc]; norm_num
  have hleib : mextDerivₗ 𝓘(ℝ, E) 4 (SmoothForm.wedge σ σ) =
      (2 : ℝ) • SmoothForm.wedge σ (mextDerivₗ 𝓘(ℝ, E) 2 σ) := by
    have hl := SmoothForm.mextDerivₗ_wedge σ σ
    simp only [even_two, Even.neg_pow, one_pow, one_smul] at hl
    rw [hl, hcast5, hcast5, hcomm, two_smul]
  rw [hw2, SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, hleib, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left two_ne_zero, Or.inr⟩

/-- On a `3`-dimensional complex manifold, every balanced `2`-form `σ` satisfies `σ_ℂ ∧ ∂σ_ℂ = 0`
(the `(3, 2)`-component of `σ ∧ dσ = 0`). -/
theorem wedge_del_eq_zero_of_isBalanced_of_finrank_eq_three
    (hn : Module.finrank ℂ E = 3) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hbal : σ.IsBalanced E hn) :
    SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
      (SmoothForm.mapCoeff Complex.ofRealCLM σ)
      ((ofComplexManifold E M).del (SmoothForm.mapCoeff Complex.ofRealCLM σ)) = 0 := by
  let J := ofComplexManifold E M
  let σC := SmoothForm.mapCoeff Complex.ofRealCLM σ
  have hw0 : SmoothForm.wedge σ (mextDerivₗ 𝓘(ℝ, E) 2 σ) = 0 :=
    wedge_mextDerivₗ_eq_zero_of_wedgePow_two_isClosed.mp
      (by simpa [show (3 - 1 : ℕ) = 2 from rfl] using (SmoothTwoForm.isBalanced_iff.mp hbal).2)
  have hC0 : SmoothForm.wedgeWith mulC σC (mextDerivₗ 𝓘(ℝ, E) 2 σC) = 0 := by
    have hm : SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.wedge σ (mextDerivₗ 𝓘(ℝ, E) 2 σ)) =
        SmoothForm.wedgeWith mulC σC (mextDerivₗ 𝓘(ℝ, E) 2 σC) := by
      rw [SmoothForm.wedge_def, SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ) mulC
        Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM (fun a b ↦ Complex.ofReal_mul a b),
        ← SmoothForm.mextDerivₗ_mapCoeff Complex.ofRealCLM σ]
    rw [← hm, hw0, map_zero]
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold σC, map_add] at hC0
  have hσ_type : σC.IsOfType J 1 1 :=
    SmoothTwoForm.isRealOneOne_iff_isOfType_one_one.mp hbal.isHermitian.isRealOneOne
  have ht32 : (SmoothForm.wedgeWith mulC σC (J.del σC)).IsOfType J 3 2 :=
    hσ_type.wedgeWith mulC_smul_left mulC_smul_right hσ_type.del
  have ht23 : (SmoothForm.wedgeWith mulC σC (J.delBar σC)).IsOfType J 2 3 :=
    hσ_type.wedgeWith mulC_smul_left mulC_smul_right hσ_type.delBar
  have hproj := congrArg (J.typeProjection 3 2) hC0
  rw [map_add, map_zero, ht32.typeProjection_self,
    ht23.typeProjection_of_ne (by decide : ((3, 2) : ℕ × ℕ) ≠ (2, 3)), add_zero] at hproj
  exact hproj

/-- On a `3`-dimensional complex manifold, if `σ` is both balanced (`d(σ²) = 0`) and SKT
(`∂∂̄ σ_ℂ = 0`), then `∂σ_ℂ ∧ ∂̄σ_ℂ = 0`. -/
theorem del_wedge_delBar_eq_zero_of_isBalanced_of_isSKT_of_finrank_eq_three
    (hn : Module.finrank ℂ E = 3) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hbal : σ.IsBalanced E hn) (hskt : σ.IsSKT E) :
    SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
      ((ofComplexManifold E M).del (SmoothForm.mapCoeff Complex.ofRealCLM σ))
      ((ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ)) = 0 := by
  let J := ofComplexManifold E M
  let σC := SmoothForm.mapCoeff Complex.ofRealCLM σ
  have hsq_closed : (σ.wedgePow 2).IsClosed := by
    simpa [show (3 - 1 : ℕ) = 2 from rfl] using (SmoothTwoForm.isBalanced_iff.mp hbal).2
  have hdd_sq : J.del (J.delBar (SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow 2))) = 0 :=
    del_delBar_mapCoeff_of_isClosed hsq_closed
  have hmap_sq : SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow 2) =
      SmoothForm.wedgeWith mulC σC σC := by
    rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_one_twoForm, SmoothForm.wedge_def,
      SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ) mulC
        Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM (fun a b ↦ Complex.ofReal_mul a b)]
  rw [hmap_sq] at hdd_sq
  have hcast_id {d : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ d) (hc : d = d) :
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, E) M ℂ q) hc α = α := rfl
  have hcomm_db : SmoothForm.wedgeWith mulC (J.delBar σC) σC =
      SmoothForm.wedgeWith mulC σC (J.delBar σC) := by
    ext x v
    rw [SmoothForm.coe_wedgeWith, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply',
      RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.pairedWedge_comm mulC.continuous₂ mulC_comm]
    have hc : v ∘ Fin.cast (Nat.add_comm 2 3) = v := by funext i; fin_cases i <;> rfl
    rw [hc]; norm_num
  have hdb_sq : J.delBar (SmoothForm.wedgeWith mulC σC σC) =
      (2 : ℂ) • SmoothForm.wedgeWith mulC σC (J.delBar σC) := by
    rw [J.delBar_wedgeWith mulC_smul_left mulC_smul_right σC σC, hcast_id, hcast_id]
    simp only [even_two, Even.neg_pow, one_pow, one_smul]
    rw [hcomm_db, ← two_smul ℂ (SmoothForm.wedgeWith mulC σC (J.delBar σC))]
  rw [hdb_sq, LinearMap.map_smul,
    J.del_wedgeWith mulC_smul_left mulC_smul_right σC (J.delBar σC), hcast_id, hcast_id,
    (SmoothTwoForm.isSKT_iff.mp hskt).2, map_zero, smul_zero, add_zero, smul_eq_zero] at hdd_sq
  exact hdd_sq.resolve_left two_ne_zero

/-- **Matsuo–Takahashi / Alexandrov–Ivanov three-dimensional balanced–SKT rigidity**:
on any smooth complex manifold `M` modelled without boundary on `E` of complex dimension
`finrank ℂ E = 3`, every smooth `2`-form `σ` that is both balanced (`d(σ²) = 0`) and SKT
(`∂∂̄ σ_ℂ = 0`) is Kähler (`dσ = 0`). -/
theorem isKahler_of_isBalanced_of_isSKT_of_finrank_eq_three [FiniteDimensional ℂ E]
    (hn : Module.finrank ℂ E = 3) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hbal : σ.IsBalanced E hn) (hskt : σ.IsSKT E) : σ.IsKahler E := by
  let J := ofComplexManifold E M
  let σC := SmoothForm.mapCoeff Complex.ofRealCLM σ
  have hσ : σ.IsHermitian E := hbal.isHermitian
  have hprim := wedge_del_eq_zero_of_isBalanced_of_finrank_eq_three hn hbal
  have hdd := del_wedge_delBar_eq_zero_of_isBalanced_of_isSKT_of_finrank_eq_three hn hbal hskt
  have hconj_smul (c z : ℂ) :
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) = conj c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    map_mul (starRingEnd ℂ) c z
  have hσC_conj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) σC = σC := by
    ext x v
    simp [σC, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hdelBar_eq_conj :
      J.delBar σC = SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.del σC) := by
    rw [J.mapCoeff_del_of_map_smul_conj hconj_smul σC, hσC_conj]
  rw [hdelBar_eq_conj] at hdd
  have hσ_type : σC.IsOfType J 1 1 :=
    SmoothTwoForm.isRealOneOne_iff_isOfType_one_one.mp hσ.isRealOneOne
  have hdel_type : (J.del σC).IsOfType J 2 1 := hσ_type.del
  have hdel_zero : J.del σC = 0 := by
    ext x v
    have hx : (J.del σC).1 x = 0 := by
      have hmap_σ : σC.1 x = Complex.ofRealCLM.compContinuousAlternatingMap (σ.1 x) := by
        ext u; simp [σC, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
      have hmap_conj : (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.del σC)).1 x =
          Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap ((J.del σC).1 x) := by
        ext u; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
      refine eq_zero_of_isOfType_two_one_at_point hn hσ x
        ((SmoothForm.isOfType_iff_forall.mp hdel_type).2 x) ?_ ?_
      · ext w
        have hp := congrArg (fun γ ↦ γ.1 x w) hprim
        rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', hmap_σ] at hp
        exact hp
      · ext w
        have hs := congrArg (fun γ ↦ γ.1 x w) hdd
        rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', hmap_conj] at hs
        exact hs
    rw [hx]; rfl
  have hdelBar_zero : J.delBar σC = 0 := by
    rw [hdelBar_eq_conj, hdel_zero, map_zero]
  have hdC_zero : mextDerivₗ 𝓘(ℝ, E) 2 σC = 0 := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold σC, hdel_zero, hdelBar_zero, add_zero]
  have hd_zero : mextDerivₗ 𝓘(ℝ, E) 2 σ = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff Complex.ofRealCLM σ] at hdC_zero
    ext x v
    have hp := congrArg (fun γ : SmoothForm 𝓘(ℝ, E) M ℂ 3 ↦ (γ.1 x v).re) hdC_zero
    simpa [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] using hp
  exact SmoothTwoForm.isKahler_iff_isClosed_and_isHermitian.mpr
    ⟨(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).mpr hd_zero, hσ⟩

/-- **Three-dimensional balanced + astheno-Kähler → Kähler rigidity**:
in complex dimension `3`, astheno-Kähler coincides with SKT (`σ^{3-2} = σ`), so every smooth
`2`-form that is both balanced and astheno-Kähler is Kähler. -/
theorem isKahler_of_isBalanced_of_isAsthenoKahler_of_finrank_eq_three [FiniteDimensional ℂ E]
    (hn : Module.finrank ℂ E = 3) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hbal : σ.IsBalanced E hn) (hastheno : σ.IsAsthenoKahler E hn) : σ.IsKahler E :=
  isKahler_of_isBalanced_of_isSKT_of_finrank_eq_three hn hbal
    ((SmoothTwoForm.isAsthenoKahler_iff_isSKT_of_finrank_eq_three hn).mp hastheno)

/-- On a `0`-dimensional complex manifold (`finrank ℂ E = 0`), every smooth Hermitian `2`-form is
Kähler (`3 > 0 = finrank ℝ E`). -/
theorem isKahler_of_isHermitian_of_finrank_eq_zero [FiniteDimensional ℂ E]
    (hn : Module.finrank ℂ E = 0) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    σ.IsKahler E := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hdim : Module.finrank ℝ E < 3 := by
    have hR := (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn); omega
  exact SmoothTwoForm.isKahler_iff_isClosed_and_isHermitian.mpr
    ⟨(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).mpr
      (SmoothForm.eq_zero_of_finrank_lt hdim (mextDerivₗ 𝓘(ℝ, E) 2 σ)), hσ⟩

/-- **Matsuo–Takahashi / Alexandrov–Ivanov balanced–SKT rigidity (`n ≤ 3`)**:
on any smooth complex manifold `M` modelled without boundary on `E` of complex dimension
`finrank ℂ E = n ≤ 3`, every smooth `2`-form `σ` that is both balanced and SKT is Kähler. -/
theorem isKahler_of_isBalanced_of_isSKT [FiniteDimensional ℂ E]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hle : n ≤ 3) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hbal : σ.IsBalanced E hn) (hskt : σ.IsSKT E) : σ.IsKahler E := by
  interval_cases n
  · exact isKahler_of_isHermitian_of_finrank_eq_zero hn hbal.isHermitian
  · exact hbal.isHermitian.isKahler_of_finrank_eq_one hn
  · exact (SmoothTwoForm.isBalanced_iff_isKahler_of_finrank_eq_two hn).mp hbal
  · exact isKahler_of_isBalanced_of_isSKT_of_finrank_eq_three hn hbal hskt

/-- In complex dimension `n ≤ 3`, being simultaneously balanced and SKT is equivalent to being
Kähler. -/
theorem isBalanced_and_isSKT_iff_isKahler [FiniteDimensional ℂ E]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hle : n ≤ 3) {σ : SmoothTwoForm 𝓘(ℝ, E) M} :
    (σ.IsBalanced E hn ∧ σ.IsSKT E) ↔ σ.IsKahler E :=
  ⟨fun ⟨hb, hs⟩ ↦ isKahler_of_isBalanced_of_isSKT hn hle hb hs,
    fun hk ↦ ⟨hk.isBalanced hn, hk.isSKT⟩⟩

end BalancedSKTRigidity

/-! ### 3. Heisenberg / Iwasawa Balanced Non-SKT Non-Kähler Witness on `ℂ × (ℂ × ℂ)` -/

section IwasawaWitness

/-- Complex dimension `finrank ℂ (ℂ × (ℂ × ℂ)) = 3`. -/
theorem finrank_complex_threeSpace : Module.finrank ℂ (ℂ × (ℂ × ℂ)) = 3 := by
  simp [Module.finrank_prod]

/-- First left-invariant `(1, 0)` `1`-form `φ₁ = dz₁` on the complex Heisenberg group
`ℂ × (ℂ × ℂ)`. -/
def iwasawaCoframe₁ : SmoothForm 𝓘(ℝ, ℂ × (ℂ × ℂ)) (ℂ × (ℂ × ℂ)) ℂ 1 :=
  SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff SmoothForm.complexDz

/-- Definitional formula for `HermitianManifold.iwasawaCoframe₁`. -/
theorem iwasawaCoframe₁_def :
    iwasawaCoframe₁ = SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff SmoothForm.complexDz :=
  by rfl

/-- Pointwise evaluation of `HermitianManifold.iwasawaCoframe₁`. -/
@[simp, grind =]
theorem iwasawaCoframe₁_apply (p : ℂ × (ℂ × ℂ))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ × (ℂ × ℂ)) p) :
    iwasawaCoframe₁.1 p v = (NormedSpace.fromTangentSpace p (v 0)).1 := by
  rw [iwasawaCoframe₁_def, SmoothForm.mpullback_apply, SmoothForm.complexDz_apply,
    NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]
  rfl

/-- Second left-invariant `(1, 0)` `1`-form `φ₂ = dz₂` on the complex Heisenberg group
`ℂ × (ℂ × ℂ)`. -/
def iwasawaCoframe₂ : SmoothForm 𝓘(ℝ, ℂ × (ℂ × ℂ)) (ℂ × (ℂ × ℂ)) ℂ 1 :=
  SmoothForm.mpullback (Prod.fst ∘ Prod.snd) (contDiff_fst.comp contDiff_snd).contMDiff
    SmoothForm.complexDz

/-- Definitional formula for `HermitianManifold.iwasawaCoframe₂`. -/
theorem iwasawaCoframe₂_def :
    iwasawaCoframe₂ =
      SmoothForm.mpullback (Prod.fst ∘ Prod.snd) (contDiff_fst.comp contDiff_snd).contMDiff
        SmoothForm.complexDz :=
  by rfl

/-- Pointwise evaluation of `HermitianManifold.iwasawaCoframe₂`. -/
@[simp, grind =]
theorem iwasawaCoframe₂_apply (p : ℂ × (ℂ × ℂ))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ × (ℂ × ℂ)) p) :
    iwasawaCoframe₂.1 p v = (NormedSpace.fromTangentSpace p (v 0)).2.1 := by
  have hfd : HasFDerivAt (Prod.fst ∘ Prod.snd)
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  rw [iwasawaCoframe₂_def, SmoothForm.mpullback_apply, SmoothForm.complexDz_apply,
    NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv, hfd.fderiv]
  rfl

/-- Third left-invariant `(1, 0)` `1`-form `φ₃ = dz₃ - z₁ dz₂` on the complex Heisenberg group
`ℂ × (ℂ × ℂ)`. -/
def iwasawaCoframe₃ : SmoothForm 𝓘(ℝ, ℂ × (ℂ × ℂ)) (ℂ × (ℂ × ℂ)) ℂ 1 :=
  SmoothForm.mpullback (Prod.snd ∘ Prod.snd) (contDiff_snd.comp contDiff_snd).contMDiff
      SmoothForm.complexDz -
    SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
      (SmoothForm.ofFunction ⟨Prod.fst, contDiff_fst.contMDiff⟩) iwasawaCoframe₂

/-- Definitional formula for `HermitianManifold.iwasawaCoframe₃`. -/
theorem iwasawaCoframe₃_def :
    iwasawaCoframe₃ =
      SmoothForm.mpullback (Prod.snd ∘ Prod.snd) (contDiff_snd.comp contDiff_snd).contMDiff
          SmoothForm.complexDz -
        SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (SmoothForm.ofFunction ⟨Prod.fst, contDiff_fst.contMDiff⟩) iwasawaCoframe₂ :=
  by rfl

/-- Pointwise evaluation of `HermitianManifold.iwasawaCoframe₃`. -/
@[simp, grind =]
theorem iwasawaCoframe₃_apply (p : ℂ × (ℂ × ℂ))
    (v : Fin 1 → TangentSpace 𝓘(ℝ, ℂ × (ℂ × ℂ)) p) :
    iwasawaCoframe₃.1 p v =
      (NormedSpace.fromTangentSpace p (v 0)).2.2 -
        p.1 * (NormedSpace.fromTangentSpace p (v 0)).2.1 := by
  have hfd : HasFDerivAt (Prod.snd ∘ Prod.snd)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have hfst : (SmoothForm.ofFunction (⟨Prod.fst, contDiff_fst.contMDiff⟩ :
      C^∞⟮𝓘(ℝ, ℂ × (ℂ × ℂ)), ℂ × (ℂ × ℂ); 𝓘(ℝ, ℂ), ℂ⟯)).1 p 0 = p.1 :=
    congr_fun (SmoothForm.ofFunction_apply_zero _) p
  rw [iwasawaCoframe₃_def, sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
    Pi.add_apply, Pi.neg_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.neg_apply, ← sub_eq_add_neg, SmoothForm.mpullback_apply,
    SmoothForm.complexDz_apply, NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv, hfd.fderiv,
    SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', pairedWedge_mulC_zero_left]
  have hcast : v ∘ Fin.cast (Nat.zero_add 1).symm = v := by funext i; fin_cases i; rfl
  rw [hcast, hfst, iwasawaCoframe₂_apply, NormedSpace.fromTangentSpace_apply]
  rfl

/-- Left-invariant Heisenberg / Iwasawa smooth Hermitian `2`-form
`ω_Iw = Re((i / 2)(φ₁ ∧ φ̄₁ + φ₂ ∧ φ̄₂ + φ₃ ∧ φ̄₃))`
`= (i / 2)(dz₁ ∧ dz̄₁ + dz₂ ∧ dz̄₂ + (dz₃ - z₁ dz₂) ∧ (dz̄₃ - z̄₁ dz̄₂))` on `ℂ × (ℂ × ℂ)`. -/
def iwasawaHermitianForm : SmoothTwoForm 𝓘(ℝ, ℂ × (ℂ × ℂ)) (ℂ × (ℂ × ℂ)) :=
  let conjMap : ℂ →L[ℝ] ℂ := Complex.conjCLE
  SmoothForm.mapCoeff Complex.reCLM
    ((Complex.I / 2 : ℂ) •
      (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          iwasawaCoframe₁ (SmoothForm.mapCoeff conjMap iwasawaCoframe₁) +
        SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          iwasawaCoframe₂ (SmoothForm.mapCoeff conjMap iwasawaCoframe₂) +
        SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          iwasawaCoframe₃ (SmoothForm.mapCoeff conjMap iwasawaCoframe₃)))

/-- Definitional formula for `HermitianManifold.iwasawaHermitianForm`. -/
theorem iwasawaHermitianForm_def :
    iwasawaHermitianForm =
      SmoothForm.mapCoeff Complex.reCLM
        ((Complex.I / 2 : ℂ) •
          (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
              iwasawaCoframe₁
              (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) iwasawaCoframe₁) +
            SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
              iwasawaCoframe₂
              (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) iwasawaCoframe₂) +
            SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
              iwasawaCoframe₃
              (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) iwasawaCoframe₃))) :=
  by rfl

private abbrev E₃ := ℂ × (ℂ × ℂ)

private theorem half_I_wedge_conj_im_zero (φ : SmoothForm 𝓘(ℝ, E₃) E₃ ℂ 1)
    (p : E₃) (v : Fin 2 → TangentSpace 𝓘(ℝ, E₃) p) :
    (((Complex.I / 2 : ℂ) •
      SmoothForm.wedgeWith mulC φ
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ)).1 p v).im = 0 := by
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_apply_one_one mulC.continuous₂,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mul_apply']
  set a : ℂ := φ.1 p ![v 0]
  set b : ℂ := φ.1 p ![v 1]
  simp only [div_eq_mul_inv, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
  norm_num
  ring

private theorem half_I_wedge_conj_re (φ : SmoothForm 𝓘(ℝ, E₃) E₃ ℂ 1)
    (p : E₃) (u w : TangentSpace 𝓘(ℝ, E₃) p) :
    (((Complex.I / 2 : ℂ) •
      SmoothForm.wedgeWith mulC φ
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ)).1 p ![u, w]).re =
      (φ.1 p ![u]).re * (φ.1 p ![w]).im - (φ.1 p ![u]).im * (φ.1 p ![w]).re := by
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_apply_one_one mulC.continuous₂,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.mul_apply']
  set a : ℂ := φ.1 p ![u]
  set b : ℂ := φ.1 p ![w]
  simp only [div_eq_mul_inv, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
  norm_num
  ring

/-- Complexification of `iwasawaHermitianForm` equals
`(i / 2) • (φ₁ ∧ φ̄₁ + φ₂ ∧ φ̄₂ + φ₃ ∧ φ̄₃)` directly, with zero imaginary discard. -/
theorem mapCoeff_ofReal_iwasawaHermitianForm :
    SmoothForm.mapCoeff Complex.ofRealCLM iwasawaHermitianForm =
      (Complex.I / 2 : ℂ) •
        (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            iwasawaCoframe₁
            (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) iwasawaCoframe₁) +
          SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            iwasawaCoframe₂
            (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) iwasawaCoframe₂) +
          SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            iwasawaCoframe₃
            (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) iwasawaCoframe₃)) := by
  ext p v
  rw [iwasawaHermitianForm_def, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply]
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, smul_add, smul_add, SmoothForm.add_toRoughForm,
      SmoothForm.add_toRoughForm, Pi.add_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.add_apply, Complex.add_im, Complex.add_im,
      half_I_wedge_conj_im_zero iwasawaCoframe₁ p v,
      half_I_wedge_conj_im_zero iwasawaCoframe₂ p v,
      half_I_wedge_conj_im_zero iwasawaCoframe₃ p v, add_zero, add_zero]

/-- Explicit real-coordinate evaluation of `HermitianManifold.iwasawaHermitianForm` at `p`. -/
@[grind =]
theorem iwasawaHermitianForm_eval₂ (p : ℂ × (ℂ × ℂ))
    (u w : TangentSpace 𝓘(ℝ, ℂ × (ℂ × ℂ)) p) :
    iwasawaHermitianForm.eval₂ p u w =
      let U := NormedSpace.fromTangentSpace p u
      let W := NormedSpace.fromTangentSpace p w
      (U.1.re * W.1.im - U.1.im * W.1.re) +
        (U.2.1.re * W.2.1.im - U.2.1.im * W.2.1.re) +
        ((U.2.2 - p.1 * U.2.1).re * (W.2.2 - p.1 * W.2.1).im -
          (U.2.2 - p.1 * U.2.1).im * (W.2.2 - p.1 * W.2.1).re) := by
  rw [SmoothBundleForm.eval₂_apply, iwasawaHermitianForm_def, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, Complex.reCLM_apply, smul_add, smul_add,
    SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm, Pi.add_apply, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply,
    Complex.add_re, Complex.add_re,
    half_I_wedge_conj_re iwasawaCoframe₁ p u w,
    half_I_wedge_conj_re iwasawaCoframe₂ p u w,
    half_I_wedge_conj_re iwasawaCoframe₃ p u w]
  simp only [iwasawaCoframe₁_apply, iwasawaCoframe₂_apply, iwasawaCoframe₃_apply,
    Matrix.cons_val_zero]

private theorem isOfType_one_zero_of_apply {φ : SmoothForm 𝓘(ℝ, E₃) E₃ ℂ 1}
    (hφ : ∀ (p : E₃) (v : TangentSpace 𝓘(ℝ, E₃) p),
      φ.1 p ![ofComplexManifold E₃ E₃ p v] = Complex.I * φ.1 p ![v]) :
    φ.IsOfType (ofComplexManifold E₃ E₃) 1 0 := by
  rw [SmoothForm.isOfType_iff_forall]
  refine ⟨rfl, fun p ↦ ?_⟩
  refine (ContinuousAlternatingMap.isOfType_one_zero_iff (φ.1 p)).mpr fun v ↦ ?_
  simpa only [smul_eq_mul] using hφ p v

private theorem fromTangentSpace_ofComplex_E₃ (p : E₃) (v : TangentSpace 𝓘(ℝ, E₃) p) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p (ofComplexManifold E₃ E₃ p v) =
      Complex.I • NormedSpace.fromTangentSpace (𝕜 := ℝ) p v :=
  (NormedSpace.fromTangentSpace_apply p _).trans
    ((ofComplexManifold_apply (E := E₃) (M := E₃) p v).trans
      (congrArg (Complex.I • ·) (NormedSpace.fromTangentSpace_apply p v).symm))

private theorem isOfType_iwasawaCoframe₁ :
    iwasawaCoframe₁.IsOfType (ofComplexManifold E₃ E₃) 1 0 :=
  isOfType_one_zero_of_apply fun p v ↦ by
    rw [iwasawaCoframe₁_apply, iwasawaCoframe₁_apply]
    simp only [Matrix.cons_val_zero, fromTangentSpace_ofComplex_E₃]; rfl

private theorem isOfType_iwasawaCoframe₂ :
    iwasawaCoframe₂.IsOfType (ofComplexManifold E₃ E₃) 1 0 :=
  isOfType_one_zero_of_apply fun p v ↦ by
    rw [iwasawaCoframe₂_apply, iwasawaCoframe₂_apply]
    simp only [Matrix.cons_val_zero, fromTangentSpace_ofComplex_E₃]; rfl

private theorem isOfType_iwasawaCoframe₃ :
    iwasawaCoframe₃.IsOfType (ofComplexManifold E₃ E₃) 1 0 :=
  isOfType_one_zero_of_apply fun p v ↦ by
    rw [iwasawaCoframe₃_apply, iwasawaCoframe₃_apply]
    simp only [Matrix.cons_val_zero, fromTangentSpace_ofComplex_E₃,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- The Iwasawa `2`-form `iwasawaHermitianForm` is Hermitian everywhere on `ℂ × (ℂ × ℂ)`. -/
theorem isHermitian_iwasawaHermitianForm : iwasawaHermitianForm.IsHermitian (ℂ × (ℂ × ℂ)) := by
  let J := ofComplexManifold E₃ E₃
  have hconj_smul (c z : ℂ) :
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) = conj c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    map_mul (starRingEnd ℂ) c z
  have h11 (φ : SmoothForm 𝓘(ℝ, E₃) E₃ ℂ 1) (hφ : φ.IsOfType J 1 0) :
      (SmoothForm.wedgeWith mulC φ
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ)).IsOfType J 1 1 :=
    hφ.wedgeWith mulC_smul_left mulC_smul_right (hφ.mapCoeff_of_map_smul_conj hconj_smul)
  have hr11 : iwasawaHermitianForm.IsRealOneOne E₃ := by
    rw [SmoothTwoForm.isRealOneOne_iff_isOfType_one_one, mapCoeff_ofReal_iwasawaHermitianForm]
    exact (((h11 _ isOfType_iwasawaCoframe₁).add (h11 _ isOfType_iwasawaCoframe₂)).add
      (h11 _ isOfType_iwasawaCoframe₃)).smul _
  refine SmoothTwoForm.isHermitian_iff.mpr ⟨SmoothTwoForm.isRealOneOne_iff.mp hr11,
    SmoothTwoForm.tames_iff.mpr fun p v hv ↦ ?_⟩
  let u : E₃ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p v
  have hu : u ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective
    (h0.trans (map_zero _).symm))
  rw [iwasawaHermitianForm_eval₂, fromTangentSpace_ofComplex_E₃]
  change 0 < (u.1.re * (Complex.I * u.1).im - u.1.im * (Complex.I * u.1).re) +
      (u.2.1.re * (Complex.I * u.2.1).im - u.2.1.im * (Complex.I * u.2.1).re) +
      ((u.2.2 - p.1 * u.2.1).re * (Complex.I * u.2.2 - p.1 * (Complex.I * u.2.1)).im -
        (u.2.2 - p.1 * u.2.1).im * (Complex.I * u.2.2 - p.1 * (Complex.I * u.2.1)).re)
  have hsubI : Complex.I * u.2.2 - p.1 * (Complex.I * u.2.1) =
      Complex.I * (u.2.2 - p.1 * u.2.1) := by ring
  have hnorm (z : ℂ) : z.re * (Complex.I * z).im - z.im * (Complex.I * z).re =
      Complex.normSq z := by
    rw [Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  rw [hsubI, hnorm, hnorm, hnorm]
  by_cases h1 : u.1 ≠ 0
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h1) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  · push Not at h1
    by_cases h2 : u.2.1 ≠ 0
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h2))
        (Complex.normSq_nonneg _)
    · push Not at h2
      have h3 : u.2.2 ≠ 0 := fun h3 ↦ hu (Prod.ext h1 (Prod.ext h2 h3))
      have h3' : u.2.2 - p.1 * u.2.1 ≠ 0 := by simpa [h2] using h3
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        (Complex.normSq_pos.mpr h3')

private theorem complexDz_eq_mextDerivₗ_id :
    SmoothForm.complexDz =
      mextDerivₗ 𝓘(ℝ, ℂ) 0
        (SmoothForm.ofFunction (⟨id, contDiff_id.contMDiff⟩ : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℂ), ℂ⟯)) := by
  let idMap : C^∞⟮𝓘(ℝ, ℂ), ℂ; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨id, contDiff_id.contMDiff⟩
  ext z v
  rw [SmoothForm.complexDz_apply, NormedSpace.fromTangentSpace_apply, mextDerivₗ_apply,
    SmoothForm.coe_ofFunction idMap, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, mvfderiv_eq_fderiv_apply]
  change v 0 = fderiv ℝ id z (v 0)
  rw [(hasFDerivAt_id z).fderiv]; rfl

private theorem mextDerivₗ_complexDz : mextDerivₗ 𝓘(ℝ, ℂ) 1 SmoothForm.complexDz = 0 := by
  rw [complexDz_eq_mextDerivₗ_id]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, ℂ) 0) _

private theorem mextDerivₗ_mpullback_complexDz {g : E₃ → ℂ}
    (hg : ContMDiff 𝓘(ℝ, E₃) 𝓘(ℝ, ℂ) ∞ g) :
    mextDerivₗ 𝓘(ℝ, E₃) 1 (SmoothForm.mpullback g hg SmoothForm.complexDz) = 0 := by
  rw [SmoothForm.mextDerivₗ_mpullback, mextDerivₗ_complexDz, LinearMap.map_zero]

private abbrev conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE

private theorem conjCLM_smul (c z : ℂ) : conjCLM (c • z) = conj c • conjCLM z :=
  map_mul (starRingEnd ℂ) c z

private theorem del_eq_zero_of_isOfType_one_zero
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hφ : φ.IsOfType (ofComplexManifold E M) 1 0) (hd : mextDerivₗ 𝓘(ℝ, E) 1 φ = 0) :
    (ofComplexManifold E M).del φ = 0 ∧ (ofComplexManifold E M).delBar φ = 0 ∧
      (ofComplexManifold E M).del (SmoothForm.mapCoeff conjCLM φ) = 0 ∧
      (ofComplexManifold E M).delBar (SmoothForm.mapCoeff conjCLM φ) = 0 := by
  have hdel : (ofComplexManifold E M).del φ = 0 := by rw [hφ.del_eq, hd, map_zero]
  have hdb : (ofComplexManifold E M).delBar φ = 0 := by rw [hφ.delBar_eq, hd, map_zero]
  refine ⟨hdel, hdb, ?_, ?_⟩
  · rw [← (ofComplexManifold E M).mapCoeff_delBar_of_map_smul_conj conjCLM_smul, hdb, map_zero]
  · rw [← (ofComplexManifold E M).mapCoeff_del_of_map_smul_conj conjCLM_smul, hdel, map_zero]

private theorem delBar_wedge_conj_of_closed
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hφ : φ.IsOfType (ofComplexManifold E M) 1 0) (hd : mextDerivₗ 𝓘(ℝ, E) 1 φ = 0) :
    (ofComplexManifold E M).delBar
      (SmoothForm.wedgeWith mulC φ (SmoothForm.mapCoeff conjCLM φ)) = 0 := by
  have hcast {d : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ d) (hc : d = d) :
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, E) M ℂ q) hc α = α := rfl
  obtain ⟨_, hdb, _, hdbc⟩ := del_eq_zero_of_isOfType_one_zero hφ hd
  rw [(ofComplexManifold E M).delBar_wedgeWith mulC_smul_left mulC_smul_right φ
    (SmoothForm.mapCoeff conjCLM φ), hcast, hcast, hdb, hdbc,
    LinearMap.map_zero₂, map_zero, smul_zero, add_zero]

private theorem heisenberg_delBar
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {φ₁ φ₂ φ₃ : SmoothForm 𝓘(ℝ, E) M ℂ 1} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hφ₁ : φ₁.IsOfType (ofComplexManifold E M) 1 0) (hd₁ : mextDerivₗ 𝓘(ℝ, E) 1 φ₁ = 0)
    (hφ₂ : φ₂.IsOfType (ofComplexManifold E M) 1 0) (hd₂ : mextDerivₗ 𝓘(ℝ, E) 1 φ₂ = 0)
    (hφ₃ : φ₃.IsOfType (ofComplexManifold E M) 1 0)
    (hd₃ : mextDerivₗ 𝓘(ℝ, E) 1 φ₃ = -SmoothForm.wedgeWith mulC φ₁ φ₂)
    (hσC : SmoothForm.mapCoeff Complex.ofRealCLM σ =
      (Complex.I / 2 : ℂ) •
        (SmoothForm.wedgeWith mulC φ₁ (SmoothForm.mapCoeff conjCLM φ₁) +
          SmoothForm.wedgeWith mulC φ₂ (SmoothForm.mapCoeff conjCLM φ₂) +
          SmoothForm.wedgeWith mulC φ₃ (SmoothForm.mapCoeff conjCLM φ₃))) :
    (ofComplexManifold E M).del φ₃ = -SmoothForm.wedgeWith mulC φ₁ φ₂ ∧
      (ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ) =
        (Complex.I / 2 : ℂ) • SmoothForm.wedgeWith mulC φ₃
          (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM φ₁)
            (SmoothForm.mapCoeff conjCLM φ₂)) := by
  have hcast {d : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ d) (hc : d = d) :
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, E) M ℂ q) hc α = α := rfl
  have h20 : (SmoothForm.wedgeWith mulC φ₁ φ₂).IsOfType (ofComplexManifold E M) 2 0 :=
    hφ₁.wedgeWith mulC_smul_left mulC_smul_right hφ₂
  have hdel₃ : (ofComplexManifold E M).del φ₃ = -SmoothForm.wedgeWith mulC φ₁ φ₂ := by
    rw [hφ₃.del_eq, hd₃, map_neg, h20.typeProjection_self]
  have hdb₃ : (ofComplexManifold E M).delBar φ₃ = 0 := by
    rw [hφ₃.delBar_eq, hd₃, map_neg,
      h20.typeProjection_of_ne (by decide : ((1, 1) : ℕ × ℕ) ≠ (2, 0)), neg_zero]
  have hdbc₃ : (ofComplexManifold E M).delBar (SmoothForm.mapCoeff conjCLM φ₃) =
      -SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM φ₁)
        (SmoothForm.mapCoeff conjCLM φ₂) := by
    rw [← (ofComplexManifold E M).mapCoeff_del_of_map_smul_conj conjCLM_smul, hdel₃, map_neg,
      SmoothForm.mapCoeff_wedgeWith mulC mulC conjCLM conjCLM conjCLM conjCLM_smul]
  refine ⟨hdel₃, ?_⟩
  rw [hσC, LinearMap.map_smul, map_add, map_add,
    delBar_wedge_conj_of_closed hφ₁ hd₁, delBar_wedge_conj_of_closed hφ₂ hd₂,
    zero_add, zero_add,
    (ofComplexManifold E M).delBar_wedgeWith mulC_smul_left mulC_smul_right φ₃
      (SmoothForm.mapCoeff conjCLM φ₃), hcast, hcast, hdb₃, hdbc₃,
    LinearMap.map_zero₂, zero_add, pow_one, map_neg, neg_one_smul ℝ, _root_.neg_neg]

private theorem heisenberg_del_delBar
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {φ₁ φ₂ φ₃ : SmoothForm 𝓘(ℝ, E) M ℂ 1} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hφ₁ : φ₁.IsOfType (ofComplexManifold E M) 1 0) (hd₁ : mextDerivₗ 𝓘(ℝ, E) 1 φ₁ = 0)
    (hφ₂ : φ₂.IsOfType (ofComplexManifold E M) 1 0) (hd₂ : mextDerivₗ 𝓘(ℝ, E) 1 φ₂ = 0)
    (hdel₃ : (ofComplexManifold E M).del φ₃ = -SmoothForm.wedgeWith mulC φ₁ φ₂)
    (hdb_σC : (ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ) =
      (Complex.I / 2 : ℂ) • SmoothForm.wedgeWith mulC φ₃
        (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM φ₁)
          (SmoothForm.mapCoeff conjCLM φ₂))) :
    (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ)) =
      (-(Complex.I / 2 : ℂ)) • SmoothForm.wedgeWith mulC
        (SmoothForm.wedgeWith mulC φ₁ φ₂)
        (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM φ₁)
          (SmoothForm.mapCoeff conjCLM φ₂)) := by
  have hcast {d : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ d) (hc : d = d) :
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, E) M ℂ q) hc α = α := rfl
  obtain ⟨_, _, hdc₁, _⟩ := del_eq_zero_of_isOfType_one_zero hφ₁ hd₁
  obtain ⟨_, _, hdc₂, _⟩ := del_eq_zero_of_isOfType_one_zero hφ₂ hd₂
  have hdel_c12 : (ofComplexManifold E M).del
      (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM φ₁)
        (SmoothForm.mapCoeff conjCLM φ₂)) = 0 := by
    rw [(ofComplexManifold E M).del_wedgeWith mulC_smul_left mulC_smul_right
      (SmoothForm.mapCoeff conjCLM φ₁) (SmoothForm.mapCoeff conjCLM φ₂), hcast, hcast,
      hdc₁, hdc₂, LinearMap.map_zero₂, map_zero, smul_zero, add_zero]
  rw [hdb_σC, LinearMap.map_smul,
    (ofComplexManifold E M).del_wedgeWith mulC_smul_left mulC_smul_right φ₃
      (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM φ₁)
        (SmoothForm.mapCoeff conjCLM φ₂)),
    hcast, hcast, hdel₃, hdel_c12, map_zero, smul_zero, add_zero, LinearMap.map_neg₂,
    smul_neg, ← neg_smul]

private theorem heisenberg_wedge_mextDerivₗ_eq_zero
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {φ₁ φ₂ φ₃ : SmoothForm 𝓘(ℝ, E) M ℂ 1} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσC : SmoothForm.mapCoeff Complex.ofRealCLM σ =
      (Complex.I / 2 : ℂ) •
        (SmoothForm.wedgeWith mulC φ₁ (SmoothForm.mapCoeff conjCLM φ₁) +
          SmoothForm.wedgeWith mulC φ₂ (SmoothForm.mapCoeff conjCLM φ₂) +
          SmoothForm.wedgeWith mulC φ₃ (SmoothForm.mapCoeff conjCLM φ₃)))
    (hdb_σC : (ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ) =
      (Complex.I / 2 : ℂ) • SmoothForm.wedgeWith mulC φ₃
        (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM φ₁)
          (SmoothForm.mapCoeff conjCLM φ₂))) :
    SmoothForm.wedge σ (mextDerivₗ 𝓘(ℝ, E) 2 σ) = 0 := by
  have hw_db : SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff Complex.ofRealCLM σ)
      ((ofComplexManifold E M).delBar (SmoothForm.mapCoeff Complex.ofRealCLM σ)) = 0 := by
    rw [hdb_σC, hσC,
      SmoothForm.wedgeWith_smul_right_of_map_smul mulC (mulC_smul_right _),
      SmoothForm.wedgeWith_smul_left_of_map_smul mulC (mulC_smul_left _)]
    suffices h0 : SmoothForm.wedgeWith mulC
        (SmoothForm.wedgeWith mulC φ₁ (SmoothForm.mapCoeff conjCLM φ₁) +
          SmoothForm.wedgeWith mulC φ₂ (SmoothForm.mapCoeff conjCLM φ₂) +
          SmoothForm.wedgeWith mulC φ₃ (SmoothForm.mapCoeff conjCLM φ₃))
        (SmoothForm.wedgeWith mulC φ₃
          (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM φ₁)
            (SmoothForm.mapCoeff conjCLM φ₂))) = 0 by
      rw [h0, smul_zero, smul_zero]
    rw [LinearMap.map_add₂, LinearMap.map_add₂]
    ext p v
    have hv : v = ![v 0, v 1, v 2, v 3, v 4] := by funext i; fin_cases i <;> rfl
    rw [hv]
    simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', pairedWedge_mulC_two_three,
      pairedWedge_mulC_one_two,
      ContinuousAlternatingMap.pairedWedge_apply_one_one mulC.continuous₂,
      ContinuousLinearMap.mul_apply']
    change _ = (0 : ℂ)
    ring
  have hσC_conj : SmoothForm.mapCoeff conjCLM (SmoothForm.mapCoeff Complex.ofRealCLM σ) =
      SmoothForm.mapCoeff Complex.ofRealCLM σ := by
    ext p v; simp [conjCLM, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hw_del : SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff Complex.ofRealCLM σ)
      ((ofComplexManifold E M).del (SmoothForm.mapCoeff Complex.ofRealCLM σ)) = 0 := by
    have hc := congrArg (SmoothForm.mapCoeff conjCLM) hw_db
    rwa [SmoothForm.mapCoeff_wedgeWith mulC mulC conjCLM conjCLM conjCLM conjCLM_smul,
      map_zero, hσC_conj,
      (ofComplexManifold E M).mapCoeff_delBar_of_map_smul_conj conjCLM_smul, hσC_conj] at hc
  have hw_dC : SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff Complex.ofRealCLM σ)
      (mextDerivₗ 𝓘(ℝ, E) 2 (SmoothForm.mapCoeff Complex.ofRealCLM σ)) = 0 := by
    rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold (SmoothForm.mapCoeff Complex.ofRealCLM σ),
      map_add, hw_del, hw_db, add_zero]
  have hm : SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.wedge σ (mextDerivₗ 𝓘(ℝ, E) 2 σ)) =
      SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff Complex.ofRealCLM σ)
        (mextDerivₗ 𝓘(ℝ, E) 2 (SmoothForm.mapCoeff Complex.ofRealCLM σ)) := by
    rw [SmoothForm.wedge_def, SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ) mulC
      Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM (fun a b ↦ Complex.ofReal_mul a b),
      ← SmoothForm.mextDerivₗ_mapCoeff Complex.ofRealCLM σ]
  rw [← hm] at hw_dC
  ext p v
  have hp := congrArg (fun γ : SmoothForm 𝓘(ℝ, E) M ℂ 5 ↦ (γ.1 p v).re) hw_dC
  simpa [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] using hp

private theorem wedge_two_two_conj_apply
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (φ₁ φ₂ : SmoothForm 𝓘(ℝ, E) M ℂ 1) (x : M) (e₁ e₂ e₃ e₄ : TangentSpace 𝓘(ℝ, E) x)
    (h11 : φ₁.1 x ![e₁] = 1) (h12 : φ₁.1 x ![e₂] = 0)
    (h13 : φ₁.1 x ![e₃] = Complex.I) (h14 : φ₁.1 x ![e₄] = 0)
    (h21 : φ₂.1 x ![e₁] = 0) (h22 : φ₂.1 x ![e₂] = 1)
    (h23 : φ₂.1 x ![e₃] = 0) (h24 : φ₂.1 x ![e₄] = Complex.I) :
    (SmoothForm.wedgeWith mulC (SmoothForm.wedgeWith mulC φ₁ φ₂)
      (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM φ₁)
        (SmoothForm.mapCoeff conjCLM φ₂))).1 x ![e₁, e₂, e₃, e₄] = -4 := by
  rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', pairedWedge_mulC_two_two]
  repeat rw [SmoothForm.wedgeWith_apply_one_one]
  simp only [mulC, ContinuousLinearMap.mul_apply', SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, conjCLM, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    h11, h12, h13, h14, h21, h22, h23, h24, map_one, map_zero, Complex.conj_I]
  linear_combination 4 * Complex.I_sq

private theorem mextDerivₗ_fst_ofFunction :
    mextDerivₗ 𝓘(ℝ, E₃) 0
      (SmoothForm.ofFunction (⟨Prod.fst, contDiff_fst.contMDiff⟩ :
        C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, ℂ), ℂ⟯)) = iwasawaCoframe₁ := by
  let fstMap : C^∞⟮𝓘(ℝ, E₃), E₃; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨Prod.fst, contDiff_fst.contMDiff⟩
  ext p v
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction fstMap, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, mvfderiv_eq_fderiv_apply,
    iwasawaCoframe₁_apply, NormedSpace.fromTangentSpace_apply]
  change fderiv ℝ Prod.fst p (v 0) = (v 0).1
  rw [hasFDerivAt_fst.fderiv]
  rfl

private theorem mextDerivₗ_iwasawaCoframe₃ :
    mextDerivₗ 𝓘(ℝ, E₃) 1 iwasawaCoframe₃ =
      -SmoothForm.wedgeWith mulC iwasawaCoframe₁ iwasawaCoframe₂ := by
  have hcast {d : ℕ} (α : SmoothForm 𝓘(ℝ, E₃) E₃ ℂ d) (hc : d = d) :
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm 𝓘(ℝ, E₃) E₃ ℂ q) hc α = α := rfl
  rw [iwasawaCoframe₃_def, map_sub, mextDerivₗ_mpullback_complexDz,
    SmoothForm.mextDerivₗ_wedgeWith mulC
      (SmoothForm.ofFunction ⟨Prod.fst, contDiff_fst.contMDiff⟩) iwasawaCoframe₂,
    hcast, hcast, mextDerivₗ_fst_ofFunction, iwasawaCoframe₂_def,
    mextDerivₗ_mpullback_complexDz, map_zero, smul_zero, add_zero, zero_sub, ← iwasawaCoframe₂_def]

/-- The Iwasawa `2`-form `iwasawaHermitianForm` is balanced (`d(ω_Iw²) = 0`) on
`ℂ × (ℂ × ℂ)`. -/
theorem isBalanced_iwasawaHermitianForm :
    iwasawaHermitianForm.IsBalanced (ℂ × (ℂ × ℂ)) finrank_complex_threeSpace := by
  obtain ⟨_, hdb⟩ := heisenberg_delBar
    isOfType_iwasawaCoframe₁ (mextDerivₗ_mpullback_complexDz _)
    isOfType_iwasawaCoframe₂ (mextDerivₗ_mpullback_complexDz _)
    isOfType_iwasawaCoframe₃ mextDerivₗ_iwasawaCoframe₃
    mapCoeff_ofReal_iwasawaHermitianForm
  have hw_real := heisenberg_wedge_mextDerivₗ_eq_zero mapCoeff_ofReal_iwasawaHermitianForm hdb
  exact SmoothTwoForm.isBalanced_iff.mpr
    ⟨isHermitian_iwasawaHermitianForm,
      wedge_mextDerivₗ_eq_zero_of_wedgePow_two_isClosed.mpr hw_real⟩

/-- The Iwasawa `2`-form `iwasawaHermitianForm` is Gauduchon on `ℂ × (ℂ × ℂ)`. -/
theorem isGauduchon_iwasawaHermitianForm :
    iwasawaHermitianForm.IsGauduchon (ℂ × (ℂ × ℂ)) finrank_complex_threeSpace :=
  isBalanced_iwasawaHermitianForm.isGauduchon

/-- The Iwasawa `2`-form `iwasawaHermitianForm` is not SKT (`∂∂̄(ω_Iw)_ℂ ≠ 0`) on
`ℂ × (ℂ × ℂ)`. -/
theorem not_isSKT_iwasawaHermitianForm : ¬ iwasawaHermitianForm.IsSKT (ℂ × (ℂ × ℂ)) := by
  intro hskt
  obtain ⟨hdel₃, hdb⟩ := heisenberg_delBar
    isOfType_iwasawaCoframe₁ (mextDerivₗ_mpullback_complexDz _)
    isOfType_iwasawaCoframe₂ (mextDerivₗ_mpullback_complexDz _)
    isOfType_iwasawaCoframe₃ mextDerivₗ_iwasawaCoframe₃
    mapCoeff_ofReal_iwasawaHermitianForm
  have hdd_eq := heisenberg_del_delBar
    isOfType_iwasawaCoframe₁ (mextDerivₗ_mpullback_complexDz _)
    isOfType_iwasawaCoframe₂ (mextDerivₗ_mpullback_complexDz _) hdel₃ hdb
  have hdd := (SmoothTwoForm.isSKT_iff.mp hskt).2
  rw [hdd_eq] at hdd
  let e₁ : TangentSpace 𝓘(ℝ, E₃) (0 : E₃) := ((1 : ℂ), ((0 : ℂ), (0 : ℂ)))
  let e₂ : TangentSpace 𝓘(ℝ, E₃) (0 : E₃) := ((0 : ℂ), ((1 : ℂ), (0 : ℂ)))
  let e₃ : TangentSpace 𝓘(ℝ, E₃) (0 : E₃) := (Complex.I, ((0 : ℂ), (0 : ℂ)))
  let e₄ : TangentSpace 𝓘(ℝ, E₃) (0 : E₃) := ((0 : ℂ), (Complex.I, (0 : ℂ)))
  have heval := congrArg
    (fun γ : SmoothForm 𝓘(ℝ, E₃) E₃ ℂ 4 ↦ γ.1 (0 : E₃) ![e₁, e₂, e₃, e₄]) hdd
  have hw4 : (SmoothForm.wedgeWith mulC (SmoothForm.wedgeWith mulC iwasawaCoframe₁ iwasawaCoframe₂)
      (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff conjCLM iwasawaCoframe₁)
        (SmoothForm.mapCoeff conjCLM iwasawaCoframe₂))).1 (0 : E₃) ![e₁, e₂, e₃, e₄] = -4 :=
    wedge_two_two_conj_apply iwasawaCoframe₁ iwasawaCoframe₂ (0 : E₃) e₁ e₂ e₃ e₄
      (by rw [iwasawaCoframe₁_apply]; rfl) (by rw [iwasawaCoframe₁_apply]; rfl)
      (by rw [iwasawaCoframe₁_apply]; rfl) (by rw [iwasawaCoframe₁_apply]; rfl)
      (by rw [iwasawaCoframe₂_apply]; rfl) (by rw [iwasawaCoframe₂_apply]; rfl)
      (by rw [iwasawaCoframe₂_apply]; rfl) (by rw [iwasawaCoframe₂_apply]; rfl)
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, hw4] at heval
  change (-(Complex.I / 2 : ℂ)) * (-4 : ℂ) = 0 at heval
  exact (by norm_num [Complex.I_ne_zero] : (-(Complex.I / 2 : ℂ)) * (-4 : ℂ) ≠ 0) heval

/-- The Iwasawa `2`-form `iwasawaHermitianForm` is not astheno-Kähler on `ℂ × (ℂ × ℂ)`. -/
theorem not_isAsthenoKahler_iwasawaHermitianForm :
    ¬ iwasawaHermitianForm.IsAsthenoKahler (ℂ × (ℂ × ℂ)) finrank_complex_threeSpace :=
  mt (SmoothTwoForm.isAsthenoKahler_iff_isSKT_of_finrank_eq_three finrank_complex_threeSpace).mp
    not_isSKT_iwasawaHermitianForm

/-- The Iwasawa `2`-form `iwasawaHermitianForm` is not Kähler on `ℂ × (ℂ × ℂ)`. -/
theorem not_isKahler_iwasawaHermitianForm : ¬ iwasawaHermitianForm.IsKahler (ℂ × (ℂ × ℂ)) :=
  mt SmoothTwoForm.IsKahler.isSKT not_isSKT_iwasawaHermitianForm

/-- **Sharpness of Matsuo–Takahashi balanced–SKT rigidity (`n = 3`)**:
the Heisenberg / Iwasawa `2`-form `iwasawaHermitianForm` on `ℂ × (ℂ × ℂ)` is Hermitian, balanced,
and Gauduchon, yet neither SKT, astheno-Kähler, nor Kähler. -/
theorem isBalanced_and_not_isSKT_and_not_isKahler_iwasawaHermitianForm :
    iwasawaHermitianForm.IsHermitian (ℂ × (ℂ × ℂ)) ∧
      iwasawaHermitianForm.IsBalanced (ℂ × (ℂ × ℂ)) finrank_complex_threeSpace ∧
      iwasawaHermitianForm.IsGauduchon (ℂ × (ℂ × ℂ)) finrank_complex_threeSpace ∧
      ¬ iwasawaHermitianForm.IsSKT (ℂ × (ℂ × ℂ)) ∧
      ¬ iwasawaHermitianForm.IsAsthenoKahler (ℂ × (ℂ × ℂ)) finrank_complex_threeSpace ∧
      ¬ iwasawaHermitianForm.IsKahler (ℂ × (ℂ × ℂ)) :=
  ⟨isHermitian_iwasawaHermitianForm, isBalanced_iwasawaHermitianForm,
    isGauduchon_iwasawaHermitianForm, not_isSKT_iwasawaHermitianForm,
    not_isAsthenoKahler_iwasawaHermitianForm, not_isKahler_iwasawaHermitianForm⟩

end IwasawaWitness

end HermitianManifold
