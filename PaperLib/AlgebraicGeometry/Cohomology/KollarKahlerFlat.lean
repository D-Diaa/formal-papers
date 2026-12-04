module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarKahlerIdentities

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar

/-!
# Global Formal Adjoints and Flat-Metric Identification on Kähler Manifolds

This module defines the global scalar formal adjoints `∂^* = -⋆_ℂ ∘ ∂̄ ∘ ⋆_ℂ` (`delSmoothAdj`)
and `∂̄^* = -⋆_ℂ ∘ ∂ ∘ ⋆_ℂ` (`delBarSmoothAdj`) on smooth `ℂ`-valued forms over a Kähler
`d`-manifold `(M, σ)`, proves their naturality under local biholomorphisms and bidegree shifts,
constructs the constant flat Kähler form `stdKahlerSmoothForm d` on `ℂᵈ`, identifies `⋆_ℂ`,
`∂`, `∂̄`, `∂^*`, and `∂̄^*` on open subsets `W ⊆ ℂᵈ` with their flat model counterparts, and
proves pointwise agreement of `complexHodgeStar` with `starFlat` at any flat point.

## Main declarations

* `AlgebraicGeometry.Kollar.delSmoothAdj`, `AlgebraicGeometry.Kollar.delBarSmoothAdj`:
  global formal adjoints `∂^*` and `∂̄^*` on smooth `ℂ`-valued forms.
* `AlgebraicGeometry.Kollar.delSmoothAdj_mpullback`,
  `AlgebraicGeometry.Kollar.delBarSmoothAdj_mpullback`: naturality under local biholomorphisms.
* `AlgebraicGeometry.Kollar.stdKahlerSmoothForm`,
  `AlgebraicGeometry.Kollar.isKahler_stdKahlerSmoothForm`: standard constant flat Kähler form
  on `ℂᵈ`.
* `AlgebraicGeometry.Kollar.delSmoothAdj_stdKahler_open_eq_flat`: on an open subset `W ⊆ ℂᵈ`
  equipped with the flat Kähler metric, `delSmoothAdj` and `delBarSmoothAdj` agree pointwise
  with `flatDelAdjoint` and `flatDelBarAdjoint`.
* `AlgebraicGeometry.Kollar.complexHodgeStar_eq_starFlat_of_flat`: pointwise identification of
  `complexHodgeStar` with `starFlat` at a flat point.
-/

@[expose] public section

noncomputable section

open Bundle Complex Filter Finset Function Set TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate Matrix
open scoped RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexKF (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-! ### 1. Global Formal Adjoints `∂^*` and `∂̄^*` and Biholomorphism Naturality -/

section FormalAdjoints

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

/-- Global formal adjoint `∂^* = -⋆_ℂ ∘ ∂̄ ∘ ⋆_ℂ` on smooth `ℂ`-valued `(k + 1)`-forms over a
Kähler `d`-manifold `(M, σ)` (and `0` when `k + 1 > 2d`). -/
def delSmoothAdj {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1) →ₗ[ℂ] SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k :=
  if hk : k + 1 ≤ 2 * d then
    -(complexHodgeStar hσ (show (2 * d - (k + 1) + 1) + k = 2 * d by omega)).comp
      (((ofComplexManifold (Fin d → ℂ) M).delBar (k := 2 * d - (k + 1))).comp
        (complexHodgeStar hσ (show (k + 1) + (2 * d - (k + 1)) = 2 * d by omega)))
  else 0

/-- Global formal adjoint `∂̄^* = -⋆_ℂ ∘ ∂ ∘ ⋆_ℂ` on smooth `ℂ`-valued `(k + 1)`-forms over a
Kähler `d`-manifold `(M, σ)` (and `0` when `k + 1 > 2d`). -/
def delBarSmoothAdj {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (k : ℕ) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1) →ₗ[ℂ] SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k :=
  if hk : k + 1 ≤ 2 * d then
    -(complexHodgeStar hσ (show (2 * d - (k + 1) + 1) + k = 2 * d by omega)).comp
      (((ofComplexManifold (Fin d → ℂ) M).del (k := 2 * d - (k + 1))).comp
        (complexHodgeStar hσ (show (k + 1) + (2 * d - (k + 1)) = 2 * d by omega)))
  else 0

/-- Explicit formula for `delSmoothAdj` when `(k + 1) + l = 2 * d`. -/
theorem delSmoothAdj_of_le {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k l : ℕ} (hkl : (k + 1) + l = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1)) :
    delSmoothAdj hσ k φ =
      -complexHodgeStar hσ (show (l + 1) + k = 2 * d by omega)
        ((ofComplexManifold (Fin d → ℂ) M).delBar (complexHodgeStar hσ hkl φ)) := by
  have hk : k + 1 ≤ 2 * d := by omega
  have hl : l = 2 * d - (k + 1) := by omega
  subst hl
  simp only [delSmoothAdj, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply]

/-- Explicit formula for `delBarSmoothAdj` when `(k + 1) + l = 2 * d`. -/
theorem delBarSmoothAdj_of_le {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {k l : ℕ} (hkl : (k + 1) + l = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1)) :
    delBarSmoothAdj hσ k φ =
      -complexHodgeStar hσ (show (l + 1) + k = 2 * d by omega)
        ((ofComplexManifold (Fin d → ℂ) M).del (complexHodgeStar hσ hkl φ)) := by
  have hk : k + 1 ≤ 2 * d := by omega
  have hl : l = 2 * d - (k + 1) := by omega
  subst hl
  simp only [delBarSmoothAdj, hk, ↓reduceDIte, LinearMap.neg_apply, LinearMap.comp_apply]

/-- `delSmoothAdj` vanishes above the top real degree `2 * d`. -/
@[simp] theorem delSmoothAdj_eq_zero_of_gt {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (hk : 2 * d < k + 1)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1)) : delSmoothAdj hσ k φ = 0 := by
  have hnot : ¬(k + 1 ≤ 2 * d) := by omega
  simp only [delSmoothAdj, hnot, ↓reduceDIte, LinearMap.zero_apply]

/-- `delBarSmoothAdj` vanishes above the top real degree `2 * d`. -/
@[simp] theorem delBarSmoothAdj_eq_zero_of_gt {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} (hk : 2 * d < k + 1)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1)) : delBarSmoothAdj hσ k φ = 0 := by
  have hnot : ¬(k + 1 ≤ 2 * d) := by omega
  simp only [delBarSmoothAdj, hnot, ↓reduceDIte, LinearMap.zero_apply]

/-- Pullback along a local biholomorphism commutes with `delSmoothAdj`. -/
theorem delSmoothAdj_mpullback {N : Type} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) (k : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1)) :
    SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (delSmoothAdj hσ k φ) =
      delSmoothAdj (hσ.mpullback_of_isLocalDiffeomorph hf) k
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff φ) := by
  have hfR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f := (hf.restrictScalars ℝ).contMDiff
  have hfJ : IsPseudoholomorphic (ofComplexManifold (Fin d → ℂ) N)
      (ofComplexManifold (Fin d → ℂ) M) f :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  by_cases hk : k + 1 ≤ 2 * d
  · set l := 2 * d - (k + 1)
    have hkl : (k + 1) + l = 2 * d := by omega
    rw [delSmoothAdj_of_le hσ hkl,
      delSmoothAdj_of_le (hσ.mpullback_of_isLocalDiffeomorph hf) hkl, map_neg,
      complexHodgeStar_mpullback hσ hf (show (l + 1) + k = 2 * d by omega),
      (ofComplexManifold (Fin d → ℂ) N).mpullback_delBar hfR hfJ,
      complexHodgeStar_mpullback hσ hf hkl]
  · rw [delSmoothAdj_eq_zero_of_gt hσ (not_le.mp hk),
      delSmoothAdj_eq_zero_of_gt (hσ.mpullback_of_isLocalDiffeomorph hf) (not_le.mp hk), map_zero]

/-- Pullback along a local biholomorphism commutes with `delBarSmoothAdj`. -/
theorem delBarSmoothAdj_mpullback {N : Type} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N] {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ f) (k : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1)) :
    SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff (delBarSmoothAdj hσ k φ) =
      delBarSmoothAdj (hσ.mpullback_of_isLocalDiffeomorph hf) k
        (SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff φ) := by
  have hfR : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f := (hf.restrictScalars ℝ).contMDiff
  have hfJ : IsPseudoholomorphic (ofComplexManifold (Fin d → ℂ) N)
      (ofComplexManifold (Fin d → ℂ) M) f :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  by_cases hk : k + 1 ≤ 2 * d
  · set l := 2 * d - (k + 1)
    have hkl : (k + 1) + l = 2 * d := by omega
    rw [delBarSmoothAdj_of_le hσ hkl,
      delBarSmoothAdj_of_le (hσ.mpullback_of_isLocalDiffeomorph hf) hkl, map_neg,
      complexHodgeStar_mpullback hσ hf (show (l + 1) + k = 2 * d by omega),
      (ofComplexManifold (Fin d → ℂ) N).mpullback_del hfR hfJ,
      complexHodgeStar_mpullback hσ hf hkl]
  · rw [delBarSmoothAdj_eq_zero_of_gt hσ (not_le.mp hk),
      delBarSmoothAdj_eq_zero_of_gt (hσ.mpullback_of_isLocalDiffeomorph hf) (not_le.mp hk),
      map_zero]

private lemma smoothForm_isOfType_neg {k p q : ℕ} {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) M) p q) :
    (-φ).IsOfType (ofComplexManifold (Fin d → ℂ) M) p q := by
  rw [← neg_one_smul ℂ φ]; exact hφ.smul (-1 : ℂ)

private lemma smoothForm_isOfType_zero {k p q : ℕ} (hpq : p + q = k) :
    (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k).IsOfType (ofComplexManifold (Fin d → ℂ) M) p q := by
  simpa using (ofComplexManifold (Fin d → ℂ) M).isOfType_typeProjection hpq
    (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k)

/-- Any smooth `ℂ`-valued `k`-form on a complex `d`-manifold vanishes when `k > 2d`. -/
theorem smoothForm_eq_zero_of_gt_two_mul {k : ℕ} (hk : 2 * d < k)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) : φ = 0 := by
  rw [← (ofComplexManifold (Fin d → ℂ) M).sum_typeProjection φ]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hpq' : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
  have hlt : d < pq.1 ∨ d < pq.2 := by omega
  exact smoothForm_isOfType_eq_zero_of_lt
    ((ofComplexManifold (Fin d → ℂ) M).isOfType_typeProjection hpq' φ) hlt

/-- `delSmoothAdj` maps `(p + 1, q)`-forms to `(p, q)`-forms. -/
theorem delSmoothAdj_isOfType {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))
    {p q k : ℕ} (hk : p + q = k) {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1)}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) M) (p + 1) q) :
    (delSmoothAdj hσ k φ).IsOfType (ofComplexManifold (Fin d → ℂ) M) p q := by
  by_cases hbd : p + 1 ≤ d ∧ q ≤ d
  · set l := (d - q) + (d - (p + 1))
    have hkl : (k + 1) + l = 2 * d := by omega
    rw [delSmoothAdj_of_le hσ hkl]
    have h1 := complexHodgeStar_isOfType hσ hkl hbd.1 hbd.2 hφ
    have h2 : ((ofComplexManifold (Fin d → ℂ) M).delBar (complexHodgeStar hσ hkl φ)).IsOfType
        (ofComplexManifold (Fin d → ℂ) M) (d - q) (d - p) := by
      have hsub : d - (p + 1) + 1 = d - p := by omega
      simpa only [hsub] using h1.delBar
    have h3 := complexHodgeStar_isOfType hσ (show (l + 1) + k = 2 * d by omega)
      (Nat.sub_le d q) (Nat.sub_le d p) h2
    rw [Nat.sub_sub_self (by omega), Nat.sub_sub_self hbd.2] at h3
    exact smoothForm_isOfType_neg h3
  · rw [smoothForm_isOfType_eq_zero_of_lt hφ (by omega), map_zero]
    exact smoothForm_isOfType_zero hk

/-- `delBarSmoothAdj` maps `(p, q + 1)`-forms to `(p, q)`-forms. -/
theorem delBarSmoothAdj_isOfType {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p q k : ℕ} (hk : p + q = k)
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (k + 1)}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) M) p (q + 1)) :
    (delBarSmoothAdj hσ k φ).IsOfType (ofComplexManifold (Fin d → ℂ) M) p q := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  · set l := (d - (q + 1)) + (d - p)
    have hkl : (k + 1) + l = 2 * d := by omega
    rw [delBarSmoothAdj_of_le hσ hkl]
    have h1 := complexHodgeStar_isOfType hσ hkl hbd.1 hbd.2 hφ
    have h2 : ((ofComplexManifold (Fin d → ℂ) M).del (complexHodgeStar hσ hkl φ)).IsOfType
        (ofComplexManifold (Fin d → ℂ) M) (d - q) (d - p) := by
      have hsub : d - (q + 1) + 1 = d - q := by omega
      simpa only [hsub] using h1.del
    have h3 := complexHodgeStar_isOfType hσ (show (l + 1) + k = 2 * d by omega)
      (Nat.sub_le d q) (Nat.sub_le d p) h2
    rw [Nat.sub_sub_self hbd.1, Nat.sub_sub_self (by omega)] at h3
    exact smoothForm_isOfType_neg h3
  · rw [smoothForm_isOfType_eq_zero_of_lt hφ (by omega), map_zero]
    exact smoothForm_isOfType_zero hk

/-- `delSmoothAdj` annihilates `(0, q + 1)`-forms. -/
theorem delSmoothAdj_eq_zero_of_isOfType_zero_left {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {q : ℕ} {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (q + 1)}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) M) 0 (q + 1)) :
    delSmoothAdj hσ q φ = 0 := by
  by_cases hq : q + 1 ≤ d
  · set l := (d - (q + 1)) + d
    have hkl : (q + 1) + l = 2 * d := by omega
    rw [delSmoothAdj_of_le hσ hkl]
    have h1 := complexHodgeStar_isOfType hσ hkl (Nat.zero_le d) hq hφ
    have h2 : (ofComplexManifold (Fin d → ℂ) M).delBar (complexHodgeStar hσ hkl φ) = 0 :=
      smoothForm_isOfType_eq_zero_of_lt h1.delBar (Or.inr (Nat.lt_succ_self d))
    rw [h2, map_zero, neg_zero]
  · rw [smoothForm_isOfType_eq_zero_of_lt hφ (Or.inr (not_le.mp hq)), map_zero]

/-- `delBarSmoothAdj` annihilates `(p + 1, 0)`-forms. -/
theorem delBarSmoothAdj_eq_zero_of_isOfType_zero_right {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) {p : ℕ} {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ (p + 1)}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) M) (p + 1) 0) :
    delBarSmoothAdj hσ p φ = 0 := by
  by_cases hp : p + 1 ≤ d
  · set l := d + (d - (p + 1))
    have hkl : (p + 1) + l = 2 * d := by omega
    rw [delBarSmoothAdj_of_le hσ hkl]
    have h1 := complexHodgeStar_isOfType hσ hkl hp (Nat.zero_le d) hφ
    have h2 : (ofComplexManifold (Fin d → ℂ) M).del (complexHodgeStar hσ hkl φ) = 0 :=
      smoothForm_isOfType_eq_zero_of_lt h1.del (Or.inl (Nat.lt_succ_self d))
    rw [h2, map_zero, neg_zero]
  · rw [smoothForm_isOfType_eq_zero_of_lt hφ (Or.inl (not_le.mp hp)), map_zero]

end FormalAdjoints

/-! ### 2. Open-Subset Form Values, Bump Extensions, and Local Dolbeault Identification -/

section OpenSubsetForms

/-- Extension by zero of a smooth `ℂ`-valued form on an open subset `W ⊆ Fin d → ℂ`. -/
def openFormVal {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ k) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ := by
  classical exact if hz : z ∈ W then φ.1 ⟨z, hz⟩ else 0

/-- Evaluation of `openFormVal` at an interior point `z ∈ W`. -/
@[simp] theorem openFormVal_of_mem {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ k) {z : Fin d → ℂ} (hz : z ∈ W) :
    openFormVal φ z = φ.1 ⟨z, hz⟩ := by
  classical simp only [openFormVal, hz, ↓reduceDIte]; rfl

/-- Evaluation of `openFormVal` outside `W`. -/
@[simp] theorem openFormVal_of_not_mem {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ k) {z : Fin d → ℂ} (hz : z ∉ W) :
    openFormVal φ z = 0 := by
  classical simp only [openFormVal, hz, ↓reduceDIte]

/-- Extension by zero of a smooth `ℝ`-valued form on an open subset `W ⊆ Fin d → ℂ`. -/
def openRealFormVal {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℝ k) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ := by
  classical exact if hz : z ∈ W then η.1 ⟨z, hz⟩ else 0

/-- Evaluation of `openRealFormVal` at an interior point `z ∈ W`. -/
@[simp] theorem openRealFormVal_of_mem {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℝ k) {z : Fin d → ℂ} (hz : z ∈ W) :
    openRealFormVal η z = η.1 ⟨z, hz⟩ := by
  classical simp only [openRealFormVal, hz, ↓reduceDIte]; rfl

/-- Evaluation of `openRealFormVal` outside `W`. -/
@[simp] theorem openRealFormVal_of_not_mem {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℝ k) {z : Fin d → ℂ} (hz : z ∉ W) :
    openRealFormVal η z = 0 := by
  classical simp only [openRealFormVal, hz, ↓reduceDIte]

/-- The inclusion `W → Fin d → ℂ` of an open subset is a holomorphic local diffeomorphism. -/
theorem isLocalDiffeomorph_opens_val {d : ℕ} (W : Opens (Fin d → ℂ)) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞
      (Subtype.val : W → Fin d → ℂ) :=
  isLocalDiffeomorph_subtype_val

/-- The real manifold derivative of `Subtype.val : W → Fin d → ℂ` acts as the identity. -/
theorem mfderiv_opens_val_apply {d : ℕ} (W : Opens (Fin d → ℂ)) (z : W)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (Subtype.val : W → Fin d → ℂ) z v = v := by
  simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]; rfl

/-- The complex manifold derivative of `Subtype.val : W → Fin d → ℂ` acts as the identity. -/
theorem mfderiv_opens_val_complex_apply {d : ℕ} (W : Opens (Fin d → ℂ)) (z : W)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) z) :
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (Subtype.val : W → Fin d → ℂ) z v = v := by
  simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]; rfl

/-- Every point of an open subset `B : Opens (Fin d → ℂ)` is a model interior point. -/
theorem opens_isInteriorPoint {d : ℕ} (B : Opens (Fin d → ℂ)) (y : B) :
    (𝓘(ℂ, Fin d → ℂ)).IsInteriorPoint y := by
  rw [ModelWithCorners.isInteriorPoint_iff]
  have hc : chartAt (Fin d → ℂ) y = (chartAt (Fin d → ℂ) y.1).subtypeRestr ⟨y⟩ := rfl
  have htar : (extChartAt 𝓘(ℂ, Fin d → ℂ) y).target = (B : Set (Fin d → ℂ)) := by
    ext x; simp [extChartAt, hc, OpenPartialHomeomorph.subtypeRestr]
  have hval : (extChartAt 𝓘(ℂ, Fin d → ℂ) y) y = y.1 := by simp [extChartAt, hc]
  rw [htar, hval, B.isOpen.interior_eq]
  exact y.2

/-- The inclusion `Opens.inclusion hBW : B → W` between open subsets of `ℂᵈ` is a holomorphic
local diffeomorphism. -/
theorem isLocalDiffeomorph_opens_inclusion {d : ℕ} {B W : Opens (Fin d → ℂ)} (hBW : B ≤ W) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (Opens.inclusion hBW) := by
  have hcont : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (Opens.inclusion hBW) :=
    contMDiff_inclusion (I := 𝓘(ℂ, Fin d → ℂ)) hBW
  intro y
  have hcomp := mfderiv_comp (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ))
    (I'' := 𝓘(ℂ, Fin d → ℂ)) y
    ((contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (U := W)).mdifferentiableAt (by simp))
    (hcont.mdifferentiableAt (by simp))
  have hmf : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (Opens.inclusion hBW) y =
      ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    ext v
    have h1 := congrArg (fun L ↦ L v) hcomp
    have h2 : (Subtype.val ∘ Opens.inclusion hBW : B → Fin d → ℂ) = Subtype.val := rfl
    rw [h2, ContinuousLinearMap.comp_apply, mfderiv_opens_val_complex_apply,
      mfderiv_opens_val_complex_apply] at h1
    exact h1.symm
  exact isLocalDiffeomorphAt_of_mfderiv_eq hcont.contMDiffOn isOpen_univ (Set.mem_univ y)
    (opens_isInteriorPoint B y) (by simp)
    (e := ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)) hmf.symm

/-- The real manifold derivative of `Opens.inclusion hBW` acts as the identity. -/
theorem mfderiv_opens_inclusion_apply {d : ℕ} {B W : Opens (Fin d → ℂ)} (hBW : B ≤ W)
    (z : B) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion hBW) z v : Fin d → ℂ) = v := by
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
    (I'' := 𝓘(ℝ, Fin d → ℂ)) z
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := W)).mdifferentiableAt (by simp))
    (((isLocalDiffeomorph_opens_inclusion hBW).restrictScalars ℝ).contMDiff.mdifferentiableAt
      (by simp))
  have h1 := congrArg (fun L ↦ L v) hcomp
  have h2 : (Subtype.val ∘ Opens.inclusion hBW : B → Fin d → ℂ) = Subtype.val := rfl
  rw [h2, ContinuousLinearMap.comp_apply, mfderiv_opens_val_apply, mfderiv_opens_val_apply] at h1
  exact h1.symm

/-- Pulling back a global smooth form on `ℂᵈ` to an open subset `W ⊆ ℂᵈ` evaluates by
restriction. -/
theorem mpullback_opens_val_apply {d k : ℕ} {W : Opens (Fin d → ℂ)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) F k) (z : W)
    (v : Fin k → TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    (SmoothForm.mpullback (Subtype.val : W → Fin d → ℂ)
      ((isLocalDiffeomorph_opens_val W).restrictScalars ℝ).contMDiff φ).1 z v =
      φ.1 z.1 (fun i ↦ (v i : Fin d → ℂ)) := by
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  congr 1; funext i; exact mfderiv_opens_val_apply W z (v i)

private lemma contDiffAt_openVal_general {d k : ℕ} {W : Opens (Fin d → ℂ)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W F k)
    (g : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F)
    (hg : ∀ y (hy : y ∈ W), g y = φ.1 ⟨y, hy⟩) (z : W) :
    ContDiffAt ℝ ∞ g z.1 := by
  have hcd := φ.isSmoothForm.contDiffOn_inChartAt_interior_target z
  have hcz : chartAt (Fin d → ℂ) z = (chartAt (Fin d → ℂ) z.1).subtypeRestr ⟨z⟩ := rfl
  have htar : (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target = (W : Set (Fin d → ℂ)) := by
    ext y; simp [extChartAt, hcz, OpenPartialHomeomorph.subtypeRestr]
  have hmem : z.1 ∈ interior (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target := by
    rw [htar, W.isOpen.interior_eq]; exact z.2
  refine (hcd.contDiffAt (isOpen_interior.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [W.isOpen.mem_nhds z.2] with y hy
  rw [hg y hy]
  have hext : (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm y = (⟨y, hy⟩ : W) := by
    have hinv : (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
        ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm y) = y :=
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z).right_inv (by rwa [htar])
    apply Subtype.ext
    simpa [extChartAt, hcz] using hinv
  have hmf_symm : mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm (Set.range (𝓘(ℝ, Fin d → ℂ))) y =
      ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
    have hcomp_ev : (Subtype.val ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm :
        (Fin d → ℂ) → Fin d → ℂ) =ᶠ[𝓝 y] id := by
      filter_upwards [W.isOpen.mem_nhds hy] with x hx
      have hinv : (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
          ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm x) = x :=
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z).right_inv (by rwa [htar])
      simpa [extChartAt, hcz] using hinv
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm y :=
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) (x := z)
        (by rw [htar]; exact hy)).mdifferentiableAt
        (by rw [modelWithCornersSelf_coe, Set.range_id]; exact Filter.univ_mem)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
      (I'' := 𝓘(ℝ, Fin d → ℂ)) y
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := W)).mdifferentiableAt (by simp))
      hmd_symm
    ext u
    have h1 := congrArg (fun L ↦ L u) hcomp
    rw [ContinuousLinearMap.comp_apply, mfderiv_opens_val_apply] at h1
    have h2 : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (Subtype.val ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm) y =
        ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
      rw [mfderiv_eq_fderiv, hcomp_ev.fderiv_eq, fderiv_id]; ext w; rfl
    rw [h2] at h1
    exact h1.symm
  refine ContinuousAlternatingMap.ext fun (v : Fin k → Fin d → ℂ) ↦ ?_
  have hin := RoughForm.inChartAt_apply φ.1 z y v
  rw [hmf_symm] at hin
  have hEq : (φ.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm y) :
        (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) (fun i ↦ ContinuousLinearMap.id ℝ (Fin d → ℂ) (v i)) =
      (φ.1 ⟨y, hy⟩ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) v :=
    congrArg (fun p : W ↦ (φ.1 p : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) v) hext
  exact (hin.trans hEq).symm

/-- `openFormVal φ` is smooth at every point of `W`. -/
theorem contDiffAt_openFormVal {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ k) (z : W) :
    ContDiffAt ℝ ∞ (openFormVal φ) z.1 :=
  contDiffAt_openVal_general φ (openFormVal φ) (fun _ hy ↦ openFormVal_of_mem φ hy) z

/-- `openRealFormVal η` is smooth at every point of `W`. -/
theorem contDiffAt_openRealFormVal {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (η : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℝ k) (z : W) :
    ContDiffAt ℝ ∞ (openRealFormVal η) z.1 :=
  contDiffAt_openVal_general η (openRealFormVal η) (fun _ hy ↦ openRealFormVal_of_mem η hy) z

/-- Smooth bump extension of a smooth form on an open subset `W ⊆ ℂᵈ` to all of `ℂᵈ`, agreeing
with `φ` on an open ball around `z : W`. -/
theorem exists_bumpExtendForm {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ k) (z : W) :
    ∃ (B : Opens (Fin d → ℂ)) (hBW : B ≤ W) (_ : z.1 ∈ B)
      (φG : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ k),
      (∀ y ∈ B, φG.1 y = openFormVal φ y) ∧
      SmoothForm.mpullback (Opens.inclusion hBW)
        ((isLocalDiffeomorph_opens_inclusion hBW).restrictScalars ℝ).contMDiff φ =
      SmoothForm.mpullback (Subtype.val : B → Fin d → ℂ)
        ((isLocalDiffeomorph_opens_val B).restrictScalars ℝ).contMDiff φG := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp W.isOpen z.1 z.2
  let χ : ContDiffBump z.1 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hcb_sub : Metric.closedBall z.1 (r / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  let g : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ := fun y ↦ (χ y : ℂ) • openFormVal φ y
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ W
    · exact ((Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt).smul
        (contDiffAt_openFormVal φ ⟨y, hy⟩)
    · have hy_out : y ∈ (tsupport (χ : (Fin d → ℂ) → ℝ))ᶜ := by
        rw [χ.tsupport_eq]; exact fun h ↦ hy (hcb_sub h)
      refine (contDiffAt_const (c := (0 : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy_out] with w hw
      have hχ0 : χ w = 0 := image_eq_zero_of_notMem_tsupport hw
      change (χ w : ℂ) • openFormVal φ w = 0
      rw [hχ0, Complex.ofReal_zero]; exact zero_smul ℂ (openFormVal φ w)
  let φG : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ k :=
    ⟨g, (isSmoothForm_modelSpace_iff.mpr hg_smooth).mem_smoothBundleForms⟩
  let B : Opens (Fin d → ℂ) := ⟨Metric.ball z.1 (r / 4), Metric.isOpen_ball⟩
  have hBW : B ≤ W := fun y hy ↦ hr_sub (Metric.ball_subset_ball (by linarith) hy)
  have hzB : z.1 ∈ B := Metric.mem_ball_self (by positivity)
  have hagree : ∀ y ∈ B, φG.1 y = openFormVal φ y := fun y hy ↦ by
    have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    change (χ y : ℂ) • openFormVal φ y = openFormVal φ y
    rw [hχ1, Complex.ofReal_one, one_smul]
  refine ⟨B, hBW, hzB, φG, hagree, ?_⟩
  ext y v
  rw [mpullback_opens_val_apply, SmoothForm.coe_mpullback, mpullback_apply, hagree y.1 y.2,
    openFormVal_of_mem φ (hBW y.2)]
  congr 1; funext i; exact mfderiv_opens_inclusion_apply hBW y (v i)

/-- On an open subset `W ⊆ ℂᵈ`, `(ofComplexManifold _ W).del` and `.delBar` agree at every point
with `flatDel` and `flatDelBar` of `openFormVal`. -/
theorem flatDel_and_flatDelBar_eq_open {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ k) (z : W) :
    ((ofComplexManifold (Fin d → ℂ) W).del φ).1 z = flatDel (openFormVal φ) z.1 ∧
      ((ofComplexManifold (Fin d → ℂ) W).delBar φ).1 z = flatDelBar (openFormVal φ) z.1 := by
  obtain ⟨B, hBW, hzB, φG, hagree, hB_pull⟩ := exists_bumpExtendForm φ z
  have hfd : fderiv ℝ (openFormVal φ) z.1 = fderiv ℝ φG.1 z.1 :=
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨B, B.isOpen.mem_nhds hzB, fun y hy ↦
      (hagree y hy).symm⟩).fderiv_eq
  have hJ_BW : IsPseudoholomorphic (ofComplexManifold (Fin d → ℂ) B)
      (ofComplexManifold (Fin d → ℂ) W) (Opens.inclusion hBW) :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((isLocalDiffeomorph_opens_inclusion hBW).contMDiff.mdifferentiable (by simp))
  have hJ_B : IsPseudoholomorphic (ofComplexManifold (Fin d → ℂ) B)
      (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)) (Subtype.val : B → Fin d → ℂ) :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((isLocalDiffeomorph_opens_val B).contMDiff.mdifferentiable (by simp))
  have hdel_B : SmoothForm.mpullback (Opens.inclusion hBW)
        ((isLocalDiffeomorph_opens_inclusion hBW).restrictScalars ℝ).contMDiff
        ((ofComplexManifold (Fin d → ℂ) W).del φ) =
      SmoothForm.mpullback (Subtype.val : B → Fin d → ℂ)
        ((isLocalDiffeomorph_opens_val B).restrictScalars ℝ).contMDiff
        ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).del φG) := by
    rw [(ofComplexManifold (Fin d → ℂ) B).mpullback_del _ hJ_BW,
      (ofComplexManifold (Fin d → ℂ) B).mpullback_del _ hJ_B, hB_pull]
  have hdelBar_B : SmoothForm.mpullback (Opens.inclusion hBW)
        ((isLocalDiffeomorph_opens_inclusion hBW).restrictScalars ℝ).contMDiff
        ((ofComplexManifold (Fin d → ℂ) W).delBar φ) =
      SmoothForm.mpullback (Subtype.val : B → Fin d → ℂ)
        ((isLocalDiffeomorph_opens_val B).restrictScalars ℝ).contMDiff
        ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).delBar φG) := by
    rw [(ofComplexManifold (Fin d → ℂ) B).mpullback_delBar _ hJ_BW,
      (ofComplexManifold (Fin d → ℂ) B).mpullback_delBar _ hJ_B, hB_pull]
  obtain ⟨hG1, hG2⟩ := flatDel_and_flatDelBar_eq φG z.1
  constructor
  · ext v
    let vB : Fin (k + 1) → TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨z.1, hzB⟩ : B) := v
    have h1 := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) B ℂ (k + 1) ↦ η.1 ⟨z.1, hzB⟩ vB) hdel_B
    rw [mpullback_opens_val_apply, SmoothForm.coe_mpullback, mpullback_apply] at h1
    have h1' : ((ofComplexManifold (Fin d → ℂ) W).del φ).1 z v =
        ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).del φG).1 z.1 v := by
      rw [← h1]; congr 1; funext i; exact (mfderiv_opens_inclusion_apply hBW ⟨z.1, hzB⟩ (vB i)).symm
    rw [h1', hG1]
    change (∑ a : Fin d, extDz a ((1 / 2 : ℂ) • (fderiv ℝ φG.1 z.1 (stdRealVec d a) -
        Complex.I • fderiv ℝ φG.1 z.1 (stdImagVec d a)))) v =
      (∑ a : Fin d, extDz a ((1 / 2 : ℂ) • (fderiv ℝ (openFormVal φ) z.1 (stdRealVec d a) -
        Complex.I • fderiv ℝ (openFormVal φ) z.1 (stdImagVec d a)))) v
    rw [hfd]
  · ext v
    let vB : Fin (k + 1) → TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨z.1, hzB⟩ : B) := v
    have h1 := congrArg
      (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) B ℂ (k + 1) ↦ η.1 ⟨z.1, hzB⟩ vB) hdelBar_B
    rw [mpullback_opens_val_apply, SmoothForm.coe_mpullback, mpullback_apply] at h1
    have h1' : ((ofComplexManifold (Fin d → ℂ) W).delBar φ).1 z v =
        ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).delBar φG).1 z.1 v := by
      rw [← h1]; congr 1; funext i
      exact (mfderiv_opens_inclusion_apply hBW ⟨z.1, hzB⟩ (vB i)).symm
    rw [h1', hG2]
    change (∑ a : Fin d, extDzBar a ((1 / 2 : ℂ) • (fderiv ℝ φG.1 z.1 (stdRealVec d a) +
        Complex.I • fderiv ℝ φG.1 z.1 (stdImagVec d a)))) v =
      (∑ a : Fin d, extDzBar a ((1 / 2 : ℂ) • (fderiv ℝ (openFormVal φ) z.1 (stdRealVec d a) +
        Complex.I • fderiv ℝ (openFormVal φ) z.1 (stdImagVec d a)))) v
    rw [hfd]

end OpenSubsetForms

/-! ### 3. Standard Flat Kähler Metric, `starFlat`, and Flat Formal Adjoints -/

section FlatMetric

/-- Constant smooth form on `Fin d → ℂ` with value `α`. -/
def constFlatForm {d k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) F k :=
  ⟨fun _ ↦ α, (isSmoothForm_modelSpace_iff.mpr contDiff_const).mem_smoothBundleForms⟩

/-- Pointwise evaluation of `constFlatForm`. -/
@[simp] theorem constFlatForm_apply {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] F) (z : Fin d → ℂ) :
    (constFlatForm α).1 z = α := rfl

/-- Standard constant flat real Kähler `2`-form `ω₀ = (i/2) ∑_a dz_a ∧ dz̄_a` on `ℂᵈ`. -/
def stdKahlerSmoothForm (d : ℕ) : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) :=
  constFlatForm (Complex.reCLM.compContinuousAlternatingMap (stdKahlerForm d))

/-- Pointwise evaluation of `stdKahlerSmoothForm`. -/
@[simp] theorem stdKahlerSmoothForm_apply (d : ℕ) (z u v : Fin d → ℂ) :
    ((stdKahlerSmoothForm d).1 z ![u, v] : ℂ) = stdKahlerForm d ![u, v] := by
  have him : (stdKahlerForm d ![u, v]).im = 0 := by
    rw [stdKahlerForm_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by simp
  exact Complex.ext rfl (by simp [him])

/-- The standard flat `2`-form `stdKahlerSmoothForm d` is a Kähler form on `ℂᵈ`. -/
theorem isKahler_stdKahlerSmoothForm (d : ℕ) :
    (stdKahlerSmoothForm d).IsKahler (Fin d → ℂ) := by
  rw [SmoothTwoForm.isKahler_iff]
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rw [SmoothForm.isClosed_def]
    funext z; ext v
    rw [mextDeriv_eq_extDeriv]
    have hfd : fderiv ℝ (fun _ : Fin d → ℂ ↦
        Complex.reCLM.compContinuousAlternatingMap (stdKahlerForm d)) z = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ)
        (Complex.reCLM.compContinuousAlternatingMap (stdKahlerForm d)) z).fderiv
    let v' : Fin (2 + 1) → Fin d → ℂ := fun i ↦ (v i : Fin d → ℂ)
    change (ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (fun _ : Fin d → ℂ ↦
          Complex.reCLM.compContinuousAlternatingMap (stdKahlerForm d)) z)) v' = 0
    rw [hfd, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp
  · rw [SmoothTwoForm.invariant_iff]
    intro z u v
    simp only [SmoothBundleForm.eval₂_apply]
    let u' : Fin d → ℂ := u
    let v' : Fin d → ℂ := v
    have hJu : ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).toEndomorphism z u : Fin d → ℂ) =
        Complex.I • u' := by rw [toEndomorphism_ofComplexManifold]; rfl
    have hJv : ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).toEndomorphism z v : Fin d → ℂ) =
        Complex.I • v' := by rw [toEndomorphism_ofComplexManifold]; rfl
    change (stdKahlerSmoothForm d).1 z
        ![((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).toEndomorphism z u : Fin d → ℂ),
          ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).toEndomorphism z v : Fin d → ℂ)] =
      (stdKahlerSmoothForm d).1 z ![u', v']
    rw [hJu, hJv]
    apply Complex.ofReal_injective
    rw [stdKahlerSmoothForm_apply, stdKahlerSmoothForm_apply, stdKahlerForm_apply,
      stdKahlerForm_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul]; ring
  · rw [SmoothTwoForm.tames_iff]
    intro z u hu
    simp only [SmoothBundleForm.eval₂_apply]
    let u' : Fin d → ℂ := u
    have hu' : u' ≠ 0 := hu
    have hJ : ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).toEndomorphism z u : Fin d → ℂ) =
        Complex.I • u' := by rw [toEndomorphism_ofComplexManifold]; rfl
    change 0 < (stdKahlerSmoothForm d).1 z
      ![u', ((ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)).toEndomorphism z u : Fin d → ℂ)]
    rw [hJ]
    have hre : (stdKahlerSmoothForm d).1 z ![u', Complex.I • u'] =
        ∑ a : Fin d, ((u' a).re ^ 2 + (u' a).im ^ 2) := by
      have h := congrArg Complex.re (stdKahlerSmoothForm_apply d z u' (Complex.I • u'))
      rw [Complex.ofReal_re, stdKahlerForm_apply, Complex.re_sum] at h
      rw [h]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hre]
    obtain ⟨a, ha⟩ : ∃ a : Fin d, u' a ≠ 0 := by
      by_contra h; push Not at h; exact hu' (funext h)
    refine Finset.sum_pos' (fun b _ ↦ by positivity) ⟨a, Finset.mem_univ a, ?_⟩
    have hpos : 0 < Complex.normSq (u' a) := Complex.normSq_pos.mpr ha
    rw [Complex.normSq_apply] at hpos; nlinarith

/-- Flat complex-linear Hodge star on constant alternating `ℂ`-forms on `ℂᵈ`. -/
def starFlat {d k l : ℕ} (hkl : k + l = 2 * d) :
    ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ) where
  toFun α := (complexHodgeStar (isKahler_stdKahlerSmoothForm d) hkl (constFlatForm α)).1 0
  map_add' α β := by
    have h : constFlatForm (α + β) = constFlatForm α + constFlatForm β := rfl
    rw [h, map_add]; rfl
  map_smul' c α := by
    have h : constFlatForm (c • α) = c • constFlatForm α := rfl
    rw [h, map_smul]; rfl

/-- Evaluation formula for `starFlat`. -/
@[simp] theorem starFlat_apply {d k l : ℕ} (hkl : k + l = 2 * d)
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    starFlat hkl α =
      (complexHodgeStar (isKahler_stdKahlerSmoothForm d) hkl (constFlatForm α)).1 0 := rfl

private lemma isLocalDiffeomorph_addRight {d : ℕ} (z : Fin d → ℂ) :
    IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (fun y : Fin d → ℂ ↦ y + z) := by
  have hcont : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ∞ (fun y : Fin d → ℂ ↦ y + z) :=
    ((contDiff_id.add contDiff_const).contMDiff).of_le le_top
  intro y
  have hmf : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (fun x : Fin d → ℂ ↦ x + z) y =
      ContinuousLinearMap.id ℂ (Fin d → ℂ) :=
    ((hasFDerivAt_id y).add_const z).hasMFDerivAt.mfderiv
  have hint : (𝓘(ℂ, Fin d → ℂ)).IsInteriorPoint y :=
    (ModelWithCorners.isInteriorPoint_iff (I := 𝓘(ℂ, Fin d → ℂ))).mpr (by simp)
  exact isLocalDiffeomorphAt_of_mfderiv_eq hcont.contMDiffOn isOpen_univ (Set.mem_univ y)
    hint (by simp) (e := ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)) hmf.symm

private lemma complexHodgeStar_congr_form {d k l : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (h1 : σ₁.IsKahler (Fin d → ℂ))
    (h2 : σ₂.IsKahler (Fin d → ℂ)) (heq : σ₁ = σ₂) (hkl : k + l = 2 * d)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k) :
    complexHodgeStar h1 hkl φ = complexHodgeStar h2 hkl φ := by
  subst heq; rfl

/-- At every point of a Kähler `d`-manifold, the Riemannian volume form does not vanish. -/
theorem exists_kahlerVolumeForm_ne_zero {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (x : M) :
    ∃ v : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x, (kahlerVolumeForm hσ).1 x v ≠ 0 := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xg
  let o := (kahlerWithMetricOrientation hσ).orientationAt xg
  let b := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg)).reindex
    (finCongr (by rw [((kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xg).out]))
  let v0 : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := fun i ↦ (b i : Fin d → ℂ)
  refine ⟨v0, ?_⟩
  rw [kahlerVolumeForm_apply]
  change riemannianVolumeForm (kahlerWithMetricOrientation hσ) xg b ≠ 0
  rw [riemannianVolumeForm_apply]; intro hz
  have h1 := o.volumeForm_robust' b b
  rw [hz, abs_zero, ← b.coe_toBasis, b.toBasis.det_self, abs_one] at h1
  exact zero_ne_one h1

/-- `complexHodgeStar` is a tensorial (pointwise) operator: if `φ` and `ψ` agree at `x`, then
`⋆_ℂ φ` and `⋆_ℂ ψ` agree at `x`. -/
theorem complexHodgeStar_eq_of_val_eq {d k l : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ)) (hkl : k + l = 2 * d)
    {φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) M ℂ k} {x : M} (hval : φ.1 x = ψ.1 x) :
    (complexHodgeStar hσ hkl φ).1 x = (complexHodgeStar hσ hkl ψ).1 x := by
  have h0 : (φ - ψ).1 x = 0 := by change φ.1 x - ψ.1 x = 0; rw [hval, sub_self]
  have hzero : (complexHodgeStar hσ hkl (φ - ψ)).1 x = 0 := by
    have hlk : l + k = 2 * d := by omega
    have hinner : kahlerPointwiseInner hσ (complexHodgeStar hσ hkl (φ - ψ))
        (complexHodgeStar hσ hkl (φ - ψ)) x = 0 := by
      obtain ⟨v₀, hv₀⟩ := exists_kahlerVolumeForm_ne_zero hσ x
      have hw := wedgeC_conjForm_complexHodgeStar hσ hlk (complexHodgeStar hσ hkl (φ - ψ))
        (complexHodgeStar hσ hkl (φ - ψ)) x (v₀ ∘ finCongr hlk)
      have hcomp : (v₀ ∘ finCongr hlk) ∘ finCongr hlk.symm = v₀ := funext fun i ↦ by simp
      rw [hcomp, complexHodgeStar_complexHodgeStar] at hw
      have hzero_w : (SmoothForm.wedgeWith mulℂ (conjForm (complexHodgeStar hσ hkl (φ - ψ)))
          ((-1 : ℂ) ^ k • (φ - ψ))).1 x (v₀ ∘ finCongr hlk) = 0 := by
        simp only [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
        have hsm : ((-1 : ℂ) ^ k • (φ - ψ)).1 x = 0 := by
          change (-1 : ℂ) ^ k • (φ - ψ).1 x = 0; rw [h0, smul_zero]
        rw [hsm, ContinuousAlternatingMap.pairedWedge_zero_right]; rfl
      exact (mul_eq_zero.mp (hzero_w.symm.trans hw).symm).resolve_right
        (Complex.ofReal_ne_zero.mpr hv₀)
    exact (kahlerPointwiseInner_self_eq_zero_iff hσ _ x).mp hinner
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- On `ℂᵈ` with the standard flat Kähler form, `complexHodgeStar` acts pointwise by `starFlat`. -/
theorem complexHodgeStar_stdKahler_apply {d k l : ℕ} (hkl : k + l = 2 * d)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ k) (z : Fin d → ℂ) :
    (complexHodgeStar (isKahler_stdKahlerSmoothForm d) hkl φ).1 z = starFlat hkl (φ.1 z) := by
  let τ : (Fin d → ℂ) → (Fin d → ℂ) := fun y ↦ y + z
  have hτ := isLocalDiffeomorph_addRight z
  have hmf (y : Fin d → ℂ) : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) τ y =
      ContinuousLinearMap.id ℝ (Fin d → ℂ) :=
    ((hasFDerivAt_id y).add_const z).hasMFDerivAt.mfderiv
  have hτ_pb : SmoothForm.mpullback τ (hτ.restrictScalars ℝ).contMDiff (stdKahlerSmoothForm d) =
      stdKahlerSmoothForm d := by
    ext y v; rw [SmoothForm.coe_mpullback, mpullback_apply]
    have hmv : ∀ i, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) τ y (v i) = v i := fun i ↦ by
      rw [hmf]; rfl
    change (stdKahlerSmoothForm d).1 (y + z)
      (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) τ y (v i)) = (stdKahlerSmoothForm d).1 y v
    simp_rw [hmv]; rfl
  have hpb := (complexHodgeStar_mpullback (isKahler_stdKahlerSmoothForm d) hτ hkl φ).trans
    (complexHodgeStar_congr_form _ (isKahler_stdKahlerSmoothForm d) hτ_pb hkl _)
  have h0_eq : (SmoothForm.mpullback τ (hτ.restrictScalars ℝ).contMDiff φ).1 0 =
      (constFlatForm (φ.1 z)).1 0 := by
    ext v; rw [SmoothForm.coe_mpullback, mpullback_apply]
    change φ.1 (0 + z) (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) τ 0 :
      (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (v i)) = φ.1 z v
    rw [hmf, zero_add]; rfl
  have hpt := complexHodgeStar_eq_of_val_eq (isKahler_stdKahlerSmoothForm d) hkl h0_eq
  have hlhs := congrArg (fun η : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ l ↦ η.1 0) hpb
  have hlhs' : (complexHodgeStar (isKahler_stdKahlerSmoothForm d) hkl φ).1 z =
      (SmoothForm.mpullback τ (hτ.restrictScalars ℝ).contMDiff
        (complexHodgeStar (isKahler_stdKahlerSmoothForm d) hkl φ)).1 0 := by
    ext v
    let v0 : Fin l → TangentSpace 𝓘(ℝ, Fin d → ℂ) (0 : Fin d → ℂ) := v
    have hm := SmoothForm.coe_mpullback τ (hτ.restrictScalars ℝ).contMDiff
      (complexHodgeStar (isKahler_stdKahlerSmoothForm d) hkl φ)
    change (complexHodgeStar (isKahler_stdKahlerSmoothForm d) hkl φ).1 z v =
      (SmoothForm.mpullback τ (hτ.restrictScalars ℝ).contMDiff
        (complexHodgeStar (isKahler_stdKahlerSmoothForm d) hkl φ)).1 0 v0
    rw [hm, mpullback_apply]
    change _ = (complexHodgeStar (isKahler_stdKahlerSmoothForm d) hkl φ).1 (0 + z)
      (fun i ↦ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) τ 0 : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (v i))
    rw [hmf, zero_add]; rfl
  exact hlhs'.trans (hlhs.trans hpt)

private lemma pairedWedge_one_eq_wedgeOne {d : ℕ}
    (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) :
    ∀ {m : ℕ} (β : (Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ) (v : Fin (m + 1) → Fin d → ℂ),
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η β
          (v ∘ Fin.cast (Nat.add_comm 1 m)) = wedgeOne η β v
  | 0, β, v => by
    rw [wedgeOne_apply, Fin.sum_univ_one]
    have h0 : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η β
        (v ∘ Fin.cast (Nat.add_comm 1 0)) = η ![v 0] * β 0 := by
      rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right]
      simp only [mulℂ_apply]
      exact congrArg (fun u ↦ η u * β 0) (funext fun i ↦ by fin_cases i; rfl)
    rw [h0, Fin.val_zero, pow_zero, one_mul]
    exact congrArg (fun w ↦ η ![v 0] * β w) (Subsingleton.elim _ _)
  | m + 1, β, v => by
    let w : Fin (0 + 1 + m) → Fin d → ℂ :=
      Fin.tail v ∘ Fin.cast (show 0 + 1 + m = m + 1 by omega)
    have harg : v ∘ Fin.cast (Nat.add_comm 1 (m + 1)) = Matrix.vecCons (v 0) w := by
      funext a; cases a using Fin.cases with
      | zero => rfl
      | succ j => simp only [Function.comp_apply, Matrix.cons_val_succ, w, Fin.tail]
                  exact congrArg v (Fin.ext rfl)
    have hcur := ContinuousAlternatingMap.curryLeftTopological_pairedWedge
      mulℂ mulℂ.continuous₂ η β (v 0) w
    rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply] at hcur
    have hfirst : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
          (η.curryLeftTopological (v 0)) β
          (w ∘ Fin.cast (show 0 + (m + 1) = 0 + 1 + m by omega)) =
        η ![v 0] * β (Fin.tail v) := by
      rw [ContinuousAlternatingMap.pairedWedge_apply_zero_left, mulℂ_apply,
        ContinuousAlternatingMap.curryLeftTopological_apply_apply]
      refine congrArg₂ (· * ·) (congrArg η (funext fun a ↦ by fin_cases a; rfl))
        (congrArg β (funext fun j ↦ by simp only [Function.comp_apply, w, Fin.tail]
                                       exact congrArg v (Fin.ext rfl)))
    have hsec : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
          (β.curryLeftTopological (v 0)) w =
        wedgeOne η (β.curryLeft (v 0)) (Fin.tail v) := by
      have hcur_eq : β.curryLeftTopological (v 0) = β.curryLeft (v 0) := by
        ext u; exact ContinuousAlternatingMap.curryLeftTopological_apply_apply β (v 0) u
      rw [hcur_eq]; exact pairedWedge_one_eq_wedgeOne η (β.curryLeft (v 0)) (Fin.tail v)
    rw [harg, hcur, hfirst, hsec, pow_one, neg_one_smul]
    have hcons : v = Matrix.vecCons (v 0) (Fin.tail v) := (Matrix.cons_head_tail v).symm
    have hcl := congrArg (fun γ : (Fin d → ℂ) [⋀^Fin (m + 1)]→L[ℝ] ℂ ↦ γ (Fin.tail v))
      (curryLeft_wedgeOne η β (v 0))
    rw [ContinuousAlternatingMap.curryLeft_apply_apply, ← hcons] at hcl
    rw [hcl]; simp [sub_eq_add_neg]

private lemma pairedWedge_reidx_eq {d a₁ a₂ b₁ b₂ n : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h1 : a₁ + b₁ = n) (h2 : a₂ + b₂ = n)
    (α₁ : (Fin d → ℂ) [⋀^Fin a₁]→L[ℝ] ℂ) (α₂ : (Fin d → ℂ) [⋀^Fin a₂]→L[ℝ] ℂ)
    (β₁ : (Fin d → ℂ) [⋀^Fin b₁]→L[ℝ] ℂ) (β₂ : (Fin d → ℂ) [⋀^Fin b₂]→L[ℝ] ℂ)
    (hα : ∀ u, α₁ u = α₂ (u ∘ Fin.cast ha.symm)) (hβ : ∀ u, β₁ u = β₂ (u ∘ Fin.cast hb.symm))
    (v : Fin n → Fin d → ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ α₁ β₁ (v ∘ finCongr h1) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ α₂ β₂ (v ∘ finCongr h2) := by
  subst ha; subst hb
  have hα' : α₁ = α₂ := by ext u; exact hα u
  have hβ' : β₁ = β₂ := by ext u; exact hβ u
  subst hα'; subst hβ'; rfl

private lemma starFlat_ext_starFlat_aux {d k l : ℕ} (hkl : (k + 1) + l = 2 * d)
    (η : (Fin d → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) (γ : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ)
    (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    hermFormInner α
        (-starFlat (show (l + 1) + k = 2 * d by omega)
          (wedgeOne (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap η)
            (starFlat hkl γ))) =
      -hermFormInner (wedgeOne η α) γ := by
  let hσ₀ := isKahler_stdKahlerSmoothForm d
  have hlk1 : (l + 1) + k = 2 * d := by omega
  have hk1 : k + (l + 1) = 2 * d := by omega
  let ηbar := Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap η
  let wbar : (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ := wedgeOne ηbar (starFlat hkl γ)
  let cα := constFlatForm α
  let cγ := constFlatForm γ
  let cβ := constFlatForm (-starFlat hlk1 wbar)
  obtain ⟨v₀, hv₀⟩ := exists_kahlerVolumeForm_ne_zero hσ₀ (0 : Fin d → ℂ)
  have hv₀C : ((kahlerVolumeForm hσ₀).1 0 v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀
  suffices hmul : hermFormInner α (-starFlat hlk1 wbar) * ((kahlerVolumeForm hσ₀).1 0 v₀ : ℂ) =
      -hermFormInner (wedgeOne η α) γ * ((kahlerVolumeForm hσ₀).1 0 v₀ : ℂ) from
    mul_right_cancel₀ hv₀C hmul
  have hL := wedgeC_conjForm_complexHodgeStar hσ₀ hk1 cα cβ 0 (v₀ ∘ finCongr hk1)
  have hR := wedgeC_conjForm_complexHodgeStar hσ₀ hkl (constFlatForm (wedgeOne η α)) cγ 0
    (v₀ ∘ finCongr hkl)
  have hL' : (SmoothForm.wedgeWith mulℂ (conjForm cα) (complexHodgeStar hσ₀ hk1 cβ)).1 0
        (v₀ ∘ finCongr hk1) =
      hermFormInner α (-starFlat hlk1 wbar) * ((kahlerVolumeForm hσ₀).1 0 v₀ : ℂ) := by
    refine hL.trans ?_
    rw [kahlerPointwiseInner_eq_hermFormInner hσ₀ cα cβ 0 (stdKahlerSmoothForm_apply d 0)]
    congr 2
  have hR' : (SmoothForm.wedgeWith mulℂ (conjForm (constFlatForm (wedgeOne η α)))
        (complexHodgeStar hσ₀ hkl cγ)).1 0 (v₀ ∘ finCongr hkl) =
      hermFormInner (wedgeOne η α) γ * ((kahlerVolumeForm hσ₀).1 0 v₀ : ℂ) := by
    refine hR.trans ?_
    rw [kahlerPointwiseInner_eq_hermFormInner hσ₀ (constFlatForm (wedgeOne η α)) cγ 0
      (stdKahlerSmoothForm_apply d 0)]
    congr 2
  rw [neg_mul, ← hL', ← hR']
  have hstarβ : complexHodgeStar hσ₀ hk1 cβ =
      (-((-1 : ℝ) ^ (l + 1))) • constFlatForm wbar := by
    have hcβ : cβ = -complexHodgeStar hσ₀ hlk1 (constFlatForm wbar) := by
      ext y v; change (-starFlat hlk1 wbar) v = -(complexHodgeStar hσ₀ hlk1 _).1 y v
      rw [complexHodgeStar_stdKahler_apply]; rfl
    rw [hcβ, map_neg, complexHodgeStar_complexHodgeStar hσ₀ hlk1 hk1 (constFlatForm wbar)]
    ext y v
    change -((-1 : ℂ) ^ (l + 1) * wbar v) = (-((-1 : ℝ) ^ (l + 1))) • wbar v
    rw [Complex.real_smul]; push_cast; ring
  have hwedge_neg : SmoothForm.wedgeWith mulℂ (conjForm cα) (complexHodgeStar hσ₀ hk1 cβ) =
      (-((-1 : ℝ) ^ (l + 1))) • SmoothForm.wedgeWith mulℂ (conjForm cα) (constFlatForm wbar) := by
    rw [hstarβ, map_smul]
  rw [hwedge_neg]
  have hsm_lhs : ((-((-1 : ℝ) ^ (l + 1))) •
        SmoothForm.wedgeWith mulℂ (conjForm cα) (constFlatForm wbar)).1 0 (v₀ ∘ finCongr hk1) =
      -((-1 : ℂ) ^ (l + 1) *
        (SmoothForm.wedgeWith mulℂ (conjForm cα) (constFlatForm wbar)).1 0
          (v₀ ∘ finCongr hk1)) := by
    change (-((-1 : ℝ) ^ (l + 1))) •
      (SmoothForm.wedgeWith mulℂ (conjForm cα) (constFlatForm wbar)).1 0 (v₀ ∘ finCongr hk1) = _
    rw [Complex.real_smul]; push_cast; ring
  rw [hsm_lhs]
  congr 1
  simp only [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
  let cα' := Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap α
  let sγ' := starFlat hkl γ
  have hcα : (conjForm cα).1 0 = cα' := by ext v; rw [conjForm_apply]; rfl
  have hcw : (conjForm (constFlatForm (wedgeOne η α))).1 0 = wedgeOne ηbar cα' := by
    ext v
    have hv := conjForm_apply (constFlatForm (wedgeOne η α)) 0 v
    rw [hv, constFlatForm_apply]
    let v' : Fin (k + 1) → Fin d → ℂ := fun i ↦ (v i : Fin d → ℂ)
    change conj (wedgeOne η α v') = wedgeOne ηbar cα' v'
    rw [wedgeOne_apply, wedgeOne_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [ηbar, cα']
  have hsγ : (complexHodgeStar hσ₀ hkl cγ).1 0 = sγ' := complexHodgeStar_stdKahler_apply hkl cγ 0
  rw [hcα, hcw, hsγ, constFlatForm_apply]
  have hsign : (-1 : ℂ) ^ (l + 1) = (-1 : ℂ) ^ k := by
    have hpow : (-1 : ℂ) ^ (l + 1) * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, add_comm, hk1]; exact (even_two_mul d).neg_one_pow
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul]; exact (even_two_mul k).neg_one_pow
    linear_combination (-1 : ℂ) ^ k * hpow - (-1 : ℂ) ^ (l + 1) * hsq
  rw [hsign]
  let v₀' : Fin (2 * d) → Fin d → ℂ := fun i ↦ (v₀ i : Fin d → ℂ)
  change (-1 : ℂ) ^ k * ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ cα' wbar
      (v₀' ∘ finCongr hk1) =
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (wedgeOne ηbar cα') sγ'
      (v₀' ∘ finCongr hkl)
  have hP_lhs := pairedWedge_reidx_eq rfl (Nat.add_comm l 1) hk1 (show k + (1 + l) = 2 * d by omega)
    cα' cα' wbar (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηbar sγ')
    (fun u ↦ rfl) (fun u ↦ (pairedWedge_one_eq_wedgeOne ηbar sγ' u).symm) v₀'
  have hP_rhs := pairedWedge_reidx_eq (Nat.add_comm k 1) rfl hkl
    (show (1 + k) + l = 2 * d by omega)
    (wedgeOne ηbar cα') (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηbar cα')
    sγ' sγ' (fun u ↦ (pairedWedge_one_eq_wedgeOne ηbar cα' u).symm) (fun u ↦ rfl) v₀'
  have hcomm_inner : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηbar cα') sγ'
        (v₀' ∘ finCongr (show (1 + k) + l = 2 * d by omega)) =
      (-1 : ℂ) ^ k * ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ cα' ηbar) sγ'
        (v₀' ∘ finCongr (show (k + 1) + l = 2 * d by omega)) := by
    have hsm : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
          (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηbar cα') sγ'
          (v₀' ∘ finCongr (show (1 + k) + l = 2 * d by omega)) =
        ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
          ((-1 : ℝ) ^ k • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ cα' ηbar) sγ'
          (v₀' ∘ finCongr (show (k + 1) + l = 2 * d by omega)) :=
      pairedWedge_reidx_eq (Nat.add_comm 1 k) rfl (show (1 + k) + l = 2 * d by omega)
        (show (k + 1) + l = 2 * d by omega) _ _ sγ' sγ'
        (fun u ↦ by
          have h := ContinuousAlternatingMap.pairedWedge_comm mulℂ.continuous₂
            (fun a b ↦ by simp [mulℂ_apply, mul_comm]) ηbar cα' u
          rw [one_mul] at h; exact h.trans (ContinuousAlternatingMap.smul_apply _ _ _).symm)
        (fun u ↦ rfl) v₀'
    rw [hsm, ContinuousAlternatingMap.pairedWedge_smul_left, ContinuousAlternatingMap.smul_apply,
      Complex.real_smul]; push_cast; rfl
  rw [hP_lhs, hP_rhs, hcomm_inner]; congr 1
  have hassoc := ContinuousAlternatingMap.pairedWedge_assoc mulℂ mulℂ mulℂ mulℂ
    mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂ mulℂ.continuous₂
    (fun a b c ↦ by simp [mulℂ_apply, mul_assoc]) cα' ηbar sγ'
    (v₀' ∘ finCongr (show (k + 1) + l = 2 * d by omega))
  rw [hassoc]
  exact congrArg (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ cα'
    (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηbar sγ'))
    (funext fun i ↦ congrArg v₀' (Fin.ext rfl))

private lemma hermFormInner_smul_right {d k : ℕ} (c : ℂ)
    (α β : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    hermFormInner α (c • β) = c * hermFormInner α β := by
  have h : formCoords d k (c • β) = c • formCoords d k β := by
    ext s; change (c • β) _ = c * β _; rfl
  change inner ℂ (formCoords d k α) (formCoords d k (c • β)) =
    c * inner ℂ (formCoords d k α) (formCoords d k β)
  rw [h, inner_smul_right]

private lemma hermFormInner_sub_right {d k : ℕ}
    (α β₁ β₂ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    hermFormInner α (β₁ - β₂) = hermFormInner α β₁ - hermFormInner α β₂ := by
  have h : formCoords d k (β₁ - β₂) = formCoords d k β₁ - formCoords d k β₂ := by
    ext s; change (β₁ - β₂) _ = β₁ _ - β₂ _; rfl
  change inner ℂ (formCoords d k α) (formCoords d k (β₁ - β₂)) =
    inner ℂ (formCoords d k α) (formCoords d k β₁) -
      inner ℂ (formCoords d k α) (formCoords d k β₂)
  rw [h, inner_sub_right]

private lemma starFlat_extDzBar_starFlat {d k l : ℕ} (hkl : (k + 1) + l = 2 * d) (a : Fin d)
    (γ : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    -starFlat (show (l + 1) + k = 2 * d by omega) (extDzBar a (starFlat hkl γ)) =
      (-2 : ℂ) • intDz a γ := by
  let lhs := -starFlat (show (l + 1) + k = 2 * d by omega) (extDzBar a (starFlat hkl γ))
  let rhs := (-2 : ℂ) • intDz a γ
  have hbar : Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (dzForm d a) =
      dzBarForm d a := by
    ext v
    change conj (dzForm d a v) = dzBarForm d a v
    rw [dzForm_apply, dzBarForm_apply]
  have hinner (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
      hermFormInner α (lhs - rhs) = 0 := by
    have h1 := starFlat_ext_starFlat_aux hkl (dzForm d a) γ α
    rw [hbar] at h1
    have h2 : hermFormInner α lhs = -hermFormInner (extDz a α) γ := h1
    rw [hermFormInner_extDz, hermFormInner_smul_right] at h2
    rw [hermFormInner_sub_right, hermFormInner_smul_right, h2]; ring
  have h0 := hinner (lhs - rhs)
  rw [hermFormInner_self] at h0
  exact sub_eq_zero.mp ((hermFormNormSq_eq_zero_iff _).mp (Complex.ofReal_injective h0))

private lemma starFlat_extDz_starFlat {d k l : ℕ} (hkl : (k + 1) + l = 2 * d) (a : Fin d)
    (γ : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
    -starFlat (show (l + 1) + k = 2 * d by omega) (extDz a (starFlat hkl γ)) =
      (-2 : ℂ) • intDzBar a γ := by
  let lhs := -starFlat (show (l + 1) + k = 2 * d by omega) (extDz a (starFlat hkl γ))
  let rhs := (-2 : ℂ) • intDzBar a γ
  have hbar : Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (dzBarForm d a) =
      dzForm d a := by
    ext v
    change conj (dzBarForm d a v) = dzForm d a v
    rw [dzBarForm_apply, dzForm_apply, starRingEnd_self_apply]
  have hinner (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
      hermFormInner α (lhs - rhs) = 0 := by
    have h1 := starFlat_ext_starFlat_aux hkl (dzBarForm d a) γ α
    rw [hbar] at h1
    have h2 : hermFormInner α lhs = -hermFormInner (extDzBar a α) γ := h1
    rw [hermFormInner_extDzBar, hermFormInner_smul_right] at h2
    rw [hermFormInner_sub_right, hermFormInner_smul_right, h2]; ring
  have h0 := hinner (lhs - rhs)
  rw [hermFormInner_self] at h0
  exact sub_eq_zero.mp ((hermFormNormSq_eq_zero_iff _).mp (Complex.ofReal_injective h0))

private lemma starFlat_comp_fderiv {d k l : ℕ} (hkl : k + l = 2 * d)
    {W : Opens (Fin d → ℂ)} (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ k)
    (z : W) (u : Fin d → ℂ) :
    fderiv ℝ (fun y ↦ starFlat hkl (openFormVal φ y)) z.1 u =
      starFlat hkl (fderiv ℝ (openFormVal φ) z.1 u) := by
  let L : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ]
      ((Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ) :=
    ((starFlat hkl).restrictScalars ℝ).toContinuousLinearMap
  have hD := L.hasFDerivAt.comp z.1
    ((contDiffAt_openFormVal φ z).differentiableAt (by simp)).hasFDerivAt
  have heq : (fun y ↦ starFlat hkl (openFormVal φ y)) = L ∘ openFormVal φ := rfl
  rw [heq, hD.fderiv]; rfl

/-- On an open subset `W ⊆ ℂᵈ` with the pulled-back standard flat Kähler form,
`complexHodgeStar` acts pointwise by `starFlat`. -/
theorem complexHodgeStar_stdKahler_open_apply {d m n : ℕ} {W : Opens (Fin d → ℂ)}
    (hmn : m + n = 2 * d) (ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ m) (y : W) :
    (complexHodgeStar ((isKahler_stdKahlerSmoothForm d).mpullback_of_isLocalDiffeomorph
      (isLocalDiffeomorph_opens_val W)) hmn ψ).1 y = starFlat hmn (ψ.1 y) := by
  let hσ₀ := (isKahler_stdKahlerSmoothForm d).mpullback_of_isLocalDiffeomorph
    (isLocalDiffeomorph_opens_val W)
  obtain ⟨B, _, hyB, ψG, hagree, _⟩ := exists_bumpExtendForm ψ y
  have hpb_eq : (SmoothForm.mpullback (Subtype.val : W → Fin d → ℂ)
      ((isLocalDiffeomorph_opens_val W).restrictScalars ℝ).contMDiff ψG).1 y = ψ.1 y := by
    ext v; rw [mpullback_opens_val_apply, hagree y.1 hyB, openFormVal_of_mem ψ y.2]; rfl
  rw [complexHodgeStar_eq_of_val_eq hσ₀ hmn hpb_eq.symm,
    ← complexHodgeStar_mpullback (isKahler_stdKahlerSmoothForm d)
      (isLocalDiffeomorph_opens_val W) hmn ψG]
  ext v; rw [mpullback_opens_val_apply, complexHodgeStar_stdKahler_apply, hagree y.1 hyB,
    openFormVal_of_mem ψ y.2]; rfl

/-- On an open subset `W ⊆ ℂᵈ` with the pulled-back standard flat Kähler form, `delSmoothAdj`
and `delBarSmoothAdj` coincide pointwise with `flatDelAdjoint` and `flatDelBarAdjoint`. -/
theorem delSmoothAdj_stdKahler_open_eq_flat {d k : ℕ} {W : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ (k + 1)) (z : W) :
    let hσ₀ := (isKahler_stdKahlerSmoothForm d).mpullback_of_isLocalDiffeomorph
      (isLocalDiffeomorph_opens_val W)
    (delSmoothAdj hσ₀ k φ).1 z = flatDelAdjoint (openFormVal φ) z.1 ∧
      (delBarSmoothAdj hσ₀ k φ).1 z = flatDelBarAdjoint (openFormVal φ) z.1 := by
  intro hσ₀
  by_cases hk : k + 1 ≤ 2 * d
  · set l := 2 * d - (k + 1)
    have hkl : (k + 1) + l = 2 * d := by omega
    have hlk1 : (l + 1) + k = 2 * d := by omega
    have hval_star : openFormVal (complexHodgeStar hσ₀ hkl φ) =
        fun y ↦ starFlat hkl (openFormVal φ y) := by
      funext y; by_cases hy : y ∈ W
      · rw [openFormVal_of_mem _ hy, openFormVal_of_mem _ hy]
        exact complexHodgeStar_stdKahler_open_apply hkl φ ⟨y, hy⟩
      · rw [openFormVal_of_not_mem _ hy, openFormVal_of_not_mem _ hy, map_zero]
    have hwDel (a : Fin d) : wirtingerDel a (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1 =
        starFlat hkl (wirtingerDel a (openFormVal φ) z.1) := by
      change (1 / 2 : ℂ) • (fderiv ℝ (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1
          (stdRealVec d a) - Complex.I • fderiv ℝ (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1
          (stdImagVec d a)) =
        starFlat hkl ((1 / 2 : ℂ) • (fderiv ℝ (openFormVal φ) z.1 (stdRealVec d a) -
          Complex.I • fderiv ℝ (openFormVal φ) z.1 (stdImagVec d a)))
      rw [hval_star, starFlat_comp_fderiv hkl φ z, starFlat_comp_fderiv hkl φ z,
        map_smul, map_sub, map_smul]
    have hwDelBar (a : Fin d) :
        wirtingerDelBar a (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1 =
          starFlat hkl (wirtingerDelBar a (openFormVal φ) z.1) := by
      change (1 / 2 : ℂ) • (fderiv ℝ (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1
          (stdRealVec d a) + Complex.I • fderiv ℝ (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1
          (stdImagVec d a)) =
        starFlat hkl ((1 / 2 : ℂ) • (fderiv ℝ (openFormVal φ) z.1 (stdRealVec d a) +
          Complex.I • fderiv ℝ (openFormVal φ) z.1 (stdImagVec d a)))
      rw [hval_star, starFlat_comp_fderiv hkl φ z, starFlat_comp_fderiv hkl φ z,
        map_smul, map_add, map_smul]
    obtain ⟨hdel_s, hdelBar_s⟩ :=
      flatDel_and_flatDelBar_eq_open (complexHodgeStar hσ₀ hkl φ) z
    constructor
    · rw [delSmoothAdj_of_le hσ₀ hkl]
      have h1 : (-(complexHodgeStar hσ₀ hlk1
            ((ofComplexManifold (Fin d → ℂ) W).delBar (complexHodgeStar hσ₀ hkl φ)))).1 z =
          -(starFlat hlk1 (flatDelBar (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1)) := by
        change -((complexHodgeStar hσ₀ hlk1 _).1 z :
          (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) = _
        rw [complexHodgeStar_stdKahler_open_apply hlk1, hdelBar_s]; rfl
      rw [h1]
      change -(starFlat hlk1 (∑ a : Fin d,
          extDzBar a (wirtingerDelBar a (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1))) =
        (-2 : ℂ) • ∑ a : Fin d, intDz a (wirtingerDelBar a (openFormVal φ) z.1)
      simp_rw [hwDelBar, map_sum, Finset.smul_sum]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ starFlat_extDzBar_starFlat hkl a _
    · rw [delBarSmoothAdj_of_le hσ₀ hkl]
      have h1 : (-(complexHodgeStar hσ₀ hlk1
            ((ofComplexManifold (Fin d → ℂ) W).del (complexHodgeStar hσ₀ hkl φ)))).1 z =
          -(starFlat hlk1 (flatDel (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1)) := by
        change -((complexHodgeStar hσ₀ hlk1 _).1 z :
          (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) = _
        rw [complexHodgeStar_stdKahler_open_apply hlk1, hdel_s]; rfl
      rw [h1]
      change -(starFlat hlk1 (∑ a : Fin d,
          extDz a (wirtingerDel a (openFormVal (complexHodgeStar hσ₀ hkl φ)) z.1))) =
        (-2 : ℂ) • ∑ a : Fin d, intDzBar a (wirtingerDel a (openFormVal φ) z.1)
      simp_rw [hwDel, map_sum, Finset.smul_sum]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ starFlat_extDz_starFlat hkl a _
  · have hφ0 : φ = 0 := smoothForm_eq_zero_of_gt_two_mul (not_le.mp hk) φ
    subst hφ0
    have hval0 : openFormVal (0 : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ (k + 1)) = 0 := by
      funext y; by_cases hy : y ∈ W
      · rw [openFormVal_of_mem _ hy]; rfl
      · rw [openFormVal_of_not_mem _ hy]; rfl
    rw [map_zero, map_zero, hval0]
    have hfd0 : fderiv ℝ (0 : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) z.1 = 0 :=
      (hasFDerivAt_const (0 : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) z.1).fderiv
    constructor
    · change 0 = (-2 : ℂ) • ∑ a : Fin d, intDz a ((1 / 2 : ℂ) •
        (fderiv ℝ (0 : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) z.1 (stdRealVec d a) +
          Complex.I • fderiv ℝ (0 : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) z.1
            (stdImagVec d a)))
      ext v; simp [hfd0]
    · change 0 = (-2 : ℂ) • ∑ a : Fin d, intDzBar a ((1 / 2 : ℂ) •
        (fderiv ℝ (0 : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) z.1 (stdRealVec d a) -
          Complex.I • fderiv ℝ (0 : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) z.1
            (stdImagVec d a)))
      ext v; simp [hfd0]

private lemma kahler_inner_eq_open {d : ℕ} {W : Opens (Fin d → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W} (hσ : σ.IsKahler (Fin d → ℂ)) (z : W)
    (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric z)) :
    inner ℝ u v = (σ.1 z ![(u : Fin d → ℂ), fun a ↦ Complex.I * (v : Fin d → ℂ) a] : ℝ) := by
  rw [WithMetric.inner_def, hσ.toContMDiffRiemannianMetric_inner, SmoothBundleForm.eval₂_apply]
  have hmf (w : TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric z)) :
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (WithMetric.ofWithMetric : WithMetric hσ.toContMDiffRiemannianMetric → W)
          (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric z) w :
        TangentSpace 𝓘(ℝ, Fin d → ℂ) z) = (w : Fin d → ℂ) :=
    congrArg
      (fun L : TangentSpace 𝓘(ℝ, Fin d → ℂ) _ →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z ↦
        (L w : Fin d → ℂ))
      (WithMetric.mfderiv_ofWithMetric (g := hσ.toContMDiffRiemannianMetric) _)
  rw [hmf, hmf]
  let u' : TangentSpace 𝓘(ℝ, Fin d → ℂ) z := (u : Fin d → ℂ)
  let v' : TangentSpace 𝓘(ℝ, Fin d → ℂ) z := (v : Fin d → ℂ)
  have hJ : (ofComplexManifold (Fin d → ℂ) W).toEndomorphism z v' =
      ((fun a ↦ Complex.I * (v : Fin d → ℂ) a : Fin d → ℂ) :
        TangentSpace 𝓘(ℝ, Fin d → ℂ) z) := by
    rw [toEndomorphism_ofComplexManifold]; rfl
  change (σ.1 z ![u', (ofComplexManifold (Fin d → ℂ) W).toEndomorphism z v'] : ℝ) = _
  rw [hJ]

/-- Two Kähler forms on `W ⊆ ℂᵈ` that agree at a point `z : W` induce the same Riemannian
volume form at `z`. -/
theorem kahlerVolumeForm_eq_of_eq_at {d : ℕ} {W : Opens (Fin d → ℂ)}
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W}
    (h1 : σ₁.IsKahler (Fin d → ℂ)) (h2 : σ₂.IsKahler (Fin d → ℂ)) {z : W}
    (heq : σ₁.1 z = σ₂.1 z) :
    (kahlerVolumeForm h1).1 z = (kahlerVolumeForm h2).1 z := by
  let xg1 := WithMetric.toWithMetric h1.toContMDiffRiemannianMetric z
  let xg2 := WithMetric.toWithMetric h2.toContMDiffRiemannianMetric z
  let _ := (kahlerWithMetricOrientation h1).fact_finrank_tangentSpace xg1
  let _ := (kahlerWithMetricOrientation h2).fact_finrank_tangentSpace xg2
  let o1 := (kahlerWithMetricOrientation h1).orientationAt xg1
  let o2 := (kahlerWithMetricOrientation h2).orientationAt xg2
  let e12 : TangentSpace 𝓘(ℝ, Fin d → ℂ) xg1 ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) xg2 :=
    { toLinearEquiv := LinearEquiv.refl ℝ (Fin d → ℂ)
      norm_map' := fun u ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, kahler_inner_eq_open h2 z, kahler_inner_eq_open h1 z,
          heq]
        rfl }
  have ho : Orientation.map (Fin (2 * d)) e12.toLinearEquiv o1 = o2 := by
    have h1o : o1 = (kahlerOrientation (d := d) (M := W)).orientationAt z :=
      orientationAt_kahlerWithMetricOrientation h1 xg1
    have h2o : o2 = (kahlerOrientation (d := d) (M := W)).orientationAt z :=
      orientationAt_kahlerWithMetricOrientation h2 xg2
    have hmap : Orientation.map (Fin (2 * d)) (LinearEquiv.refl ℝ (Fin d → ℂ))
        ((kahlerOrientation (d := d) (M := W)).orientationAt z) =
        (kahlerOrientation (d := d) (M := W)).orientationAt z := by
      simp; rfl
    change Orientation.map (Fin (2 * d)) (LinearEquiv.refl ℝ (Fin d → ℂ)) o1 = o2
    rw [h1o, h2o, hmap]
  ext v
  let v1 : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg1 := v
  let v2 : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xg2 := v
  rw [kahlerVolumeForm_apply, kahlerVolumeForm_apply]
  change (riemannianVolumeForm (kahlerWithMetricOrientation h1) xg1) v1 =
    (riemannianVolumeForm (kahlerWithMetricOrientation h2) xg2) v2
  rw [riemannianVolumeForm_apply, riemannianVolumeForm_apply]
  change o1.volumeForm v1 = o2.volumeForm v2
  rw [← ho, Orientation.volumeForm_map o1 e12 v2]
  rfl

/-- At a flat point `z : W` where `σ_z = stdKahlerForm d`, `complexHodgeStar hσ` agrees with
`starFlat`. -/
theorem complexHodgeStar_eq_starFlat_of_flat {d m n : ℕ} {W : Opens (Fin d → ℂ)}
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) W} (hσ : σ.IsKahler (Fin d → ℂ))
    (hmn : m + n = 2 * d) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) W ℂ m) {z : W}
    (hflat : ∀ u v : Fin d → ℂ, (σ.1 z ![u, v] : ℂ) = stdKahlerForm d ![u, v]) :
    (complexHodgeStar hσ hmn φ).1 z = starFlat hmn (φ.1 z) := by
  let hσ₀ := (isKahler_stdKahlerSmoothForm d).mpullback_of_isLocalDiffeomorph
    (isLocalDiffeomorph_opens_val W)
  have hσ_eq : σ.1 z = (SmoothForm.mpullback (Subtype.val : W → Fin d → ℂ)
      ((isLocalDiffeomorph_opens_val W).restrictScalars ℝ).contMDiff
      (stdKahlerSmoothForm d)).1 z := by
    ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, mpullback_opens_val_apply]
    apply Complex.ofReal_injective
    exact (hflat (v 0) (v 1)).trans (stdKahlerSmoothForm_apply d z.1 (v 0) (v 1)).symm
  have hvol : (kahlerVolumeForm hσ).1 z = (kahlerVolumeForm hσ₀).1 z :=
    kahlerVolumeForm_eq_of_eq_at hσ hσ₀ hσ_eq
  let ψ := complexHodgeStar hσ hmn φ - complexHodgeStar hσ₀ hmn φ
  have hnm : n + m = 2 * d := by omega
  let cα := complexHodgeStar hσ₀ hnm ψ
  obtain ⟨v₀, hv₀⟩ := exists_kahlerVolumeForm_ne_zero hσ₀ z
  have hwedge0 :
      (SmoothForm.wedgeWith mulℂ (conjForm cα) ψ).1 z (v₀ ∘ finCongr hmn) = 0 := by
    have hsub_w : SmoothForm.wedgeWith mulℂ (conjForm cα) ψ =
        SmoothForm.wedgeWith mulℂ (conjForm cα) (complexHodgeStar hσ hmn φ) -
          SmoothForm.wedgeWith mulℂ (conjForm cα) (complexHodgeStar hσ₀ hmn φ) :=
      map_sub _ _ _
    rw [hsub_w]
    have h1 := wedgeC_conjForm_complexHodgeStar hσ hmn cα φ z (v₀ ∘ finCongr hmn)
    have h2 := wedgeC_conjForm_complexHodgeStar hσ₀ hmn cα φ z (v₀ ∘ finCongr hmn)
    have hka : kahlerPointwiseInner hσ cα φ z = kahlerPointwiseInner hσ₀ cα φ z :=
      (kahlerPointwiseInner_eq_hermFormInner hσ cα φ z hflat).trans
        (kahlerPointwiseInner_eq_hermFormInner hσ₀ cα φ z (fun u v ↦ by
          rw [mpullback_opens_val_apply]; exact stdKahlerSmoothForm_apply d z.1 u v)).symm
    change (SmoothForm.wedgeWith mulℂ (conjForm cα) (complexHodgeStar hσ hmn φ)).1 z
        (v₀ ∘ finCongr hmn) -
      (SmoothForm.wedgeWith mulℂ (conjForm cα) (complexHodgeStar hσ₀ hmn φ)).1 z
        (v₀ ∘ finCongr hmn) = 0
    rw [h1, h2, hvol, hka, sub_self]
  have hself := wedgeC_conjForm_complexHodgeStar hσ₀ hmn cα cα z (v₀ ∘ finCongr hmn)
  have hself' :
      (SmoothForm.wedgeWith mulℂ (conjForm cα) (complexHodgeStar hσ₀ hmn cα)).1 z
        (v₀ ∘ finCongr hmn) =
      kahlerPointwiseInner hσ₀ cα cα z * ((kahlerVolumeForm hσ₀).1 z v₀ : ℂ) := by
    refine hself.trans ?_; congr 2
  have hstar_cα : complexHodgeStar hσ₀ hmn cα = (-1 : ℂ) ^ n • ψ :=
    complexHodgeStar_complexHodgeStar hσ₀ hnm hmn ψ
  have hmul0 :
      kahlerPointwiseInner hσ₀ cα cα z * ((kahlerVolumeForm hσ₀).1 z v₀ : ℂ) = 0 := by
    have h1 : (SmoothForm.wedgeWith mulℂ (conjForm cα) (complexHodgeStar hσ₀ hmn cα)).1 z
        (v₀ ∘ finCongr hmn) = (-1 : ℂ) ^ n *
          (SmoothForm.wedgeWith mulℂ (conjForm cα) ψ).1 z (v₀ ∘ finCongr hmn) := by
      have hw : SmoothForm.wedgeWith mulℂ (conjForm cα) (complexHodgeStar hσ₀ hmn cα) =
          (-1 : ℝ) ^ n • SmoothForm.wedgeWith mulℂ (conjForm cα) ψ := by
        rw [hstar_cα]
        have hrc : ((-1 : ℂ) ^ n • ψ) = ((-1 : ℝ) ^ n • ψ) := by
          ext y v; change (-1 : ℂ) ^ n * ψ.1 y v = ((-1 : ℝ) ^ n) • ψ.1 y v
          rw [Complex.real_smul]; push_cast; rfl
        rw [hrc, map_smul]
      rw [hw]
      change ((-1 : ℝ) ^ n) • (SmoothForm.wedgeWith mulℂ (conjForm cα) ψ).1 z
        (v₀ ∘ finCongr hmn) = _
      rw [Complex.real_smul]; push_cast; rfl
    rw [← hself', h1, hwedge0, mul_zero]
  have hcα0 : cα.1 z = 0 := (kahlerPointwiseInner_self_eq_zero_iff hσ₀ cα z).mp
    ((mul_eq_zero.mp hmul0).resolve_right (Complex.ofReal_ne_zero.mpr hv₀))
  have hψ0 : ((-1 : ℂ) ^ n • ψ).1 z = 0 := by
    have h := complexHodgeStar_eq_of_val_eq hσ₀ hmn (φ := cα) (ψ := 0) (by simpa using hcα0)
    rw [map_zero, hstar_cα] at h; exact h
  have hψ_z : ψ.1 z = 0 := by
    ext v
    have h := congrArg
      (fun α : TangentSpace 𝓘(ℝ, Fin d → ℂ) z [⋀^Fin n]→L[ℝ] ℂ ↦ α v) hψ0
    change (-1 : ℂ) ^ n * ψ.1 z v = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero n (by norm_num))
  have hdiff : (complexHodgeStar hσ hmn φ).1 z = (complexHodgeStar hσ₀ hmn φ).1 z :=
    sub_eq_zero.mp hψ_z
  exact hdiff.trans (complexHodgeStar_stdKahler_open_apply hmn φ z)

end FlatMetric

end AlgebraicGeometry.Kollar
