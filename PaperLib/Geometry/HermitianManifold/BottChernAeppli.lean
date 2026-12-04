/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HermitianManifold.ComplexHodgeStar

/-!
# Formal Adjoints, Fourth-Order Bott–Chern / Aeppli Laplacians, and Schweitzer Star Duality

For a smooth complex manifold `M` without boundary modelled on a finite-dimensional complex normed
space `E` (`Module.finrank ℂ E = n`) equipped with a smooth Hermitian `2`-form `σ`
(`hσ : σ.IsHermitian E`), this module develops under standard Lean axioms:
1. **Formal `L²`-adjoints `∂*` and `∂̄*`** (`delAdjointSucc`, `delBarAdjointSucc`, `delAdjointType`,
   `delBarAdjointType`), nilpotency `(∂*)² = 0` and `(∂̄*)² = 0`, anticommutativity
   `∂* ∂̄* + ∂̄* ∂* = 0`, and Stokes `L²`-adjointness on compact Hausdorff Hermitian manifolds.
2. **Dolbeault and fourth-order Bott–Chern / Aeppli Laplacians** (`dolbeaultLaplacian`,
   `delLaplacian`, `bottChernLaplacian`, `aeppliLaplacian`), harmonic subspaces
   (`dolbeaultHarmonicForms`, `delHarmonicForms`, `bottChernHarmonicForms`, `aeppliHarmonicForms`),
   and compact harmonic kernel characterizations (`mem_dolbeaultHarmonicForms_iff`,
   `mem_delHarmonicForms_iff`, `mem_bottChernHarmonicForms_iff`, `mem_aeppliHarmonicForms_iff`).
3. **Schweitzer star duality and cohomological injectivity**: the `ℝ`-linear (`ℂ`-antilinear)
   equivalence `conjHodgeStarBottChernHarmonicEquiv : ℋ^{p, q}_BC(M, σ) ≃ₗ[ℝ]
   ℋ^{n - p, n - q}_A(M, σ)`, the `ℂ`-linear equivalence `complexHodgeStarBottChernHarmonicEquiv :
   ℋ^{p, q}_BC(M, σ) ≃ₗ[ℂ] ℋ^{n - q, n - p}_A(M, σ)`, complex dimension identities, canonical
   injective maps from harmonic forms into Dolbeault, Bott–Chern, and Aeppli cohomology, and
   non-degenerate Fubini–Study harmonic witnesses on `OnePoint ℂ`.

## Main declarations

- `HermitianManifold.delAdjointSucc`, `HermitianManifold.delBarAdjointSucc`,
  `HermitianManifold.delAdjointType`, `HermitianManifold.delBarAdjointType`,
  `HermitianManifold.hermitianL2Inner_delType_right`,
  `HermitianManifold.hermitianL2Inner_delBarType_right`
- `HermitianManifold.dolbeaultLaplacian`, `HermitianManifold.delLaplacian`,
  `HermitianManifold.bottChernLaplacian`, `HermitianManifold.aeppliLaplacian`,
  `HermitianManifold.bottChernHarmonicForms`, `HermitianManifold.aeppliHarmonicForms`,
  `HermitianManifold.mem_bottChernHarmonicForms_iff`,
  `HermitianManifold.mem_aeppliHarmonicForms_iff`
- `HermitianManifold.conjHodgeStarBottChernHarmonicEquiv`,
  `HermitianManifold.complexHodgeStarBottChernHarmonicEquiv`,
  `HermitianManifold.finrank_bottChernHarmonicForms_eq_aeppliHarmonicForms`,
  `HermitianManifold.dolbeaultHarmonicToCohomology_injective`,
  `HermitianManifold.bottChernHarmonicToCohomology_injective`,
  `HermitianManifold.aeppliHarmonicToCohomology_injective`,
  `HermitianManifold.exists_nonzero_harmonicForms_onePoint`
-/

public section

noncomputable section

open Bundle Module Set TauCeti SmoothAlmostComplexStructure
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold

namespace HermitianManifold

local instance instBottChernAeppliFiniteDimReal (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] : FiniteDimensional ℝ E :=
  FiniteDimensional.trans ℝ ℂ E

private abbrev mulℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ

/-! ### 1. Formal `L²`-Adjoints `∂*` and `∂̄*` -/

section FormalAdjoints

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem complexHodgeStar_cast {n k₁ k₂ l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hk : k₁ = k₂)
    (h₁ : k₁ + l = 2 * n) (h₂ : k₂ + l = 2 * n) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ k₁) :
    complexHodgeStar hσ hn h₂ (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hk ψ) =
      complexHodgeStar hσ hn h₁ ψ := by subst hk; rfl

private theorem cast_complexHodgeStar {n k l₁ l₂ : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hl : l₁ = l₂)
    (h₁ : k + l₁ = 2 * n) (h₂ : k + l₂ = 2 * n) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hl (complexHodgeStar hσ hn h₁ ψ) =
      complexHodgeStar hσ hn h₂ ψ := by subst hl; rfl

private theorem complexHodgeStar_delBar_congr {n k l₁ l₂ m : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hl : l₁ = l₂)
    (h₁ : k + l₁ = 2 * n) (h₁' : (l₁ + 1) + m = 2 * n)
    (h₂ : k + l₂ = 2 * n) (h₂' : (l₂ + 1) + m = 2 * n) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexHodgeStar hσ hn h₁' ((ofComplexManifold E M).delBar (complexHodgeStar hσ hn h₁ ψ)) =
      complexHodgeStar hσ hn h₂'
        ((ofComplexManifold E M).delBar (complexHodgeStar hσ hn h₂ ψ)) := by
  subst hl; rfl

private theorem complexHodgeStar_del_congr {n k l₁ l₂ m : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hl : l₁ = l₂)
    (h₁ : k + l₁ = 2 * n) (h₁' : (l₁ + 1) + m = 2 * n)
    (h₂ : k + l₂ = 2 * n) (h₂' : (l₂ + 1) + m = 2 * n) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexHodgeStar hσ hn h₁' ((ofComplexManifold E M).del (complexHodgeStar hσ hn h₁ ψ)) =
      complexHodgeStar hσ hn h₂' ((ofComplexManifold E M).del (complexHodgeStar hσ hn h₂ ψ)) := by
  subst hl; rfl

private theorem complexHodgeStar_neg_complexHodgeStar_cast {n k m l : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hml : m = l)
    (hmk : m + k = 2 * n) (hkl : k + l = 2 * n) (ζ : SmoothForm 𝓘(ℝ, E) M ℂ m) :
    complexHodgeStar hσ hn hkl (-complexHodgeStar hσ hn hmk ζ) =
      (-(-1 : ℂ) ^ m) • LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hml ζ := by
  subst l; rw [map_neg, complexHodgeStar_complexHodgeStar_eq_neg_one_pow]
  change -((-1 : ℂ) ^ m • ζ) = (-(-1 : ℂ) ^ m) • ζ
  ext x v; simp

omit [FiniteDimensional ℂ E] in
private theorem del_cast_eq {a b : ℕ} (hab : a = b) (ζ : SmoothForm 𝓘(ℝ, E) M ℂ a) :
    (ofComplexManifold E M).del (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab ζ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (congrArg (· + 1) hab)
        ((ofComplexManifold E M).del ζ) := by subst b; rfl

omit [FiniteDimensional ℂ E] in
private theorem delBar_cast_eq {a b : ℕ} (hab : a = b) (ζ : SmoothForm 𝓘(ℝ, E) M ℂ a) :
    (ofComplexManifold E M).delBar
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab ζ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (congrArg (· + 1) hab)
        ((ofComplexManifold E M).delBar ζ) := by subst b; rfl

/-- Formal `L²`-adjoint `∂* : Ω^{p + 1, q}(M) →ₗ[ℂ] Ω^{p, q}(M)` of `∂`, given by
`-⋆_σ ∘ ∂̄ ∘ ⋆_σ = -⋆̄_σ ∘ ∂ ∘ ⋆̄_σ` when `p + 1 ≤ n ∧ q ≤ n` and `0` out of range. -/
def delAdjointSucc {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) (p + 1) q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  if h : p + 1 ≤ n ∧ q ≤ n then
    -((typeFormsCast (Nat.sub_sub_self (by omega : p ≤ n)) (Nat.sub_sub_self h.2)).toLinearMap ∘ₗ
      (hodgeStarType hσ hn (Nat.sub_le n q) (Nat.sub_le n p)).toLinearMap ∘ₗ
      (typeFormsCast rfl (by omega : n - (p + 1) + 1 = n - p)).toLinearMap ∘ₗ
      (ofComplexManifold E M).delBarType (n - q) (n - (p + 1)) ∘ₗ
      (hodgeStarType hσ hn h.1 h.2).toLinearMap)
  else 0

/-- Formal `L²`-adjoint `∂̄* : Ω^{p, q + 1}(M) →ₗ[ℂ] Ω^{p, q}(M)` of `∂̄`, given by
`-⋆_σ ∘ ∂ ∘ ⋆_σ = -⋆̄_σ ∘ ∂̄ ∘ ⋆̄_σ` when `p ≤ n ∧ q + 1 ≤ n` and `0` out of range. -/
def delBarAdjointSucc {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) p (q + 1) →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  if h : p ≤ n ∧ q + 1 ≤ n then
    -((typeFormsCast (Nat.sub_sub_self h.1) (Nat.sub_sub_self (by omega : q ≤ n))).toLinearMap ∘ₗ
      (hodgeStarType hσ hn (Nat.sub_le n q) (Nat.sub_le n p)).toLinearMap ∘ₗ
      (typeFormsCast (by omega : n - (q + 1) + 1 = n - q) rfl).toLinearMap ∘ₗ
      (ofComplexManifold E M).delType (n - (q + 1)) (n - p) ∘ₗ
      (hodgeStarType hσ hn h.1 h.2).toLinearMap)
  else 0

/-- Total formal `L²`-adjoint `∂* : Ω^{p, q}(M) →ₗ[ℂ] Ω^{p - 1, q}(M)` (`0` when `p = 0`). -/
def delAdjointType {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) : (p q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) (p - 1) q
  | 0, _ => 0
  | p + 1, q => delAdjointSucc hσ hn p q

/-- Total formal `L²`-adjoint `∂̄* : Ω^{p, q}(M) →ₗ[ℂ] Ω^{p, q - 1}(M)` (`0` when `q = 0`). -/
def delBarAdjointType {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p : ℕ) : (q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p (q - 1)
  | 0 => 0
  | q + 1 => delBarAdjointSucc hσ hn p q

/-- Vanishing of `HermitianManifold.delAdjointType` in holomorphic degree `0`. -/
@[simp, grind =]
theorem delAdjointType_zero {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (q : ℕ) : delAdjointType hσ hn 0 q = 0 := by rfl

/-- Agreement of `HermitianManifold.delAdjointType` with `delAdjointSucc` on `Ω^{p + 1, q}(M)`. -/
@[simp, grind =]
theorem delAdjointType_succ {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) : delAdjointType hσ hn (p + 1) q = delAdjointSucc hσ hn p q :=
  by rfl

/-- Vanishing of `HermitianManifold.delBarAdjointType` in antiholomorphic degree `0`. -/
@[simp, grind =]
theorem delBarAdjointType_zero {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p : ℕ) : delBarAdjointType hσ hn p 0 = 0 := by rfl

/-- Agreement of `HermitianManifold.delBarAdjointType` with `delBarAdjointSucc` on
`Ω^{p, q + 1}(M)`. -/
@[simp, grind =]
theorem delBarAdjointType_succ {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    delBarAdjointType hσ hn p (q + 1) = delBarAdjointSucc hσ hn p q := by rfl

/-- Underlying smooth form of `delAdjointSucc` via `⋆_σ` (`-⋆_σ ∘ ∂̄ ∘ ⋆_σ`). -/
theorem coe_delAdjointSucc_of_le {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (hp1 : p + 1 ≤ n) (hq : q ≤ n)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) (p + 1) q) :
    (delAdjointSucc hσ hn p q β).1 = -complexHodgeStar hσ hn
      (by omega : (((n - q) + (n - (p + 1))) + 1) + (p + q) = 2 * n)
      ((ofComplexManifold E M).delBar (complexHodgeStar hσ hn
        (by omega : ((p + 1) + q) + ((n - q) + (n - (p + 1))) = 2 * n) β.1)) := by
  rw [delAdjointSucc]; split_ifs with h
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_neg, coe_typeFormsCast, coe_hodgeStarType, coe_delBarType]
    rw [cast_complexHodgeStar hσ hn _ _ (by omega : ((n - q) + (n - p)) + (p + q) = 2 * n),
      complexHodgeStar_cast hσ hn _ (by omega) _]
  · exact absurd ⟨hp1, hq⟩ h

/-- Underlying smooth form of `delAdjointSucc` via `⋆̄_σ` (`-⋆̄_σ ∘ ∂ ∘ ⋆̄_σ`). -/
theorem coe_delAdjointSucc_eq_conjHodgeStar {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp1 : p + 1 ≤ n) (hq : q ≤ n)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) (p + 1) q) :
    (delAdjointSucc hσ hn p q β).1 = -conjHodgeStar hσ hn
      (by omega : (((n - (p + 1)) + (n - q)) + 1) + (p + q) = 2 * n)
      ((ofComplexManifold E M).del (conjHodgeStar hσ hn
        (by omega : ((p + 1) + q) + ((n - (p + 1)) + (n - q)) = 2 * n) β.1)) := by
  rw [coe_delAdjointSucc_of_le hσ hn hp1 hq,
    complexHodgeStar_delBar_congr hσ hn (by omega) _ _
      (by omega : ((p + 1) + q) + ((n - (p + 1)) + (n - q)) = 2 * n)
      (by omega : (((n - (p + 1)) + (n - q)) + 1) + (p + q) = 2 * n),
    conjHodgeStar_apply, conjHodgeStar_apply, ← AlgebraicGeometry.Kollar.conjForm_delBar,
    complexHodgeStar_conjForm, AlgebraicGeometry.Kollar.conjForm_conjForm]

/-- Underlying smooth form of `delBarAdjointSucc` via `⋆_σ` (`-⋆_σ ∘ ∂ ∘ ⋆_σ`). -/
theorem coe_delBarAdjointSucc_of_le {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq1 : q + 1 ≤ n)
    (γ : (ofComplexManifold E M).typeForms (F := ℂ) p (q + 1)) :
    (delBarAdjointSucc hσ hn p q γ).1 = -complexHodgeStar hσ hn
      (by omega : (((n - (q + 1)) + (n - p)) + 1) + (p + q) = 2 * n)
      ((ofComplexManifold E M).del (complexHodgeStar hσ hn
        (by omega : (p + (q + 1)) + ((n - (q + 1)) + (n - p)) = 2 * n) γ.1)) := by
  rw [delBarAdjointSucc]; split_ifs with h
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_neg, coe_typeFormsCast, coe_hodgeStarType, coe_delType]
    rw [cast_complexHodgeStar hσ hn _ _ (by omega : ((n - q) + (n - p)) + (p + q) = 2 * n),
      complexHodgeStar_cast hσ hn _ (by omega) _, complexHodgeStar_cast hσ hn _ (by omega) _]
  · exact absurd ⟨hp, hq1⟩ h

/-- Underlying smooth form of `delBarAdjointSucc` via `⋆̄_σ` (`-⋆̄_σ ∘ ∂̄ ∘ ⋆̄_σ`). -/
theorem coe_delBarAdjointSucc_eq_conjHodgeStar {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq1 : q + 1 ≤ n)
    (γ : (ofComplexManifold E M).typeForms (F := ℂ) p (q + 1)) :
    (delBarAdjointSucc hσ hn p q γ).1 = -conjHodgeStar hσ hn
      (by omega : (((n - p) + (n - (q + 1))) + 1) + (p + q) = 2 * n)
      ((ofComplexManifold E M).delBar (conjHodgeStar hσ hn
        (by omega : (p + (q + 1)) + ((n - p) + (n - (q + 1))) = 2 * n) γ.1)) := by
  rw [coe_delBarAdjointSucc_of_le hσ hn hp hq1,
    complexHodgeStar_del_congr hσ hn (by omega) _ _
      (by omega : (p + (q + 1)) + ((n - p) + (n - (q + 1))) = 2 * n)
      (by omega : (((n - p) + (n - (q + 1))) + 1) + (p + q) = 2 * n),
    conjHodgeStar_apply, conjHodgeStar_apply, ← AlgebraicGeometry.Kollar.conjForm_del,
    complexHodgeStar_conjForm, AlgebraicGeometry.Kollar.conjForm_conjForm]

/-- Nilpotency `(∂*)² = 0` for `HermitianManifold.delAdjointSucc`. -/
@[simp, grind =]
theorem delAdjointSucc_comp_delAdjointSucc {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (p q : ℕ) :
    delAdjointSucc hσ hn p q ∘ₗ delAdjointSucc hσ hn (p + 1) q = 0 := by
  ext β : 1; by_cases h : p + 2 ≤ n ∧ q ≤ n
  · apply Subtype.ext; rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_zero,
      coe_delAdjointSucc_of_le hσ hn (by omega) h.2, coe_delAdjointSucc_of_le hσ hn h.1 h.2,
      complexHodgeStar_neg_complexHodgeStar_cast hσ hn (by omega), LinearMap.map_smul,
      delBar_cast_eq, delBar_delBar_ofComplexManifold, LinearEquiv.map_zero, smul_zero,
      LinearMap.map_zero, neg_zero]
  · exact (congrArg _ ((subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < p + 2 ∨ finrank ℂ E < q)).elim β 0)).trans (map_zero _)

/-- Nilpotency `(∂̄*)² = 0` for `HermitianManifold.delBarAdjointSucc`. -/
@[simp, grind =]
theorem delBarAdjointSucc_comp_delBarAdjointSucc {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (p q : ℕ) :
    delBarAdjointSucc hσ hn p q ∘ₗ delBarAdjointSucc hσ hn p (q + 1) = 0 := by
  ext γ : 1; by_cases h : p ≤ n ∧ q + 2 ≤ n
  · apply Subtype.ext; rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_zero,
      coe_delBarAdjointSucc_of_le hσ hn h.1 (by omega), coe_delBarAdjointSucc_of_le hσ hn h.1 h.2,
      complexHodgeStar_neg_complexHodgeStar_cast hσ hn (by omega), LinearMap.map_smul,
      del_cast_eq, del_del_ofComplexManifold, LinearEquiv.map_zero, smul_zero,
      LinearMap.map_zero, neg_zero]
  · exact (congrArg _ ((subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < p ∨ finrank ℂ E < q + 2)).elim γ 0)).trans (map_zero _)

/-- Anticommutativity `∂* ∂̄* + ∂̄* ∂* = 0` on `Ω^{p + 1, q + 1}(M)`. -/
theorem delAdjointSucc_comp_delBarAdjointSucc_add {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (p q : ℕ) :
    delAdjointSucc hσ hn p q ∘ₗ delBarAdjointSucc hσ hn (p + 1) q +
      delBarAdjointSucc hσ hn p q ∘ₗ delAdjointSucc hσ hn p (q + 1) = 0 := by
  ext η : 1; by_cases h : p + 1 ≤ n ∧ q + 1 ≤ n
  · apply Subtype.ext
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      Submodule.coe_add, Submodule.coe_zero, coe_delAdjointSucc_of_le hσ hn h.1 (by omega),
      coe_delBarAdjointSucc_of_le hσ hn h.1 h.2, coe_delBarAdjointSucc_of_le hσ hn (by omega) h.2,
      coe_delAdjointSucc_of_le hσ hn h.1 h.2,
      complexHodgeStar_neg_complexHodgeStar_cast hσ hn (by omega),
      complexHodgeStar_neg_complexHodgeStar_cast hσ hn (by omega)]
    simp only [LinearMap.map_smul, delBar_cast_eq, del_cast_eq]
    rw [complexHodgeStar_cast hσ hn _ (by omega) _, complexHodgeStar_cast hσ hn _ (by omega) _,
      delBar_del_ofComplexManifold, LinearMap.map_neg, smul_neg]
    abel
  · exact (congrArg _ ((subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < p + 1 ∨ finrank ℂ E < q + 1)).elim η 0)).trans (map_zero _)

/-- Nilpotency `(∂*)² = 0` for `HermitianManifold.delAdjointType`. -/
@[simp, grind =]
theorem delAdjointType_comp_delAdjointType {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (p q : ℕ) :
    delAdjointType hσ hn (p - 1) q ∘ₗ delAdjointType hσ hn p q = 0 := by
  cases p with | zero => simp | succ p => cases p with | zero => simp | succ p => simp

/-- Nilpotency `(∂̄*)² = 0` for `HermitianManifold.delBarAdjointType`. -/
@[simp, grind =]
theorem delBarAdjointType_comp_delBarAdjointType {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (p q : ℕ) :
    delBarAdjointType hσ hn p (q - 1) ∘ₗ delBarAdjointType hσ hn p q = 0 := by
  cases q with | zero => simp | succ q => cases q with | zero => simp | succ q => simp

/-- Anticommutativity `∂* ∂̄* + ∂̄* ∂* = 0` for `delAdjointType` and `delBarAdjointType`. -/
theorem delAdjointType_comp_delBarAdjointType_add {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (p q : ℕ) :
    delAdjointType hσ hn p (q - 1) ∘ₗ delBarAdjointType hσ hn p q +
      delBarAdjointType hσ hn (p - 1) q ∘ₗ delAdjointType hσ hn p q = 0 := by
  cases p with
  | zero => simp
  | succ p =>
    cases q with
    | zero => simp
    | succ q => exact delAdjointSucc_comp_delBarAdjointSucc_add hσ hn p q

private theorem integral_del_wedge_eq_zero [CompactSpace M] [T2Space M] {n k l : ℕ}
    (hn : finrank ℂ E = n) (hkl : k + 1 + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ l) :
    integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hkl
        (SmoothForm.wedgeWith mulℂ ((ofComplexManifold E M).del φ) ψ)) +
    ((-1 : ℝ) ^ k : ℂ) * integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : k + (l + 1) = 2 * n)
        (SmoothForm.wedgeWith mulℂ φ ((ofComplexManifold E M).del ψ))) = 0 := by
  have h0 := integralComplexTopForm_del_eq_zero hn (by omega : (k + l) + 1 = 2 * n)
    (SmoothForm.wedgeWith mulℂ φ ψ)
  rw [(ofComplexManifold E M).del_wedgeWith (μ := mulℂ) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_left_comm]) φ ψ, LinearEquiv.map_add, LinearEquiv.map_smul,
    SmoothForm.cast_cast, SmoothForm.cast_cast, integralComplexTopForm_add_of_compactSpace,
    integralComplexTopForm_smul_real, Complex.real_smul] at h0
  simpa using h0

private theorem integral_delBar_wedge_eq_zero [CompactSpace M] [T2Space M] {n k l : ℕ}
    (hn : finrank ℂ E = n) (hkl : k + 1 + l = 2 * n)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ l) :
    integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hkl
        (SmoothForm.wedgeWith mulℂ ((ofComplexManifold E M).delBar φ) ψ)) +
    ((-1 : ℝ) ^ k : ℂ) * integralComplexTopForm (complexTopOrientation E M hn)
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : k + (l + 1) = 2 * n)
        (SmoothForm.wedgeWith mulℂ φ ((ofComplexManifold E M).delBar ψ))) = 0 := by
  have h0 := integralComplexTopForm_delBar_eq_zero hn (by omega : (k + l) + 1 = 2 * n)
    (SmoothForm.wedgeWith mulℂ φ ψ)
  rw [(ofComplexManifold E M).delBar_wedgeWith (μ := mulℂ) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_left_comm]) φ ψ, LinearEquiv.map_add, LinearEquiv.map_smul,
    SmoothForm.cast_cast, SmoothForm.cast_cast, integralComplexTopForm_add_of_compactSpace,
    integralComplexTopForm_smul_real, Complex.real_smul] at h0
  simpa using h0

omit [FiniteDimensional ℂ E] in
private theorem cast_wedgeWith_left_eq {a b c d : ℕ} (hab : a = b) (hcd : b + c = d)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ a) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ c) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hcd (SmoothForm.wedgeWith mulℂ
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab φ) ψ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : a + c = d)
        (SmoothForm.wedgeWith mulℂ φ ψ) := by subst b; subst d; rfl

omit [FiniteDimensional ℂ E] in
private theorem cast_wedgeWith_right_eq {a b c d : ℕ} (hbc : b = c) (had : a + c = d)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ a) (ψ : SmoothForm 𝓘(ℝ, E) M ℂ b) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) had (SmoothForm.wedgeWith mulℂ φ
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hbc ψ)) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : a + b = d)
        (SmoothForm.wedgeWith mulℂ φ ψ) := by subst c; subst d; rfl

omit [FiniteDimensional ℂ E] in
private theorem cast_smul_complex {a b : ℕ} (hab : a = b) (c : ℂ) (ζ : SmoothForm 𝓘(ℝ, E) M ℂ a) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab (c • ζ) =
      c • LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab ζ := by subst b; rfl

private theorem conjHodgeStar_neg_conjHodgeStar_cast {n k m l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hml : m = l)
    (hmk : m + k = 2 * n) (hkl : k + l = 2 * n) (ζ : SmoothForm 𝓘(ℝ, E) M ℂ m) :
    conjHodgeStar hσ hn hkl (-conjHodgeStar hσ hn hmk ζ) =
      (-(-1 : ℂ) ^ m) • LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hml ζ := by
  subst l; rw [map_neg, conjHodgeStar_conjHodgeStar]
  change -((-1 : ℂ) ^ m • ζ) = (-(-1 : ℂ) ^ m) • ζ
  ext x v; simp

/-- **Formal `L²`-adjointness of `∂` and `∂*` (right)**: `⟨β, ∂α⟩_{L²} = ⟨∂* β, α⟩_{L²}`. -/
theorem hermitianL2Inner_delType_right [CompactSpace M] [T2Space M] {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) (p + 1) q) :
    hermitianL2Inner hσ hn β ((ofComplexManifold E M).delType p q α) =
      hermitianL2Inner hσ hn (delAdjointSucc hσ hn p q β) α := by
  by_cases h : p + 1 ≤ n ∧ q ≤ n
  · rw [hermitianL2Inner_eq_integralComplexTopForm hσ hn h.1 h.2,
      hermitianL2Inner_eq_integralComplexTopForm hσ hn (by omega) h.2, coe_delType,
      coe_conjHodgeStarType, coe_conjHodgeStarType,
      coe_delAdjointSucc_eq_conjHodgeStar hσ hn h.1 h.2]
    change integralComplexTopForm _ (LinearEquiv.cast _ (SmoothForm.wedgeWith mulℂ _ _)) =
      integralComplexTopForm _ (LinearEquiv.cast _ (SmoothForm.wedgeWith mulℂ _ _))
    rw [cast_wedgeWith_left_eq, conjHodgeStar_neg_conjHodgeStar_cast hσ hn (by omega),
      SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right (μ := ContinuousLinearMap.mul ℂ ℂ),
      cast_smul_complex, integralComplexTopForm_smul_of_compactSpace, cast_wedgeWith_right_eq]
    have hst := integral_del_wedge_eq_zero hn
      (by omega : (p + q) + 1 + ((n - (p + 1)) + (n - q)) = 2 * n) α.1
      (conjHodgeStar hσ hn (by omega : ((p + 1) + q) + ((n - (p + 1)) + (n - q)) = 2 * n) β.1)
    have hpow : ((-1 : ℝ) ^ (p + q) : ℂ) = (-1 : ℂ) ^ (((n - (p + 1)) + (n - q)) + 1) := by
      push_cast; exact neg_one_pow_congr (Nat.even_add.mp ⟨n, by omega⟩)
    rw [hpow] at hst; linear_combination hst
  · have hsub := subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < p + 1 ∨ finrank ℂ E < q)
    rw [hsub.elim β 0, map_zero, hermitianL2Inner_zero_left, hermitianL2Inner_zero_left]

/-- **Formal `L²`-adjointness of `∂` and `∂*` (left)**: `⟨∂α, β⟩_{L²} = ⟨α, ∂* β⟩_{L²}`. -/
theorem hermitianL2Inner_delType_left [CompactSpace M] [T2Space M] {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) (p + 1) q) :
    hermitianL2Inner hσ hn ((ofComplexManifold E M).delType p q α) β =
      hermitianL2Inner hσ hn α (delAdjointSucc hσ hn p q β) := by
  rw [← conj_hermitianL2Inner, hermitianL2Inner_delType_right, conj_hermitianL2Inner]

/-- **Formal `L²`-adjointness of `∂̄` and `∂̄*` (right)**: `⟨γ, ∂̄α⟩_{L²} = ⟨∂̄* γ, α⟩_{L²}`. -/
theorem hermitianL2Inner_delBarType_right [CompactSpace M] [T2Space M] {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (γ : (ofComplexManifold E M).typeForms (F := ℂ) p (q + 1)) :
    hermitianL2Inner hσ hn γ ((ofComplexManifold E M).delBarType p q α) =
      hermitianL2Inner hσ hn (delBarAdjointSucc hσ hn p q γ) α := by
  by_cases h : p ≤ n ∧ q + 1 ≤ n
  · rw [hermitianL2Inner_eq_integralComplexTopForm hσ hn h.1 h.2,
      hermitianL2Inner_eq_integralComplexTopForm hσ hn h.1 (by omega), coe_delBarType,
      coe_conjHodgeStarType, coe_conjHodgeStarType,
      coe_delBarAdjointSucc_eq_conjHodgeStar hσ hn h.1 h.2]
    change integralComplexTopForm _ (LinearEquiv.cast _ (SmoothForm.wedgeWith mulℂ _ _)) =
      integralComplexTopForm _ (LinearEquiv.cast _ (SmoothForm.wedgeWith mulℂ _ _))
    rw [conjHodgeStar_neg_conjHodgeStar_cast hσ hn (by omega),
      SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right (μ := ContinuousLinearMap.mul ℂ ℂ),
      cast_smul_complex, integralComplexTopForm_smul_of_compactSpace, cast_wedgeWith_right_eq]
    have hst := integral_delBar_wedge_eq_zero hn
      (by omega : (p + q) + 1 + ((n - p) + (n - (q + 1))) = 2 * n) α.1
      (conjHodgeStar hσ hn (by omega : (p + (q + 1)) + ((n - p) + (n - (q + 1))) = 2 * n) γ.1)
    have hpow : ((-1 : ℝ) ^ (p + q) : ℂ) = (-1 : ℂ) ^ (((n - p) + (n - (q + 1))) + 1) := by
      push_cast; exact neg_one_pow_congr (Nat.even_add.mp ⟨n, by omega⟩)
    rw [hpow] at hst; linear_combination hst
  · have hsub := subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < p ∨ finrank ℂ E < q + 1)
    rw [hsub.elim γ 0, map_zero, hermitianL2Inner_zero_left, hermitianL2Inner_zero_left]

/-- **Formal `L²`-adjointness of `∂̄` and `∂̄*` (left)**: `⟨∂̄α, γ⟩_{L²} = ⟨α, ∂̄* γ⟩_{L²}`. -/
theorem hermitianL2Inner_delBarType_left [CompactSpace M] [T2Space M] {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (γ : (ofComplexManifold E M).typeForms (F := ℂ) p (q + 1)) :
    hermitianL2Inner hσ hn ((ofComplexManifold E M).delBarType p q α) γ =
      hermitianL2Inner hσ hn α (delBarAdjointSucc hσ hn p q γ) := by
  rw [← conj_hermitianL2Inner, hermitianL2Inner_delBarType_right, conj_hermitianL2Inner]

/-- **Formal `L²`-adjointness of `∂∂̄` and `∂̄* ∂*`**: `⟨∂∂̄ α, η⟩_{L²} = ⟨α, ∂̄* (∂* η)⟩_{L²}`. -/
theorem hermitianL2Inner_delDelBarType_left [CompactSpace M] [T2Space M] {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (η : (ofComplexManifold E M).typeForms (F := ℂ) (p + 1) (q + 1)) :
    hermitianL2Inner hσ hn (delDelBarType E M ℂ p q α) η =
      hermitianL2Inner hσ hn α
        (delBarAdjointSucc hσ hn p q (delAdjointSucc hσ hn p (q + 1) η)) := by
  rw [delDelBarType_def, LinearMap.comp_apply, hermitianL2Inner_delType_left,
    hermitianL2Inner_delBarType_left]

end FormalAdjoints

/-! ### 2. Dolbeault and Fourth-Order Bott–Chern / Aeppli Laplacians and Star Duality -/

section Laplacians

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private def dolbeaultDownTerm {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) : (p q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q
  | _, 0 => 0
  | p, q + 1 => (ofComplexManifold E M).delBarType p q ∘ₗ delBarAdjointSucc hσ hn p q

private def delDownTerm {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) : (p q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q
  | 0, _ => 0
  | p + 1, q => (ofComplexManifold E M).delType p q ∘ₗ delAdjointSucc hσ hn p q

private def bcTerm1 {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) : (p q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q
  | 0, _ | _ + 1, 0 => 0
  | p + 1, q + 1 =>
    delDelBarType E M ℂ p q ∘ₗ delBarAdjointSucc hσ hn p q ∘ₗ delAdjointSucc hσ hn p (q + 1)

private def bcTerm3 {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) : (p q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q
  | 0, _ => 0
  | p + 1, q =>
    (delBarAdjointSucc hσ hn (p + 1) q ∘ₗ (ofComplexManifold E M).delType p (q + 1)) ∘ₗ
      (delAdjointSucc hσ hn p (q + 1) ∘ₗ (ofComplexManifold E M).delBarType (p + 1) q)

private def bcTerm4 {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) : (p q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q
  | _, 0 => 0
  | p, q + 1 =>
    (delAdjointSucc hσ hn p (q + 1) ∘ₗ (ofComplexManifold E M).delBarType (p + 1) q) ∘ₗ
      (delBarAdjointSucc hσ hn (p + 1) q ∘ₗ (ofComplexManifold E M).delType p (q + 1))

private def aeppliTerm5 {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) : (p q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q
  | 0, _ => 0
  | p + 1, q =>
    ((ofComplexManifold E M).delType p q ∘ₗ delBarAdjointSucc hσ hn p q) ∘ₗ
      ((ofComplexManifold E M).delBarType p q ∘ₗ delAdjointSucc hσ hn p q)

private def aeppliTerm6 {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) : (p q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q
  | _, 0 => 0
  | p, q + 1 =>
    ((ofComplexManifold E M).delBarType p q ∘ₗ delAdjointSucc hσ hn p q) ∘ₗ
      ((ofComplexManifold E M).delType p q ∘ₗ delBarAdjointSucc hσ hn p q)

/-- Second-order Dolbeault Laplacian `Δ_{∂̄} = ∂̄ ∂̄* + ∂̄* ∂̄` on `Ω^{p, q}(M)`. -/
def dolbeaultLaplacian {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  dolbeaultDownTerm hσ hn p q +
    delBarAdjointSucc hσ hn p q ∘ₗ (ofComplexManifold E M).delBarType p q

/-- Second-order `∂`-Laplacian `Δ_∂ = ∂ ∂* + ∂* ∂` on `Ω^{p, q}(M)`. -/
def delLaplacian {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  delDownTerm hσ hn p q + delAdjointSucc hσ hn p q ∘ₗ (ofComplexManifold E M).delType p q

/-- Fourth-order Kodaira–Spencer / Schweitzer Bott–Chern Laplacian
`Δ_BC = (∂∂̄)(∂∂̄)* + (∂∂̄)*(∂∂̄) + (∂̄* ∂)(∂̄* ∂)* + (∂̄* ∂)*(∂̄* ∂) + ∂̄* ∂̄ + ∂* ∂`
on `Ω^{p, q}(M)`. -/
def bottChernLaplacian {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  bcTerm1 hσ hn p q +
    ((delBarAdjointSucc hσ hn p q ∘ₗ delAdjointSucc hσ hn p (q + 1)) ∘ₗ delDelBarType E M ℂ p q) +
    bcTerm3 hσ hn p q + bcTerm4 hσ hn p q +
    (delBarAdjointSucc hσ hn p q ∘ₗ (ofComplexManifold E M).delBarType p q) +
    (delAdjointSucc hσ hn p q ∘ₗ (ofComplexManifold E M).delType p q)

/-- Fourth-order Schweitzer Aeppli Laplacian
`Δ_A = ∂ ∂* + ∂̄ ∂̄* + (∂∂̄)*(∂∂̄) + (∂∂̄)(∂∂̄)* + (∂ ∂̄*)(∂ ∂̄*)* + (∂ ∂̄*)*(∂ ∂̄*)`
on `Ω^{p, q}(M)`. -/
def aeppliLaplacian {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) p q :=
  delDownTerm hσ hn p q + dolbeaultDownTerm hσ hn p q +
    ((delBarAdjointSucc hσ hn p q ∘ₗ delAdjointSucc hσ hn p (q + 1)) ∘ₗ delDelBarType E M ℂ p q) +
    bcTerm1 hσ hn p q + aeppliTerm5 hσ hn p q + aeppliTerm6 hσ hn p q

/-- Dolbeault harmonic `(p, q)`-forms `ℋ^{p, q}_{∂̄}(M, σ) = ker Δ_{∂̄}`. -/
def dolbeaultHarmonicForms {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    Submodule ℂ ((ofComplexManifold E M).typeForms (F := ℂ) p q) :=
  LinearMap.ker (dolbeaultLaplacian hσ hn p q)

/-- `∂`-harmonic `(p, q)`-forms `ℋ^{p, q}_∂(M, σ) = ker Δ_∂`. -/
def delHarmonicForms {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    Submodule ℂ ((ofComplexManifold E M).typeForms (F := ℂ) p q) :=
  LinearMap.ker (delLaplacian hσ hn p q)

/-- Bott–Chern harmonic `(p, q)`-forms `ℋ^{p, q}_BC(M, σ) = ker Δ_BC`. -/
def bottChernHarmonicForms {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    Submodule ℂ ((ofComplexManifold E M).typeForms (F := ℂ) p q) :=
  LinearMap.ker (bottChernLaplacian hσ hn p q)

/-- Aeppli harmonic `(p, q)`-forms `ℋ^{p, q}_A(M, σ) = ker Δ_A`. -/
def aeppliHarmonicForms {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    Submodule ℂ ((ofComplexManifold E M).typeForms (F := ℂ) p q) :=
  LinearMap.ker (aeppliLaplacian hσ hn p q)

private theorem complexHodgeStar_eq_zero_iff {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (ζ : SmoothForm 𝓘(ℝ, E) M ℂ k) : complexHodgeStar hσ hn hkl ζ = 0 ↔ ζ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h2 := congrArg (complexHodgeStar hσ hn (by omega : l + k = 2 * n)) h
  rw [complexHodgeStar_complexHodgeStar_eq_neg_one_pow, map_zero] at h2
  exact (smul_eq_zero.mp h2).resolve_left (by simp)

private theorem complexHodgeStar_complexHodgeStar_cast {n k l k' : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkk : k = k')
    (hkl : k + l = 2 * n) (hlk : l + k' = 2 * n) (ζ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    complexHodgeStar hσ hn hlk (complexHodgeStar hσ hn hkl ζ) =
      (-1 : ℂ) ^ k • LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hkk ζ := by
  subst k'; exact complexHodgeStar_complexHodgeStar_eq_neg_one_pow hσ hn hkl hlk ζ

private theorem conjHodgeStar_eq_zero_iff {n k l : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkl : k + l = 2 * n)
    (ζ : SmoothForm 𝓘(ℝ, E) M ℂ k) : conjHodgeStar hσ hn hkl ζ = 0 ↔ ζ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h2 := congrArg (conjHodgeStar hσ hn (by omega : l + k = 2 * n)) h
  rw [conjHodgeStar_conjHodgeStar, map_zero] at h2
  exact (smul_eq_zero.mp h2).resolve_left (by simp)

private theorem conjHodgeStar_conjHodgeStar_cast {n k l k' : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hkk : k = k')
    (hkl : k + l = 2 * n) (hlk : l + k' = 2 * n) (ζ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjHodgeStar hσ hn hlk (conjHodgeStar hσ hn hkl ζ) =
      (-1 : ℂ) ^ k • LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hkk ζ := by
  subst k'; exact conjHodgeStar_conjHodgeStar hσ hn hkl hlk ζ

omit [FiniteDimensional ℂ E] in
private theorem del_cast_eq_zero_iff {a b : ℕ} (hab : a = b) (ζ : SmoothForm 𝓘(ℝ, E) M ℂ a) :
    (ofComplexManifold E M).del (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab ζ) =
      0 ↔ (ofComplexManifold E M).del ζ = 0 := by subst b; rfl

omit [FiniteDimensional ℂ E] in
private theorem delBar_cast_eq_zero_iff {a b : ℕ} (hab : a = b) (ζ : SmoothForm 𝓘(ℝ, E) M ℂ a) :
    (ofComplexManifold E M).delBar
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) hab ζ) = 0 ↔
      (ofComplexManifold E M).delBar ζ = 0 := by subst b; rfl

omit [FiniteDimensional ℂ E] in
private theorem delType_eq_zero_iff (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (ofComplexManifold E M).delType p q φ = 0 ↔ (ofComplexManifold E M).del φ.1 = 0 := by
  rw [Subtype.ext_iff, coe_delType, Submodule.coe_zero, LinearEquiv.map_eq_zero_iff]

omit [FiniteDimensional ℂ E] in
private theorem delBarType_eq_zero_iff (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (ofComplexManifold E M).delBarType p q φ = 0 ↔ (ofComplexManifold E M).delBar φ.1 = 0 := by
  rw [Subtype.ext_iff, coe_delBarType, Submodule.coe_zero]

omit [FiniteDimensional ℂ E] in
private theorem delDelBarType_eq_zero_iff (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    delDelBarType E M ℂ p q φ = 0 ↔
      (ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ.1) = 0 := by
  rw [Subtype.ext_iff, coe_delDelBarType, Submodule.coe_zero, LinearEquiv.map_eq_zero_iff]

private theorem delAdjointType_eq_zero_iff_of_conjHodgeStar {n p q m : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (hm : p + m = n) (hq : q ≤ n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (ψ : (ofComplexManifold E M).typeForms (F := ℂ) m (n - q))
    (hψ : ψ.1 = conjHodgeStar hσ hn (by omega : (p + q) + (m + (n - q)) = 2 * n) φ.1) :
    delAdjointType hσ hn m (n - q) ψ = 0 ↔ (ofComplexManifold E M).delType p q φ = 0 := by
  cases m with
  | zero =>
    simp only [delAdjointType_zero, LinearMap.zero_apply, true_iff]
    exact (subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < p + 1 ∨ finrank ℂ E < q)).elim _ 0
  | succ r =>
    rw [delAdjointType_succ, delType_eq_zero_iff, Subtype.ext_iff, Submodule.coe_zero,
      coe_delAdjointSucc_eq_conjHodgeStar hσ hn (by omega) (Nat.sub_le n q), hψ,
      conjHodgeStar_conjHodgeStar_cast hσ hn (by omega), neg_eq_zero,
      conjHodgeStar_eq_zero_iff, LinearMap.map_smul, smul_eq_zero, del_cast_eq_zero_iff]
    simp

private theorem delBarAdjointType_eq_zero_iff_of_conjHodgeStar {n p q m : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hm : q + m = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (ψ : (ofComplexManifold E M).typeForms (F := ℂ) (n - p) m)
    (hψ : ψ.1 = conjHodgeStar hσ hn (by omega : (p + q) + ((n - p) + m) = 2 * n) φ.1) :
    delBarAdjointType hσ hn (n - p) m ψ = 0 ↔ (ofComplexManifold E M).delBarType p q φ = 0 := by
  cases m with
  | zero =>
    simp only [delBarAdjointType_zero, LinearMap.zero_apply, true_iff]
    exact (subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < p ∨ finrank ℂ E < q + 1)).elim _ 0
  | succ r =>
    rw [delBarAdjointType_succ, delBarType_eq_zero_iff, Subtype.ext_iff, Submodule.coe_zero,
      coe_delBarAdjointSucc_eq_conjHodgeStar hσ hn (Nat.sub_le n p) (by omega), hψ,
      conjHodgeStar_conjHodgeStar_cast hσ hn (by omega), neg_eq_zero,
      conjHodgeStar_eq_zero_iff, LinearMap.map_smul, smul_eq_zero, delBar_cast_eq_zero_iff]
    simp

private theorem delBarAdjointType_delAdjointType_iff_delDelBarType_conjHodgeStar {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    delBarAdjointType hσ hn (p - 1) q (delAdjointType hσ hn p q φ) = 0 ↔
      delDelBarType E M ℂ (n - p) (n - q) (conjHodgeStarType hσ hn hp hq φ) = 0 := by
  cases p with
  | zero =>
    simp only [delAdjointType_zero, LinearMap.zero_apply, map_zero, Nat.sub_zero, true_iff]
    exact (subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < n + 1 ∨ finrank ℂ E < n - q + 1)).elim _ 0
  | succ p =>
    cases q with
    | zero =>
      simp only [delBarAdjointType_zero, LinearMap.zero_apply, Nat.sub_zero, true_iff]
      exact (subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
        (by omega : finrank ℂ E < n - (p + 1) + 1 ∨ finrank ℂ E < n + 1)).elim _ 0
    | succ q =>
      change delBarAdjointSucc hσ hn p q (delAdjointSucc hσ hn p (q + 1) φ) = 0 ↔ _
      rw [delDelBarType_eq_zero_iff, coe_conjHodgeStarType, Subtype.ext_iff, Submodule.coe_zero,
        coe_delBarAdjointSucc_eq_conjHodgeStar hσ hn (by omega) hq,
        coe_delAdjointSucc_eq_conjHodgeStar hσ hn hp (by omega),
        conjHodgeStar_neg_conjHodgeStar_cast hσ hn (by omega), neg_eq_zero,
        conjHodgeStar_eq_zero_iff, LinearMap.map_smul, smul_eq_zero]
      simp only [neg_eq_zero, pow_eq_zero_iff', one_ne_zero, false_and, false_or,
        delBar_cast_eq_zero_iff, delBar_del_ofComplexManifold]

private theorem delAdjointType_eq_zero_iff_of_complexHodgeStar {n p q m : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hm : q + m = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (ψ : (ofComplexManifold E M).typeForms (F := ℂ) m (n - p))
    (hψ : ψ.1 = complexHodgeStar hσ hn (by omega : (p + q) + (m + (n - p)) = 2 * n) φ.1) :
    delAdjointType hσ hn m (n - p) ψ = 0 ↔ (ofComplexManifold E M).delBarType p q φ = 0 := by
  cases m with
  | zero =>
    simp only [delAdjointType_zero, LinearMap.zero_apply, true_iff]
    exact (subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < p ∨ finrank ℂ E < q + 1)).elim _ 0
  | succ r =>
    rw [delAdjointType_succ, delBarType_eq_zero_iff, Subtype.ext_iff, Submodule.coe_zero,
      coe_delAdjointSucc_of_le hσ hn (by omega) (Nat.sub_le n p), hψ,
      complexHodgeStar_complexHodgeStar_cast hσ hn (by omega), neg_eq_zero,
      complexHodgeStar_eq_zero_iff, LinearMap.map_smul, smul_eq_zero, delBar_cast_eq_zero_iff]
    simp

private theorem delBarAdjointType_eq_zero_iff_of_complexHodgeStar {n p q m : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (hm : p + m = n) (hq : q ≤ n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q)
    (ψ : (ofComplexManifold E M).typeForms (F := ℂ) (n - q) m)
    (hψ : ψ.1 = complexHodgeStar hσ hn (by omega : (p + q) + ((n - q) + m) = 2 * n) φ.1) :
    delBarAdjointType hσ hn (n - q) m ψ = 0 ↔ (ofComplexManifold E M).delType p q φ = 0 := by
  cases m with
  | zero =>
    simp only [delBarAdjointType_zero, LinearMap.zero_apply, true_iff]
    exact (subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < p + 1 ∨ finrank ℂ E < q)).elim _ 0
  | succ r =>
    rw [delBarAdjointType_succ, delType_eq_zero_iff, Subtype.ext_iff, Submodule.coe_zero,
      coe_delBarAdjointSucc_of_le hσ hn (Nat.sub_le n q) (by omega), hψ,
      complexHodgeStar_complexHodgeStar_cast hσ hn (by omega), neg_eq_zero,
      complexHodgeStar_eq_zero_iff, LinearMap.map_smul, smul_eq_zero, del_cast_eq_zero_iff]
    simp

private theorem delBarAdjointType_delAdjointType_iff_delDelBarType_hodgeStarType {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    delBarAdjointType hσ hn (p - 1) q (delAdjointType hσ hn p q φ) = 0 ↔
      delDelBarType E M ℂ (n - q) (n - p) (hodgeStarType hσ hn hp hq φ) = 0 := by
  cases p with
  | zero =>
    simp only [delAdjointType_zero, LinearMap.zero_apply, map_zero, Nat.sub_zero, true_iff]
    exact (subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
      (by omega : finrank ℂ E < n - q + 1 ∨ finrank ℂ E < n + 1)).elim _ 0
  | succ p =>
    cases q with
    | zero =>
      simp only [delBarAdjointType_zero, LinearMap.zero_apply, Nat.sub_zero, true_iff]
      exact (subsingleton_typeForms_of_finrank_lt (E := E) (M := M)
        (by omega : finrank ℂ E < n + 1 ∨ finrank ℂ E < n - (p + 1) + 1)).elim _ 0
    | succ q =>
      change delBarAdjointSucc hσ hn p q (delAdjointSucc hσ hn p (q + 1) φ) = 0 ↔ _
      rw [delDelBarType_eq_zero_iff, coe_hodgeStarType, Subtype.ext_iff, Submodule.coe_zero,
        coe_delBarAdjointSucc_of_le hσ hn (by omega) hq,
        coe_delAdjointSucc_of_le hσ hn hp (by omega),
        complexHodgeStar_neg_complexHodgeStar_cast hσ hn (by omega), neg_eq_zero,
        complexHodgeStar_eq_zero_iff, LinearMap.map_smul, smul_eq_zero]
      simp only [neg_eq_zero, pow_eq_zero_iff', one_ne_zero, false_and, false_or,
        del_cast_eq_zero_iff]

section CompactKernels

variable [CompactSpace M] [T2Space M]

private theorem re_inner_dolbeaultDown {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (hermitianL2Inner hσ hn φ (dolbeaultDownTerm hσ hn p q φ)).re =
      (hermitianL2Inner hσ hn (delBarAdjointType hσ hn p q φ)
        (delBarAdjointType hσ hn p q φ)).re := by
  cases q with
  | zero => simp [dolbeaultDownTerm]
  | succ q => rw [dolbeaultDownTerm, LinearMap.comp_apply, hermitianL2Inner_delBarType_right]; rfl

private theorem re_inner_delDown {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (hermitianL2Inner hσ hn φ (delDownTerm hσ hn p q φ)).re =
      (hermitianL2Inner hσ hn (delAdjointType hσ hn p q φ) (delAdjointType hσ hn p q φ)).re := by
  cases p with
  | zero => simp [delDownTerm]
  | succ p => rw [delDownTerm, LinearMap.comp_apply, hermitianL2Inner_delType_right]; rfl

private theorem re_inner_bcTerm1 {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (hermitianL2Inner hσ hn φ (bcTerm1 hσ hn p q φ)).re =
      (hermitianL2Inner hσ hn (delBarAdjointType hσ hn (p - 1) q (delAdjointType hσ hn p q φ))
        (delBarAdjointType hσ hn (p - 1) q (delAdjointType hσ hn p q φ))).re := by
  cases p with
  | zero => simp [bcTerm1]
  | succ p =>
    cases q with
    | zero => simp [bcTerm1]
    | succ q =>
      rw [bcTerm1, LinearMap.comp_apply, LinearMap.comp_apply,
        ← conj_hermitianL2Inner hσ hn φ, Complex.conj_re, hermitianL2Inner_delDelBarType_left]
      rfl

/-- **Dolbeault harmonic characterization**: `Δ_{∂̄} φ = 0 ↔ ∂̄ φ = 0 ∧ ∂̄* φ = 0`. -/
theorem mem_dolbeaultHarmonicForms_iff {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    φ ∈ dolbeaultHarmonicForms hσ hn p q ↔
      (ofComplexManifold E M).delBarType p q φ = 0 ∧ delBarAdjointType hσ hn p q φ = 0 := by
  rw [dolbeaultHarmonicForms, LinearMap.mem_ker]; refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h0 : (hermitianL2Inner hσ hn φ (dolbeaultLaplacian hσ hn p q φ)).re = 0 := by
      rw [h, hermitianL2Inner_zero_right, Complex.zero_re]
    rw [dolbeaultLaplacian, LinearMap.add_apply, LinearMap.comp_apply, hermitianL2Inner_add_right,
      Complex.add_re, re_inner_dolbeaultDown, ← hermitianL2Inner_delBarType_left] at h0
    have n1 := re_hermitianL2Inner_self_nonneg hσ hn (delBarAdjointType hσ hn p q φ)
    have n2 := re_hermitianL2Inner_self_nonneg hσ hn ((ofComplexManifold E M).delBarType p q φ)
    exact ⟨(re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith),
      (re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith)⟩
  · rw [dolbeaultLaplacian, LinearMap.add_apply, LinearMap.comp_apply, h1, map_zero, add_zero]
    cases q with
    | zero => rfl
    | succ q => rw [delBarAdjointType_succ] at h2; rw [dolbeaultDownTerm, LinearMap.comp_apply, h2,
        map_zero]

/-- **`∂`-harmonic characterization**: `Δ_∂ φ = 0 ↔ ∂ φ = 0 ∧ ∂* φ = 0`. -/
theorem mem_delHarmonicForms_iff {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    φ ∈ delHarmonicForms hσ hn p q ↔
      (ofComplexManifold E M).delType p q φ = 0 ∧ delAdjointType hσ hn p q φ = 0 := by
  rw [delHarmonicForms, LinearMap.mem_ker]; refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h0 : (hermitianL2Inner hσ hn φ (delLaplacian hσ hn p q φ)).re = 0 := by
      rw [h, hermitianL2Inner_zero_right, Complex.zero_re]
    rw [delLaplacian, LinearMap.add_apply, LinearMap.comp_apply, hermitianL2Inner_add_right,
      Complex.add_re, re_inner_delDown, ← hermitianL2Inner_delType_left] at h0
    have n1 := re_hermitianL2Inner_self_nonneg hσ hn (delAdjointType hσ hn p q φ)
    have n2 := re_hermitianL2Inner_self_nonneg hσ hn ((ofComplexManifold E M).delType p q φ)
    exact ⟨(re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith),
      (re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith)⟩
  · rw [delLaplacian, LinearMap.add_apply, LinearMap.comp_apply, h1, map_zero, add_zero]
    cases p with
    | zero => rfl
    | succ p => rw [delAdjointType_succ] at h2; rw [delDownTerm, LinearMap.comp_apply, h2, map_zero]

/-- **Bott–Chern harmonic characterization**:
`Δ_BC φ = 0 ↔ ∂ φ = 0 ∧ ∂̄ φ = 0 ∧ ∂̄* (∂* φ) = 0`. -/
theorem mem_bottChernHarmonicForms_iff {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    φ ∈ bottChernHarmonicForms hσ hn p q ↔
      (ofComplexManifold E M).delType p q φ = 0 ∧
      (ofComplexManifold E M).delBarType p q φ = 0 ∧
      delBarAdjointType hσ hn (p - 1) q (delAdjointType hσ hn p q φ) = 0 := by
  rw [bottChernHarmonicForms, LinearMap.mem_ker]; refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have h0 : (hermitianL2Inner hσ hn φ (bottChernLaplacian hσ hn p q φ)).re = 0 := by
      rw [h, hermitianL2Inner_zero_right, Complex.zero_re]
    have ht2 : (hermitianL2Inner hσ hn φ
        (((delBarAdjointSucc hσ hn p q ∘ₗ delAdjointSucc hσ hn p (q + 1)) ∘ₗ
          delDelBarType E M ℂ p q) φ)).re =
        (hermitianL2Inner hσ hn (delDelBarType E M ℂ p q φ)
          (delDelBarType E M ℂ p q φ)).re := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hermitianL2Inner_delDelBarType_left]
    have ht5 : (hermitianL2Inner hσ hn φ
        ((delBarAdjointSucc hσ hn p q ∘ₗ (ofComplexManifold E M).delBarType p q) φ)).re =
        (hermitianL2Inner hσ hn ((ofComplexManifold E M).delBarType p q φ)
          ((ofComplexManifold E M).delBarType p q φ)).re := by
      rw [LinearMap.comp_apply, ← hermitianL2Inner_delBarType_left]
    have ht6 : (hermitianL2Inner hσ hn φ
        ((delAdjointSucc hσ hn p q ∘ₗ (ofComplexManifold E M).delType p q) φ)).re =
        (hermitianL2Inner hσ hn ((ofComplexManifold E M).delType p q φ)
          ((ofComplexManifold E M).delType p q φ)).re := by
      rw [LinearMap.comp_apply, ← hermitianL2Inner_delType_left]
    simp only [bottChernLaplacian, LinearMap.add_apply, hermitianL2Inner_add_right, Complex.add_re,
      re_inner_bcTerm1, ht2, ht5, ht6] at h0
    have n1 := re_hermitianL2Inner_self_nonneg hσ hn
      (delBarAdjointType hσ hn (p - 1) q (delAdjointType hσ hn p q φ))
    have n2 := re_hermitianL2Inner_self_nonneg hσ hn (delDelBarType E M ℂ p q φ)
    have n3 : 0 ≤ (hermitianL2Inner hσ hn φ (bcTerm3 hσ hn p q φ)).re := by
      cases p with
      | zero => simp [bcTerm3]
      | succ p =>
        simp only [bcTerm3, LinearMap.comp_apply]; rw [← hermitianL2Inner_delBarType_left,
          hermitianL2Inner_delType_right]; exact re_hermitianL2Inner_self_nonneg hσ hn _
    have n4 : 0 ≤ (hermitianL2Inner hσ hn φ (bcTerm4 hσ hn p q φ)).re := by
      cases q with
      | zero => simp [bcTerm4]
      | succ q =>
        simp only [bcTerm4, LinearMap.comp_apply]; rw [← hermitianL2Inner_delType_left,
          hermitianL2Inner_delBarType_right]; exact re_hermitianL2Inner_self_nonneg hσ hn _
    have n5 := re_hermitianL2Inner_self_nonneg hσ hn ((ofComplexManifold E M).delBarType p q φ)
    have n6 := re_hermitianL2Inner_self_nonneg hσ hn ((ofComplexManifold E M).delType p q φ)
    exact ⟨(re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith),
      (re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith),
      (re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith)⟩
  · have hdd : delDelBarType E M ℂ p q φ = 0 := by
      rw [delDelBarType_def, LinearMap.comp_apply, h2, map_zero]
    have ht1 : bcTerm1 hσ hn p q φ = 0 := by
      cases p with
      | zero => rfl
      | succ p =>
        cases q with
        | zero => rfl
        | succ q =>
          change delBarAdjointSucc hσ hn p q (delAdjointSucc hσ hn p (q + 1) φ) = 0 at h3
          rw [bcTerm1, LinearMap.comp_apply, LinearMap.comp_apply, h3, map_zero]
    have ht3 : bcTerm3 hσ hn p q φ = 0 := by
      cases p with | zero => rfl | succ p => simp only [bcTerm3, LinearMap.comp_apply, h2, map_zero]
    have ht4 : bcTerm4 hσ hn p q φ = 0 := by
      cases q with | zero => rfl | succ q => simp only [bcTerm4, LinearMap.comp_apply, h1, map_zero]
    simp only [bottChernLaplacian, LinearMap.add_apply, ht1, LinearMap.comp_apply, hdd, ht3, ht4,
      h2, h1, map_zero, add_zero]

/-- **Aeppli harmonic characterization**:
`Δ_A φ = 0 ↔ ∂∂̄ φ = 0 ∧ ∂* φ = 0 ∧ ∂̄* φ = 0`. -/
theorem mem_aeppliHarmonicForms_iff {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    φ ∈ aeppliHarmonicForms hσ hn p q ↔
      delDelBarType E M ℂ p q φ = 0 ∧
      delAdjointType hσ hn p q φ = 0 ∧
      delBarAdjointType hσ hn p q φ = 0 := by
  rw [aeppliHarmonicForms, LinearMap.mem_ker]; refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have h0 : (hermitianL2Inner hσ hn φ (aeppliLaplacian hσ hn p q φ)).re = 0 := by
      rw [h, hermitianL2Inner_zero_right, Complex.zero_re]
    simp only [aeppliLaplacian, LinearMap.add_apply, hermitianL2Inner_add_right, Complex.add_re,
      re_inner_delDown, re_inner_dolbeaultDown, re_inner_bcTerm1, LinearMap.comp_apply,
      ← hermitianL2Inner_delDelBarType_left] at h0
    have n1 := re_hermitianL2Inner_self_nonneg hσ hn (delAdjointType hσ hn p q φ)
    have n2 := re_hermitianL2Inner_self_nonneg hσ hn (delBarAdjointType hσ hn p q φ)
    have n3 := re_hermitianL2Inner_self_nonneg hσ hn (delDelBarType E M ℂ p q φ)
    have n4 := re_hermitianL2Inner_self_nonneg hσ hn
      (delBarAdjointType hσ hn (p - 1) q (delAdjointType hσ hn p q φ))
    have n5 : 0 ≤ (hermitianL2Inner hσ hn φ (aeppliTerm5 hσ hn p q φ)).re := by
      cases p with
      | zero => simp [aeppliTerm5]
      | succ p =>
        simp only [aeppliTerm5, LinearMap.comp_apply]; rw [hermitianL2Inner_delType_right,
          ← hermitianL2Inner_delBarType_left]; exact re_hermitianL2Inner_self_nonneg hσ hn _
    have n6 : 0 ≤ (hermitianL2Inner hσ hn φ (aeppliTerm6 hσ hn p q φ)).re := by
      cases q with
      | zero => simp [aeppliTerm6]
      | succ q =>
        simp only [aeppliTerm6, LinearMap.comp_apply]; rw [hermitianL2Inner_delBarType_right,
          ← hermitianL2Inner_delType_left]; exact re_hermitianL2Inner_self_nonneg hσ hn _
    exact ⟨(re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith),
      (re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith),
      (re_hermitianL2Inner_self_eq_zero_iff hσ hn _).mp (by linarith)⟩
  · have hd1 : delDownTerm hσ hn p q φ = 0 := by
      cases p with
      | zero => rfl
      | succ p => rw [delAdjointType_succ] at h2; rw [delDownTerm, LinearMap.comp_apply, h2,
          map_zero]
    have hd2 : dolbeaultDownTerm hσ hn p q φ = 0 := by
      cases q with
      | zero => rfl
      | succ q => rw [delBarAdjointType_succ] at h3; rw [dolbeaultDownTerm, LinearMap.comp_apply,
          h3, map_zero]
    have ht1 : bcTerm1 hσ hn p q φ = 0 := by
      cases p with
      | zero => rfl
      | succ p =>
        cases q with
        | zero => rfl
        | succ q => rw [delAdjointType_succ] at h2; simp only [bcTerm1, LinearMap.comp_apply, h2,
            map_zero]
    have ht5 : aeppliTerm5 hσ hn p q φ = 0 := by
      cases p with
      | zero => rfl
      | succ p => rw [delAdjointType_succ] at h2; simp only [aeppliTerm5, LinearMap.comp_apply, h2,
          map_zero]
    have ht6 : aeppliTerm6 hσ hn p q φ = 0 := by
      cases q with
      | zero => rfl
      | succ q => rw [delBarAdjointType_succ] at h3; simp only [aeppliTerm6, LinearMap.comp_apply,
          h3, map_zero]
    simp only [aeppliLaplacian, LinearMap.add_apply, hd1, hd2, LinearMap.comp_apply, h1, ht1, ht5,
      ht6, map_zero, add_zero]

/-- `conjHodgeStarType` maps Bott–Chern harmonic `(p, q)`-forms to Aeppli harmonic
`(n - p, n - q)`-forms (and conversely). -/
theorem conjHodgeStarType_mem_aeppliHarmonicForms_iff {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    conjHodgeStarType hσ hn hp hq φ ∈ aeppliHarmonicForms hσ hn (n - p) (n - q) ↔
      φ ∈ bottChernHarmonicForms hσ hn p q := by
  rw [mem_aeppliHarmonicForms_iff, mem_bottChernHarmonicForms_iff,
    delAdjointType_eq_zero_iff_of_conjHodgeStar hσ hn (by omega) hq φ _
      (coe_conjHodgeStarType hσ hn hp hq φ),
    delBarAdjointType_eq_zero_iff_of_conjHodgeStar hσ hn hp (by omega) φ _
      (coe_conjHodgeStarType hσ hn hp hq φ),
    ← delBarAdjointType_delAdjointType_iff_delDelBarType_conjHodgeStar hσ hn hp hq φ]
  tauto

/-- `hodgeStarType` maps Bott–Chern harmonic `(p, q)`-forms to Aeppli harmonic
`(n - q, n - p)`-forms (and conversely). -/
theorem hodgeStarType_mem_aeppliHarmonicForms_iff {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    hodgeStarType hσ hn hp hq φ ∈ aeppliHarmonicForms hσ hn (n - q) (n - p) ↔
      φ ∈ bottChernHarmonicForms hσ hn p q := by
  rw [mem_aeppliHarmonicForms_iff, mem_bottChernHarmonicForms_iff,
    delAdjointType_eq_zero_iff_of_complexHodgeStar hσ hn hp (by omega) φ _
      (coe_hodgeStarType hσ hn hp hq φ),
    delBarAdjointType_eq_zero_iff_of_complexHodgeStar hσ hn (by omega) hq φ _
      (coe_hodgeStarType hσ hn hp hq φ),
    ← delBarAdjointType_delAdjointType_iff_delDelBarType_hodgeStarType hσ hn hp hq φ]
  tauto

/-- **Schweitzer conjugate Hodge star duality on harmonic forms**: `⋆̄_σ` restricts to an
`ℝ`-linear (`ℂ`-antilinear) equivalence
`ℋ^{p, q}_BC(M, σ) ≃ₗ[ℝ] ℋ^{n - p, n - q}_A(M, σ)` for `p ≤ n` and `q ≤ n`. -/
def conjHodgeStarBottChernHarmonicEquiv {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n) :
    bottChernHarmonicForms hσ hn p q ≃ₗ[ℝ] aeppliHarmonicForms hσ hn (n - p) (n - q) where
  toFun φ := ⟨conjHodgeStarType hσ hn hp hq φ.1,
    (conjHodgeStarType_mem_aeppliHarmonicForms_iff hσ hn hp hq φ.1).mpr φ.2⟩
  invFun ψ := ⟨(conjHodgeStarType hσ hn hp hq).symm ψ.1,
    (conjHodgeStarType_mem_aeppliHarmonicForms_iff hσ hn hp hq _).mp <| by
      rw [LinearEquiv.apply_symm_apply]; exact ψ.2⟩
  map_add' _ _ := Subtype.ext (LinearEquiv.map_add _ _ _)
  map_smul' _ _ := Subtype.ext (LinearEquiv.map_smul _ _ _)
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)

/-- Underlying `(n - p, n - q)`-form of `conjHodgeStarBottChernHarmonicEquiv`. -/
@[simp, grind =]
theorem coe_conjHodgeStarBottChernHarmonicEquiv {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (φ : bottChernHarmonicForms hσ hn p q) :
    (conjHodgeStarBottChernHarmonicEquiv hσ hn hp hq φ).1 =
      conjHodgeStarType hσ hn hp hq φ.1 := by rfl

/-- **Schweitzer complex Hodge star duality on harmonic forms**: `⋆_σ` restricts to a `ℂ`-linear
equivalence `ℋ^{p, q}_BC(M, σ) ≃ₗ[ℂ] ℋ^{n - q, n - p}_A(M, σ)` for `p ≤ n` and `q ≤ n`. -/
def complexHodgeStarBottChernHarmonicEquiv {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n) :
    bottChernHarmonicForms hσ hn p q ≃ₗ[ℂ] aeppliHarmonicForms hσ hn (n - q) (n - p) where
  toFun φ := ⟨hodgeStarType hσ hn hp hq φ.1,
    (hodgeStarType_mem_aeppliHarmonicForms_iff hσ hn hp hq φ.1).mpr φ.2⟩
  invFun ψ := ⟨(hodgeStarType hσ hn hp hq).symm ψ.1,
    (hodgeStarType_mem_aeppliHarmonicForms_iff hσ hn hp hq _).mp <| by
      rw [LinearEquiv.apply_symm_apply]; exact ψ.2⟩
  map_add' _ _ := Subtype.ext (LinearEquiv.map_add _ _ _)
  map_smul' _ _ := Subtype.ext (LinearEquiv.map_smul _ _ _)
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)

/-- Underlying `(n - q, n - p)`-form of `complexHodgeStarBottChernHarmonicEquiv`. -/
@[simp, grind =]
theorem coe_complexHodgeStarBottChernHarmonicEquiv {n p q : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (hp : p ≤ n) (hq : q ≤ n)
    (φ : bottChernHarmonicForms hσ hn p q) :
    (complexHodgeStarBottChernHarmonicEquiv hσ hn hp hq φ).1 =
      hodgeStarType hσ hn hp hq φ.1 := by rfl

/-- **Complex dimension duality** `dim_ℂ ℋ^{p, q}_BC(M, σ) = dim_ℂ ℋ^{n - p, n - q}_A(M, σ)`
for `p ≤ n` and `q ≤ n`. -/
theorem finrank_bottChernHarmonicForms_eq_aeppliHarmonicForms {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) :
    finrank ℂ (bottChernHarmonicForms hσ hn p q) =
      finrank ℂ (aeppliHarmonicForms hσ hn (n - p) (n - q)) := by
  have h := (conjHodgeStarBottChernHarmonicEquiv hσ hn hp hq).finrank_eq
  rw [finrank_real_of_complex, finrank_real_of_complex] at h; omega

/-- **Swapped complex dimension duality** `dim_ℂ ℋ^{p, q}_BC(M, σ) =
dim_ℂ ℋ^{n - q, n - p}_A(M, σ)` for `p ≤ n` and `q ≤ n`. -/
theorem finrank_bottChernHarmonicForms_eq_aeppliHarmonicForms_swap {n p q : ℕ}
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n)
    (hp : p ≤ n) (hq : q ≤ n) :
    finrank ℂ (bottChernHarmonicForms hσ hn p q) =
      finrank ℂ (aeppliHarmonicForms hσ hn (n - q) (n - p)) :=
  (complexHodgeStarBottChernHarmonicEquiv hσ hn hp hq).finrank_eq

/-- Canonical `ℂ`-linear map `ℋ^{p, q}_{∂̄}(M, σ) →ₗ[ℂ] H^{p, q}_{∂̄}(M; ℂ)`. -/
def dolbeaultHarmonicToCohomology {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    dolbeaultHarmonicForms hσ hn p q →ₗ[ℂ] dolbeaultCohomology E M ℂ p q :=
  (dolbeaultCohomology.mk p q).comp <| Submodule.inclusion fun φ hφ ↦
    (Dolbeault.mem_closedForms p q φ).mpr <| by
      have h := ((mem_dolbeaultHarmonicForms_iff hσ hn φ).mp hφ).1
      rwa [Subtype.ext_iff, coe_delBarType, Submodule.coe_zero] at h

/-- **Injectivity of `dolbeaultHarmonicToCohomology`** on compact Hausdorff Hermitian manifolds. -/
theorem dolbeaultHarmonicToCohomology_injective {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (p q : ℕ) :
    Function.Injective (dolbeaultHarmonicToCohomology hσ hn p q) := by
  rw [injective_iff_map_eq_zero]; intro φ h0; apply Subtype.ext
  have hex : φ.1 ∈ Dolbeault.exactForms E M ℂ p q :=
    (dolbeaultCohomology.mk_eq_zero_iff p q _).mp h0
  have hharm := ((mem_dolbeaultHarmonicForms_iff hσ hn φ.1).mp φ.2).2
  cases q with
  | zero => rwa [Dolbeault.exactForms_zero, Submodule.mem_bot] at hex
  | succ q =>
    rw [← Aeppli.delBarExactForms_def] at hex
    obtain ⟨ψ, hψ⟩ := (Aeppli.mem_delBarExactForms_succ p q φ.1).mp hex
    rw [delBarAdjointType_succ] at hharm
    refine (hermitianL2Inner_self_eq_zero_iff hσ hn φ.1).mp ?_
    rw [← hψ, hermitianL2Inner_delBarType_left, hψ, hharm, hermitianL2Inner_zero_right]

/-- Canonical `ℂ`-linear map `ℋ^{p, q}_BC(M, σ) →ₗ[ℂ] H^{p, q}_BC(M; ℂ)`. -/
def bottChernHarmonicToCohomology {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    bottChernHarmonicForms hσ hn p q →ₗ[ℂ] bottChernCohomology E M ℂ p q :=
  (bottChernCohomology.mk p q).comp <| Submodule.inclusion fun φ hφ ↦ by
    rw [BottChern.closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
    have h := (mem_bottChernHarmonicForms_iff hσ hn φ).mp hφ; exact ⟨h.1, h.2.1⟩

/-- **Injectivity of `bottChernHarmonicToCohomology`** on compact Hausdorff Hermitian manifolds. -/
theorem bottChernHarmonicToCohomology_injective {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (p q : ℕ) :
    Function.Injective (bottChernHarmonicToCohomology hσ hn p q) := by
  rw [injective_iff_map_eq_zero]; intro φ h0; apply Subtype.ext
  have hex : φ.1 ∈ BottChern.exactForms E M ℂ p q :=
    (bottChernCohomology.mk_eq_zero_iff p q _).mp h0
  have hharm := ((mem_bottChernHarmonicForms_iff hσ hn φ.1).mp φ.2).2.2
  cases p with
  | zero => rwa [BottChern.exactForms_zero_left, Submodule.mem_bot] at hex
  | succ p =>
    cases q with
    | zero => rwa [BottChern.exactForms_zero_right, Submodule.mem_bot] at hex
    | succ q =>
      obtain ⟨η, hη⟩ := (BottChern.mem_exactForms_succ_succ p q φ.1).mp hex
      change delBarAdjointSucc hσ hn p q (delAdjointSucc hσ hn p (q + 1) φ.1) = 0 at hharm
      refine (hermitianL2Inner_self_eq_zero_iff hσ hn φ.1).mp ?_
      rw [← hη, hermitianL2Inner_delDelBarType_left, hη, hharm, hermitianL2Inner_zero_right]

/-- Canonical `ℂ`-linear map `ℋ^{p, q}_A(M, σ) →ₗ[ℂ] H^{p, q}_A(M; ℂ)`. -/
def aeppliHarmonicToCohomology {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (hn : finrank ℂ E = n) (p q : ℕ) :
    aeppliHarmonicForms hσ hn p q →ₗ[ℂ] aeppliCohomology E M ℂ p q :=
  (aeppliCohomology.mk p q).comp <| Submodule.inclusion fun φ hφ ↦ by
    rw [Aeppli.closedForms_def, LinearMap.mem_ker]
    exact ((mem_aeppliHarmonicForms_iff hσ hn φ).mp hφ).1

/-- **Injectivity of `aeppliHarmonicToCohomology`** on compact Hausdorff Hermitian manifolds. -/
theorem aeppliHarmonicToCohomology_injective {n : ℕ} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) (hn : finrank ℂ E = n) (p q : ℕ) :
    Function.Injective (aeppliHarmonicToCohomology hσ hn p q) := by
  rw [injective_iff_map_eq_zero]; intro φ h0; apply Subtype.ext
  have hex : φ.1 ∈ Aeppli.exactForms E M ℂ p q := (aeppliCohomology.mk_eq_zero_iff p q _).mp h0
  rw [Aeppli.exactForms_def, Submodule.mem_sup] at hex
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hsum⟩ := hex
  obtain ⟨_, hd, hdb⟩ := (mem_aeppliHarmonicForms_iff hσ hn φ.1).mp φ.2
  have h1 : hermitianL2Inner hσ hn β₁ φ.1 = 0 := by
    cases p with
    | zero =>
      rw [Aeppli.delExactForms_zero, Submodule.mem_bot] at hβ₁; rw [hβ₁, hermitianL2Inner_zero_left]
    | succ p =>
      obtain ⟨μ, rfl⟩ := (Aeppli.mem_delExactForms_succ p q β₁).mp hβ₁
      rw [delAdjointType_succ] at hd
      rw [hermitianL2Inner_delType_left, hd, hermitianL2Inner_zero_right]
  have h2 : hermitianL2Inner hσ hn β₂ φ.1 = 0 := by
    cases q with
    | zero =>
      rw [Aeppli.delBarExactForms_zero, Submodule.mem_bot] at hβ₂
      rw [hβ₂, hermitianL2Inner_zero_left]
    | succ q =>
      obtain ⟨ν, rfl⟩ := (Aeppli.mem_delBarExactForms_succ p q β₂).mp hβ₂
      rw [delBarAdjointType_succ] at hdb
      rw [hermitianL2Inner_delBarType_left, hdb, hermitianL2Inner_zero_right]
  refine (hermitianL2Inner_self_eq_zero_iff hσ hn φ.1).mp ?_
  rw [← hsum, hermitianL2Inner_add_left, hsum, h1, h2, add_zero]

end CompactKernels

end Laplacians

/-! ### 3. Non-Degenerate Harmonic Witness on the Riemann Sphere -/

section OnePointWitness

/-- **Unconditional Riemann sphere harmonic witness**: on `OnePoint ℂ` equipped with the
Fubini–Study Hermitian form `OnePoint.fubiniStudyForm`, there exist a nonzero `(0, 0)` Bott–Chern
harmonic form `φ₀` and a dual nonzero `(1, 1)` Aeppli harmonic form `ψ₁` with strictly positive
`L²` norm and nonzero Bott–Chern and Aeppli cohomology classes. -/
theorem exists_nonzero_harmonicForms_onePoint :
    ∃ (hFS : OnePoint.fubiniStudyForm.IsHermitian ℂ) (hn : finrank ℂ ℂ = 1)
      (φ₀ : bottChernHarmonicForms hFS hn 0 0)
      (ψ₁ : aeppliHarmonicForms hFS hn (1 - 0) (1 - 0)),
      φ₀ ≠ 0 ∧ ψ₁ ≠ 0 ∧
      0 < (hermitianL2Inner hFS hn φ₀.1 φ₀.1).re ∧
      bottChernHarmonicToCohomology hFS hn 0 0 φ₀ ≠ 0 ∧
      aeppliHarmonicToCohomology hFS hn (1 - 0) (1 - 0) ψ₁ ≠ 0 := by
  have hn : finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hFS : OnePoint.fubiniStudyForm.IsHermitian ℂ :=
    SmoothTwoForm.isHermitian_iff.mpr OnePoint.compatible_fubiniStudyForm
  let oneMap : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  let u : (ofComplexManifold ℂ (OnePoint ℂ)).typeForms (F := ℂ) 0 0 :=
    ⟨SmoothForm.ofFunction oneMap,
      ((ofComplexManifold ℂ (OnePoint ℂ)).mem_typeForms 0 0 _).mpr
        (SmoothForm.isOfType_zero_zero _ _)⟩
  have hu_ne : u ≠ 0 := fun h ↦ by
    have h1 : (u.1.1 (default : OnePoint ℂ) 0 : ℂ) = 0 := by rw [h]; rfl
    have h2 : (u.1.1 (default : OnePoint ℂ) 0 : ℂ) = 1 := by
      dsimp only [u]; rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]; rfl
    exact one_ne_zero (h2.symm.trans h1)
  have hmext : mextDerivₗ 𝓘(ℝ, ℂ) 0 u.1 = 0 := by
    ext x v; have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    dsimp only [u]; rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, hv, mextDeriv_ofFunction_apply]
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun _ : OnePoint ℂ ↦ (1 : ℂ)) x (v 0) = 0
    rw [mfderiv_const, zero_apply]
  have hu_bc : u ∈ bottChernHarmonicForms hFS hn 0 0 := by
    rw [mem_bottChernHarmonicForms_iff]; refine ⟨?_, ?_, by simp⟩
    · apply Subtype.ext; rw [coe_delType, Submodule.coe_zero, LinearEquiv.map_eq_zero_iff,
        (SmoothForm.isOfType_zero_zero u.1 _).del_eq, hmext, map_zero]
    · apply Subtype.ext; rw [coe_delBarType, Submodule.coe_zero,
        (SmoothForm.isOfType_zero_zero u.1 _).delBar_eq, hmext, map_zero]
  let φ₀ : bottChernHarmonicForms hFS hn 0 0 := ⟨u, hu_bc⟩
  have hφ₀_ne : φ₀ ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
  let ψ₁ := conjHodgeStarBottChernHarmonicEquiv hFS hn (Nat.zero_le 1) (Nat.zero_le 1) φ₀
  have hψ₁_ne : ψ₁ ≠ 0 := (LinearEquiv.map_ne_zero_iff _).mpr hφ₀_ne
  refine ⟨hFS, hn, φ₀, ψ₁, hφ₀_ne, hψ₁_ne, ?_, ?_, ?_⟩
  · exact (re_hermitianL2Inner_self_nonneg hFS hn u).lt_of_ne'
      (mt (re_hermitianL2Inner_self_eq_zero_iff hFS hn u).mp hu_ne)
  · exact fun h ↦ hφ₀_ne (bottChernHarmonicToCohomology_injective hFS hn 0 0
      (h.trans (map_zero _).symm))
  · exact fun h ↦ hψ₁_ne (aeppliHarmonicToCohomology_injective hFS hn (1 - 0) (1 - 0)
      (h.trans (map_zero _).symm))

end OnePointWitness

end HermitianManifold
