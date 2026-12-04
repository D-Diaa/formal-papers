/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PlanarPolynomial.GlobalEquivalence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import PaperLib.Dynamics.Flow.ParallelPullbackInjectivity
import PaperLib.Geometry.RealAlgebraic.BialynickiBirulaRosenlicht

/-!
# Parallel Vector Field Pullbacks and Global Diffeomorphisms

Establishes the Braun–Llibre global diffeomorphism theorem for planar polynomial local
diffeomorphisms pulling back parallel (`annular`, `radial`, or `strip`) vector fields under
standard Lean axioms, together with its full two-sided characterization and base-case /
hypothesis-sharpness theorems:

1. **Braun–Llibre global diffeomorphism theorem**:
   `Dynamics.braun_llibre_parallel_pullback_global_diffeomorphism` (Braun & Llibre, *Pacific J.
   Math.* **333** (2024), 1–15, Theorem 5 and Remark 6): if a polynomial local diffeomorphism
   `F = (P, Q) : ℝ² → ℝ²` pulls back a `C¹` parallel (`annular` or `radial` surrounding a singular
   point, or `strip`) vector field `X` to a vector field topologically equivalent to `X` on `ℝ²`,
   then `F` is a global diffeomorphism of `ℝ²`. Proved unconditionally under standard Lean axioms
   by combining parallel pullback global injectivity
   (`PaperLib.Dynamics.injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_parallel`)
   with the planar Białynicki-Birula–Rosenlicht surjectivity theorem
   (`PaperLib.RealAlgebraic.surjective_of_injective_planarPolyMap_of_jacobian_ne_zero`).
2. **Two-sided characterization**:
   `Dynamics.isPlanarTopologicallyEquivalent_planarPullbackVF_iff_isGlobalDiffeomorphism`.
3. **Unconditional base cases and sharpness witnesses**:
   - `Dynamics.isPlanarTopologicallyEquivalent_planarPullbackVF_of_isPlanarGlobalDiffeomorphism`
     (`(b) → (a)` direction);
   - `Dynamics.isPlanarTopologicallyEquivalent_planarPullbackVF_affine`
     (two-sided `(a) ↔ (b)` for arbitrary affine planar maps);
   - `Dynamics.not_isPlanarGlobalDiffeomorphism_arctan_witness`
     (sharpness of polynomiality via `F(x, y) = (arctan x, y)` and `stripField`);
   - `Dynamics.not_isPlanarGlobalDiffeomorphism_cubed_witness`
     (sharpness of nowhere-vanishing Jacobian via `F(x, y) = (x(x² + y²), y(x² + y²))` and
     `annularField`).

## Main results

* `Dynamics.braun_llibre_parallel_pullback_global_diffeomorphism`,
  `Dynamics.isPlanarTopologicallyEquivalent_planarPullbackVF_iff_isGlobalDiffeomorphism`,
  `Dynamics.isPlanarTopologicallyEquivalent_planarPullbackVF_of_isPlanarGlobalDiffeomorphism`,
  `Dynamics.isPlanarTopologicallyEquivalent_planarPullbackVF_affine`,
  `Dynamics.not_isPlanarGlobalDiffeomorphism_arctan_witness`,
  `Dynamics.not_isPlanarGlobalDiffeomorphism_cubed_witness`.

## References

* F. Braun and J. Llibre, *Parallel vector fields and global injectivity in two dimensions*,
  Pacific J. Math. **333** (2024), 1–15, Theorem 5 and Remark 6.
* A. Białynicki-Birula and M. Rosenlicht, *Injective morphisms of real algebraic varieties*,
  Proc. Amer. Math. Soc. **13** (1962), 200–203.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Dynamics

section UnconditionalBaseCases

private lemma singular_unique_of_parallel {X : ℝ × ℝ → ℝ × ℝ}
    (hpar : (∃ p, X p = 0 ∧ IsPlanarAnnularSurrounding X Set.univ p) ∨
            (∃ p, X p = 0 ∧ IsPlanarRadialSurrounding X Set.univ p) ∨
            IsPlanarStrip X Set.univ)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : X z₁ = 0) (hz₂ : X z₂ = 0) : z₁ = z₂ := by
  rcases hpar with ⟨p, _, hp⟩ | ⟨p, _, hp⟩ | hs
  · have hmem : ∀ z : ℝ × ℝ, X z = 0 → z = p := fun z hz ↦ by
      by_contra hne
      obtain ⟨e⟩ := hp.exists_singular_equiv
      have h0 := (e ⟨⟨z, trivial, hne⟩, hz⟩).2
      have hne0 : ((e ⟨⟨z, trivial, hne⟩, hz⟩).1 : ℝ × ℝ) ≠ 0 :=
        (e ⟨⟨z, trivial, hne⟩, hz⟩).1.2
      exact hne0 ((annularField_eq_zero_iff _).mp h0)
    exact (hmem z₁ hz₁).trans (hmem z₂ hz₂).symm
  · have hmem : ∀ z : ℝ × ℝ, X z = 0 → z = p := fun z hz ↦ by
      by_contra hne
      obtain ⟨e⟩ := hp.exists_singular_equiv
      have h0 := (e ⟨⟨z, trivial, hne⟩, hz⟩).2
      have hne0 : ((e ⟨⟨z, trivial, hne⟩, hz⟩).1 : ℝ × ℝ) ≠ 0 :=
        (e ⟨⟨z, trivial, hne⟩, hz⟩).1.2
      exact hne0 ((radialField_eq_zero_iff _).mp h0)
    exact (hmem z₁ hz₁).trans (hmem z₂ hz₂).symm
  · exfalso
    obtain ⟨e⟩ := hs.exists_singular_equiv
    exact stripField_ne_zero _ (e ⟨⟨z₁, trivial⟩, hz₁⟩).2

private lemma singular_unique_equiv {X Y : ℝ × ℝ → ℝ × ℝ}
    (hY : ∀ p q, Y p = 0 → Y q = 0 → p = q)
    (heq : IsPlanarTopologicallyEquivalent X Set.univ Y Set.univ)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : X z₁ = 0) (hz₂ : X z₂ = 0) : z₁ = z₂ := by
  obtain ⟨e⟩ := heq.exists_singular_equiv
  let a₁ : {p : (Set.univ : Set (ℝ × ℝ)) // X p = 0} := ⟨⟨z₁, trivial⟩, hz₁⟩
  let a₂ : {p : (Set.univ : Set (ℝ × ℝ)) // X p = 0} := ⟨⟨z₂, trivial⟩, hz₂⟩
  exact congrArg (fun x ↦ x.1.1)
    (e.injective (Subtype.ext (Subtype.ext (hY _ _ (e a₁).2 (e a₂).2))))

private noncomputable def affine2x2CLM (a₁ b₁ a₂ b₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + b₁ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (a₂ • ContinuousLinearMap.fst ℝ ℝ ℝ + b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma affine2x2CLM_apply (a₁ b₁ a₂ b₂ : ℝ) (v : ℝ × ℝ) :
    affine2x2CLM a₁ b₁ a₂ b₂ v = (a₁ * v.1 + b₁ * v.2, a₂ * v.1 + b₂ * v.2) := by
  simp [affine2x2CLM, smul_eq_mul]

private lemma hasFDerivAt_affine (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (a₁ * p.1 + b₁ * p.2 + c₁, a₂ * p.1 + b₂ * p.2 + c₂))
      (affine2x2CLM a₁ b₁ a₂ b₂) z := by
  have hL : (fun p : ℝ × ℝ ↦ (a₁ * p.1 + b₁ * p.2, a₂ * p.1 + b₂ * p.2)) =
      affine2x2CLM a₁ b₁ a₂ b₂ := by ext p <;> simp [affine2x2CLM_apply]
  have hF : (fun p : ℝ × ℝ ↦ (a₁ * p.1 + b₁ * p.2 + c₁, a₂ * p.1 + b₂ * p.2 + c₂)) =
      fun p ↦ affine2x2CLM a₁ b₁ a₂ b₂ p + (c₁, c₂) := by
    ext p <;> simp [affine2x2CLM_apply]
  rw [hF]
  simpa using (affine2x2CLM a₁ b₁ a₂ b₂).hasFDerivAt.add_const (c₁, c₂)

private lemma affine2x2CLM_not_isInvertible_of_det_zero {a₁ b₁ a₂ b₂ : ℝ}
    (hdet : a₁ * b₂ - b₁ * a₂ = 0) : ¬ (affine2x2CLM a₁ b₁ a₂ b₂).IsInvertible := by
  rintro ⟨e, he⟩
  have hinj : Function.Injective (affine2x2CLM a₁ b₁ a₂ b₂) := he ▸ e.injective
  by_cases hdc : b₂ ≠ 0 ∨ a₂ ≠ 0
  · have hv : (b₂, -a₂) ≠ (0, 0) := fun h ↦ by
      rcases hdc with h1 | h1
      · exact h1 (congrArg Prod.fst h)
      · exact h1 (neg_eq_zero.mp (congrArg Prod.snd h))
    have h0 : affine2x2CLM a₁ b₁ a₂ b₂ (b₂, -a₂) = affine2x2CLM a₁ b₁ a₂ b₂ (0, 0) := by
      rw [affine2x2CLM_apply, affine2x2CLM_apply]; ext <;> [linarith; ring]
    exact hv (hinj h0)
  · push Not at hdc
    by_cases hba : b₁ ≠ 0 ∨ a₁ ≠ 0
    · have hv : (-b₁, a₁) ≠ (0, 0) := fun h ↦ by
        rcases hba with h1 | h1
        · exact h1 (neg_eq_zero.mp (congrArg Prod.fst h))
        · exact h1 (congrArg Prod.snd h)
      have h0 : affine2x2CLM a₁ b₁ a₂ b₂ (-b₁, a₁) = affine2x2CLM a₁ b₁ a₂ b₂ (0, 0) := by
        rw [affine2x2CLM_apply, affine2x2CLM_apply]; ext <;> [ring; linarith]
      exact hv (hinj h0)
    · push Not at hba
      have h0 : affine2x2CLM a₁ b₁ a₂ b₂ (1, 0) = affine2x2CLM a₁ b₁ a₂ b₂ (0, 0) := by
        simp [affine2x2CLM_apply, hdc.1, hdc.2, hba.1, hba.2]
      exact absurd (hinj h0) (by simp)

private noncomputable def affine2x2Equiv {a₁ b₁ a₂ b₂ : ℝ} (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let j := (a₁ * b₂ - b₁ * a₂)⁻¹
  { toLinearEquiv :=
      { toFun := affine2x2CLM a₁ b₁ a₂ b₂
        invFun := affine2x2CLM (j * b₂) (-j * b₁) (-j * a₂) (j * a₁)
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun v ↦ by
          simp only [affine2x2CLM_apply]; apply Prod.ext
          · calc (j * b₂) * (a₁ * v.1 + b₁ * v.2) + (-j * b₁) * (a₂ * v.1 + b₂ * v.2)
                = ((a₁ * b₂ - b₁ * a₂) * j) * v.1 := by ring
              _ = v.1 := by simp only [j]; rw [mul_inv_cancel₀ hdet, one_mul]
          · calc (-j * a₂) * (a₁ * v.1 + b₁ * v.2) + (j * a₁) * (a₂ * v.1 + b₂ * v.2)
                = ((a₁ * b₂ - b₁ * a₂) * j) * v.2 := by ring
              _ = v.2 := by simp only [j]; rw [mul_inv_cancel₀ hdet, one_mul]
        right_inv := fun w ↦ by
          simp only [affine2x2CLM_apply]; apply Prod.ext
          · calc a₁ * ((j * b₂) * w.1 + (-j * b₁) * w.2) +
                    b₁ * ((-j * a₂) * w.1 + (j * a₁) * w.2)
                = ((a₁ * b₂ - b₁ * a₂) * j) * w.1 := by ring
              _ = w.1 := by simp only [j]; rw [mul_inv_cancel₀ hdet, one_mul]
          · calc a₂ * ((j * b₂) * w.1 + (-j * b₁) * w.2) +
                    b₂ * ((-j * a₂) * w.1 + (j * a₁) * w.2)
                = ((a₁ * b₂ - b₁ * a₂) * j) * w.2 := by ring
              _ = w.2 := by simp only [j]; rw [mul_inv_cancel₀ hdet, one_mul] }
    continuous_toFun := (affine2x2CLM a₁ b₁ a₂ b₂).continuous
    continuous_invFun := (affine2x2CLM (j * b₂) (-j * b₁) (-j * a₂) (j * a₁)).continuous }

/-- **Unconditional `(b) → (a)` direction (under standard Lean axioms)**: every global `C¹`
diffeomorphism `F : ℝ² → ℝ²` conjugates `planarPullbackVF F X` to `X` on `ℝ²`. -/
theorem isPlanarTopologicallyEquivalent_planarPullbackVF_of_isPlanarGlobalDiffeomorphism
    {F : ℝ × ℝ → ℝ × ℝ} (X : ℝ × ℝ → ℝ × ℝ) (hF : IsPlanarGlobalDiffeomorphism F) :
    IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ :=
  hF.isPlanarTopologicallyEquivalent_planarPullbackVF X

/-- **Unconditional affine base case (under standard Lean axioms)**: for every affine map
`F(x, y) = (a₁ x + b₁ y + c₁, a₂ x + b₂ y + c₂)` and every parallel vector field `X`,
`planarPullbackVF F X` is topologically equivalent to `X` on `ℝ²` if and only if `F` is a global
diffeomorphism of `ℝ²`. -/
theorem isPlanarTopologicallyEquivalent_planarPullbackVF_affine
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) {X : ℝ × ℝ → ℝ × ℝ}
    (hpar : (∃ p, X p = 0 ∧ IsPlanarAnnularSurrounding X Set.univ p) ∨
            (∃ p, X p = 0 ∧ IsPlanarRadialSurrounding X Set.univ p) ∨
            IsPlanarStrip X Set.univ) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (a₁ * p.1 + b₁ * p.2 + c₁, a₂ * p.1 + b₂ * p.2 + c₂)
    IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ ↔
      IsPlanarGlobalDiffeomorphism F := by
  intro F
  refine ⟨fun heq ↦ ?_, fun hglob ↦ hglob.isPlanarTopologicallyEquivalent_planarPullbackVF X⟩
  by_cases hdet : a₁ * b₂ - b₁ * a₂ = 0
  · exfalso
    have hnot : ∀ z : ℝ × ℝ, ¬ (fderiv ℝ F z).IsInvertible := fun z ↦ by
      rw [(hasFDerivAt_affine a₁ b₁ c₁ a₂ b₂ c₂ z).fderiv]
      exact affine2x2CLM_not_isInvertible_of_det_zero hdet
    have hz0 : planarPullbackVF F X (0, 0) = 0 := by
      rw [planarPullbackVF_apply, ContinuousLinearMap.inverse_of_not_isInvertible (hnot (0, 0)),
        zero_apply]
    have hz1 : planarPullbackVF F X (1, 0) = 0 := by
      rw [planarPullbackVF_apply, ContinuousLinearMap.inverse_of_not_isInvertible (hnot (1, 0)),
        zero_apply]
    have hEq := singular_unique_equiv (fun _ _ hp hq ↦ singular_unique_of_parallel hpar hp hq)
      heq hz0 hz1
    exact one_ne_zero (congrArg Prod.fst hEq).symm
  · refine ⟨?_, fun z ↦ ?_, ?_⟩
    · have hF' : F = fun p ↦ affine2x2CLM a₁ b₁ a₂ b₂ p + (c₁, c₂) := by
        ext p <;> simp [F, affine2x2CLM_apply]
      rw [hF']; exact (affine2x2CLM a₁ b₁ a₂ b₂).contDiff.add contDiff_const
    · rw [(hasFDerivAt_affine a₁ b₁ c₁ a₂ b₂ c₂ z).fderiv]
      exact ⟨affine2x2Equiv hdet, rfl⟩
    · let E := affine2x2Equiv hdet
      have hsub : ∀ p, F p = E p + (c₁, c₂) := fun p ↦ by
        simp [F, E, affine2x2Equiv, affine2x2CLM_apply]
      constructor
      · intro p q hpq
        exact E.injective (add_right_cancel (by rw [← hsub p, ← hsub q, hpq]))
      · intro w
        refine ⟨E.symm (w - (c₁, c₂)), ?_⟩
        rw [hsub, E.apply_symm_apply, sub_add_cancel]

/-- **Sharpness witness 1 (non-polynomiality obstruction, under standard Lean axioms)**: the smooth
injective local diffeomorphism `F(x, y) = (arctan x, y)` satisfies `planarPullbackVF F X = X` for
the canonical strip vector field `X = (0, 1)`, so `planarPullbackVF F X` and `X` are
topologically equivalent on `ℝ²`, yet `F` is not surjective (hence not a global diffeomorphism). -/
theorem not_isPlanarGlobalDiffeomorphism_arctan_witness :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.arctan p.1, p.2)
    ContDiff ℝ 1 F ∧
    (∀ z, (fderiv ℝ F z).IsInvertible) ∧
    Function.Injective F ∧
    IsPlanarStrip stripField Set.univ ∧
    planarPullbackVF F stripField = stripField ∧
    IsPlanarTopologicallyEquivalent (planarPullbackVF F stripField) Set.univ stripField Set.univ ∧
    (Real.pi / 2, (0 : ℝ)) ∉ Set.range F ∧
    ¬ IsPlanarGlobalDiffeomorphism F := by
  intro F
  have hF_c1 : ContDiff ℝ 1 F :=
    ((Real.contDiff_arctan.of_le le_top).comp contDiff_fst).prodMk contDiff_snd
  have hfderiv : ∀ z : ℝ × ℝ, fderiv ℝ F z =
      affine2x2CLM (1 / (1 + z.1 ^ 2)) 0 0 1 := fun z ↦ by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.arctan p.1)
        ((1 / (1 + z.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (Real.hasDerivAt_arctan z.1).comp_hasFDerivAt z
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hprod := h1.prodMk h2
    have heq : (((1 / (1 + z.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) = affine2x2CLM (1 / (1 + z.1 ^ 2)) 0 0 1 := by
      apply ContinuousLinearMap.ext; intro v
      simp [affine2x2CLM_apply, smul_eq_mul]
    rw [heq] at hprod; exact hprod.fderiv
  have hdet_ne : ∀ z : ℝ × ℝ, (1 / (1 + z.1 ^ 2)) * 1 - 0 * 0 ≠ 0 := fun z ↦ by
    rw [mul_one, mul_zero, sub_zero]; positivity
  have hinv : ∀ z : ℝ × ℝ, (fderiv ℝ F z).IsInvertible := fun z ↦ by
    rw [hfderiv z]; exact ⟨affine2x2Equiv (hdet_ne z), rfl⟩
  have hpull : planarPullbackVF F stripField = stripField := by
    funext z
    rw [planarPullbackVF_apply, hfderiv z]
    have hf' : affine2x2CLM (1 / (1 + z.1 ^ 2)) 0 0 1 =
        ((affine2x2Equiv (hdet_ne z) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := rfl
    rw [hf', ContinuousLinearMap.inverse_equiv, stripField_def, stripField_def]
    refine (affine2x2Equiv (hdet_ne z)).symm_apply_eq.mpr ?_
    change ((0 : ℝ), (1 : ℝ)) = affine2x2CLM (1 / (1 + z.1 ^ 2)) 0 0 1 (0, 1)
    rw [affine2x2CLM_apply]; simp
  have hnotin : (Real.pi / 2, (0 : ℝ)) ∉ Set.range F := by
    rintro ⟨p, hp⟩
    have hpi := congrArg Prod.fst hp
    exact (Real.arctan_lt_pi_div_two p.1).ne hpi
  refine ⟨hF_c1, hinv, fun p q hpq ↦ by
      have hpq1 := congrArg Prod.fst hpq
      have hpq2 := congrArg Prod.snd hpq
      dsimp only [F] at hpq1 hpq2
      exact Prod.ext (Real.arctan_injective hpq1) hpq2,
    isPlanarStrip_stripField, hpull,
    by rw [hpull]; exact isPlanarTopologicallyEquivalent_refl stripField Set.univ,
    hnotin, fun hglob ↦ hnotin (hglob.2.2.2 (Real.pi / 2, 0))⟩

/-- **Sharpness witness 2 (vanishing-Jacobian obstruction, under standard Lean axioms)**: the
polynomial map `F(x, y) = (x(x² + y²), y(x² + y²))` satisfies `planarPullbackVF F annularField =
annularField` identically on `ℝ²` (where `annularField` is `C¹` and annular surrounding `(0, 0)`),
yet `J(P, Q)(0, 0) = 0` and `F` is not a global diffeomorphism. -/
theorem not_isPlanarGlobalDiffeomorphism_cubed_witness :
    let P : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
    let Q : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 * (p.1 ^ 2 + p.2 ^ 2), p.2 * (p.1 ^ 2 + p.2 ^ 2))
    (∀ z, F z = (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q)) ∧
    ContDiff ℝ 1 (annularField : ℝ × ℝ → ℝ × ℝ) ∧
    (annularField (0 : ℝ × ℝ) = 0 ∧ IsPlanarAnnularSurrounding annularField Set.univ 0) ∧
    planarPullbackVF F annularField = annularField ∧
    IsPlanarTopologicallyEquivalent (planarPullbackVF F annularField) Set.univ
      annularField Set.univ ∧
    MvPolynomial.eval ![0, 0] (MvPolynomial.planarJacobian P Q) = 0 ∧
    ¬ IsPlanarGlobalDiffeomorphism F := by
  intro P Q F
  have hpoly : ∀ z : ℝ × ℝ,
      F z = (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q) := fun z ↦ by
    simp [F, P, Q]
  have hfderiv : ∀ z : ℝ × ℝ, fderiv ℝ F z =
      affine2x2CLM (3 * z.1 ^ 2 + z.2 ^ 2) (2 * z.1 * z.2)
        (2 * z.1 * z.2) (z.1 ^ 2 + 3 * z.2 ^ 2) := fun z ↦ by
    have hr2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
        ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)).mul
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z))
      have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)).mul
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z))
      refine ((h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
        simp [pow_two])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_eq_mul]; ring
    have hF1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2 + p.2 ^ 2))
        ((3 * z.1 ^ 2 + z.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * z.1 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hr2).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_eq_mul]; ring
    have hF2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * (p.1 ^ 2 + p.2 ^ 2))
        ((2 * z.1 * z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (z.1 ^ 2 + 3 * z.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul hr2).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [smul_eq_mul]; ring
    have hprod := hF1.prodMk hF2
    have heq : (((3 * z.1 ^ 2 + z.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * z.1 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((2 * z.1 * z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (z.1 ^ 2 + 3 * z.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        affine2x2CLM (3 * z.1 ^ 2 + z.2 ^ 2) (2 * z.1 * z.2)
          (2 * z.1 * z.2) (z.1 ^ 2 + 3 * z.2 ^ 2) := by
      apply ContinuousLinearMap.ext; intro v
      simp [affine2x2CLM_apply, smul_eq_mul]
    rw [heq] at hprod; exact hprod.fderiv
  have hfderiv0 : fderiv ℝ F (0, 0) = 0 := by
    rw [hfderiv (0, 0)]; apply ContinuousLinearMap.ext; intro v
    simp [affine2x2CLM_apply]
  have hpull : planarPullbackVF F annularField = annularField := by
    funext z
    by_cases hz : z = 0
    · subst hz
      rw [planarPullbackVF_apply, show (0 : ℝ × ℝ) = (0, 0) from rfl, hfderiv0]
      simp [annularField_def, F]; rfl
    · have hrpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
        by_contra hle; push Not at hle
        have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        exact hz (Prod.ext h1 h2)
      have hdet : (3 * z.1 ^ 2 + z.2 ^ 2) * (z.1 ^ 2 + 3 * z.2 ^ 2) -
          (2 * z.1 * z.2) * (2 * z.1 * z.2) ≠ 0 := by
        have hid : (3 * z.1 ^ 2 + z.2 ^ 2) * (z.1 ^ 2 + 3 * z.2 ^ 2) -
            (2 * z.1 * z.2) * (2 * z.1 * z.2) = 3 * (z.1 ^ 2 + z.2 ^ 2) ^ 2 := by ring
        rw [hid]; positivity
      let e := affine2x2Equiv hdet
      have he_eq : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ F z := (hfderiv z).symm
      have he_ann : e (annularField z) = annularField (F z) := by
        change affine2x2CLM _ _ _ _ (annularField z) = annularField (F z)
        rw [affine2x2CLM_apply]; ext <;> simp only [annularField_def, F] <;> ring
      rw [planarPullbackVF_apply, ← he_eq, ContinuousLinearMap.inverse_equiv, ← he_ann]
      exact e.symm_apply_apply (annularField z)
  have hJ0 : MvPolynomial.eval ![0, 0] (MvPolynomial.planarJacobian P Q) = 0 := by
    have hp0 : MvPolynomial.pderiv 0 P = 3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
      simp [P, Derivation.leibniz, MvPolynomial.pderiv_X]; ring
    have hp1 : MvPolynomial.pderiv 1 P = 2 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
      simp [P, Derivation.leibniz, MvPolynomial.pderiv_X]; ring
    have hq0 : MvPolynomial.pderiv 0 Q = 2 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
      simp [Q, Derivation.leibniz, MvPolynomial.pderiv_X]; ring
    have hq1 : MvPolynomial.pderiv 1 Q = MvPolynomial.X 0 ^ 2 + 3 * MvPolynomial.X 1 ^ 2 := by
      simp [Q, Derivation.leibniz, MvPolynomial.pderiv_X]; ring
    rw [MvPolynomial.eval_planarJacobian, hp0, hp1, hq0, hq1]
    simp
  have hAnn_c1 : ContDiff ℝ 1 (annularField : ℝ × ℝ → ℝ × ℝ) := by
    have h : (annularField : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (-p.2, p.1) := funext annularField_def
    rw [h]; exact contDiff_snd.neg.prodMk contDiff_fst
  refine ⟨hpoly, hAnn_c1, ⟨(annularField_eq_zero_iff 0).mpr rfl,
      isPlanarAnnularSurrounding_annularField⟩,
    hpull, by rw [hpull]; exact isPlanarTopologicallyEquivalent_refl annularField Set.univ,
    hJ0, fun hglob ↦ ?_⟩
  obtain ⟨e, he⟩ := hglob.2.1 (0, 0)
  rw [hfderiv0] at he
  have hinj : Function.Injective (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := he ▸ e.injective
  have hz := hinj (show (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (1, 0) =
    (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) by simp)
  exact one_ne_zero (congrArg Prod.fst hz)

end UnconditionalBaseCases

section BraunLlibreTheorem

/-- **Braun–Llibre Parallel Pullback Global Diffeomorphism Theorem**
(Braun & Llibre, *Pacific J. Math.* **333** (2024), 1–15, Theorem 5 and Remark 6):
if `F = (P, Q) : ℝ² → ℝ²` is a polynomial map with nowhere-vanishing Jacobian determinant, and
`X : ℝ² → ℝ²` is a `C¹` vector field that is annular surrounding a singular point, radial
surrounding a singular point, or strip on `ℝ²`, then topological equivalence of
`planarPullbackVF F X` and `X` on `ℝ²` implies that `F` is a global `C¹` diffeomorphism of
`ℝ²`. -/
theorem braun_llibre_parallel_pullback_global_diffeomorphism
    {P Q : MvPolynomial (Fin 2) ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hF : ∀ z, F z = (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q))
    (hJ : ∀ z : Fin 2 → ℝ, MvPolynomial.eval z (MvPolynomial.planarJacobian P Q) ≠ 0)
    {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ 1 X)
    (hpar : (∃ p, X p = 0 ∧ IsPlanarAnnularSurrounding X Set.univ p) ∨
            (∃ p, X p = 0 ∧ IsPlanarRadialSurrounding X Set.univ p) ∨
            IsPlanarStrip X Set.univ)
    (heq : IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ) :
    IsPlanarGlobalDiffeomorphism F := by
  have hF_c1 : ContDiff ℝ 1 F := contDiff_eval_planarPolyPair hF
  have hinv : ∀ z, (fderiv ℝ F z).IsInvertible := fun z ↦
    (isInvertible_fderiv_eval_iff_planarJacobian_ne_zero hF z).mpr (hJ ![z.1, z.2])
  have hinj : Function.Injective F :=
    PaperLib.Dynamics.injective_of_isPlanarTopologicallyEquivalent_planarPullbackVF_parallel
      hF_c1 hinv hX hpar heq
  have hFeq : F = fun z : ℝ × ℝ ↦
      (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q) := funext hF
  have hsurj : Function.Surjective F := by
    rw [hFeq] at hinj ⊢
    exact PaperLib.RealAlgebraic.surjective_of_injective_planarPolyMap_of_jacobian_ne_zero
      P Q (fun z ↦ hJ ![z.1, z.2]) hinj
  exact ⟨hF_c1, hinv, hinj, hsurj⟩

/-- **Full two-sided Sabatini–Gutiérrez / Braun–Llibre characterization** for polynomial local
diffeomorphisms and `C¹` parallel vector fields: `planarPullbackVF F X` and `X` are
topologically equivalent on `ℝ²` if and only if `F` is a global diffeomorphism of `ℝ²`. -/
theorem isPlanarTopologicallyEquivalent_planarPullbackVF_iff_isGlobalDiffeomorphism
    {P Q : MvPolynomial (Fin 2) ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    (hF : ∀ z, F z = (MvPolynomial.eval ![z.1, z.2] P, MvPolynomial.eval ![z.1, z.2] Q))
    (hJ : ∀ z : Fin 2 → ℝ, MvPolynomial.eval z (MvPolynomial.planarJacobian P Q) ≠ 0)
    {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ 1 X)
    (hpar : (∃ p, X p = 0 ∧ IsPlanarAnnularSurrounding X Set.univ p) ∨
            (∃ p, X p = 0 ∧ IsPlanarRadialSurrounding X Set.univ p) ∨
            IsPlanarStrip X Set.univ) :
    IsPlanarTopologicallyEquivalent (planarPullbackVF F X) Set.univ X Set.univ ↔
      IsPlanarGlobalDiffeomorphism F :=
  ⟨braun_llibre_parallel_pullback_global_diffeomorphism hF hJ hX hpar,
    fun hglob ↦ hglob.isPlanarTopologicallyEquivalent_planarPullbackVF X⟩

end BraunLlibreTheorem

end Dynamics
