/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.SCDMapping.SubspaceOperations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Graphically Lipschitzian Mappings and SC Derivative Transformation Laws

Graphically Lipschitzian set-valued mappings on real normed spaces and of dimension `d`,
dimension specialization, and exact primal and adjoint subspace-containing (SC) derivative
transformation laws:

1. **Definitions and dimension specialization**: `IsGraphicallyLipschitzianDimAt`,
   `IsGraphicallyLipschitzianAt` (on real normed spaces `E₁`, `E₂`), and the canonical
   equivalence `isGraphicallyLipschitzianAt_iff_isGraphicallyLipschitzianDimAt` (`d = n`).
2. **Diffeomorphism tangent-cone and graphical-smoothness invariance**:
   `c1OpenPartialHomeomorphDerivAt`, `posTangentConeAt_image_openPartialHomeomorph`,
   graphical smoothness equivalence, and `tangentSubspace` pushforward under local `C¹`
   diffeomorphisms.
3. **SCD property and exact SC derivative transformation formulas**:
   `primalSCDeriv_eq_of_isGraphicallyLipschitzianAt`,
   `adjointSCDeriv_eq_of_isGraphicallyLipschitzianAt`,
   `hasSCDPropertyAt_of_isGraphicallyLipschitzianAt`, and
   `hasSCDPropertyAround_of_isGraphicallyLipschitzianAt`.

## Main declarations
- `VariationalAnalysis.IsGraphicallyLipschitzianDimAt`,
  `VariationalAnalysis.IsGraphicallyLipschitzianAt`,
  `VariationalAnalysis.isGraphicallyLipschitzianAt_iff_isGraphicallyLipschitzianDimAt`.
- `VariationalAnalysis.c1OpenPartialHomeomorphDerivAt`,
  `VariationalAnalysis.posTangentConeAt_image_openPartialHomeomorph`.
- `VariationalAnalysis.primalSCDeriv_eq_of_isGraphicallyLipschitzianAt`,
  `VariationalAnalysis.adjointSCDeriv_eq_of_isGraphicallyLipschitzianAt`,
  `VariationalAnalysis.hasSCDPropertyAt_of_isGraphicallyLipschitzianAt`,
  `VariationalAnalysis.hasSCDPropertyAround_of_isGraphicallyLipschitzianAt`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace VariationalAnalysis

namespace VariationalAnalysis

noncomputable section

/-! ### 1. Graphically Lipschitzian Mappings and Dimension Specialization -/

section GraphicallyLipschitzianDefs

/-- `F` is graphically Lipschitzian of dimension `d` at `(xBar, yBar) ∈ graph F` if `d ≤ n + m`
and there exist a local `C¹` diffeomorphism `Φ` on an open neighborhood `Φ.source` of `(xBar, yBar)`
into `E d × E (n + m - d)`, an open set `U ⊆ E d`, and a Lipschitz map
`f : E d → E (n + m - d)` on `U` such that `Φ(graph F ∩ Φ.source) = graph f ∩ (U × univ)`. -/
def IsGraphicallyLipschitzianDimAt {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (d : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  d ≤ n + m ∧ (xBar, yBar) ∈ SetValuedMap.graph F ∧
    ∃ (Φ : OpenPartialHomeomorph
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n + m - d))))
      (U : Set (EuclideanSpace ℝ (Fin d))) (K : ℝ≥0)
      (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (n + m - d))),
      (xBar, yBar) ∈ Φ.source ∧
      ContDiffOn ℝ 1 Φ Φ.source ∧
      ContDiffOn ℝ 1 Φ.symm Φ.target ∧
      IsOpen U ∧
      LipschitzOnWith K f U ∧
      Φ '' (SetValuedMap.graph F ∩ Φ.source) =
        SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ)

/-- Definitional formula for `IsGraphicallyLipschitzianDimAt`. -/
theorem isGraphicallyLipschitzianDimAt_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (d : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsGraphicallyLipschitzianDimAt F d xBar yBar =
      (d ≤ n + m ∧ (xBar, yBar) ∈ SetValuedMap.graph F ∧
        ∃ (Φ : OpenPartialHomeomorph
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n + m - d))))
          (U : Set (EuclideanSpace ℝ (Fin d))) (K : ℝ≥0)
          (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (n + m - d))),
          (xBar, yBar) ∈ Φ.source ∧
          ContDiffOn ℝ 1 Φ Φ.source ∧
          ContDiffOn ℝ 1 Φ.symm Φ.target ∧
          IsOpen U ∧
          LipschitzOnWith K f U ∧
          Φ '' (SetValuedMap.graph F ∩ Φ.source) =
            SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ)) := rfl

@[simp, grind =]
theorem isGraphicallyLipschitzianDimAt_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (d : ℕ) (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsGraphicallyLipschitzianDimAt F d xBar yBar ↔
      d ≤ n + m ∧ (xBar, yBar) ∈ SetValuedMap.graph F ∧
        ∃ (Φ : OpenPartialHomeomorph
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n + m - d))))
          (U : Set (EuclideanSpace ℝ (Fin d))) (K : ℝ≥0)
          (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (n + m - d))),
          (xBar, yBar) ∈ Φ.source ∧
          ContDiffOn ℝ 1 Φ Φ.source ∧
          ContDiffOn ℝ 1 Φ.symm Φ.target ∧
          IsOpen U ∧
          LipschitzOnWith K f U ∧
          Φ '' (SetValuedMap.graph F ∩ Φ.source) =
            SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) := Iff.rfl

/-- `F` is graphically Lipschitzian at `(xBar, yBar) ∈ graph F` if there exist a local `C¹`
diffeomorphism `Φ` on an open neighborhood `Φ.source` of `(xBar, yBar)` in `E₁ × E₂`, an open set
`U ⊆ E₁`, and a Lipschitz map `f : E₁ → E₂` on `U` such that
`Φ(graph F ∩ Φ.source) = graph f ∩ (U × univ)`. -/
def IsGraphicallyLipschitzianAt {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (F : E₁ → Set E₂) (xBar : E₁) (yBar : E₂) : Prop :=
  (xBar, yBar) ∈ SetValuedMap.graph F ∧
    ∃ (Φ : OpenPartialHomeomorph (E₁ × E₂) (E₁ × E₂))
      (U : Set E₁) (K : ℝ≥0) (f : E₁ → E₂),
      (xBar, yBar) ∈ Φ.source ∧
      ContDiffOn ℝ 1 Φ Φ.source ∧
      ContDiffOn ℝ 1 Φ.symm Φ.target ∧
      IsOpen U ∧
      LipschitzOnWith K f U ∧
      Φ '' (SetValuedMap.graph F ∩ Φ.source) =
        SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ)

/-- Definitional formula for `IsGraphicallyLipschitzianAt`. -/
theorem isGraphicallyLipschitzianAt_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (F : E₁ → Set E₂) (xBar : E₁) (yBar : E₂) :
    IsGraphicallyLipschitzianAt F xBar yBar =
      ((xBar, yBar) ∈ SetValuedMap.graph F ∧
        ∃ (Φ : OpenPartialHomeomorph (E₁ × E₂) (E₁ × E₂))
          (U : Set E₁) (K : ℝ≥0) (f : E₁ → E₂),
          (xBar, yBar) ∈ Φ.source ∧
          ContDiffOn ℝ 1 Φ Φ.source ∧
          ContDiffOn ℝ 1 Φ.symm Φ.target ∧
          IsOpen U ∧
          LipschitzOnWith K f U ∧
          Φ '' (SetValuedMap.graph F ∩ Φ.source) =
            SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ)) := rfl

@[simp, grind =]
theorem isGraphicallyLipschitzianAt_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (F : E₁ → Set E₂) (xBar : E₁) (yBar : E₂) :
    IsGraphicallyLipschitzianAt F xBar yBar ↔
      (xBar, yBar) ∈ SetValuedMap.graph F ∧
        ∃ (Φ : OpenPartialHomeomorph (E₁ × E₂) (E₁ × E₂))
          (U : Set E₁) (K : ℝ≥0) (f : E₁ → E₂),
          (xBar, yBar) ∈ Φ.source ∧
          ContDiffOn ℝ 1 Φ Φ.source ∧
          ContDiffOn ℝ 1 Φ.symm Φ.target ∧
          IsOpen U ∧
          LipschitzOnWith K f U ∧
          Φ '' (SetValuedMap.graph F ∩ Φ.source) =
            SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) := Iff.rfl

/-- Dimension-specialization equivalence: `IsGraphicallyLipschitzianAt F xBar yBar` holds iff
`IsGraphicallyLipschitzianDimAt F n xBar yBar` holds. -/
theorem isGraphicallyLipschitzianAt_iff_isGraphicallyLipschitzianDimAt {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    IsGraphicallyLipschitzianAt F xBar yBar ↔
      IsGraphicallyLipschitzianDimAt F n xBar yBar := by
  let e : EuclideanSpace ℝ (Fin (n + m - n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.add_sub_cancel_left n m))
  let E : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + m - n))) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).prodCongr e.toContinuousLinearEquiv
  rw [isGraphicallyLipschitzianAt_iff, isGraphicallyLipschitzianDimAt_iff]
  constructor
  · rintro ⟨hxy, Φ, U, K, f, hp, hΦ, hΦinv, hU, hLip, himg⟩
    refine ⟨Nat.le_add_right n m, hxy, Φ.trans E.symm.toHomeomorph.toOpenPartialHomeomorph, U, K,
      e.symm ∘ f, ?_, ?_, ?_, hU,
      by simpa using e.symm.isometry.lipschitzWith.comp_lipschitzOnWith hLip, ?_⟩
    · simpa [OpenPartialHomeomorph.trans_source] using hp
    · have hsub : (Φ.trans E.symm.toHomeomorph.toOpenPartialHomeomorph).source ⊆ Φ.source := by
        rw [OpenPartialHomeomorph.trans_source]
        exact inter_subset_left
      exact (E.symm.contDiff.comp_contDiffOn hΦ).mono hsub
    · intro q hq
      have hq' : E q ∈ Φ.target := by simpa [OpenPartialHomeomorph.trans_target] using hq
      have h1 : ContDiffWithinAt ℝ 1 (Φ.symm ∘ E) (E ⁻¹' Φ.target) q :=
        (hΦinv (E q) hq').comp q (E.contDiff.contDiffWithinAt) (mapsTo_preimage _ _)
      exact h1.mono (by simp)
    · ext ⟨u, v⟩
      rw [mem_image]
      constructor
      · rintro ⟨p, ⟨hpF, hpS⟩, hEq⟩
        change E.symm (Φ p) = (u, v) at hEq
        have hpS' : p ∈ Φ.source := by
          rw [OpenPartialHomeomorph.trans_source] at hpS
          exact hpS.1
        have hmem : Φ p ∈ Φ '' (SetValuedMap.graph F ∩ Φ.source) := ⟨p, ⟨hpF, hpS'⟩, rfl⟩
        rw [himg] at hmem
        rcases hmem with ⟨hfp, huU, _⟩
        change (Φ p).2 = f (Φ p).1 at hfp
        have hpEq' : Φ p = E (u, v) := by
          rw [← hEq, E.apply_symm_apply]
        have hu_eq : (Φ p).1 = u := by simp [hpEq', E]
        have hv_eq : (Φ p).2 = e v := by simp [hpEq', E]
        refine ⟨?_, ?_, trivial⟩
        · change v = e.symm (f u)
          rw [← hu_eq, ← hfp, hv_eq, e.symm_apply_apply]
        · exact hu_eq ▸ huU
      · rintro ⟨huv, huU, _⟩
        change v = e.symm (f u) at huv
        have hmem : (u, e v) ∈ SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) := by
          refine ⟨?_, huU, trivial⟩
          change e v = f u
          rw [huv, e.apply_symm_apply]
        rw [← himg] at hmem
        rcases hmem with ⟨p, ⟨hpF, hpS⟩, hpEq⟩
        refine ⟨p, ⟨hpF, ?_⟩, ?_⟩
        · rw [OpenPartialHomeomorph.trans_source]
          exact ⟨hpS, mem_univ _⟩
        · have hpEq' : Φ p = (u, e v) := hpEq
          change E.symm (Φ p) = (u, v)
          rw [hpEq']
          ext <;> simp [E]
  · rintro ⟨_, hxy, Φ, U, K, f, hp, hΦ, hΦinv, hU, hLip, himg⟩
    refine ⟨hxy, Φ.trans E.toHomeomorph.toOpenPartialHomeomorph, U, K, e ∘ f, ?_, ?_, ?_, hU,
      by simpa using e.isometry.lipschitzWith.comp_lipschitzOnWith hLip, ?_⟩
    · simpa [OpenPartialHomeomorph.trans_source] using hp
    · have hsub : (Φ.trans E.toHomeomorph.toOpenPartialHomeomorph).source ⊆ Φ.source := by
        rw [OpenPartialHomeomorph.trans_source]
        exact inter_subset_left
      exact (E.contDiff.comp_contDiffOn hΦ).mono hsub
    · intro q hq
      have hq' : E.symm q ∈ Φ.target := by simpa [OpenPartialHomeomorph.trans_target] using hq
      have h1 : ContDiffWithinAt ℝ 1 (Φ.symm ∘ E.symm) (E.symm ⁻¹' Φ.target) q :=
        (hΦinv (E.symm q) hq').comp q (E.symm.contDiff.contDiffWithinAt) (mapsTo_preimage _ _)
      exact h1.mono (by simp)
    · ext ⟨u, v⟩
      rw [mem_image]
      constructor
      · rintro ⟨p, ⟨hpF, hpS⟩, hEq⟩
        change E (Φ p) = (u, v) at hEq
        have hpS' : p ∈ Φ.source := by
          rw [OpenPartialHomeomorph.trans_source] at hpS
          exact hpS.1
        have hmem : Φ p ∈ Φ '' (SetValuedMap.graph F ∩ Φ.source) := ⟨p, ⟨hpF, hpS'⟩, rfl⟩
        rw [himg] at hmem
        rcases hmem with ⟨hfp, huU, _⟩
        change (Φ p).2 = f (Φ p).1 at hfp
        have hpEq' : Φ p = E.symm (u, v) := by
          rw [← hEq, E.symm_apply_apply]
        have hu_eq : (Φ p).1 = u := by simp [hpEq', E]
        have hv_eq : (Φ p).2 = e.symm v := by simp [hpEq', E]
        refine ⟨?_, ?_, trivial⟩
        · change v = e (f u)
          rw [← hu_eq, ← hfp, hv_eq, e.apply_symm_apply]
        · exact hu_eq ▸ huU
      · rintro ⟨huv, huU, _⟩
        change v = e (f u) at huv
        have hmem : (u, e.symm v) ∈ SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) := by
          refine ⟨?_, huU, trivial⟩
          change e.symm v = f u
          rw [huv, e.symm_apply_apply]
        rw [← himg] at hmem
        rcases hmem with ⟨p, ⟨hpF, hpS⟩, hpEq⟩
        refine ⟨p, ⟨hpF, ?_⟩, ?_⟩
        · rw [OpenPartialHomeomorph.trans_source]
          exact ⟨hpS, mem_univ _⟩
        · have hpEq' : Φ p = (u, e.symm v) := hpEq
          change E (Φ p) = (u, v)
          rw [hpEq']
          ext <;> simp [E]

end GraphicallyLipschitzianDefs

/-! ### 2. Local C¹ Diffeomorphism Derivatives and Tangent Cone Invariance -/

section DiffeomorphismTangentCones

private lemma posTangentConeAt_inter_nhds' {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) {U : Set E} {p : E} (hU : U ∈ 𝓝 p) :
    posTangentConeAt (S ∩ U) p = posTangentConeAt S p := by
  refine Subset.antisymm ((posTangentConeAt_inter_subset S U p).trans inter_subset_left) ?_
  intro v hv
  rw [mem_posTangentConeAt_iff_exists_seq_pos] at hv ⊢
  rcases hv with ⟨t, d, ht_pos, ht_lim, hd_lim, hmem⟩
  have hpt_lim : Tendsto (fun k ↦ p + t k • d k) atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.add (ht_lim.smul hd_lim)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpt_lim.eventually hU)
  exact ⟨fun k ↦ t (k + N), fun k ↦ d (k + N), fun k ↦ ht_pos (k + N),
    ht_lim.comp (tendsto_add_atTop_nat N), hd_lim.comp (tendsto_add_atTop_nat N),
    fun k ↦ ⟨hmem (k + N), hN (k + N) (Nat.le_add_left N k)⟩⟩

private lemma hasFDerivAt_image_posTangentConeAt_subset {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Φ : E₁ → E₂} {D : E₁ →L[ℝ] E₂} {p : E₁} (hΦ : HasFDerivAt Φ D p) (S : Set E₁) :
    D '' posTangentConeAt S p ⊆ posTangentConeAt (Φ '' S) (Φ p) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_posTangentConeAt_iff_exists_seq_pos] at hv ⊢
  rcases hv with ⟨t, d, ht_pos, ht_lim, hd_lim, hmem⟩
  refine ⟨t, fun k ↦ (t k)⁻¹ • (Φ (p + t k • d k) - Φ p), ht_pos, ht_lim,
    tendsto_slope_of_hasFDerivAt hΦ ht_pos ht_lim hd_lim, fun k ↦ ?_⟩
  rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, add_sub_cancel]
  exact mem_image_of_mem Φ (hmem k)

/-- Continuous linear equivalence induced by the Fréchet derivative of a local `C¹`
diffeomorphism `Φ : OpenPartialHomeomorph E₁ E₂` at `p ∈ Φ.source`. -/
def c1OpenPartialHomeomorphDerivAt {𝕜 : Type*} {E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (Φ : OpenPartialHomeomorph E₁ E₂)
    (hΦ : ContDiffOn 𝕜 1 Φ Φ.source) (hΦinv : ContDiffOn 𝕜 1 Φ.symm Φ.target)
    (p : E₁) (hp : p ∈ Φ.source) : E₁ ≃L[𝕜] E₂ :=
  let D : E₁ →L[𝕜] E₂ := fderiv 𝕜 Φ p
  let Dinv : E₂ →L[𝕜] E₁ := fderiv 𝕜 Φ.symm (Φ p)
  have hΦ_has : HasFDerivAt Φ D p :=
    ((hΦ.contDiffAt (Φ.open_source.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hΦinv_has : HasFDerivAt Φ.symm Dinv (Φ p) :=
    ((hΦinv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hp))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hcomp1 : Dinv.comp D = ContinuousLinearMap.id 𝕜 E₁ := by
    have hid : HasFDerivAt (Φ.symm ∘ Φ) (Dinv.comp D) p := hΦinv_has.comp p hΦ_has
    have heq : id =ᶠ[𝓝 p] Φ.symm ∘ Φ :=
      eventuallyEq_of_mem (Φ.open_source.mem_nhds hp) fun x hx ↦ (Φ.left_inv hx).symm
    exact (hid.congr_of_eventuallyEq heq).unique (hasFDerivAt_id p)
  have hcomp2 : D.comp Dinv = ContinuousLinearMap.id 𝕜 E₂ := by
    have hΦ_has' : HasFDerivAt Φ D (Φ.symm (Φ p)) := by rwa [Φ.left_inv hp]
    have hid : HasFDerivAt (Φ ∘ Φ.symm) (D.comp Dinv) (Φ p) := hΦ_has'.comp (Φ p) hΦinv_has
    have heq : id =ᶠ[𝓝 (Φ p)] Φ ∘ Φ.symm :=
      eventuallyEq_of_mem (Φ.open_target.mem_nhds (Φ.map_source hp)) fun y hy ↦
        (Φ.right_inv hy).symm
    exact (hid.congr_of_eventuallyEq heq).unique (hasFDerivAt_id (Φ p))
  { toFun := D
    invFun := Dinv
    map_add' := D.map_add
    map_smul' := D.map_smul
    left_inv := DFunLike.congr_fun hcomp1
    right_inv := DFunLike.congr_fun hcomp2
    continuous_toFun := D.continuous
    continuous_invFun := Dinv.continuous }

@[simp]
theorem c1OpenPartialHomeomorphDerivAt_toCLM {𝕜 : Type*} {E₁ E₂ : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (Φ : OpenPartialHomeomorph E₁ E₂)
    (hΦ : ContDiffOn 𝕜 1 Φ Φ.source) (hΦinv : ContDiffOn 𝕜 1 Φ.symm Φ.target)
    (p : E₁) (hp : p ∈ Φ.source) :
    (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv p hp).toContinuousLinearMap = fderiv 𝕜 Φ p := rfl

@[simp]
theorem c1OpenPartialHomeomorphDerivAt_symm_toCLM {𝕜 : Type*} {E₁ E₂ : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (Φ : OpenPartialHomeomorph E₁ E₂)
    (hΦ : ContDiffOn 𝕜 1 Φ Φ.source) (hΦinv : ContDiffOn 𝕜 1 Φ.symm Φ.target)
    (p : E₁) (hp : p ∈ Φ.source) :
    (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv p hp).symm.toContinuousLinearMap =
      fderiv 𝕜 Φ.symm (Φ p) := rfl

/-- Invariance of the contingent cone `posTangentConeAt` under a local `C¹` diffeomorphism `Φ`.
-/
theorem posTangentConeAt_image_openPartialHomeomorph {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (Φ : OpenPartialHomeomorph E₁ E₂)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦinv : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (S : Set E₁) {p : E₁} (hp : p ∈ Φ.source) :
    posTangentConeAt (Φ '' (S ∩ Φ.source)) (Φ p) =
      (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv p hp) '' posTangentConeAt S p := by
  let D := c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv p hp
  have hΦ_has : HasFDerivAt Φ D.toContinuousLinearMap p :=
    ((hΦ.contDiffAt (Φ.open_source.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hΦinv_has : HasFDerivAt Φ.symm D.symm.toContinuousLinearMap (Φ p) :=
    ((hΦinv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hp))).differentiableAt
      one_ne_zero).hasFDerivAt
  have htanS : posTangentConeAt (S ∩ Φ.source) p = posTangentConeAt S p :=
    posTangentConeAt_inter_nhds' S (Φ.open_source.mem_nhds hp)
  refine Subset.antisymm ?_ ?_
  · intro w hw
    refine ⟨D.symm w, ?_, D.apply_symm_apply w⟩
    have hpre := hasFDerivAt_image_posTangentConeAt_subset hΦinv_has (Φ '' (S ∩ Φ.source))
    have hmem : D.symm w ∈ posTangentConeAt (Φ.symm '' (Φ '' (S ∩ Φ.source))) (Φ.symm (Φ p)) :=
      hpre (mem_image_of_mem (D.symm : E₂ → E₁) hw)
    have himg_eq : Φ.symm '' (Φ '' (S ∩ Φ.source)) = S ∩ Φ.source := by
      ext x
      rw [mem_image]
      constructor
      · rintro ⟨q, ⟨y, ⟨hyS, hySrc⟩, rfl⟩, rfl⟩
        rw [Φ.left_inv hySrc]
        exact ⟨hyS, hySrc⟩
      · intro ⟨hxS, hxSrc⟩
        exact ⟨Φ x, ⟨x, ⟨hxS, hxSrc⟩, rfl⟩, Φ.left_inv hxSrc⟩
    rw [himg_eq, Φ.left_inv hp, htanS] at hmem
    exact hmem
  · rintro w ⟨v, hv, rfl⟩
    rw [← htanS] at hv
    exact hasFDerivAt_image_posTangentConeAt_subset hΦ_has (S ∩ Φ.source)
      (mem_image_of_mem (D : E₁ → E₂) hv)

end DiffeomorphismTangentCones

/-! ### 3. SCD Property and Exact SC Derivative Transformation Laws -/

section GraphicallyLipschitzianSCD

private lemma graphicallySmoothLocus_iff_of_openPartialHomeomorph {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    (Φ : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦinv : ContDiffOn ℝ 1 Φ.symm Φ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (himg : Φ '' (SetValuedMap.graph F ∩ Φ.source) =
      SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ))
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ Φ.source) (hmemF : p ∈ SetValuedMap.graph F) :
    (p ∈ graphicallySmoothLocus F ↔
      Φ p ∈ graphicallySmoothLocus (fun u ↦ {f u})) ∧
      (p ∈ graphicallySmoothLocus F →
        Φ p ∈ graphicallySmoothLocus (fun u ↦ {f u}) →
        tangentSubspace (fun u ↦ {f u}) (Φ p).1 (Φ p).2 =
          mapProdLinearEquiv (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv p hp)
            (tangentSubspace F p.1 p.2)) := by
  let D := c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv p hp
  have hq_mem : Φ p ∈ SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) := by
    rw [← himg]
    exact ⟨p, ⟨hmemF, hp⟩, rfl⟩
  rcases hq_mem with ⟨hq_graph, hqU, _⟩
  have htan_eq : posTangentConeAt (SetValuedMap.graph (fun u ↦ {f u})) (Φ p) =
      D '' posTangentConeAt (SetValuedMap.graph F) p := by
    have hU_nhds : (U ×ˢ univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) ∈
        𝓝 (Φ p) :=
      (hU.prod isOpen_univ).mem_nhds ⟨hqU, mem_univ _⟩
    rw [← posTangentConeAt_inter_nhds' _ hU_nhds, ← himg]
    exact posTangentConeAt_image_openPartialHomeomorph Φ hΦ hΦinv (SetValuedMap.graph F) hp
  have hiff : p ∈ graphicallySmoothLocus F ↔
      Φ p ∈ graphicallySmoothLocus (fun u ↦ {f u}) := by
    rw [mem_graphicallySmoothLocus_iff, mem_graphicallySmoothLocus_iff]
    refine and_congr (iff_of_true hmemF hq_graph) ?_
    constructor
    · rintro ⟨W, hW_eq, hW_dim⟩
      refine ⟨W.map D.toLinearMap, ?_, (D.toLinearEquiv.finrank_map_eq W).trans hW_dim⟩
      ext w
      rw [SetLike.mem_coe, Submodule.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv' : v ∈ posTangentConeAt (SetValuedMap.graph F) p := by
          rw [← hW_eq]; exact hv
        rw [htan_eq]
        exact mem_image_of_mem (D : _ → _) hv'
      · intro hw
        rw [htan_eq] at hw
        rcases hw with ⟨v, hv, rfl⟩
        refine ⟨v, ?_, rfl⟩
        rw [← SetLike.mem_coe, hW_eq]
        exact hv
    · rintro ⟨W', hW'_eq, hW'_dim⟩
      refine ⟨W'.map D.symm.toLinearMap, ?_,
        (D.symm.toLinearEquiv.finrank_map_eq W').trans hW'_dim⟩
      ext v
      rw [SetLike.mem_coe, Submodule.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ∈ posTangentConeAt (SetValuedMap.graph (fun u ↦ {f u})) (Φ p) := by
          rw [← hW'_eq]; exact hw
        rw [htan_eq] at hw'
        rcases hw' with ⟨u, hu, rfl⟩
        simpa using hu
      · intro hv
        have hDv : D v ∈ (W' : Set _) := by
          rw [hW'_eq, htan_eq]
          exact mem_image_of_mem (D : _ → _) hv
        exact ⟨D v, hDv, D.symm_apply_apply v⟩
  refine ⟨hiff, fun hsF hsf ↦ ?_⟩
  have hsf' : ((Φ p).1, (Φ p).2) ∈ graphicallySmoothLocus (fun u ↦ {f u}) := hsf
  have hsF' : (p.1, p.2) ∈ graphicallySmoothLocus F := hsF
  rw [SetLike.ext_iff]
  intro w
  rw [mem_tangentSubspace_iff hsf', mem_mapProdLinearEquiv_iff, mem_tangentSubspace_iff hsF',
    htan_eq, mem_image]
  constructor
  · rintro ⟨v, hv, hvw⟩
    subst hvw
    have hv' : (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv p hp).symm (D v) ∈
        posTangentConeAt (SetValuedMap.graph F) p := by
      have heq : (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv p hp).symm (D v) = v :=
        D.symm_apply_apply v
      rwa [heq]
    exact hv'
  · intro hw
    exact ⟨D.symm w, hw, D.apply_symm_apply w⟩

/-- Exact primal SC derivative transformation formula for graphically Lipschitzian mappings:
if `Φ` and `f` witness `IsGraphicallyLipschitzianAt F xBar yBar` with `(uBar, f uBar) = Φ (xBar,
yBar)` and `DΦ = c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (xBar, yBar) hp`, then
`primalSCDeriv F xBar yBar = (fun A ↦ mapProdLinearEquiv DΦ.symm (rangeGraphSubspace A)) ''
bouligandJacobian f uBar`. -/
theorem primalSCDeriv_eq_of_isGraphicallyLipschitzianAt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin m)}
    (Φ : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hp : (xBar, yBar) ∈ Φ.source)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦinv : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hLip : LipschitzOnWith K f U)
    (hxy : (xBar, yBar) ∈ SetValuedMap.graph F)
    (himg : Φ '' (SetValuedMap.graph F ∩ Φ.source) =
      SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ)) :
    primalSCDeriv F xBar yBar =
      (fun A ↦ mapProdLinearEquiv
        (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (xBar, yBar) hp).symm
        (rangeGraphSubspace A)) '' bouligandJacobian f (Φ (xBar, yBar)).1 := by
  let DΦ := c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (xBar, yBar) hp
  let uBar := (Φ (xBar, yBar)).1
  have hqBar_mem : Φ (xBar, yBar) ∈ SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) := by
    rw [← himg]
    exact ⟨(xBar, yBar), ⟨hxy, hp⟩, rfl⟩
  rcases hqBar_mem with ⟨hqBar_graph, huBarU, _⟩
  have hqBar_eq : Φ (xBar, yBar) = (uBar, f uBar) :=
    Prod.ext rfl hqBar_graph
  have hLip_uBar : LocallyLipschitzAt f uBar := hLip.locallyLipschitzAt (hU.mem_nhds huBarU)
  have hsingle : primalSCDeriv (fun u ↦ {f u}) uBar (f uBar) =
      rangeGraphSubspace '' bouligandJacobian f uBar :=
    primalSCDeriv_singleton_eq_of_locallyLipschitzAt hLip_uBar
  have himg_single : (fun A ↦ mapProdLinearEquiv DΦ.symm (rangeGraphSubspace A)) ''
      bouligandJacobian f uBar =
      mapProdLinearEquiv DΦ.symm '' primalSCDeriv (fun u ↦ {f u}) uBar (f uBar) := by
    rw [hsingle, Set.image_image]
  rw [himg_single]
  refine Subset.antisymm ?_ ?_
  · rintro L ⟨p, hp_smooth, hp_lim, hL_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hp_lim.eventually (Φ.open_source.mem_nhds hp))
    let pN : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := fun k ↦ p (k + N)
    have hpN_src : ∀ k, pN k ∈ Φ.source := fun k ↦ hN (k + N) (Nat.le_add_left N k)
    have hpN_smooth : ∀ k, pN k ∈ graphicallySmoothLocus F := fun k ↦ hp_smooth (k + N)
    have hpN_graph : ∀ k, pN k ∈ SetValuedMap.graph F :=
      fun k ↦ graphicallySmoothLocus_subset_graph F (hpN_smooth k)
    have hpN_lim : Tendsto pN atTop (𝓝 (xBar, yBar)) :=
      hp_lim.comp (tendsto_add_atTop_nat N)
    let qN : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := fun k ↦ Φ (pN k)
    have hqN_smooth : ∀ k, qN k ∈ graphicallySmoothLocus (fun u ↦ {f u}) := fun k ↦
      (graphicallySmoothLocus_iff_of_openPartialHomeomorph Φ hΦ hΦinv hU himg
        (hpN_src k) (hpN_graph k)).1.1 (hpN_smooth k)
    have hqN_lim : Tendsto qN atTop (𝓝 (uBar, f uBar)) := by
      rw [← hqBar_eq]
      exact (Φ.continuousOn.continuousAt (Φ.open_source.mem_nhds hp)).tendsto.comp hpN_lim
    have hDk_lim : Tendsto
        (fun k ↦
          (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (pN k) (hpN_src k)).toContinuousLinearMap)
        atTop (𝓝 DΦ.toContinuousLinearMap) := by
      have hfderiv_cont : ContinuousAt (fderiv ℝ Φ) (xBar, yBar) :=
        (hΦ.continuousOn_fderiv_of_isOpen Φ.open_source le_rfl).continuousAt
          (Φ.open_source.mem_nhds hp)
      exact hfderiv_cont.tendsto.comp hpN_lim
    have htan_eq : (fun k ↦ tangentSubspace (fun u ↦ {f u}) (qN k).1 (qN k).2) =
        fun k ↦ mapProdLinearEquiv
          (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (pN k) (hpN_src k))
          (tangentSubspace F (pN k).1 (pN k).2) := by
      funext k
      exact (graphicallySmoothLocus_iff_of_openPartialHomeomorph Φ hΦ hΦinv hU himg
        (hpN_src k) (hpN_graph k)).2 (hpN_smooth k) (hqN_smooth k)
    have hM_lim : Tendsto (fun k ↦ tangentSubspace (fun u ↦ {f u}) (qN k).1 (qN k).2)
        atTop (𝓝 (mapProdLinearEquiv DΦ L)) := by
      rw [htan_eq]
      exact tendsto_mapProdLinearEquiv hDk_lim (hL_lim.comp (tendsto_add_atTop_nat N))
    exact ⟨mapProdLinearEquiv DΦ L, ⟨qN, hqN_smooth, hqN_lim, hM_lim⟩,
      mapProdLinearEquiv_symm_apply DΦ L⟩
  · rintro _ ⟨M, ⟨q, hq_smooth, hq_lim, hM_lim⟩, rfl⟩
    rw [← hqBar_eq] at hq_lim
    have hq_tgt : ∀ᶠ k in atTop, q k ∈ Φ.target :=
      hq_lim.eventually (Φ.open_target.mem_nhds (Φ.map_source hp))
    have hq_U : ∀ᶠ k in atTop, q k ∈ (U ×ˢ univ :
        Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
      hq_lim.eventually ((hU.prod isOpen_univ).mem_nhds ⟨huBarU, mem_univ _⟩)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hq_tgt.and hq_U)
    let qN : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := fun k ↦ q (k + N)
    have hqN_tgt : ∀ k, qN k ∈ Φ.target := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1
    have hqN_U : ∀ k, qN k ∈ (U ×ˢ univ :
        Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
      fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
    have hqN_smooth : ∀ k, qN k ∈ graphicallySmoothLocus (fun u ↦ {f u}) :=
      fun k ↦ hq_smooth (k + N)
    have hpN_in : ∀ k, ∃ p ∈ SetValuedMap.graph F ∩ Φ.source, Φ p = qN k := by
      intro k
      have hq_mem : qN k ∈ SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) :=
        ⟨graphicallySmoothLocus_subset_graph _ (hqN_smooth k), hqN_U k⟩
      rwa [← himg] at hq_mem
    let pN : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) := fun k ↦ Φ.symm (qN k)
    have hpN_graph : ∀ k, pN k ∈ SetValuedMap.graph F := by
      intro k
      obtain ⟨p₀, ⟨hp₀F, hp₀S⟩, hp₀Eq⟩ := hpN_in k
      dsimp only [pN]
      rw [← hp₀Eq, Φ.left_inv hp₀S]
      exact hp₀F
    have hpN_src : ∀ k, pN k ∈ Φ.source := fun k ↦ Φ.map_target (hqN_tgt k)
    have hΦpN : ∀ k, Φ (pN k) = qN k := fun k ↦ Φ.right_inv (hqN_tgt k)
    have hpN_smooth : ∀ k, pN k ∈ graphicallySmoothLocus F := by
      intro k
      have h1 := (graphicallySmoothLocus_iff_of_openPartialHomeomorph Φ hΦ hΦinv hU himg
        (hpN_src k) (hpN_graph k)).1
      rw [hΦpN k] at h1
      exact h1.2 (hqN_smooth k)
    have hpN_lim : Tendsto pN atTop (𝓝 (xBar, yBar)) := by
      have h1 : Tendsto pN atTop (𝓝 (Φ.symm (Φ (xBar, yBar)))) :=
        (Φ.symm.continuousOn.continuousAt
          (Φ.open_target.mem_nhds (Φ.map_source hp))).tendsto.comp
          (hq_lim.comp (tendsto_add_atTop_nat N))
      rwa [Φ.left_inv hp] at h1
    have hDkInv_lim : Tendsto
        (fun k ↦ (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (pN k)
          (hpN_src k)).symm.toContinuousLinearMap)
        atTop (𝓝 DΦ.symm.toContinuousLinearMap) := by
      have hfderiv_cont : ContinuousAt (fderiv ℝ Φ.symm) (Φ (xBar, yBar)) :=
        (hΦinv.continuousOn_fderiv_of_isOpen Φ.open_target le_rfl).continuousAt
          (Φ.open_target.mem_nhds (Φ.map_source hp))
      have hlim := hfderiv_cont.tendsto.comp (hq_lim.comp (tendsto_add_atTop_nat N))
      refine hlim.congr fun k ↦ ?_
      change fderiv ℝ Φ.symm (qN k) = fderiv ℝ Φ.symm (Φ (pN k))
      rw [hΦpN k]
    have htan_eq : (fun k ↦ tangentSubspace F (pN k).1 (pN k).2) =
        fun k ↦ mapProdLinearEquiv
          (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (pN k) (hpN_src k)).symm
          (tangentSubspace (fun u ↦ {f u}) (qN k).1 (qN k).2) := by
      funext k
      have h1 := (graphicallySmoothLocus_iff_of_openPartialHomeomorph Φ hΦ hΦinv hU himg
        (hpN_src k) (hpN_graph k)).2 (hpN_smooth k) (by rw [hΦpN k]; exact hqN_smooth k)
      rw [hΦpN k] at h1
      rw [h1]
      exact (mapProdLinearEquiv_symm_apply _ _).symm
    refine ⟨pN, hpN_smooth, hpN_lim, ?_⟩
    rw [htan_eq]
    exact tendsto_mapProdLinearEquiv hDkInv_lim (hM_lim.comp (tendsto_add_atTop_nat N))

/-- Exact adjoint SC derivative transformation formula for graphically Lipschitzian mappings:
`adjointSCDeriv F xBar yBar =
  (fun A ↦ mapProdLinearEquiv (symplecticTransposeEquiv DΦ.symm)
    (rangeGraphSubspace (ContinuousLinearMap.adjoint A))) '' bouligandJacobian f uBar`. -/
theorem adjointSCDeriv_eq_of_isGraphicallyLipschitzianAt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin m)}
    (Φ : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (hp : (xBar, yBar) ∈ Φ.source)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦinv : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hLip : LipschitzOnWith K f U)
    (hxy : (xBar, yBar) ∈ SetValuedMap.graph F)
    (himg : Φ '' (SetValuedMap.graph F ∩ Φ.source) =
      SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ)) :
    adjointSCDeriv F xBar yBar =
      (fun A ↦ mapProdLinearEquiv
        (symplecticTransposeEquiv
          (c1OpenPartialHomeomorphDerivAt Φ hΦ hΦinv (xBar, yBar) hp).symm)
        (rangeGraphSubspace (ContinuousLinearMap.adjoint A))) ''
          bouligandJacobian f (Φ (xBar, yBar)).1 := by
  rw [adjointSCDeriv_def,
    primalSCDeriv_eq_of_isGraphicallyLipschitzianAt Φ hp hΦ hΦinv U hU K f hLip hxy himg,
    Set.image_image]
  simp only [adjointSubspace_mapProdLinearEquiv, adjointSubspace_rangeGraphSubspace]

/-- Every mapping `F` that is graphically Lipschitzian at `(xBar, yBar)` has the SCD property at
`(xBar, yBar)`. -/
theorem hasSCDPropertyAt_of_isGraphicallyLipschitzianAt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin m)}
    (hGL : IsGraphicallyLipschitzianAt F xBar yBar) :
    HasSCDPropertyAt F xBar yBar := by
  rcases hGL with ⟨hxy, Φ, U, K, f, hp, hΦ, hΦinv, hU, hLip, himg⟩
  have hqBar_mem : Φ (xBar, yBar) ∈ SetValuedMap.graph (fun u ↦ {f u}) ∩ (U ×ˢ univ) := by
    rw [← himg]
    exact ⟨(xBar, yBar), ⟨hxy, hp⟩, rfl⟩
  have hne : (bouligandJacobian f (Φ (xBar, yBar)).1).Nonempty :=
    nonempty_bouligandJacobian (hU.mem_nhds hqBar_mem.2.1) hLip
  rw [hasSCDPropertyAt_iff,
    adjointSCDeriv_eq_of_isGraphicallyLipschitzianAt Φ hp hΦ hΦinv U hU K f hLip hxy himg]
  exact ⟨hxy, hne.image _⟩

/-- Every mapping `F` that is graphically Lipschitzian at `(xBar, yBar)` has the SCD property
around `(xBar, yBar)`. -/
theorem hasSCDPropertyAround_of_isGraphicallyLipschitzianAt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin m)}
    (hGL : IsGraphicallyLipschitzianAt F xBar yBar) :
    HasSCDPropertyAround F xBar yBar := by
  rcases hGL with ⟨hxy, Φ, U, K, f, hp, hΦ, hΦinv, hU, hLip, himg⟩
  refine ⟨hxy, Φ.source, Φ.open_source.mem_nhds hp, fun x' y' ⟨hx'y', hx'Src⟩ ↦ ?_⟩
  exact hasSCDPropertyAt_of_isGraphicallyLipschitzianAt
    ⟨hx'y', Φ, U, K, f, hx'Src, hΦ, hΦinv, hU, hLip, himg⟩

end GraphicallyLipschitzianSCD

end

end VariationalAnalysis
