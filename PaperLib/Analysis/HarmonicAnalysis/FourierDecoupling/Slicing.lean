/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.FourierDecoupling.LocalDecoupling
public import PaperLib.Analysis.NonlinearKineticDecoupling.DefParaboloid

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Inversion

/-!
# Coordinate Permutations and Codimension-1 Schwartz Slicing for Fourier Decoupling

This module develops coordinate-permutation invariance and codimension-1 Schwartz slicing
infrastructure for `graphExtension` and `graphNeighborhood` on `EuclideanSpace ℝ (Fin (d + 1))`,
building on `PaperLib.Analysis.HarmonicAnalysis.FourierDecoupling.LocalDecoupling` and
`PaperLib.Analysis.NonlinearKineticDecoupling.DefParaboloid`:

* **Coordinate permutation linear isometries**: `permCoordLE σ` on `EuclideanSpace ℝ (Fin d)` and
  its last-coordinate-fixing lift `permSpaceLE σ` on `EuclideanSpace ℝ (Fin (d + 1))`, together
  with `graphExtension_perm`, `graphNeighborhood_perm`, and `decoupling_iff_perm`.
* **Codimension-1 Schwartz slicing operator**: `schwartzCoordSlice k t` restricting a Schwartz
  function `f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)` along the affine coordinate slice
  `insertCoord k · t` as a continuous linear map
  `𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`, with exact
  Fourier transform formula `fourier_schwartzCoordSlice_apply` and support projection inclusions
  `support_fourier_schwartzCoordSlice_subset`, `tsupport_fourier_schwartzCoordSlice_closed_subset`,
  and `tsupport_fourier_schwartzCoordSlice_graphNeighborhood_subset`.
* **Slicing decoupling bridges**: `eLpNorm_decoupling_of_slice` (global Schwartz `ℓ²(L^p)`
  decoupling deduced from uniform slice decoupling for `2 ≤ p < ∞`) and
  `eLpNorm_graphExtension_ball_le_of_slice_decoupling` (local ball decoupling for
  `graphExtension` via `ballEnvelope` and `schwartzCoordSlice`).

## Main declarations

* `PaperLib.MeasureTheory.permCoordLE`, `PaperLib.MeasureTheory.permSpaceLE`: coordinate
  permutation linear isometry equivalences on frequency and spacetime Euclidean spaces.
* `PaperLib.MeasureTheory.permCoordLE_apply`, `PaperLib.MeasureTheory.permCoordLE_symm_apply`,
  `PaperLib.MeasureTheory.permSpaceLE_castSucc`, `PaperLib.MeasureTheory.permSpaceLE_last`,
  `PaperLib.MeasureTheory.permSpaceLE_joinLast`, `PaperLib.MeasureTheory.splitLast_permSpaceLE`:
  evaluation and splitting identities for coordinate permutations.
* `PaperLib.MeasureTheory.graphExtension_perm`, `PaperLib.MeasureTheory.graphNeighborhood_perm`,
  `PaperLib.MeasureTheory.tsupport_fourier_perm_subset`,
  `PaperLib.MeasureTheory.decoupling_iff_perm`: permutation invariance of `graphExtension`,
  `graphNeighborhood`, Fourier support, and global `ℓ^q(L^p)` Schwartz decoupling.
* `PaperLib.MeasureTheory.schwartzCoordSlice`, `PaperLib.MeasureTheory.schwartzCoordSlice_apply`,
  `PaperLib.MeasureTheory.fourier_schwartzCoordSlice_apply`: codimension-1 Schwartz restriction CLM
  and its exact Fourier transform formula.
* `PaperLib.MeasureTheory.support_fourier_schwartzCoordSlice_subset`,
  `PaperLib.MeasureTheory.tsupport_fourier_schwartzCoordSlice_closed_subset`,
  `PaperLib.MeasureTheory.isClosed_graphNeighborhood`,
  `PaperLib.MeasureTheory.tsupport_fourier_schwartzCoordSlice_graphNeighborhood_subset`: Fourier
  support projection theorems under codimension-1 slicing.
* `PaperLib.MeasureTheory.eLpNorm_decoupling_of_slice`,
  `PaperLib.MeasureTheory.eLpNorm_graphExtension_ball_le_of_slice_decoupling`: global Schwartz and
  local ball `ℓ²(L^p)` decoupling via codimension-1 slicing.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal Real BigOperators FourierTransform SchwartzMap RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Coordinate permutations on frequency and spacetime Euclidean spaces -/

section Permutations

variable {d : ℕ}

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin d)` permuting coordinates by `σ`,
satisfying `permCoordLE σ ξ i = ξ (σ.symm i)` (so `(permCoordLE σ ξ) (σ i) = ξ i`). -/
def permCoordLE (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun ξ := WithLp.toLp 2 (fun i : Fin d ↦ ξ (σ.symm i))
  invFun ξ := WithLp.toLp 2 (fun i : Fin d ↦ ξ (σ i))
  left_inv ξ := by ext i; simp
  right_inv ξ := by ext i; simp
  map_add' ξ₁ ξ₂ := by ext i; simp
  map_smul' c ξ := by ext i; simp
  norm_map' ξ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin d, ‖ξ (σ.symm i)‖ ^ 2 = ∑ i : Fin d, ‖ξ i‖ ^ 2
    exact σ.symm.sum_comp (fun i ↦ ‖ξ i‖ ^ 2)

theorem permCoordLE_def (σ : Equiv.Perm (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    permCoordLE σ ξ = WithLp.toLp 2 (fun i : Fin d ↦ ξ (σ.symm i)) := by
  rfl

@[simp, grind =]
theorem permCoordLE_apply (σ : Equiv.Perm (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    permCoordLE σ ξ i = ξ (σ.symm i) := by
  rfl

@[simp, grind =]
theorem permCoordLE_symm_apply (σ : Equiv.Perm (Fin d)) (ξ : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    (permCoordLE σ).symm ξ i = ξ (σ i) := by
  rfl

/-- Inverse of `permCoordLE σ` is `permCoordLE σ⁻¹`. -/
theorem permCoordLE_symm (σ : Equiv.Perm (Fin d)) :
    (permCoordLE σ).symm = permCoordLE σ⁻¹ := by
  ext ξ i
  rfl

/-- Identity permutation induces the identity linear isometry equivalence. -/
@[simp]
theorem permCoordLE_refl :
    permCoordLE (Equiv.refl (Fin d)) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext ξ i
  rfl

/-- Composition of `permCoordLE` respects permutation multiplication. -/
theorem permCoordLE_mul (σ₁ σ₂ : Equiv.Perm (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    permCoordLE (σ₁ * σ₂) ξ = permCoordLE σ₁ (permCoordLE σ₂ ξ) := by
  ext i
  simp [Equiv.Perm.mul_def]

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin (d + 1))` permuting the first `d`
coordinates by `σ` and fixing the last coordinate `Fin.last d`. -/
def permSpaceLE (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := joinLast (permCoordLE σ (splitLast x).1) (splitLast x).2
  invFun x := joinLast ((permCoordLE σ).symm (splitLast x).1) (splitLast x).2
  left_inv x := by
    simp only [splitLast_joinLast, LinearIsometryEquiv.symm_apply_apply]
    exact joinLast_splitLast x
  right_inv x := by
    simp only [splitLast_joinLast, LinearIsometryEquiv.apply_symm_apply]
    exact joinLast_splitLast x
  map_add' x y := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [splitLast_snd]
    · simp [splitLast_fst_apply]
  map_smul' c x := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [splitLast_snd]
    · simp [splitLast_fst_apply]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖joinLast (permCoordLE σ (splitLast x).1) (splitLast x).2‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_sq_joinLast, (permCoordLE σ).norm_map, ← norm_sq_splitLast]

theorem permSpaceLE_def (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    permSpaceLE σ x = joinLast (permCoordLE σ (splitLast x).1) (splitLast x).2 := by
  rfl

@[simp, grind =]
theorem permSpaceLE_castSucc (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Fin d) :
    permSpaceLE σ x i.castSucc = x (σ.symm i).castSucc := by
  rw [permSpaceLE_def, joinLast_castSucc, permCoordLE_apply, splitLast_fst_apply]

@[simp, grind =]
theorem permSpaceLE_last (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    permSpaceLE σ x (Fin.last d) = x (Fin.last d) := by
  rw [permSpaceLE_def, joinLast_last, splitLast_snd]

@[simp, grind =]
theorem permSpaceLE_joinLast (σ : Equiv.Perm (Fin d)) (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    permSpaceLE σ (joinLast x' xn) = joinLast (permCoordLE σ x') xn := by
  rw [permSpaceLE_def, splitLast_joinLast]

@[simp, grind =]
theorem splitLast_permSpaceLE (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    splitLast (permSpaceLE σ x) = (permCoordLE σ (splitLast x).1, (splitLast x).2) := by
  rw [permSpaceLE_def, splitLast_joinLast]

/-- Inverse of `permSpaceLE σ` is `permSpaceLE σ⁻¹`. -/
theorem permSpaceLE_symm (σ : Equiv.Perm (Fin d)) :
    (permSpaceLE σ).symm = permSpaceLE σ⁻¹ := by
  ext x j
  change joinLast ((permCoordLE σ).symm (splitLast x).1) (splitLast x).2 j =
    joinLast (permCoordLE σ⁻¹ (splitLast x).1) (splitLast x).2 j
  rw [permCoordLE_symm]

/-- Permutation invariance of `graphExtension`: permuting coordinates of the phase, frequency set,
and amplitude evaluates `graphExtension` at the permuted spacetime vector `permSpaceLE σ x`. -/
theorem graphExtension_perm (σ : Equiv.Perm (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension (ψ ∘ permCoordLE σ) (permCoordLE σ ⁻¹' Q) (g ∘ permCoordLE σ) x =
      graphExtension ψ Q g (permSpaceLE σ x) := by
  have hmp : MeasurePreserving (permCoordLE σ) volume volume :=
    (permCoordLE σ).measurePreserving
  have hemb : MeasurableEmbedding (permCoordLE σ) :=
    (permCoordLE σ).toHomeomorph.measurableEmbedding
  have himg : permCoordLE σ '' (permCoordLE σ ⁻¹' Q) = Q :=
    (permCoordLE σ).toEquiv.image_preimage Q
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    Real.fourierChar (∑ i : Fin d, permSpaceLE σ x i.castSucc * ξ i +
      permSpaceLE σ x (Fin.last d) * ψ ξ) • g ξ
  have hint_ch := hmp.setIntegral_image_emb hemb F (permCoordLE σ ⁻¹' Q)
  rw [himg] at hint_ch
  rw [graphExtension_def, graphExtension_def, hint_ch]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only [F, Function.comp_apply]
  congr 2
  simp only [permSpaceLE_castSucc, permSpaceLE_last, permCoordLE_apply]
  rw [σ.symm.sum_comp (fun j ↦ x j.castSucc * η j)]

/-- Permutation covariance of `graphNeighborhood`. -/
theorem graphNeighborhood_perm (σ : Equiv.Perm (Fin d)) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    ξ ∈ graphNeighborhood (ψ ∘ permCoordLE σ) (permCoordLE σ ⁻¹' Q) δ ↔
      permSpaceLE σ ξ ∈ graphNeighborhood ψ Q δ := by
  simp [mem_graphNeighborhood, splitLast_permSpaceLE]

/-- Fourier support transport for `freqAffineSchwartz` under coordinate permutation `permSpaceLE σ`
and zero frequency shift. -/
theorem tsupport_fourier_perm_subset (σ : Equiv.Perm (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆ graphNeighborhood ψ Q δ) :
    tsupport (𝓕 (freqAffineSchwartz (permSpaceLE σ).toContinuousLinearEquiv 0 f :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      graphNeighborhood (ψ ∘ permCoordLE σ) (permCoordLE σ ⁻¹' Q) δ := by
  let B := (permSpaceLE σ).toContinuousLinearEquiv
  have hsupp_eq : Function.support (𝓕 (freqAffineSchwartz B 0 f :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      permSpaceLE σ ⁻¹' Function.support (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) := by
    intro ζ hζ
    rw [Function.mem_support] at hζ
    rw [Set.mem_preimage, Function.mem_support]
    rw [← SchwartzMap.fourier_coe, fourier_freqAffineSchwartz_apply, add_zero,
      SchwartzMap.fourier_coe] at hζ
    exact hζ
  have hts_sub : tsupport (𝓕 (freqAffineSchwartz B 0 f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      permSpaceLE σ ⁻¹' tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) := by
    refine (closure_mono hsupp_eq).trans ?_
    exact (permSpaceLE σ).continuous.closure_preimage_subset _
  intro ζ hζ
  exact (graphNeighborhood_perm σ ψ Q δ ζ).2 (hf (hts_sub hζ))

/-- Permutation invariance of global `ℓ^q(L^p)` Schwartz decoupling via `freqAffineSchwartz` and
`permSpaceLE σ`. -/
theorem decoupling_iff_perm {ι : Type*} (σ : Equiv.Perm (Fin d)) (S : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) :
    eLpNorm (∑ i ∈ S, (freqAffineSchwartz (permSpaceLE σ).toContinuousLinearEquiv 0 (f i) :
        EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C *
        (∑ i ∈ S, eLpNorm (freqAffineSchwartz (permSpaceLE σ).toContinuousLinearEquiv 0 (f i) :
            EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (ENNReal.ofReal p) volume ^ q) ^ (1 / q) ↔
    eLpNorm (∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C *
        (∑ i ∈ S, eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ q) ^ (1 / q) :=
  decoupling_iff_freqAffineSchwartz (permSpaceLE σ).toContinuousLinearEquiv 0 S f hp hq

end Permutations

/-! ### Codimension-1 Schwartz slicing operator and Fourier projection -/

section SchwartzSlice

variable {d : ℕ}

/-- Linear isometry inserting `0` at coordinate `k : Fin (d + 1)` into
`EuclideanSpace ℝ (Fin d)`. -/
def insertCoordZeroLI (k : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun y := insertCoord k y 0
  map_add' y₁ y₂ := by
    ext j
    refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j <;> simp
  map_smul' c y := by
    ext j
    refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j <;> simp
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖insertCoord k y 0‖ ^ 2 = ‖y‖ ^ 2
    rw [norm_sq_insertCoord, zero_pow two_ne_zero, add_zero]

@[simp, grind =]
theorem insertCoordZeroLI_apply (k : Fin (d + 1)) (y : EuclideanSpace ℝ (Fin d)) :
    insertCoordZeroLI k y = insertCoord k y 0 := by
  rfl

private lemma insertCoord_eq_add (k : Fin (d + 1)) (t : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin d) ↦ insertCoord k y t) =
      fun y ↦ (insertCoordZeroLI k).toContinuousLinearMap y + insertCoord k 0 t := by
  ext y j
  refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j <;> simp

/-- `y ↦ insertCoord k y t` has temperate growth on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasTemperateGrowth_insertCoord (k : Fin (d + 1)) (t : ℝ) :
    Function.HasTemperateGrowth (fun y : EuclideanSpace ℝ (Fin d) ↦ insertCoord k y t) := by
  rw [insertCoord_eq_add k t]
  exact (insertCoordZeroLI k).toContinuousLinearMap.hasTemperateGrowth.add
    (Function.HasTemperateGrowth.const _)

/-- `y ↦ insertCoord k y t` is 1-antilipschitz (in fact an isometry). -/
theorem antilipschitzWith_insertCoord (k : Fin (d + 1)) (t : ℝ) :
    AntilipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ insertCoord k y t) := by
  refine Isometry.antilipschitzWith ?_
  rw [isometry_iff_dist_eq]
  intro y₁ y₂
  have hsub : insertCoord k y₁ t - insertCoord k y₂ t = insertCoordZeroLI k (y₁ - y₂) := by
    ext j
    refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j <;> simp
  rw [dist_eq_norm, dist_eq_norm, hsub, (insertCoordZeroLI k).norm_map]

/-- Codimension-1 Schwartz slicing operator restricting `f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)`
to the affine coordinate hyperplane `y ↦ insertCoord k y t` as a continuous `ℂ`-linear map
`𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
def schwartzCoordSlice (k : Fin (d + 1)) (t : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦ insertCoord k y t)
    (hasTemperateGrowth_insertCoord k t) (antilipschitzWith_insertCoord k t)

theorem schwartzCoordSlice_def (k : Fin (d + 1)) (t : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    schwartzCoordSlice k t f = SchwartzMap.compCLMOfAntilipschitz ℂ
      (g := fun y : EuclideanSpace ℝ (Fin d) ↦ insertCoord k y t)
      (hasTemperateGrowth_insertCoord k t) (antilipschitzWith_insertCoord k t) f := by
  rfl

@[simp, grind =]
theorem schwartzCoordSlice_apply (k : Fin (d + 1)) (t : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (y : EuclideanSpace ℝ (Fin d)) :
    schwartzCoordSlice k t f y = f (insertCoord k y t) := by
  rw [schwartzCoordSlice_def, SchwartzMap.compCLMOfAntilipschitz_apply]
  rfl

private lemma inner_insertCoord (k : Fin (d + 1)) (y₁ y₂ : EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : ℝ) :
    ⟪insertCoord k y₁ t₁, insertCoord k y₂ t₂⟫ = ⟪y₁, y₂⟫ + t₁ * t₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  simp only [Pi.star_apply, RCLike.star_def, conj_trivial]
  rw [Fin.sum_univ_succAbove _ k]
  simp [add_comm, mul_comm]

private lemma integrable_fourier_insertCoord_prod (k : Fin (d + 1))
    (f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) (insertCoord k p.1 p.2))
      (volume.prod volume) := by
  have hmp := measurePreserving_insertCoord k
  have hemb := measurableEmbedding_insertCoord k
  have hf : Integrable (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  exact (hmp.integrable_comp_emb hemb).2 hf

/-- Exact Fourier transform formula for codimension-1 Schwartz slicing `schwartzCoordSlice k t f`:
`𝓕 (schwartzCoordSlice k t f) η = ∫ u : ℝ, 𝐞 (u * t) • 𝓕 f (insertCoord k η u)`. -/
theorem fourier_schwartzCoordSlice_apply (k : Fin (d + 1)) (t : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    𝓕 (schwartzCoordSlice k t f : EuclideanSpace ℝ (Fin d) → ℂ) η =
      ∫ u : ℝ, Real.fourierChar (u * t) •
        (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) (insertCoord k η u) := by
  let gF : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := 𝓕 f
  have hgF_coe : (gF : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =
      𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) :=
    SchwartzMap.fourier_coe f
  let H : EuclideanSpace ℝ (Fin d) → ℂ := fun η' ↦
    ∫ u : ℝ, Real.fourierChar (u * t) • (gF : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
      (insertCoord k η' u)
  have hprod_int := integrable_fourier_insertCoord_prod k f
  simp_rw [← hgF_coe] at hprod_int
  -- Show `H` is continuous using a uniform `(1 + u^2)⁻¹` decay bound on `gF`.
  obtain ⟨C₀, hC₀_bd⟩ := gF.decay' 0 0
  obtain ⟨C₂, hC₂_bd⟩ := gF.decay' 2 0
  let M : ℝ := max C₀ 0 + max C₂ 0
  have hM_nn : 0 ≤ M := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hpt_bound : ∀ (η' : EuclideanSpace ℝ (Fin d)) (u : ℝ),
      ‖Real.fourierChar (u * t) • (gF : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
        (insertCoord k η' u)‖ ≤ M * (1 + u ^ 2)⁻¹ := by
    intro η' u
    rw [Circle.norm_smul]
    have h0 : ‖gF (insertCoord k η' u)‖ ≤ C₀ := by
      have h0' := hC₀_bd (insertCoord k η' u)
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0'
      exact h0'
    have h2 : ‖insertCoord k η' u‖ ^ 2 * ‖gF (insertCoord k η' u)‖ ≤ C₂ := by
      have h2' := hC₂_bd (insertCoord k η' u)
      simp only [norm_iteratedFDeriv_zero] at h2'
      exact h2'
    have hu2 : u ^ 2 * ‖gF (insertCoord k η' u)‖ ≤ C₂ := by
      have hsq : u ^ 2 ≤ ‖insertCoord k η' u‖ ^ 2 := by
        rw [norm_sq_insertCoord]
        linarith [sq_nonneg ‖η'‖]
      exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans h2
    have hsum : (1 + u ^ 2) * ‖gF (insertCoord k η' u)‖ ≤ M := by
      have : (1 + u ^ 2) * ‖gF (insertCoord k η' u)‖ =
          ‖gF (insertCoord k η' u)‖ + u ^ 2 * ‖gF (insertCoord k η' u)‖ := by ring
      rw [this]
      exact add_le_add (h0.trans (le_max_left _ _)) (hu2.trans (le_max_left _ _))
    have h1u : 0 < 1 + u ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h1u, mul_comm]
    exact hsum
  have hmaj_int : Integrable (fun u : ℝ ↦ M * (1 + u ^ 2)⁻¹) volume := by
    simpa only [add_comm (1 : ℝ)] using (integrable_inv_one_add_sq).const_mul M
  have hinc_prod : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ insertCoord k p.1 p.2 := by
    convert (insertCoordLI k).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin d)) ℝ).symm.continuous using 1
    funext p
    exact (insertCoordLI_apply k (WithLp.toLp 2 p)).symm
  have hcont_H : Continuous H := by
    refine continuous_of_dominated ?_ (fun η' ↦ ae_of_all _ fun u ↦ hpt_bound η' u) hmaj_int ?_
    · intro η'
      have hcont_u : Continuous fun u : ℝ ↦ Real.fourierChar (u * t) •
          (gF : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (insertCoord k η' u) := by
        have hchar : Continuous fun u : ℝ ↦ (Real.fourierChar (u * t) : ℂ) :=
          continuous_subtype_val.comp
            (Real.continuous_fourierChar.comp (continuous_id.mul continuous_const))
        have hinc : Continuous fun u : ℝ ↦ insertCoord k η' u :=
          hinc_prod.comp (continuous_const.prodMk continuous_id)
        simp only [Circle.smul_def, smul_eq_mul]
        exact hchar.mul (gF.continuous.comp hinc)
      exact hcont_u.aestronglyMeasurable
    · refine ae_of_all _ fun u ↦ ?_
      have hinc : Continuous fun η' : EuclideanSpace ℝ (Fin d) ↦ insertCoord k η' u :=
        hinc_prod.comp (continuous_id.prodMk continuous_const)
      exact continuous_const.smul (gF.continuous.comp hinc)
  -- Show `H` is integrable on `ℝ^d`.
  have hnorm_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ‖gF (insertCoord k p.1 p.2)‖) (volume.prod volume) := hprod_int.norm
  have hint_H : Integrable H volume := by
    refine hnorm_prod.integral_prod_left.mono' hcont_H.aestronglyMeasurable
      (ae_of_all _ fun η' ↦ ?_)
    have hnorm_u : ∫ u : ℝ, ‖Real.fourierChar (u * t) • gF (insertCoord k η' u)‖ =
        ∫ u : ℝ, ‖gF (insertCoord k η' u)‖ := by
      simp [Circle.norm_smul]
    exact (norm_integral_le_integral_norm _).trans_eq hnorm_u
  -- Show `𝓕⁻ H = schwartzCoordSlice k t f` by Fubini + Fourier inversion on `ℝ^(d+1)`.
  have hinv_H : 𝓕⁻ H = (schwartzCoordSlice k t f : EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext y
    rw [Real.fourierInv_eq, schwartzCoordSlice_apply]
    have hinner_eq : ∀ η' : EuclideanSpace ℝ (Fin d),
        Real.fourierChar ⟪η', y⟫ • H η' =
          ∫ u : ℝ, Real.fourierChar ⟪insertCoord k η' u, insertCoord k y t⟫ •
            gF (insertCoord k η' u) := fun η' ↦ by
      have hsmul : Real.fourierChar ⟪η', y⟫ • H η' =
          (Real.fourierChar ⟪η', y⟫ : ℂ) * H η' := rfl
      rw [hsmul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [inner_insertCoord k η' y u t, AddChar.map_add_eq_mul]
      simp only [Circle.smul_def, Circle.coe_mul, smul_eq_mul]
      ring
    simp_rw [hinner_eq]
    let K : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun p ↦
      Real.fourierChar ⟪insertCoord k p.1 p.2, insertCoord k y t⟫ • gF (insertCoord k p.1 p.2)
    have hK_cont : Continuous K := by
      have hchar : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (Real.fourierChar ⟪insertCoord k p.1 p.2, insertCoord k y t⟫ : ℂ) :=
        continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (hinc_prod.inner continuous_const))
      simp only [K, Circle.smul_def, smul_eq_mul]
      exact hchar.mul (gF.continuous.comp hinc_prod)
    have hK_int : Integrable K (volume.prod volume) :=
      hnorm_prod.mono' hK_cont.aestronglyMeasurable
        (ae_of_all _ fun p ↦ by simp [K, Circle.norm_smul])
    rw [← integral_prod K hK_int]
    have hmp := measurePreserving_insertCoord k
    have hemb := measurableEmbedding_insertCoord k
    have hcov := hmp.integral_comp hemb
      (fun ζ : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Real.fourierChar ⟪ζ, insertCoord k y t⟫ • gF ζ)
    have hvol : (volume.prod volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) = volume := rfl
    change ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        Real.fourierChar ⟪insertCoord k p.1 p.2, insertCoord k y t⟫ • gF (insertCoord k p.1 p.2)
        ∂(volume.prod volume) = _
    rw [hvol, hcov, ← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe]
    exact congrFun (congrArg DFunLike.coe (FourierPair.fourierInv_fourier_eq f)) (insertCoord k y t)
  let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := schwartzCoordSlice k t f
  let ψF : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕 φ
  have hψF_coe : (ψF : EuclideanSpace ℝ (Fin d) → ℂ) =
      𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) :=
    SchwartzMap.fourier_coe φ
  have hinv_ψF : 𝓕⁻ (ψF : EuclideanSpace ℝ (Fin d) → ℂ) = (φ : EuclideanSpace ℝ (Fin d) → ℂ) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact congrArg DFunLike.coe (FourierPair.fourierInv_fourier_eq φ)
  have hdiff_F : 𝓕 (fun η' : EuclideanSpace ℝ (Fin d) ↦ H η' - ψF η') = 0 := by
    ext ξ
    rw [Real.fourier_eq, Pi.zero_apply]
    have hsub : (fun η' : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (-⟪η', ξ⟫) • (H η' - ψF η')) =
        (fun η' ↦ Real.fourierChar (-⟪η', ξ⟫) • H η' -
          Real.fourierChar (-⟪η', ξ⟫) • ψF η') := by
      ext η'
      simp [smul_sub]
    have hchar_cont : Continuous fun η' : EuclideanSpace ℝ (Fin d) ↦
        (Real.fourierChar (-⟪η', ξ⟫) : ℂ) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
    rw [hsub, integral_sub]
    · have h1 : ∫ η' : EuclideanSpace ℝ (Fin d), Real.fourierChar (-⟪η', ξ⟫) • H η' =
          𝓕⁻ H (-ξ) := by
        rw [Real.fourierInv_eq]
        simp [inner_neg_right]
      have h2 : ∫ η' : EuclideanSpace ℝ (Fin d), Real.fourierChar (-⟪η', ξ⟫) • ψF η' =
          𝓕⁻ (ψF : EuclideanSpace ℝ (Fin d) → ℂ) (-ξ) := by
        rw [Real.fourierInv_eq]
        simp [inner_neg_right]
      rw [h1, h2, hinv_H, hinv_ψF, sub_self]
    · refine hint_H.norm.mono' ?_
        (ae_of_all _ fun η' ↦ (Circle.norm_smul (Real.fourierChar (-⟪η', ξ⟫)) (H η')).le)
      exact (hchar_cont.mul hcont_H).aestronglyMeasurable
    · refine ψF.integrable.norm.mono' ?_
        (ae_of_all _ fun η' ↦ (Circle.norm_smul (Real.fourierChar (-⟪η', ξ⟫)) (ψF η')).le)
      exact (hchar_cont.mul ψF.continuous).aestronglyMeasurable
  have hdiff_zero : (fun η' : EuclideanSpace ℝ (Fin d) ↦ H η' - ψF η') = 0 :=
    (hcont_H.sub ψF.continuous).eq_zero_of_fourier_eq_zero (hint_H.sub ψF.integrable) hdiff_F
  have h_eq : 𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) η = H η := by
    rw [← hψF_coe]
    have h0 := congrFun hdiff_zero η
    exact (sub_eq_zero.1 h0).symm
  exact h_eq.trans (by simp [H, hgF_coe])

/-- Open Fourier support inclusion for `schwartzCoordSlice k t f`:
`support (𝓕 (schwartzCoordSlice k t f)) ⊆ {η | ∃ u : ℝ, insertCoord k η u ∈ support (𝓕 f)}`. -/
theorem support_fourier_schwartzCoordSlice_subset (k : Fin (d + 1)) (t : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    Function.support (𝓕 (schwartzCoordSlice k t f : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆
      {η : EuclideanSpace ℝ (Fin d) | ∃ u : ℝ,
        insertCoord k η u ∈ Function.support (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))} := by
  intro η hη
  rw [Function.mem_support, fourier_schwartzCoordSlice_apply] at hη
  change ∃ u : ℝ,
    insertCoord k η u ∈ Function.support (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
  by_contra! hzero
  apply hη
  refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
  have hfu : (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) (insertCoord k η u) = 0 := by
    by_contra hne
    exact hzero u (Function.mem_support.2 hne)
  simp [hfu]

/-- General closed-target Fourier support inclusion under codimension-1 Schwartz slicing. -/
theorem tsupport_fourier_schwartzCoordSlice_closed_subset (k : Fin (d + 1)) (t : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    {S : Set (EuclideanSpace ℝ (Fin (d + 1)))} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆ S)
    (hT_closed : IsClosed T)
    (hproj : ∀ η : EuclideanSpace ℝ (Fin d), (∃ u : ℝ, insertCoord k η u ∈ S) → η ∈ T) :
    tsupport (𝓕 (schwartzCoordSlice k t f : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ T := by
  refine closure_minimal ?_ hT_closed
  intro η hη
  rcases support_fourier_schwartzCoordSlice_subset k t f hη with ⟨u, hu⟩
  exact hproj η ⟨u, hf (subset_tsupport _ hu)⟩

/-- Closedness of `graphNeighborhood ψ P r` whenever `P` is closed and `ψ` is continuous on `P`. -/
theorem isClosed_graphNeighborhood {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsClosed P) (hψ : ContinuousOn ψ P) (r : ℝ) :
    IsClosed (graphNeighborhood ψ P r) := by
  refine isSeqClosed_iff_isClosed.1 fun u x hu hx ↦ ?_
  have hsplit_cont : Continuous (splitLast (d := d)) := by
    convert (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).continuous.comp
      splitLastLI.continuous using 1
    funext y
    simp [splitLastLI_apply]
  have hsplit_lim : Tendsto (fun n ↦ splitLast (u n)) atTop (𝓝 (splitLast x)) :=
    hsplit_cont.continuousAt.tendsto.comp hx
  have hf_lim : Tendsto (fun n ↦ (splitLast (u n)).1) atTop (𝓝 (splitLast x).1) :=
    continuous_fst.continuousAt.tendsto.comp hsplit_lim
  have hs_lim : Tendsto (fun n ↦ (splitLast (u n)).2) atTop (𝓝 (splitLast x).2) :=
    continuous_snd.continuousAt.tendsto.comp hsplit_lim
  simp_rw [mem_graphNeighborhood] at hu ⊢
  have hx1 : (splitLast x).1 ∈ P :=
    hP.mem_of_tendsto hf_lim (Eventually.of_forall fun n ↦ (hu n).1)
  have hψ_lim : Tendsto (fun n ↦ ψ (splitLast (u n)).1) atTop (𝓝 (ψ (splitLast x).1)) :=
    (hψ (splitLast x).1 hx1).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf_lim
        (Eventually.of_forall fun n ↦ (hu n).1))
  have hdiff_lim : Tendsto (fun n ↦ |(splitLast (u n)).2 - ψ (splitLast (u n)).1|)
      atTop (𝓝 |(splitLast x).2 - ψ (splitLast x).1|) :=
    (hs_lim.sub hψ_lim).abs
  exact ⟨hx1, le_of_tendsto hdiff_lim (Eventually.of_forall fun n ↦ (hu n).2)⟩

private lemma splitLast_insertCoord_castSucc (k : Fin (d + 1))
    (η : EuclideanSpace ℝ (Fin (d + 1))) (u : ℝ) :
    splitLast (insertCoord k.castSucc η u) =
      (insertCoord k (splitLast η).1 u, (splitLast η).2) := by
  refine Prod.ext ?_ ?_
  · ext i
    refine Fin.succAboveCases k ?_ (fun j ↦ ?_) i
    · simp
    · rw [splitLast_fst_apply, insertCoord_succAbove, splitLast_fst_apply,
        ← Fin.castSucc_succAbove_castSucc, insertCoord_succAbove]
  · rw [splitLast_snd, splitLast_snd]
    have hlast : (k.castSucc).succAbove (Fin.last d) = Fin.last (d + 1) := by
      rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last _)]
      rfl
    rw [← hlast, insertCoord_succAbove]

/-- Projection of `graphNeighborhood` under horizontal codimension-1 slicing
`schwartzCoordSlice k.castSucc t`: if `tsupport (𝓕 f) ⊆ graphNeighborhood ψ P δ` on `ℝ^(d + 2)`,
and dropping coordinate `k` maps `P` into closed `P₀` while perturbing `ψ` to `ψ₀` by at most
`ε_phase`, then every slice `schwartzCoordSlice k.castSucc t f` has closed Fourier support in
`graphNeighborhood ψ₀ P₀ (δ + ε_phase)`. -/
theorem tsupport_fourier_schwartzCoordSlice_graphNeighborhood_subset (k : Fin (d + 1)) (t : ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin (d + 2)), ℂ))
    {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {P : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {δ : ℝ} (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (d + 2)) → ℂ)) ⊆ graphNeighborhood ψ P δ)
    {ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {P₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hP₀ : IsClosed P₀) (hψ₀ : ContinuousOn ψ₀ P₀) {ε_phase : ℝ}
    (hproj : ∀ ξ ∈ P, removeCoord k ξ ∈ P₀ ∧ |ψ ξ - ψ₀ (removeCoord k ξ)| ≤ ε_phase) :
    tsupport (𝓕 (schwartzCoordSlice k.castSucc t f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) ⊆
      graphNeighborhood ψ₀ P₀ (δ + ε_phase) := by
  refine tsupport_fourier_schwartzCoordSlice_closed_subset k.castSucc t f hf
    (isClosed_graphNeighborhood hP₀ hψ₀ _) fun η ⟨u, hu⟩ ↦ ?_
  rw [mem_graphNeighborhood, splitLast_insertCoord_castSucc] at hu
  have hrem := hproj (insertCoord k (splitLast η).1 u) hu.1
  rw [removeCoord_insertCoord] at hrem
  rw [mem_graphNeighborhood]
  refine ⟨hrem.1, ?_⟩
  calc |(splitLast η).2 - ψ₀ (splitLast η).1|
      = |((splitLast η).2 - ψ (insertCoord k (splitLast η).1 u)) +
          (ψ (insertCoord k (splitLast η).1 u) - ψ₀ (splitLast η).1)| := by ring_nf
    _ ≤ |(splitLast η).2 - ψ (insertCoord k (splitLast η).1 u)| +
          |ψ (insertCoord k (splitLast η).1 u) - ψ₀ (splitLast η).1| := abs_add_le _ _
    _ ≤ δ + ε_phase := add_le_add hu.2 hrem.2

/-! ### Global Schwartz and local `graphExtension` slicing decoupling theorems -/

/-- **Global Schwartz slicing decoupling (`2 ≤ p < ∞`)**: if a finite family `{f i}_{i ∈ S}` in
`𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)` satisfies `ℓ²(L^p)` decoupling with uniform constant `D`
on every codimension-1 slice `schwartzCoordSlice k t`, then it satisfies the same global `ℓ²(L^p)`
decoupling inequality on `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem eLpNorm_decoupling_of_slice {ι : Type*} (k : Fin (d + 1)) (S : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) {p D : ℝ} (hp : 2 ≤ p) (_hD : 0 ≤ D)
    (hslice : ∀ t : ℝ,
      eLpNorm (∑ i ∈ S, (schwartzCoordSlice k t (f i) : EuclideanSpace ℝ (Fin d) → ℂ))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal D *
          (∑ i ∈ S,
            eLpNorm (schwartzCoordSlice k t (f i) : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :
    eLpNorm (∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal D *
        (∑ i ∈ S,
          eLpNorm (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  have hsum_meas : AEStronglyMeasurable
      (fun x ↦ ∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x) volume :=
    Finset.aestronglyMeasurable_fun_sum S fun i _ ↦ (f i).continuous.aestronglyMeasurable
  have hi_meas : ∀ i ∈ S, AEStronglyMeasurable (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) volume :=
    fun i _ ↦ (f i).continuous.aestronglyMeasurable
  have hmain := eLpNorm_le_of_slice_l2_bound k S hp2 ENNReal.ofReal_ne_top
    (fun x ↦ ∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x)
    (fun i x ↦ (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x)
    hsum_meas hi_meas (ENNReal.ofReal D) fun t ↦ by
      have h1 : (fun y ↦ ∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (insertCoord k y t)) =
          (∑ i ∈ S, (schwartzCoordSlice k t (f i) : EuclideanSpace ℝ (Fin d) → ℂ)) := by
        ext y
        simp
      rw [h1]
      simp_rw [← schwartzCoordSlice_apply (k := k) (t := t)]
      exact hslice t
  have hsum_eq : (∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)) =
      fun x ↦ ∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) x := by
    ext x
    simp
  rw [hsum_eq]
  exact hmain

/-- **Local `graphExtension` decoupling via codimension-1 slicing (`2 ≤ p < ∞`)**: combines
`eLpNorm_decoupling_of_slice` with `eLpNorm_graphExtension_ball_le_of_schwartz_decoupling` to pass
from slicewise Schwartz decoupling of `ballEnvelope`-localized extensions directly to ball-to-weight
`ℓ²(L^p)` decoupling for `graphExtension`. -/
theorem eLpNorm_graphExtension_ball_le_of_slice_decoupling {ι : Type*} (k : Fin (d + 2))
    (S : Finset ι) {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {Q : ι → Set (EuclideanSpace ℝ (Fin (d + 1)))} {g : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hQ_bdd : ∀ i ∈ S, Bornology.IsBounded (Q i))
    (hQ_m : ∀ i ∈ S, MeasurableSet (Q i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → volume (Q i ∩ Q j) = 0)
    (hψ_bdd : ∀ i ∈ S, Bornology.IsBounded (ψ '' Q i))
    (hψ_m : ∀ i ∈ S, AEMeasurable ψ (volume.restrict (Q i)))
    (hg : ∀ i ∈ S, IntegrableOn g (Q i) volume)
    {p : ℝ} (hp : 2 ≤ p) {R : ℝ} (hR : 0 < R)
    (x₀ : EuclideanSpace ℝ (Fin (d + 2))) {D : ℝ} (hD : 0 ≤ D)
    (hslice : ∀ t : ℝ,
      eLpNorm (∑ i ∈ S.attach,
          (schwartzCoordSlice k t (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope (d + 1) hR x₀)
            (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2)
            (hg i.1 i.2)) : EuclideanSpace ℝ (Fin (d + 1)) → ℂ))
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal D *
          (∑ i ∈ S.attach,
            eLpNorm (schwartzCoordSlice k t (graphExtensionSchwartz ψ (Q i.1) g
                (ballEnvelope (d + 1) hR x₀) (hQ_bdd i.1 i.2) (hQ_m i.1 i.2)
                (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2)) :
                EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) :
    eLpNorm (graphExtension ψ (⋃ i ∈ S, Q i) g) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal (ballEnvelopeConst (d + 1) * D) *
        (∑ i ∈ S,
          eLpNorm (graphExtension ψ (Q i) g) (ENNReal.ofReal p)
            (ballWeightMeasure (d + 2) x₀ R) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hp1 : 1 ≤ p := by linarith
  refine eLpNorm_graphExtension_ball_le_of_schwartz_decoupling S hQ_bdd hQ_m hdisj hψ_bdd hψ_m hg
    hp1 hR x₀ hD ?_
  have hglob := eLpNorm_decoupling_of_slice k S.attach
    (fun i : {i // i ∈ S} ↦ graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope (d + 1) hR x₀)
      (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2) (hg i.1 i.2))
    hp hD hslice
  have hsum_eq : (fun x ↦ ∑ i ∈ S.attach,
      (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope (d + 1) hR x₀)
        (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2)
        (hg i.1 i.2) : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) x) =
      ∑ i ∈ S.attach, (graphExtensionSchwartz ψ (Q i.1) g (ballEnvelope (d + 1) hR x₀)
        (hQ_bdd i.1 i.2) (hQ_m i.1 i.2) (hψ_bdd i.1 i.2) (hψ_m i.1 i.2)
        (hg i.1 i.2) : EuclideanSpace ℝ (Fin (d + 2)) → ℂ) := by
    ext x
    simp
  rw [hsum_eq]
  exact hglob

end SchwartzSlice

end PaperLib.MeasureTheory
