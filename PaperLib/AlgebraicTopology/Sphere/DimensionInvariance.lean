module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Homotopy.PuncturedStarConvex

import PaperLib.AlgebraicTopology.Sphere.Degree

/-!
# Homotopy and Topological Dimension Invariance of Spheres and Normed Spaces

This module establishes homotopy-equivalence and homeomorphism dimension invariance for unit spheres
of finite-dimensional real normed spaces, constructs the radial deformation homotopy equivalence
between a punctured real normed space `E \ {0}` and its unit sphere `S(E)`, and deduces full
topological dimension invariance for arbitrary finite-dimensional real normed spaces (including
dimension `0`).

## Main declarations

- `ContinuousMap.HomotopyEquiv.finrank_eq_of_sphere`, `Homeomorph.finrank_eq_of_sphere`
  (proved in `PaperLib.AlgebraicTopology.Sphere.Degree`),
  `TauCeti.nonempty_homotopyEquiv_sphere_iff`, `TauCeti.nonempty_homeomorph_sphere_iff`,
  `TauCeti.nonempty_homotopyEquiv_sphere_iff_of_finrank_eq`,
  `TauCeti.nonempty_homeomorph_sphere_iff_of_finrank_eq`: homotopy-equivalence and homeomorphism
  dimension invariance for unit spheres across arbitrary universes and all finite dimensions
  (including dimension `0`).
- `TauCeti.puncturedNormedSpaceHomotopyEquivSphere`: radial deformation homotopy equivalence
  `({0}ᶜ : Set E) ≃ₕ sphere (0 : E) 1` sending `z ↦ ‖z‖⁻¹ • z` with inclusion homotopy inverse.
- `Homeomorph.finrank_eq_of_normedSpace`, `TauCeti.nonempty_homeomorph_normedSpace_iff`:
  topological dimension invariance `Nonempty (E ≃ₜ F) ↔ Module.finrank ℝ E = Module.finrank ℝ F`
  for arbitrary finite-dimensional real normed spaces (including dimension `0`), together with
  `[Nontrivial]` positive and negative witnesses in dimensions `2` and `3`.
-/

public section

noncomputable section

open Metric Module Set
open scoped ContinuousMap

/-! ### 1. Sphere homotopy and homeomorphism dimension invariance -/

section SphereDimensionInvariance

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace TauCeti

/-- Unit spheres of two finite-dimensional real normed spaces (including dimension `0`) are
homotopy equivalent if and only if the ambient spaces have equal real dimension. -/
theorem nonempty_homotopyEquiv_sphere_iff :
    Nonempty (sphere (0 : E) 1 ≃ₕ sphere (0 : F) 1) ↔
      Module.finrank ℝ E = Module.finrank ℝ F :=
  ⟨fun ⟨e⟩ ↦ e.finrank_eq_of_sphere,
    fun hEF ↦ ⟨(sphereHomeomorphOfFinrankEq hEF).toHomotopyEquiv⟩⟩

/-- Unit spheres of two finite-dimensional real normed spaces (including dimension `0`) are
homeomorphic if and only if the ambient spaces have equal real dimension. -/
theorem nonempty_homeomorph_sphere_iff :
    Nonempty (sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) ↔
      Module.finrank ℝ E = Module.finrank ℝ F :=
  ⟨fun ⟨h⟩ ↦ h.finrank_eq_of_sphere, fun hEF ↦ ⟨sphereHomeomorphOfFinrankEq hEF⟩⟩

/-- If `Module.finrank ℝ E = m + 1` and `Module.finrank ℝ F = n + 1`, then `S(E) ≃ₕ S(F)` if and
only if `m = n`. -/
theorem nonempty_homotopyEquiv_sphere_iff_of_finrank_eq {m n : ℕ}
    (hE : Module.finrank ℝ E = m + 1) (hF : Module.finrank ℝ F = n + 1) :
    Nonempty (sphere (0 : E) 1 ≃ₕ sphere (0 : F) 1) ↔ m = n := by
  rw [nonempty_homotopyEquiv_sphere_iff, hE, hF, Nat.add_right_cancel_iff]

/-- If `Module.finrank ℝ E = m + 1` and `Module.finrank ℝ F = n + 1`, then `S(E) ≃ₜ S(F)` if and
only if `m = n`. -/
theorem nonempty_homeomorph_sphere_iff_of_finrank_eq {m n : ℕ}
    (hE : Module.finrank ℝ E = m + 1) (hF : Module.finrank ℝ F = n + 1) :
    Nonempty (sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) ↔ m = n := by
  rw [nonempty_homeomorph_sphere_iff, hE, hF, Nat.add_right_cancel_iff]

end TauCeti

end SphereDimensionInvariance

/-! ### 2. Punctured normed space deformation retraction and normed-space dimension invariance -/

namespace TauCeti

section PuncturedNormedSpace

/-- Radial deformation homotopy equivalence `({0}ᶜ : Set E) ≃ₕ sphere (0 : E) 1` between a
punctured real normed space `E \ {0}` and its unit sphere, sending `z ↦ ‖z‖⁻¹ • z` with homotopy
inverse given by the unit-sphere inclusion. -/
def puncturedNormedSpaceHomotopyEquivSphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ({0}ᶜ : Set E) ≃ₕ sphere (0 : E) 1 :=
  complSingletonHomotopyEquivSphere (0 : E)

/-- Explicit definition of `TauCeti.puncturedNormedSpaceHomotopyEquivSphere`. -/
theorem puncturedNormedSpaceHomotopyEquivSphere_def (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    puncturedNormedSpaceHomotopyEquivSphere E = complSingletonHomotopyEquivSphere (0 : E) :=
  (rfl)

/-- Coerced value of `TauCeti.puncturedNormedSpaceHomotopyEquivSphere E` at `z` is the radial
normalization `‖(z : E)‖⁻¹ • (z : E)`. -/
@[simp, grind =]
theorem coe_puncturedNormedSpaceHomotopyEquivSphere_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : ({0}ᶜ : Set E)) :
    (puncturedNormedSpaceHomotopyEquivSphere E z : E) = ‖(z : E)‖⁻¹ • (z : E) := by
  simp [puncturedNormedSpaceHomotopyEquivSphere]

/-- Explicit subtype evaluation of `TauCeti.puncturedNormedSpaceHomotopyEquivSphere`. -/
theorem puncturedNormedSpaceHomotopyEquivSphere_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : ({0}ᶜ : Set E)) :
    puncturedNormedSpaceHomotopyEquivSphere E z =
      ⟨‖(z : E)‖⁻¹ • (z : E), mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp z.2))]⟩ :=
  Subtype.ext (coe_puncturedNormedSpaceHomotopyEquivSphere_apply z)

/-- Coerced value of `(TauCeti.puncturedNormedSpaceHomotopyEquivSphere E).symm` is the sphere
inclusion `z ↦ (z : E)`. -/
@[simp, grind =]
theorem coe_puncturedNormedSpaceHomotopyEquivSphere_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : sphere (0 : E) 1) :
    ((puncturedNormedSpaceHomotopyEquivSphere E).symm z : E) = (z : E) := by
  simp [puncturedNormedSpaceHomotopyEquivSphere]

/-- Explicit subtype evaluation of `(TauCeti.puncturedNormedSpaceHomotopyEquivSphere E).symm`. -/
theorem puncturedNormedSpaceHomotopyEquivSphere_symm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : sphere (0 : E) 1) :
    (puncturedNormedSpaceHomotopyEquivSphere E).symm z =
      ⟨(z : E), mem_compl_singleton_iff.mpr (ne_zero_of_mem_unit_sphere z)⟩ :=
  Subtype.ext (coe_puncturedNormedSpaceHomotopyEquivSphere_symm_apply z)

end PuncturedNormedSpace

end TauCeti

section NormedSpaceDimensionInvariance

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Topological dimension invariance of finite-dimensional real normed spaces**: any homeomorphism
`Φ : E ≃ₜ F` between finite-dimensional real normed spaces (including dimension `0`) preserves
`Module.finrank ℝ`. -/
theorem Homeomorph.finrank_eq_of_normedSpace (Φ : E ≃ₜ F) :
    Module.finrank ℝ E = Module.finrank ℝ F := by
  let Φ₀ : E ≃ₜ F := Φ.trans (Homeomorph.subRight (Φ 0))
  have hΦ₀ : Φ₀ 0 = 0 := sub_self (Φ 0)
  have hpunc (x : E) : x ∈ ({0}ᶜ : Set E) ↔ Φ₀ x ∈ ({0}ᶜ : Set F) := by
    simp only [mem_compl_singleton_iff]
    exact ⟨fun hx h0 ↦ hx (Φ₀.injective (h0.trans hΦ₀.symm)), fun hfx hx ↦ hfx (hx ▸ hΦ₀)⟩
  let Φ_punc : ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set F) := Φ₀.subtype hpunc
  let e_sphere : sphere (0 : E) 1 ≃ₕ sphere (0 : F) 1 :=
    (TauCeti.puncturedNormedSpaceHomotopyEquivSphere E).symm.trans
      (Φ_punc.toHomotopyEquiv.trans (TauCeti.puncturedNormedSpaceHomotopyEquivSphere F))
  exact e_sphere.finrank_eq_of_sphere

namespace TauCeti

/-- Two arbitrary finite-dimensional real normed spaces `E` and `F` (including dimension `0`) are
homeomorphic if and only if `Module.finrank ℝ E = Module.finrank ℝ F`. -/
theorem nonempty_homeomorph_normedSpace_iff :
    Nonempty (E ≃ₜ F) ↔ Module.finrank ℝ E = Module.finrank ℝ F :=
  ⟨fun ⟨Φ⟩ ↦ Φ.finrank_eq_of_normedSpace,
    fun hEF ↦ ⟨(ContinuousLinearEquiv.ofFinrankEq hEF).toHomeomorph⟩⟩

end TauCeti

end NormedSpaceDimensionInvariance

/-! ### 3. Nontrivial positive and negative dimension-invariance witnesses -/

namespace TauCeti

/-- Positive `[Nontrivial]` witness in dimension `2`: `EuclideanSpace ℝ (Fin 2)` ($L^2$ norm) and
`Fin 2 → ℝ` (sup norm) are homeomorphic. -/
theorem nonempty_homeomorph_euclideanSpace_fin_two_pi :
    Nonempty (EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ)) := by
  rw [nonempty_homeomorph_normedSpace_iff, finrank_euclideanSpace_fin, Module.finrank_fin_fun]

/-- Negative `[Nontrivial]` witness: `S¹` and `S²` are not homotopy equivalent. -/
theorem not_nonempty_homotopyEquiv_sphere_fin_two_three :
    ¬ Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₕ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [nonempty_homotopyEquiv_sphere_iff, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  decide

/-- Negative `[Nontrivial]` witness: `S¹` and `S²` are not homeomorphic. -/
theorem not_nonempty_homeomorph_sphere_fin_two_three :
    ¬ Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [nonempty_homeomorph_sphere_iff, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  decide

/-- Negative `[Nontrivial]` witness: `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)` are
not homeomorphic. -/
theorem not_nonempty_homeomorph_euclideanSpace_fin_two_three :
    ¬ Nonempty (EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  rw [nonempty_homeomorph_normedSpace_iff, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  decide

end TauCeti

end
