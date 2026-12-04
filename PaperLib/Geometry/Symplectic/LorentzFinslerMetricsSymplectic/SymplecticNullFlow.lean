/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Symplectic.LorentzFinslerMetricsSymplectic.CartanLiouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Symplectic Cotangent Pairing, Null-Cone Isotropy, and Conformal Null Cogeodesic Flow

This module develops the Hamiltonian and symplectic dynamics of fiberwise `2`-homogeneous
dispersion functions, mass shells, and null dispersion cones on normed linear cotangent phase
spaces `E × StrongDual ℝ E`, smooth cotangent bundles `TauCeti.CotangentBundle I M`, and general
symplectic manifolds, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Dimension-free linear cotangent Liouville pairing, mass-shell dichotomy, and scaling**:
  on `E × StrongDual ℝ E` over any real normed space `E`, `dH_z(Z(z)) = 2 * H z` and
  `λ_z(X_z) = 2 * H z` for any vector `X_z` satisfying `ι_{X_z} ω = dH_z`; strict transversality
  `λ_z(X_z) = 2 * c ≠ 0` and `X_z ≠ 0` on `{H = c}` (`c ≠ 0`); scalar vanishings, kernel inclusion
  `span{Z(z), X_z} ≤ ker(dH_z) ⊓ ker(λ_z)`, and symplectic isotropy (`IsIsotropic`) along
  `LorentzFinsler.nullCone H`; and projective scaling
  `X(q, c • p) = (c • (X(q, p)).1, c ^ 2 • (X(q, p)).2)` via Hahn–Banach weak nondegeneracy with
  rescaled cogeodesics and `[FiniteDimensional ℝ E]` `hamiltonianVectorField` corollaries.
- **Cotangent-bundle Liouville pairing and isotropic null plane on `T^*M`**:
  `λ_z(X_G(z)) = 2 * G z`, nonvanishing on non-null mass shells, and kernel inclusion plus
  symplectic isotropy of `span{Z(z), X_G(z)}` along `LorentzFinsler.nullCone G` on
  `TauCeti.CotangentBundle I M`.
- **Product Hamiltonian Leibniz rule and conformal null cogeodesic invariance**:
  `X_{f H}(z) = f(z) • X_H(z) + H(z) • X_f(z)`, reduction to `f(z) • X_H(z)` on
  `LorentzFinsler.nullCone H`, conservation of `LorentzFinsler.nullCone H` along integral curves,
  conformal reparametrization `γ ∘ τ` under differentiability of `f` along `γ ∘ τ`, separation
  witnesses for `LorentzFinsler.IsSndPosHomogeneousOn`, the globally positive `e^q` non-null
  counterexample, and the 4D optical null-cone witness.

## Main results

- `PaperLib.Geometry.Symplectic.fderiv_cotangentLiouvilleField_of_eventually`,
  `PaperLib.Geometry.Symplectic.cotangentLiouvilleForm_apply_of_hamiltonianEq`,
  `PaperLib.Geometry.Symplectic.fderiv_apply_eq_zero_of_hamiltonianEq`,
  `PaperLib.Geometry.Symplectic.span_cotangentLiouvilleField_le_ker_of_mem_nullCone`,
  `PaperLib.Geometry.Symplectic.isIsotropic_span_cotangentLiouvilleField_of_mem_nullCone`,
  `PaperLib.Geometry.Symplectic.hamiltonianEq_smul_snd_of_isSndPosHomogeneousOn`,
  `PaperLib.Geometry.Symplectic.hasDerivAt_cogeodesic_rescale_of_hamiltonianEq`.
- `PaperLib.Geometry.Symplectic.cotangentLiouvilleForm_hamiltonianVectorField_of_eventually`,
  `PaperLib.Geometry.Symplectic.liouvilleForm_hamiltonianVectorField_of_eventually`,
  `PaperLib.Geometry.Symplectic.span_vectorBundleEulerField_le_ker_of_mem_nullCone`,
  `PaperLib.Geometry.Symplectic.eval₂_symplecticForm_span_eq_zero_of_mem_nullCone`.
- `PaperLib.Geometry.Symplectic.hamiltonianVectorField_mul`,
  `PaperLib.Geometry.Symplectic.hasDerivAt_comp_conformal_of_mem_nullCone`,
  `PaperLib.Geometry.Symplectic.manifold_isMIntegralCurve_comp_conformal_nullCone`,
  `PaperLib.Geometry.Symplectic.non_null_hamiltonianVectorField_mul_ne_smul_forall`,
  `PaperLib.Geometry.Symplectic.optical_nullCone_conformal_hamiltonianVectorField`.

## References

* [J. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), 2nd ed. 2013, Springer New York,
  Ch. 22, doi:10.1007/978-1-4419-9982-5.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, Berlin, 2001, Lectures 2 and 18.
* P. Libermann and C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, D. Reidel
  Publishing Co., Dordrecht, 1987, Chapters II–III.

## Tags

symplectic geometry, cotangent bundle, Liouville form, Euler vector field, null dispersion cone,
mass shell, conformal invariance, Hamiltonian flow
-/

public section

noncomputable section

namespace PaperLib.Geometry.Symplectic

open Bundle Filter _root_.LorentzFinsler Set TauCeti
open scoped ContDiff Manifold Topology

/-! ### 1. Dimension-free linear cotangent Liouville pairing, dichotomy, and cogeodesic scaling -/

section LinearCotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Covector Euler identity on `E × StrongDual ℝ E`.** If `H` is differentiable at `z` and
`H (z.1, t • z.2) = t ^ 2 * H z` near `t = 1`, then `(fderiv ℝ (H (z.1, ·)) z.2) z.2 = 2 * H z`. -/
theorem fderiv_snd_apply_self_of_eventually {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E}
    (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    (fderiv ℝ (fun r : StrongDual ℝ E ↦ H (z.1, r)) z.2) z.2 = 2 * H z := by
  let φ : StrongDual ℝ E → ℝ := fun r ↦ H (z.1, r)
  have hφ : DifferentiableAt ℝ φ z.2 :=
    hH.comp z.2 ((differentiableAt_const z.1).prodMk differentiableAt_id)
  have hray : HasDerivAt (fun t : ℝ ↦ t • z.2) z.2 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const z.2
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (t • z.2)) (fderiv ℝ φ z.2 z.2) 1 := by
    have hφ1 : HasFDerivAt φ (fderiv ℝ φ z.2) ((1 : ℝ) • z.2) := by
      simpa only [one_smul] using hφ.hasFDerivAt
    exact hφ1.comp_hasDerivAt 1 hray
  have hrhs : HasDerivAt (fun t : ℝ ↦ t ^ 2 * H z) (2 * H z) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (H z)
  exact hcomp.unique (hrhs.congr_of_eventuallyEq heq)

/-- Conic covector Euler identity via `isSndPosHomogeneousOn_iff_forall_isPosHomogeneousOn`. -/
theorem fderiv_snd_apply_self_of_isSndPosHomogeneousOn {H : E × StrongDual ℝ E → ℝ}
    {U : Set (E × StrongDual ℝ E)} {z : E × StrongDual ℝ E}
    (hhom : IsSndPosHomogeneousOn 2 U H) (hz : z ∈ U) (hH : DifferentiableAt ℝ H z) :
    (fderiv ℝ (fun r : StrongDual ℝ E ↦ H (z.1, r)) z.2) z.2 = 2 * H z :=
  (isSndPosHomogeneousOn_iff_forall_isPosHomogeneousOn.mp hhom z.1).fderiv_apply_self_real hz
    (hH.comp z.2 ((differentiableAt_const z.1).prodMk differentiableAt_id))

/-- At any differentiable `z : E × StrongDual ℝ E`, `fderiv ℝ H z (cotangentLiouvilleField z)`
equals `(fderiv ℝ (H (z.1, ·)) z.2) z.2`. -/
theorem fderiv_cotangentLiouvilleField_eq_fderiv_snd {H : E × StrongDual ℝ E → ℝ}
    {z : E × StrongDual ℝ E} (hH : DifferentiableAt ℝ H z) :
    fderiv ℝ H z (cotangentLiouvilleField z) =
      (fderiv ℝ (fun r : StrongDual ℝ E ↦ H (z.1, r)) z.2) z.2 := by
  rw [cotangentLiouvilleField_apply]
  have hinr : HasFDerivAt (fun r : StrongDual ℝ E ↦ (z.1, r))
      (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact (DFunLike.congr_fun (hH.hasFDerivAt.comp z.2 hinr).fderiv z.2).symm

/-- **Dimension-free radial Euler identity:**
`fderiv ℝ H z (cotangentLiouvilleField z) = 2 * H z`. -/
theorem fderiv_cotangentLiouvilleField_of_eventually {H : E × StrongDual ℝ E → ℝ}
    {z : E × StrongDual ℝ E} (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    fderiv ℝ H z (cotangentLiouvilleField z) = 2 * H z := by
  rw [fderiv_cotangentLiouvilleField_eq_fderiv_snd hH, fderiv_snd_apply_self_of_eventually hH heq]

/-- Conic dimension-free radial Euler identity under `IsSndPosHomogeneousOn 2 U H`. -/
theorem fderiv_cotangentLiouvilleField_of_isSndPosHomogeneousOn {H : E × StrongDual ℝ E → ℝ}
    {U : Set (E × StrongDual ℝ E)} {z : E × StrongDual ℝ E}
    (hhom : IsSndPosHomogeneousOn 2 U H) (hz : z ∈ U) (hH : DifferentiableAt ℝ H z) :
    fderiv ℝ H z (cotangentLiouvilleField z) = 2 * H z := by
  rw [fderiv_cotangentLiouvilleField_eq_fderiv_snd hH,
    fderiv_snd_apply_self_of_isSndPosHomogeneousOn hhom hz hH]

/-- For any `X_z : E × StrongDual ℝ E` satisfying `∀ w, ω(X_z, w) = dH_z(w)`,
`cotangentLiouvilleForm z ![X_z] = fderiv ℝ H z (cotangentLiouvilleField z)`. -/
theorem cotangentLiouvilleForm_apply_eq_fderiv_euler_of_hamiltonianEq {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E}
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    cotangentLiouvilleForm z ![X_z] = fderiv ℝ H z (cotangentLiouvilleField z) := by
  have h := hX (cotangentLiouvilleField z)
  rw [strongDualCotangentSymplecticForm_apply, cotangentLiouvilleField_apply,
    map_zero, sub_zero] at h
  rwa [cotangentLiouvilleForm_apply, Matrix.cons_val_zero, cotangentLiouvilleField_apply]

/-- **Dimension-free linear cotangent Liouville--Hamiltonian identity:** for any `X_z` satisfying
`∀ w, ω(X_z, w) = dH_z(w)`, `cotangentLiouvilleForm z ![X_z] = 2 * H z`. -/
theorem cotangentLiouvilleForm_apply_of_hamiltonianEq {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E} (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z)
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    cotangentLiouvilleForm z ![X_z] = 2 * H z :=
  (cotangentLiouvilleForm_apply_eq_fderiv_euler_of_hamiltonianEq hX).trans
    (fderiv_cotangentLiouvilleField_of_eventually hH heq)

/-- Conic dimension-free linear cotangent Liouville--Hamiltonian identity. -/
theorem cotangentLiouvilleForm_apply_of_isSndPosHomogeneousOn {H : E × StrongDual ℝ E → ℝ}
    {U : Set (E × StrongDual ℝ E)} {z X_z : E × StrongDual ℝ E}
    (hhom : IsSndPosHomogeneousOn 2 U H) (hz : z ∈ U) (hH : DifferentiableAt ℝ H z)
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    cotangentLiouvilleForm z ![X_z] = 2 * H z :=
  cotangentLiouvilleForm_apply_of_hamiltonianEq hH
    (by simpa only [Real.rpow_two] using hhom.eventually_nhds_one hz) hX

/-- Along `massShell c H` on `E × StrongDual ℝ E`, `λ_z(X_z) = 2 * c`. -/
theorem cotangentLiouvilleForm_apply_of_mem_massShell {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E} {c : ℝ} (hz : z ∈ massShell c H) (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z)
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    cotangentLiouvilleForm z ![X_z] = 2 * c := by
  rw [cotangentLiouvilleForm_apply_of_hamiltonianEq hH heq hX, mem_massShell_iff.mp hz]

/-- On any non-null mass shell `massShell c H` (`c ≠ 0`) in `E × StrongDual ℝ E`, `λ_z(X_z) ≠ 0`. -/
theorem cotangentLiouvilleForm_apply_ne_zero_of_mem_massShell {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E} {c : ℝ} (hc : c ≠ 0) (hz : z ∈ massShell c H)
    (hH : DifferentiableAt ℝ H z) (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z)
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    cotangentLiouvilleForm z ![X_z] ≠ 0 :=
  cotangentLiouvilleForm_apply_of_mem_massShell hz hH heq hX ▸ mul_ne_zero two_ne_zero hc

/-- On any non-null mass shell `massShell c H` (`c ≠ 0`) in `E × StrongDual ℝ E`, `X_z ≠ 0`. -/
theorem hamiltonianEq_ne_zero_of_mem_massShell {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E} {c : ℝ} (hc : c ≠ 0) (hz : z ∈ massShell c H)
    (hH : DifferentiableAt ℝ H z) (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z)
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    X_z ≠ 0 := by
  intro hzero
  apply cotangentLiouvilleForm_apply_ne_zero_of_mem_massShell hc hz hH heq hX
  rw [cotangentLiouvilleForm_apply, Matrix.cons_val_zero, hzero, Prod.fst_zero, map_zero]

/-- Along `nullCone H` on `E × StrongDual ℝ E`, `λ_z(X_z) = 0`. -/
theorem cotangentLiouvilleForm_apply_of_mem_nullCone {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E} (hz : z ∈ nullCone H) (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z)
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    cotangentLiouvilleForm z ![X_z] = 0 := by
  rw [cotangentLiouvilleForm_apply_of_hamiltonianEq hH heq hX, mem_nullCone_iff.mp hz, mul_zero]

/-- Along `nullCone H` on `E × StrongDual ℝ E`, `fderiv ℝ H z (cotangentLiouvilleField z) = 0`. -/
theorem fderiv_cotangentLiouvilleField_eq_zero_of_mem_nullCone {H : E × StrongDual ℝ E → ℝ}
    {z : E × StrongDual ℝ E} (hz : z ∈ nullCone H) (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    fderiv ℝ H z (cotangentLiouvilleField z) = 0 := by
  rw [fderiv_cotangentLiouvilleField_of_eventually hH heq, mem_nullCone_iff.mp hz, mul_zero]

/-- Any vector `X_z` satisfying `∀ w, ω(X_z, w) = dH_z(w)` annihilates `fderiv ℝ H z`. -/
theorem fderiv_apply_eq_zero_of_hamiltonianEq {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E}
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    fderiv ℝ H z X_z = 0 := by
  rw [← hX X_z, (strongDualCotangentSymplecticForm (V := E)).self_eq_zero]

/-- Along `nullCone H` on `E × StrongDual ℝ E`, `ω(Z(z), X_z) = 0`. -/
theorem strongDualCotangentSymplecticForm_euler_of_mem_nullCone {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E} (hz : z ∈ nullCone H) (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z)
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    strongDualCotangentSymplecticForm (cotangentLiouvilleField z) X_z = 0 := by
  rw [strongDualCotangentSymplecticForm_cotangentLiouvilleField, neg_eq_zero]
  have hfun : (fun _ : Fin 1 ↦ X_z) = ![X_z] := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  exact hfun ▸ cotangentLiouvilleForm_apply_of_mem_nullCone hz hH heq hX

/-- **Dimension-free null-cone kernel inclusion on `E × StrongDual ℝ E`:**
`span ℝ {Z(z), X_z} ≤ ker(dH_z) ⊓ ker(λ_z)` at every `z ∈ nullCone H`. -/
theorem span_cotangentLiouvilleField_le_ker_of_mem_nullCone {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E} (hz : z ∈ nullCone H) (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z)
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    Submodule.span ℝ {cotangentLiouvilleField z, X_z} ≤
      LinearMap.ker (fderiv ℝ H z).toLinearMap ⊓
        LinearMap.ker (z.2.comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E))).toLinearMap := by
  rw [Submodule.span_le, insert_subset_iff, singleton_subset_iff]
  refine ⟨⟨fderiv_cotangentLiouvilleField_eq_zero_of_mem_nullCone hz hH heq, ?_⟩,
    ⟨fderiv_apply_eq_zero_of_hamiltonianEq hX, ?_⟩⟩
  · simp [cotangentLiouvilleField_apply]
  · simpa [cotangentLiouvilleForm_apply] using
      cotangentLiouvilleForm_apply_of_mem_nullCone hz hH heq hX

/-- **Dimension-free symplectic isotropy on `E × StrongDual ℝ E`:** at any `z ∈ nullCone H`,
`span ℝ {Z(z), X_z}` is isotropic for `strongDualCotangentSymplecticForm`. -/
theorem isIsotropic_span_cotangentLiouvilleField_of_mem_nullCone {H : E × StrongDual ℝ E → ℝ}
    {z X_z : E × StrongDual ℝ E} (hz : z ∈ nullCone H) (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z)
    (hX : ∀ w, strongDualCotangentSymplecticForm X_z w = fderiv ℝ H z w) :
    (strongDualCotangentSymplecticForm (V := E)).IsIsotropic
      (Submodule.span ℝ {cotangentLiouvilleField z, X_z}) := by
  let symp := strongDualCotangentSymplecticForm (V := E)
  have hZX := strongDualCotangentSymplecticForm_euler_of_mem_nullCone hz hH heq hX
  rw [SymplecticForm.isIsotropic_span_iff]
  rintro u (rfl | rfl) v (rfl | rfl)
  · exact symp.self_eq_zero _
  · exact hZX
  · linarith [symp.neg_eq u (cotangentLiouvilleField z)]
  · exact symp.self_eq_zero _

private def covectorScaleCLM (c : ℝ) : (E × StrongDual ℝ E) →L[ℝ] (E × StrongDual ℝ E) :=
  (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).prod
    (c • ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))

@[simp]
private theorem covectorScaleCLM_apply (c : ℝ) (z : E × StrongDual ℝ E) :
    covectorScaleCLM c z = (z.1, c • z.2) := rfl

/-- **Dimension-free projective scaling of linear cotangent Hamiltonian vector fields.** On an open
covector-conic set `W ⊆ E × StrongDual ℝ E` where `H` is differentiable and `2`-homogeneous in the
covector factor, any vector field `X` satisfying Hamilton's equation on `W` scales by
`X(q, c • p) = (c • (X(q, p)).1, c ^ 2 • (X(q, p)).2)` for `(q, p) ∈ W` and `0 < c`, uniquely
determined via Hahn–Banach weak nondegeneracy. -/
theorem hamiltonianEq_smul_snd_of_isSndPosHomogeneousOn
    {W : Set (E × StrongDual ℝ E)} (hW : IsOpen W)
    (hcone : ∀ z ∈ W, ∀ c : ℝ, 0 < c → (z.1, c • z.2) ∈ W)
    {H : E × StrongDual ℝ E → ℝ} (hhom : IsSndPosHomogeneousOn 2 W H)
    (hdiff : DifferentiableOn ℝ H W) {X : E × StrongDual ℝ E → E × StrongDual ℝ E}
    (hX : ∀ z ∈ W, ∀ w, strongDualCotangentSymplecticForm (X z) w = fderiv ℝ H z w)
    {q : E} {p : StrongDual ℝ E} (hz : (q, p) ∈ W) {c : ℝ} (hc : 0 < c) :
    X (q, c • p) = (c • (X (q, p)).1, c ^ 2 • (X (q, p)).2) := by
  let S : (E × StrongDual ℝ E) →L[ℝ] (E × StrongDual ℝ E) := covectorScaleCLM c
  have hz_diff : DifferentiableAt ℝ H (q, p) := (hdiff (q, p) hz).differentiableAt (hW.mem_nhds hz)
  have hcz : (q, c • p) ∈ W := hcone (q, p) hz c hc
  have hcz_diff : DifferentiableAt ℝ H (q, c • p) :=
    (hdiff (q, c • p) hcz).differentiableAt (hW.mem_nhds hcz)
  have hev : (H ∘ S) =ᶠ[𝓝 (q, p)] fun y ↦ c ^ 2 * H y := by
    filter_upwards [hW.mem_nhds hz] with y hy
    simpa [S, Real.rpow_two] using hhom hy hc
  have hfderiv_eq : (fderiv ℝ H (q, c • p)).comp S = c ^ 2 • fderiv ℝ H (q, p) :=
    (hcz_diff.hasFDerivAt.comp (q, p) S.hasFDerivAt).unique
      ((hz_diff.hasFDerivAt.const_mul (c ^ 2)).congr_of_eventuallyEq hev)
  refine sub_eq_zero.mp ((strongDualCotangentSymplecticForm (V := E)).nondegenerate.1 _ ?_)
  rintro ⟨δq, β⟩
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]
  change strongDualCotangentSymplecticForm (X (q, c • p)) (δq, β) =
    strongDualCotangentSymplecticForm (c • (X (q, p)).1, c ^ 2 • (X (q, p)).2) (δq, β)
  rw [hX (q, c • p) hcz (δq, β)]
  have hβ := DFunLike.congr_fun hfderiv_eq (δq, c⁻¹ • β)
  have hS : S (δq, c⁻¹ • β) = (δq, β) := by simp [S, smul_inv_smul₀ hc.ne']
  rw [ContinuousLinearMap.comp_apply, hS, smul_apply, smul_eq_mul,
    ← hX (q, p) hz (δq, c⁻¹ • β)] at hβ
  simp only [hβ, strongDualCotangentSymplecticForm_apply, smul_apply, map_smul, smul_eq_mul]
  field_simp [hc.ne']

/-- **Dimension-free projective cogeodesic rescaling.** If `γ` is an integral curve of `X` in `W`,
then `s ↦ ((γ (c * s)).1, c • (γ (c * s)).2)` is again an integral curve of `X` for `c > 0`. -/
theorem hasDerivAt_cogeodesic_rescale_of_hamiltonianEq
    {W : Set (E × StrongDual ℝ E)} (hW : IsOpen W)
    (hcone : ∀ z ∈ W, ∀ c : ℝ, 0 < c → (z.1, c • z.2) ∈ W)
    {H : E × StrongDual ℝ E → ℝ} (hhom : IsSndPosHomogeneousOn 2 W H)
    (hdiff : DifferentiableOn ℝ H W) {X : E × StrongDual ℝ E → E × StrongDual ℝ E}
    (hX : ∀ z ∈ W, ∀ w, strongDualCotangentSymplecticForm (X z) w = fderiv ℝ H z w)
    {γ : ℝ → E × StrongDual ℝ E} (hγ : ∀ t, γ t ∈ W ∧ HasDerivAt γ (X (γ t)) t)
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun s ↦ ((γ (c * s)).1, c • (γ (c * s)).2))
      (X ((γ (c * t)).1, c • (γ (c * t)).2)) t := by
  let S : (E × StrongDual ℝ E) →L[ℝ] (E × StrongDual ℝ E) := covectorScaleCLM c
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  have hS := S.hasFDerivAt.comp_hasDerivAt t ((hγ (c * t)).2.scomp t hlin)
  have hval : S (c • X (γ (c * t))) = X ((γ (c * t)).1, c • (γ (c * t)).2) := by
    rw [hamiltonianEq_smul_snd_of_isSndPosHomogeneousOn hW hcone hhom hdiff hX (hγ (c * t)).1 hc]
    ext <;> simp [S, sq, mul_smul]
  rwa [hval] at hS

/-! ### 2. Finite-dimensional linear cotangent `hamiltonianVectorField` corollaries -/

section FiniteDimensionalLinear

variable [FiniteDimensional ℝ E]

/-- Pairing `cotangentLiouvilleForm z` with `X_H(z)` equals `fderiv ℝ H z (Z z)`. -/
theorem cotangentLiouvilleForm_hamiltonianVectorField_eq_fderiv_euler (H : E × StrongDual ℝ E → ℝ)
    (z : E × StrongDual ℝ E) :
    cotangentLiouvilleForm z
      ![(strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z] =
        fderiv ℝ H z (cotangentLiouvilleField z) :=
  cotangentLiouvilleForm_apply_eq_fderiv_euler_of_hamiltonianEq
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- When `H` is differentiable at `z`, `λ_z(X_H(z)) = (fderiv ℝ (H (z.1, ·)) z.2) z.2`. -/
theorem cotangentLiouvilleForm_hamiltonianVectorField_eq_fderiv_snd
    {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E} (hH : DifferentiableAt ℝ H z) :
    cotangentLiouvilleForm z
      ![(strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z] =
      (fderiv ℝ (fun r : StrongDual ℝ E ↦ H (z.1, r)) z.2) z.2 :=
  (cotangentLiouvilleForm_hamiltonianVectorField_eq_fderiv_euler H z).trans
    (fderiv_cotangentLiouvilleField_eq_fderiv_snd hH)

/-- **Finite-dimensional linear cotangent identity:** `λ_z(X_H(z)) = 2 * H z`. -/
theorem cotangentLiouvilleForm_hamiltonianVectorField_of_eventually
    {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E} (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    cotangentLiouvilleForm z
      ![(strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z] = 2 * H z :=
  cotangentLiouvilleForm_apply_of_hamiltonianEq hH heq
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- Conic finite-dimensional linear cotangent Liouville--Hamiltonian identity. -/
theorem cotangentLiouvilleForm_hamiltonianVectorField_of_isSndPosHomogeneousOn
    {H : E × StrongDual ℝ E → ℝ} {U : Set (E × StrongDual ℝ E)} {z : E × StrongDual ℝ E}
    (hhom : IsSndPosHomogeneousOn 2 U H) (hz : z ∈ U) (hH : DifferentiableAt ℝ H z) :
    cotangentLiouvilleForm z
      ![(strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z] = 2 * H z :=
  cotangentLiouvilleForm_apply_of_isSndPosHomogeneousOn hhom hz hH
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- Along `massShell c H` on finite-dimensional `E × StrongDual ℝ E`, `λ_z(X_H(z)) = 2 * c`. -/
theorem cotangentLiouvilleForm_hamiltonianVectorField_of_mem_massShell
    {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E} {c : ℝ} (hz : z ∈ massShell c H)
    (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    cotangentLiouvilleForm z
      ![(strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z] = 2 * c :=
  cotangentLiouvilleForm_apply_of_mem_massShell hz hH heq
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- On any non-null mass shell `massShell c H` (`c ≠ 0`), `λ_z(X_H(z)) ≠ 0`. -/
theorem cotangentLiouvilleForm_hamiltonianVectorField_ne_zero_of_mem_massShell
    {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E} {c : ℝ} (hc : c ≠ 0)
    (hz : z ∈ massShell c H) (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    cotangentLiouvilleForm z
      ![(strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z] ≠ 0 :=
  cotangentLiouvilleForm_apply_ne_zero_of_mem_massShell hc hz hH heq
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- On any non-null mass shell `massShell c H` (`c ≠ 0`), `X_H(z) ≠ 0`. -/
theorem linear_hamiltonianVectorField_ne_zero_of_mem_massShell
    {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E} {c : ℝ} (hc : c ≠ 0)
    (hz : z ∈ massShell c H) (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z ≠ 0 :=
  hamiltonianEq_ne_zero_of_mem_massShell hc hz hH heq
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- Along `nullCone H` on finite-dimensional `E × StrongDual ℝ E`, `λ_z(X_H(z)) = 0`. -/
theorem cotangentLiouvilleForm_hamiltonianVectorField_of_mem_nullCone
    {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E} (hz : z ∈ nullCone H)
    (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    cotangentLiouvilleForm z
      ![(strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z] = 0 :=
  cotangentLiouvilleForm_apply_of_mem_nullCone hz hH heq
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- On finite-dimensional `E × StrongDual ℝ E`, `fderiv ℝ H z (X_H(z)) = 0` everywhere. -/
theorem fderiv_apply_hamiltonianVectorField_eq_zero
    (H : E × StrongDual ℝ E → ℝ) (z : E × StrongDual ℝ E) :
    fderiv ℝ H z ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z) = 0 :=
  (strongDualCotangentSymplecticForm (V := E)).fderiv_apply_hamiltonianVectorField H z

/-- Symplectic orthogonality of `Z(z)` and `X_H(z)` along `nullCone H` in finite dimensions. -/
theorem strongDualCotangentSymplecticForm_euler_hamiltonian_of_mem_nullCone
    {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E} (hz : z ∈ nullCone H)
    (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    strongDualCotangentSymplecticForm (cotangentLiouvilleField z)
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z) = 0 :=
  strongDualCotangentSymplecticForm_euler_of_mem_nullCone hz hH heq
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- Kernel inclusion `span ℝ {Z(z), X_H(z)} ≤ ker(dH_z) ⊓ ker(λ_z)` on `nullCone H`. -/
theorem span_cotangentLiouvilleField_hamiltonianVectorField_le_ker_of_mem_nullCone
    {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E} (hz : z ∈ nullCone H)
    (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    Submodule.span ℝ
        {cotangentLiouvilleField z,
          (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z} ≤
      LinearMap.ker (fderiv ℝ H z).toLinearMap ⊓
        LinearMap.ker (z.2.comp (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E))).toLinearMap :=
  span_cotangentLiouvilleField_le_ker_of_mem_nullCone hz hH heq
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- Symplectic isotropy of `span ℝ {Z(z), X_H(z)}` along `nullCone H` in finite dimensions. -/
theorem isIsotropic_span_cotangentLiouvilleField_hamiltonianVectorField_of_mem_nullCone
    {H : E × StrongDual ℝ E → ℝ} {z : E × StrongDual ℝ E} (hz : z ∈ nullCone H)
    (hH : DifferentiableAt ℝ H z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ 2 * H z) :
    (strongDualCotangentSymplecticForm (V := E)).IsIsotropic
      (Submodule.span ℝ
        {cotangentLiouvilleField z,
          (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H z}) :=
  isIsotropic_span_cotangentLiouvilleField_of_mem_nullCone hz hH heq
    ((strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)

/-- **Projective scaling of `hamiltonianVectorField` in finite dimensions.** -/
theorem hamiltonianVectorField_smul_snd_of_isSndPosHomogeneousOn
    {U : Set (E × StrongDual ℝ E)} (hU : IsOpen U)
    (hcone : ∀ z ∈ U, ∀ c : ℝ, 0 < c → (z.1, c • z.2) ∈ U)
    {H : E × StrongDual ℝ E → ℝ} (hhom : IsSndPosHomogeneousOn 2 U H)
    (hdiff : DifferentiableOn ℝ H U) {q : E} {p : StrongDual ℝ E} (hz : (q, p) ∈ U)
    {c : ℝ} (hc : 0 < c) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (q, c • p) =
      (c • ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (q, p)).1,
        c ^ 2 • ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (q, p)).2) :=
  hamiltonianEq_smul_snd_of_isSndPosHomogeneousOn hU hcone hhom hdiff
    (fun z _ ↦ (strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z) hz hc

/-- **Projective cogeodesic rescaling** for `hamiltonianVectorField` in finite dimensions. -/
theorem hasDerivAt_cogeodesic_rescale {U : Set (E × StrongDual ℝ E)} (hU : IsOpen U)
    (hcone : ∀ z ∈ U, ∀ c : ℝ, 0 < c → (z.1, c • z.2) ∈ U)
    {H : E × StrongDual ℝ E → ℝ} (hhom : IsSndPosHomogeneousOn 2 U H)
    (hdiff : DifferentiableOn ℝ H U) {γ : ℝ → E × StrongDual ℝ E}
    (hγ : ∀ t, γ t ∈ U ∧
      HasDerivAt γ
        ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H (γ t)) t)
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun s ↦ ((γ (c * s)).1, c • (γ (c * s)).2))
      ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField H
        ((γ (c * t)).1, c • (γ (c * t)).2)) t :=
  hasDerivAt_cogeodesic_rescale_of_hamiltonianEq hU hcone hhom hdiff
    (fun z _ ↦ (strongDualCotangentSymplecticForm (V := E)).apply_hamiltonianVectorField H z)
    hγ hc t

end FiniteDimensionalLinear

end LinearCotangent

/-! ### 3. Cotangent-bundle Liouville pairing and isotropic null plane on `CotangentBundle I M` -/

section CotangentBundleManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Euler identity on `CotangentBundle I M`:** `dG_z(Z z) = 2 * G z`. -/
theorem mvfderiv_cotangent_vectorBundleEulerField_of_eventually
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M}
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) G z (vectorBundleEulerField I z) = 2 * G z :=
  mvfderiv_vectorBundleEulerField_of_eventually hG (by simpa only [Real.rpow_two] using heq)

/-- Global `IsFiberHomogeneous 2` Euler identity on `CotangentBundle I M`. -/
theorem mvfderiv_cotangent_vectorBundleEulerField_of_isFiberHomogeneous
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} (hhom : IsFiberHomogeneous 2 G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) G z (vectorBundleEulerField I z) = 2 * G z :=
  mvfderiv_vectorBundleEulerField_of_eventually hG (hhom.eventually_nhds_one z)

/-- Along `nullCone G` on `CotangentBundle I M`, `mvfderiv _ G z (Z z) = 0`. -/
theorem mvfderiv_vectorBundleEulerField_eq_zero_of_mem_nullCone
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} (hz : z ∈ nullCone G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) G z (vectorBundleEulerField I z) = 0 := by
  simp [mvfderiv_cotangent_vectorBundleEulerField_of_eventually hG heq, mem_nullCone_iff.mp hz]

variable [FiniteDimensional ℝ E]

/-- On `CotangentBundle I M`, `λ_z(X_G(z)) = mvfderiv _ G z (vectorBundleEulerField I z)`. -/
theorem liouvilleForm_hamiltonianVectorField_eq_mvfderiv
    (G : CotangentBundle I M → ℝ) (z : CotangentBundle I M) :
    (CotangentBundle.liouvilleForm I M).1 z
      ![(CotangentBundle.symplecticForm I M).hamiltonianVectorField G z] =
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) G z (vectorBundleEulerField I z) := by
  have hint := congrFun
    (CotangentBundle.symplecticForm_interior_vectorBundleEulerField (I := I) (M := M)) z
  have heval := congrArg
    (fun α ↦ α ![(CotangentBundle.symplecticForm I M).hamiltonianVectorField G z]) hint
  simp only [RoughForm.interior_apply, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply] at heval
  have hswap := SmoothBundleForm.eval₂_swap
    (CotangentBundle.symplecticForm I M) z (vectorBundleEulerField I z)
    ((CotangentBundle.symplecticForm I M).hamiltonianVectorField G z)
  rw [SmoothBundleForm.eval₂_apply,
    (CotangentBundle.isSymplectic_symplecticForm
      (I := I) (M := M)).isNondegenerate.eval₂_hamiltonianVectorField] at hswap
  change (CotangentBundle.symplecticForm I M).1 z _ = _ at hswap
  linarith

/-- **Cotangent-bundle Liouville--Hamiltonian identity:** `λ_z(X_G(z)) = 2 * G z`. -/
theorem liouvilleForm_hamiltonianVectorField_of_eventually
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M}
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z) :
    (CotangentBundle.liouvilleForm I M).1 z
      ![(CotangentBundle.symplecticForm I M).hamiltonianVectorField G z] = 2 * G z := by
  rw [liouvilleForm_hamiltonianVectorField_eq_mvfderiv,
    mvfderiv_cotangent_vectorBundleEulerField_of_eventually hG heq]

/-- Global `2`-homogeneous cotangent-bundle Liouville--Hamiltonian identity. -/
theorem liouvilleForm_hamiltonianVectorField_of_isFiberHomogeneous
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} (hhom : IsFiberHomogeneous 2 G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z) :
    (CotangentBundle.liouvilleForm I M).1 z
      ![(CotangentBundle.symplecticForm I M).hamiltonianVectorField G z] = 2 * G z :=
  liouvilleForm_hamiltonianVectorField_of_eventually hG
    (by simpa only [Real.rpow_two] using hhom.eventually_nhds_one z)

/-- Conic `2`-homogeneous cotangent-bundle Liouville--Hamiltonian identity on `A`. -/
theorem liouvilleForm_hamiltonianVectorField_of_isFiberHomogeneousOn
    {G : CotangentBundle I M → ℝ} {A : Set (CotangentBundle I M)}
    {z : CotangentBundle I M} (hhom : IsFiberHomogeneousOn 2 A G) (hz : z ∈ A)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z) :
    (CotangentBundle.liouvilleForm I M).1 z
      ![(CotangentBundle.symplecticForm I M).hamiltonianVectorField G z] = 2 * G z :=
  liouvilleForm_hamiltonianVectorField_of_eventually hG
    (by simpa only [Real.rpow_two] using hhom.eventually_nhds_one hz)

/-- Along `massShell c G` on `CotangentBundle I M`, `λ_z(X_G(z)) = 2 * c`. -/
theorem liouvilleForm_hamiltonianVectorField_of_mem_massShell
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} {c : ℝ} (hz : z ∈ massShell c G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z) :
    (CotangentBundle.liouvilleForm I M).1 z
      ![(CotangentBundle.symplecticForm I M).hamiltonianVectorField G z] = 2 * c := by
  rw [liouvilleForm_hamiltonianVectorField_of_eventually hG heq, mem_massShell_iff.mp hz]

/-- On `massShell c G` (`c ≠ 0`) in `CotangentBundle I M`, `λ_z(X_G(z)) ≠ 0`. -/
theorem liouvilleForm_hamiltonianVectorField_ne_zero_of_mem_massShell
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} {c : ℝ} (hc : c ≠ 0)
    (hz : z ∈ massShell c G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z) :
    (CotangentBundle.liouvilleForm I M).1 z
      ![(CotangentBundle.symplecticForm I M).hamiltonianVectorField G z] ≠ 0 :=
  liouvilleForm_hamiltonianVectorField_of_mem_massShell hz hG heq ▸ mul_ne_zero two_ne_zero hc

/-- On any non-null mass shell `massShell c G` (`c ≠ 0`) in `CotangentBundle I M`, `X_G(z) ≠ 0`. -/
theorem cotangent_hamiltonianVectorField_ne_zero_of_mem_massShell
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} {c : ℝ} (hc : c ≠ 0)
    (hz : z ∈ massShell c G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z) :
    (CotangentBundle.symplecticForm I M).hamiltonianVectorField G z ≠ 0 := by
  intro hzero
  apply liouvilleForm_hamiltonianVectorField_ne_zero_of_mem_massShell hc hz hG heq
  rw [CotangentBundle.liouvilleForm_apply, Matrix.cons_val_zero, hzero, map_zero, map_zero]

/-- Along `nullCone G` on `CotangentBundle I M`, `λ_z(X_G(z)) = 0`. -/
theorem liouvilleForm_hamiltonianVectorField_of_mem_nullCone
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} (hz : z ∈ nullCone G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z) :
    (CotangentBundle.liouvilleForm I M).1 z
      ![(CotangentBundle.symplecticForm I M).hamiltonianVectorField G z] = 0 := by
  simp [liouvilleForm_hamiltonianVectorField_of_eventually hG heq, mem_nullCone_iff.mp hz]

/-- On `CotangentBundle I M`, `X_G(z)` annihilates `mvfderiv _ G z` everywhere. -/
theorem mvfderiv_cotangent_hamiltonianVectorField_eq_zero
    (G : CotangentBundle I M → ℝ) (z : CotangentBundle I M) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) G z
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField G z) = 0 :=
  ((CotangentBundle.isSymplectic_symplecticForm
    (I := I) (M := M)).isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField G
    ).mvfderiv_apply_self z

/-- **Symplectic orthogonality of the Euler and Hamiltonian fields on `nullCone G`.** -/
theorem eval₂_symplecticForm_euler_hamiltonian_of_mem_nullCone
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} (hz : z ∈ nullCone G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z) :
    SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I M) z
      (vectorBundleEulerField I z)
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField G z) = 0 := by
  rw [SmoothBundleForm.eval₂_swap,
    (CotangentBundle.isSymplectic_symplecticForm
      (I := I) (M := M)).isNondegenerate.eval₂_hamiltonianVectorField,
    mvfderiv_vectorBundleEulerField_eq_zero_of_mem_nullCone hz hG heq, neg_zero]

/-- **Manifold null-cone kernel inclusion on `CotangentBundle I M`:**
`span ℝ {Z(z), X_G(z)} ≤ ker(dG_z) ⊓ ker(λ_z)` at every `z ∈ nullCone G`. -/
theorem span_vectorBundleEulerField_le_ker_of_mem_nullCone
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} (hz : z ∈ nullCone G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z) :
    Submodule.span ℝ
        {vectorBundleEulerField I z,
          (CotangentBundle.symplecticForm I M).hamiltonianVectorField G z} ≤
      LinearMap.ker (mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) G z).toLinearMap ⊓
        RoughForm.ker (CotangentBundle.liouvilleForm I M).1 z := by
  rw [Submodule.span_le, insert_subset_iff, singleton_subset_iff]
  refine ⟨⟨mvfderiv_vectorBundleEulerField_eq_zero_of_mem_nullCone hz hG heq, ?_⟩,
    ⟨mvfderiv_cotangent_hamiltonianVectorField_eq_zero G z, ?_⟩⟩
  · rw [SetLike.mem_coe, RoughForm.mem_ker, CotangentBundle.liouvilleForm_apply,
      Matrix.cons_val_zero, mfderiv_proj_vectorBundleEulerField, map_zero]
  · rw [SetLike.mem_coe, RoughForm.mem_ker]
    exact liouvilleForm_hamiltonianVectorField_of_mem_nullCone hz hG heq

/-- **Manifold symplectic isotropy on `CotangentBundle I M`:** at any `z ∈ nullCone G`, the
canonical symplectic form vanishes identically on `span ℝ {Z(z), X_G(z)}`. -/
theorem eval₂_symplecticForm_span_eq_zero_of_mem_nullCone
    {G : CotangentBundle I M → ℝ} {z : CotangentBundle I M} (hz : z ∈ nullCone G)
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ 2 * G z)
    {u v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z}
    (hu : u ∈ Submodule.span ℝ
      {vectorBundleEulerField I z,
        (CotangentBundle.symplecticForm I M).hamiltonianVectorField G z})
    (hv : v ∈ Submodule.span ℝ
      {vectorBundleEulerField I z,
        (CotangentBundle.symplecticForm I M).hamiltonianVectorField G z}) :
    SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I M) z u v = 0 := by
  obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hu
  obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hv
  have hZX := eval₂_symplecticForm_euler_hamiltonian_of_mem_nullCone hz hG heq
  have hXZ : SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I M) z
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField G z)
      (vectorBundleEulerField I z) = 0 := by rw [SmoothBundleForm.eval₂_swap, hZX, neg_zero]
  simp only [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
    SmoothBundleForm.eval₂_self, hZX, hXZ, smul_zero, add_zero]

end CotangentBundleManifold

/-! ### 4. Product Hamiltonian Leibniz rule, conformal null invariance, and witnesses -/

section ConformalNullInvarianceAndWitnesses

section SymplecticVectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Product Hamiltonian Leibniz rule:** `X_{f H}(z) = f(z) • X_H(z) + H(z) • X_f(z)`. -/
theorem hamiltonianVectorField_mul (ω₀ : SymplecticForm V) {f H : V → ℝ} {z : V}
    (hf : DifferentiableAt ℝ f z) (hH : DifferentiableAt ℝ H z) :
    ω₀.hamiltonianVectorField (fun y ↦ f y * H y) z =
      f z • ω₀.hamiltonianVectorField H z + H z • ω₀.hamiltonianVectorField f z := by
  rw [eq_comm, ω₀.eq_hamiltonianVectorField_iff, fderiv_fun_mul hf hH]
  intro v; simp [map_add, map_smul]

/-- **Collinearity of conformal Hamiltonian vector fields along `nullCone H`:**
`X_{f H}(z) = f(z) • X_H(z)` whenever `z ∈ nullCone H` and `f`, `H` are differentiable at `z`. -/
theorem hamiltonianVectorField_mul_of_mem_nullCone (ω₀ : SymplecticForm V) {f H : V → ℝ} {z : V}
    (hz : z ∈ nullCone H) (hf : DifferentiableAt ℝ f z)
    (hH : DifferentiableAt ℝ H z) :
    ω₀.hamiltonianVectorField (fun y ↦ f y * H y) z = f z • ω₀.hamiltonianVectorField H z := by
  rw [hamiltonianVectorField_mul ω₀ hf hH, mem_nullCone_iff.mp hz, zero_smul, add_zero]

/-- **Invariance of `nullCone H` along Hamiltonian integral curves.** -/
theorem mem_nullCone_of_hasDerivAt_hamiltonianVectorField (ω₀ : SymplecticForm V) {H : V → ℝ}
    {γ : ℝ → V} {t₀ : ℝ}
    (hγ : ∀ t, HasDerivAt γ (ω₀.hamiltonianVectorField H (γ t)) t)
    (hH : ∀ t, DifferentiableAt ℝ H (γ t)) (ht₀ : γ t₀ ∈ nullCone H) (t : ℝ) :
    γ t ∈ nullCone H := by
  rw [mem_nullCone_iff] at ht₀ ⊢
  exact (ω₀.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField isPreconnected_univ
    (fun u _ ↦ (hγ u).hasDerivWithinAt) (fun u _ ↦ hH u) (mem_univ t₀) (mem_univ t)).trans ht₀

/-- **Pointwise conformal reparametrization of null integral curves.** -/
theorem hasDerivAt_comp_conformal_nullCone (ω₀ : SymplecticForm V) {f H : V → ℝ} {γ : ℝ → V}
    {τ : ℝ → ℝ} {s : ℝ}
    (hnull : γ (τ s) ∈ nullCone H) (hf : DifferentiableAt ℝ f (γ (τ s)))
    (hH : DifferentiableAt ℝ H (γ (τ s)))
    (hγ : HasDerivAt γ (ω₀.hamiltonianVectorField H (γ (τ s))) (τ s))
    (hτ : HasDerivAt τ (f (γ (τ s))) s) :
    HasDerivAt (γ ∘ τ) (ω₀.hamiltonianVectorField (fun y ↦ f y * H y) ((γ ∘ τ) s)) s ∧
      (γ ∘ τ) s ∈ nullCone (fun y ↦ f y * H y) := by
  refine ⟨?_, mem_nullCone_mul_of_mem_nullCone f hnull⟩
  have hvel := hamiltonianVectorField_mul_of_mem_nullCone ω₀ hnull hf hH
  simpa only [Function.comp_apply, hvel] using hγ.scomp s hτ

/-- **Global conformal invariance of null integral curves** with `f` differentiable on `γ ∘ τ`. -/
theorem hasDerivAt_comp_conformal_of_mem_nullCone (ω₀ : SymplecticForm V) {f H : V → ℝ} {γ : ℝ → V}
    {τ : ℝ → ℝ} {t₀ : ℝ}
    (hγ : ∀ t, HasDerivAt γ (ω₀.hamiltonianVectorField H (γ t)) t)
    (hf : ∀ s, DifferentiableAt ℝ f (γ (τ s))) (hH : ∀ t, DifferentiableAt ℝ H (γ t))
    (ht₀ : γ t₀ ∈ nullCone H) (hτ : ∀ s, HasDerivAt τ (f (γ (τ s))) s) (s : ℝ) :
    HasDerivAt (γ ∘ τ) (ω₀.hamiltonianVectorField (fun y ↦ f y * H y) ((γ ∘ τ) s)) s ∧
      (γ ∘ τ) s ∈ nullCone (fun y ↦ f y * H y) :=
  hasDerivAt_comp_conformal_nullCone ω₀
    (mem_nullCone_of_hasDerivAt_hamiltonianVectorField ω₀ hγ hH ht₀ (τ s))
    (hf s) (hH (τ s)) (hγ (τ s)) (hτ s)

end SymplecticVectorSpace

section SymplecticManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Manifold product Hamiltonian Leibniz rule** for `SmoothTwoForm.hamiltonianVectorField`. -/
theorem manifold_hamiltonianVectorField_mul (σ : SmoothTwoForm I M) {f G : M → ℝ} {z : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f z) (hG : MDifferentiableAt I 𝓘(ℝ) G z) :
    σ.hamiltonianVectorField (fun y ↦ f y * G y) z =
      f z • σ.hamiltonianVectorField G z + G z • σ.hamiltonianVectorField f z := by
  simp only [SmoothTwoForm.hamiltonianVectorField_def, mvfderiv_fun_mul hf hG, map_add, map_smul]

/-- **Manifold conformal Hamiltonian collinearity on `nullCone G`.** -/
theorem manifold_hamiltonianVectorField_mul_of_mem_nullCone (σ : SmoothTwoForm I M)
    {f G : M → ℝ} {z : M} (hz : z ∈ nullCone G) (hf : MDifferentiableAt I 𝓘(ℝ) f z)
    (hG : MDifferentiableAt I 𝓘(ℝ) G z) :
    σ.hamiltonianVectorField (fun y ↦ f y * G y) z = f z • σ.hamiltonianVectorField G z := by
  rw [manifold_hamiltonianVectorField_mul σ hf hG, mem_nullCone_iff.mp hz, zero_smul, add_zero]

/-- **Manifold null-cone conservation** along an integral curve of `σ.hamiltonianVectorField G`. -/
theorem manifold_mem_nullCone_of_isMIntegralCurve [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {G : M → ℝ} {γ : ℝ → M} {t₀ : ℝ}
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField G))
    (hG : ∀ t, MDifferentiableAt I 𝓘(ℝ) G (γ t)) (ht₀ : γ t₀ ∈ nullCone G) (t : ℝ) :
    γ t ∈ nullCone G := by
  rw [mem_nullCone_iff] at ht₀ ⊢
  exact ((hσ.isHamiltonianVectorField_hamiltonianVectorField G).apply_eq_of_isMIntegralCurve
    hγ hG t₀ t).trans ht₀

/-- **Manifold conformal reparametrization of null curves** with `f` differentiable on `γ ∘ τ`. -/
theorem manifold_isMIntegralCurve_comp_conformal_nullCone [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {f G : M → ℝ} {γ : ℝ → M} {τ : ℝ → ℝ} {t₀ : ℝ}
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField G))
    (hf : ∀ s, MDifferentiableAt I 𝓘(ℝ) f (γ (τ s)))
    (hG : ∀ t, MDifferentiableAt I 𝓘(ℝ) G (γ t))
    (ht₀ : γ t₀ ∈ nullCone G) (hτ : ∀ s, HasDerivAt τ (f (γ (τ s))) s) :
    IsMIntegralCurve (γ ∘ τ) (σ.hamiltonianVectorField (fun y ↦ f y * G y)) ∧
      ∀ s, (γ ∘ τ) s ∈ nullCone (fun y ↦ f y * G y) := by
  have hnull := manifold_mem_nullCone_of_isMIntegralCurve hσ hγ hG ht₀
  refine ⟨fun s ↦ ?_, fun s ↦ mem_nullCone_mul_of_mem_nullCone f (hnull (τ s))⟩
  have hcomp := (hγ (τ s)).comp s (hτ s).hasFDerivAt.hasMFDerivAt
  have hmap : ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField G (γ (τ s)))).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (f (γ (τ s)))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        (σ.hamiltonianVectorField (fun y ↦ f y * G y) ((γ ∘ τ) s)) := by
    refine ContinuousLinearMap.ext fun r ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, Function.comp_apply,
      manifold_hamiltonianVectorField_mul_of_mem_nullCone σ (hnull (τ s)) (hf s) (hG (τ s)),
      smul_eq_mul, smul_smul, mul_comm r (f (γ (τ s)))]
  exact hmap ▸ hcomp

end SymplecticManifold

/-! ### 5. Nontrivial separation witnesses, non-null counterexample, and 4D optical null flow -/

section WitnessesAndCounterexample

/-- Positive nontrivial witness for `IsSndPosHomogeneousOn` over any nontrivial `E`. -/
theorem exists_isSndPosHomogeneousOn_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ H : E × StrongDual ℝ E → ℝ, IsSndPosHomogeneousOn 2 univ H ∧ H ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun z ↦ ‖z.2‖ ^ 2, isSndPosHomogeneousOn_iff.mpr fun z _ t ht ↦ ?_, fun h0 ↦ ?_⟩
  · dsimp only; rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, Real.rpow_two]
  · refine hv (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun p ↦ ?_)
    have hp0 : p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun h0 (0, p)))
    simp [hp0]

/-- Negative nontrivial witness for `IsSndPosHomogeneousOn` on `{z | z.2 ≠ 0}` and `univ`. -/
theorem exists_not_isSndPosHomogeneousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ H : E × StrongDual ℝ E → ℝ,
      ¬ IsSndPosHomogeneousOn 2 {z | z.2 ≠ 0} H ∧ ¬ IsSndPosHomogeneousOn 2 univ H := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hex : ∃ p : StrongDual ℝ E, p ≠ 0 := by
    by_contra! hall
    exact hv (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun p ↦ by simp [hall p])
  obtain ⟨p, hp⟩ := hex
  have hnslit : ¬ IsSndPosHomogeneousOn 2 {z : E × StrongDual ℝ E | z.2 ≠ 0} (fun _ ↦ 1) := by
    intro hhom
    have h2 := isSndPosHomogeneousOn_iff.mp hhom (z := (0, p)) hp two_pos
    norm_num at h2
  exact ⟨fun _ ↦ 1, hnslit, fun huniv ↦ hnslit (huniv.mono (subset_univ _))⟩

/-- Positive nontrivial lightlike witness for `LorentzFinsler.nullCone`. -/
theorem exists_mem_nullCone_ne_zero :
    let H : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ :=
      fun z ↦ -(z.2 ![1, 0]) ^ 2 + (z.2 ![0, 1]) ^ 2
    ∃ z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ), z.2 ≠ 0 ∧ z ∈ nullCone H := by
  intro H
  let p : StrongDual ℝ (Fin 2 → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  refine ⟨(0, p), fun hp ↦ ?_, by simp [H, p]⟩
  have hval := DFunLike.congr_fun hp ![1, 0]; simp [p] at hval

/-- Negative nontrivial witness for `LorentzFinsler.nullCone`. -/
theorem exists_notMem_nullCone :
    let H : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ :=
      fun z ↦ -(z.2 ![1, 0]) ^ 2 + (z.2 ![0, 1]) ^ 2
    ∃ z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ), z ∉ nullCone H :=
  ⟨(0, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0), by simp⟩

/-- Positive nontrivial timelike witness for `LorentzFinsler.massShell (-1)`. -/
theorem exists_mem_massShell :
    let H : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ :=
      fun z ↦ -(z.2 ![1, 0]) ^ 2 + (z.2 ![0, 1]) ^ 2
    ∃ z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ), z ∈ massShell (-1) H :=
  ⟨(0, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0), by simp⟩

/-- Negative nontrivial witness for `LorentzFinsler.massShell (-1)`. -/
theorem exists_notMem_massShell :
    let H : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ :=
      fun z ↦ -(z.2 ![1, 0]) ^ 2 + (z.2 ![0, 1]) ^ 2
    ∃ z : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ), z ∉ massShell (-1) H :=
  ⟨(0, 0), by simp⟩

/-- **Sharpness of `z ∈ nullCone H` with a globally positive conformal factor.** On
`ℝ × StrongDual ℝ ℝ`, for `H(q, p) = (p 1)² / 2`, globally positive `f(q, p) = Real.exp q > 0`,
and `z₀ = (0, id)` (`H z₀ = 1 / 2`), `X_{f H}(z₀) = (1, -½ id)` is not collinear with `X_H(z₀)`. -/
theorem non_null_hamiltonianVectorField_mul_ne_smul_forall :
    let symp := strongDualCotangentSymplecticForm (V := ℝ)
    let H : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ (z.2 1) ^ 2 / 2
    let f : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ Real.exp z.1
    let z₀ : ℝ × StrongDual ℝ ℝ := (0, ContinuousLinearMap.id ℝ ℝ)
    z₀ ∉ nullCone H ∧ (∀ z, 0 < f z) ∧
      ∀ a : ℝ, symp.hamiltonianVectorField (fun y ↦ f y * H y) z₀ ≠
        a • symp.hamiltonianVectorField H z₀ := by
  intro symp H f z₀
  refine ⟨by norm_num [H, z₀], fun z ↦ Real.exp_pos z.1, fun a hEq ↦ ?_⟩
  have hH_fderiv : HasFDerivAt H
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))) z₀ := by
    let ℓ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))
    have h2 : HasFDerivAt (fun z : ℝ × StrongDual ℝ ℝ ↦ 2⁻¹ * (ℓ z * ℓ z)) ℓ z₀ := by
      refine ((ℓ.hasFDerivAt.mul ℓ.hasFDerivAt).const_mul (2⁻¹ : ℝ)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
      simp [ℓ, z₀]; ring
    have hfun : H = fun z ↦ 2⁻¹ * (ℓ z * ℓ z) := by
      funext z; simp [H, ℓ]; ring
    rwa [hfun]
  have hf_fderiv : HasFDerivAt f (ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)) z₀ :=
    ((Real.hasDerivAt_exp z₀.1).hasFDerivAt.comp z₀
      (ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [z₀])
  have hXH : symp.hamiltonianVectorField H z₀ = (1, 0) := by
    symm; rw [symp.eq_hamiltonianVectorField_iff, hH_fderiv.fderiv]; intro v; simp [symp]
  have hXf : symp.hamiltonianVectorField f z₀ = (0, -ContinuousLinearMap.id ℝ ℝ) := by
    symm; rw [symp.eq_hamiltonianVectorField_iff, hf_fderiv.fderiv]; intro v; simp [symp]
  rw [hamiltonianVectorField_mul symp hf_fderiv.differentiableAt hH_fderiv.differentiableAt,
    hXH, hXf] at hEq
  have h2 := congrArg (fun w : ℝ × StrongDual ℝ ℝ ↦ w.2 1) hEq; simp [f, H, z₀] at h2

/-- At `z₀ = (0, id)`, `X_{f H}(z₀) ≠ f(z₀) • X_H(z₀)` for `f(q, p) = Real.exp q`. -/
theorem non_null_hamiltonianVectorField_mul_ne_self_smul :
    let symp := strongDualCotangentSymplecticForm (V := ℝ)
    let H : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ (z.2 1) ^ 2 / 2
    let f : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ Real.exp z.1
    let z₀ : ℝ × StrongDual ℝ ℝ := (0, ContinuousLinearMap.id ℝ ℝ)
    symp.hamiltonianVectorField (fun y ↦ f y * H y) z₀ ≠
      f z₀ • symp.hamiltonianVectorField H z₀ :=
  non_null_hamiltonianVectorField_mul_ne_smul_forall.2.2 _

/-- **Four-dimensional optical null-cone conformal Hamiltonian witness.** On
`(Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)` with `H(q, p) = 2⁻¹ * ((p ![1, 0]) ^ 2 - (p ![0, 1]) ^ 2)`
and spatially varying positive `f(q, p) = 1 + (q 1) ^ 2` at `z₀ = (![0, 1], proj 0 + proj 1)`,
`df_{z₀} ≠ 0` and `X_H(z₀) ≠ 0`, yet `X_{f H}(z₀) = f(z₀) • X_H(z₀)`. -/
theorem optical_nullCone_conformal_hamiltonianVectorField :
    let symp := strongDualCotangentSymplecticForm (V := Fin 2 → ℝ)
    let H : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ :=
      fun z ↦ 2⁻¹ * ((z.2 ![1, 0]) ^ 2 - (z.2 ![0, 1]) ^ 2)
    let f : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) → ℝ := fun z ↦ 1 + (z.1 1) ^ 2
    let z₀ : (Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ) :=
      (![0, 1], ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    z₀ ∈ nullCone H ∧ (∀ z, 0 < f z) ∧ fderiv ℝ f z₀ ≠ 0 ∧
      symp.hamiltonianVectorField H z₀ ≠ 0 ∧
      symp.hamiltonianVectorField (fun y ↦ f y * H y) z₀ =
        f z₀ • symp.hamiltonianVectorField H z₀ := by
  intro symp H f z₀
  have hz₀ : z₀ ∈ nullCone H := by simp [H, z₀]
  have hf_pos : ∀ z, 0 < f z := fun z ↦ by dsimp only [f]; positivity
  let ℓq : ((Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (StrongDual ℝ (Fin 2 → ℝ)))
  have hf_fderiv : HasFDerivAt f ((2 : ℝ) • ℓq) z₀ := by
    have hsq : HasFDerivAt (fun z ↦ 1 + ℓq z * ℓq z) ((2 : ℝ) • ℓq) z₀ := by
      refine ((hasFDerivAt_const (1 : ℝ) z₀).add (ℓq.hasFDerivAt.mul ℓq.hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [ℓq, z₀]; ring
    have hfun : f = fun z ↦ 1 + ℓq z * ℓq z := by funext z; simp [f, ℓq]; ring
    rwa [hfun]
  have hdf_ne : fderiv ℝ f z₀ ≠ 0 := by
    rw [hf_fderiv.fderiv]; intro h0
    have hval := DFunLike.congr_fun h0 (![0, 1], 0); simp [ℓq] at hval
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  let L₀ : ((Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ e₀).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (StrongDual ℝ (Fin 2 → ℝ)))
  let L₁ : ((Fin 2 → ℝ) × StrongDual ℝ (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ e₁).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (StrongDual ℝ (Fin 2 → ℝ)))
  have hH_fderiv : HasFDerivAt H (L₀ - L₁) z₀ := by
    have hdiff : HasFDerivAt (fun z ↦ 2⁻¹ * (L₀ z * L₀ z - L₁ z * L₁ z)) (L₀ - L₁) z₀ := by
      refine (((L₀.hasFDerivAt.mul L₀.hasFDerivAt).sub
        (L₁.hasFDerivAt.mul L₁.hasFDerivAt)).const_mul (2⁻¹ : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [L₀, L₁, e₀, e₁, z₀]; ring
    have hfun : H = fun z ↦ 2⁻¹ * (L₀ z * L₀ z - L₁ z * L₁ z) := by
      funext z; simp [H, L₀, L₁, e₀, e₁]; ring
    rwa [hfun]
  have hXH : symp.hamiltonianVectorField H z₀ = (![1, -1], 0) := by
    symm; rw [symp.eq_hamiltonianVectorField_iff, hH_fderiv.fderiv]; rintro ⟨δq, β⟩
    have hvec : (![1, -1] : Fin 2 → ℝ) = e₀ - e₁ := by
      funext i; fin_cases i <;> norm_num [e₀, e₁]
    simp [symp, L₀, L₁, hvec, map_sub]
  have hXH_ne : symp.hamiltonianVectorField H z₀ ≠ 0 := by
    rw [hXH]; intro h0; have hval := congrFun (congrArg Prod.fst h0) 0; norm_num at hval
  exact ⟨hz₀, hf_pos, hdf_ne, hXH_ne,
    hamiltonianVectorField_mul_of_mem_nullCone symp hz₀ hf_fderiv.differentiableAt
      hH_fderiv.differentiableAt⟩

end WitnessesAndCounterexample

end ConformalNullInvarianceAndWitnesses

end PaperLib.Geometry.Symplectic

end
