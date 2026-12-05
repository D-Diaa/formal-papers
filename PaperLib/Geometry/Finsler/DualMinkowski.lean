module

public import PaperLib.Geometry.Finsler.Reversibility

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dual Minkowski Norms, Coordinate-Free Fiber Legendre Duality, and the Planar $\ell^4$ Witness

Smoothness, strong convexity, and bipolar duality of `dualNorm F` and `legendreInv F` on
`EuclideanSpace ℝ (Fin n)`, coordinate-free fiberwise Legendre duality (`fiberLegendre`,
`covectorDualNorm`, `fiberHamiltonian`, `fiberLegendreH`) and `0`-homogeneous dual Riemannian
orthonormal frames on finite-dimensional real normed spaces, non-differentiability at `0` for
non-reversible Randers norms, and the planar `ℓ⁴` sharpness witness `lpFourNorm`, proved under
standard Lean axioms.

## Main definitions

- `PaperLib.FinslerGeometry.fiberLegendre`: coordinate-free fiberwise Legendre transform
  `ℒ_F(v) = D(½ F²)_v : V →L[ℝ] ℝ`.
- `PaperLib.FinslerGeometry.covectorDualNorm`: coordinate-free dual Minkowski norm
  `F*(p) = sup {p v | F v = 1}` on `V →L[ℝ] ℝ`.
- `PaperLib.FinslerGeometry.fiberHamiltonian`: coordinate-free fiberwise Hamiltonian
  `H(p) = ½ F*(p)²` on `V →L[ℝ] ℝ`.
- `PaperLib.FinslerGeometry.fiberLegendreH`: coordinate-free inverse fiberwise Legendre transform
  `ℒ_H : (V →L[ℝ] ℝ) → V`.
- `PaperLib.FinslerGeometry.fiberLegendreEquiv`: bundled bijection `V ≃ (V →L[ℝ] ℝ)` given by
  `fiberLegendre F` and `fiberLegendreH F`.
- `PaperLib.FinslerGeometry.lpFourNorm`: planar `ℓ⁴` norm `(y₀⁴ + y₁⁴)^{1/4}` on
  `EuclideanSpace ℝ (Fin 2)`.

## Main results

- **Euclidean dual Minkowski norm & bipolarity**:
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.contDiffOn_legendreMap`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.inner_fderiv_legendreMap`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.contDiffOn_legendreInv`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fderiv_legendreMap_comp_fderiv_legendreInv`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fderiv_legendreInv_comp_fderiv_legendreMap`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.contDiffOn_dualNorm`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fundamentalTensor_dualNorm_apply`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fundamentalTensor_dualNorm_pos`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.dualNorm_isMinkowskiNorm`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.legendreMap_dualNorm`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.legendreInv_dualNorm`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.dualNorm_dualNorm`.
- **Coordinate-free fiberwise Legendre duality**:
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.covectorDualNorm`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fiberLegendre_zero`,
  `PaperLib.FinslerGeometry.fiberLegendreH_zero`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fiberLegendreH_fiberLegendre`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fiberLegendre_fiberLegendreH`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.covectorDualNorm_fiberLegendre`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.covectorDualNorm_eq_sSup_div`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fiberHamiltonian_eq_pairing_sub`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.hasFDerivAt_fiberHamiltonian`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fderiv_fiberHamiltonian_apply`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.contDiffOn_fiberLegendre`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.contDiffOn_fiberLegendreH`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.contDiffOn_fiberHamiltonian`,
  `PaperLib.FinslerGeometry.differentiableAt_zero_iff_exists_continuousLinearMap_of_posHomogeneous`,
  `PaperLib.FinslerGeometry.not_differentiableAt_fiberLegendreH_randers_zero`,
  `PaperLib.FinslerGeometry.not_differentiableAt_legendreInv_randers_zero`.
- **Induced dual fiber metric & `0`-homogeneous frame**:
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fundamentalTensor_covectorDualNorm_symm`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fundamentalTensor_covectorDualNorm_pos`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fundamentalTensor_covectorDualNorm_smul`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fiberHamiltonian_eq_half_fundamentalTensor_self`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fiberHamiltonian_smul_nonneg`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.fiberHamiltonian_smul_of_isReversible`,
  `PaperLib.FinslerGeometry.IsMinkowskiNorm.exists_dualOrthonormalFrame`.
- **Planar `ℓ⁴` sharpness witness**:
  `PaperLib.FinslerGeometry.lpFourNorm_zero`, `PaperLib.FinslerGeometry.lpFourNorm_pos`,
  `PaperLib.FinslerGeometry.isPosHomogeneousOn_lpFourNorm`,
  `PaperLib.FinslerGeometry.contDiffOn_lpFourNorm`, `PaperLib.FinslerGeometry.lpFourNorm_add_le`,
  `PaperLib.FinslerGeometry.fundamentalTensor_lpFourNorm_single_eq_zero`,
  `PaperLib.FinslerGeometry.not_isMinkowskiNorm_lpFourNorm`.

## References

- D. Bao, S.-S. Chern, and Z. Shen, *An Introduction to Riemann–Finsler Geometry*,
  Graduate Texts in Mathematics 200, Springer, 2000, DOI: 10.1007/978-1-4612-1268-3.
- Z. Shen, *Lectures on Finsler Geometry*, World Scientific, 2001, DOI: 10.1142/4619.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI: 10.1515/9781400873173.
- A. C. Thompson, *Minkowski Geometry*, Encyclopedia of Mathematics and its Applications 63,
  Cambridge University Press, 1996, DOI: 10.1017/CBO9781107325845.
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PaperLib.FinslerGeometry

open _root_.FinslerGeometry

/-! ### 1. Euclidean Dual Minkowski Norm and Bipolar Duality -/

section EuclideanDualMinkowski
variable {n : ℕ}
private lemma legendreMap_eq_toDual_symm_comp (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    legendreMap F =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap) ∘
        fderiv ℝ (halfSq F) := by ext y i; rw [legendreMap_def]; rfl

/-- For any Minkowski norm `F` on `EuclideanSpace ℝ (Fin n)`, `legendreMap F` is `C^∞` on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.contDiffOn_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (legendreMap F) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  rw [legendreMap_eq_toDual_symm_comp]
  exact D.contDiff.comp_contDiffOn
    (hF.contDiffOn_halfSq.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp))

/-- `⟪fderiv ℝ (legendreMap F) y u, v⟫ = fundamentalTensor F y u v` at every `y ≠ 0`. -/
theorem IsMinkowskiNorm.inner_fderiv_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (legendreMap F) y u, v⟫ = fundamentalTensor F y u v := by
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hdf := (((hF.contDiffAt_halfSq hy).of_le (by simp)).fderiv_right
    (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfL : fderiv ℝ (legendreMap F) y = D.comp (fderiv ℝ (fderiv ℝ (halfSq F)) y) := by
    rw [legendreMap_eq_toDual_symm_comp]; exact (D.hasFDerivAt.comp y hdf.hasFDerivAt).fderiv
  rw [hfL, ContinuousLinearMap.comp_apply, fundamentalTensor_apply]
  exact InnerProductSpace.toDual_symm_apply

private lemma IsMinkowskiNorm.exists_equiv_fderiv_legendreMap {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ (legendreMap F) y ∧
      HasStrictFDerivAt (legendreMap F)
        (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) y ∧
      HasStrictFDerivAt (legendreInv F)
        (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (legendreMap F y) ∧
      ContDiffAt ℝ ∞ (legendreInv F) (legendreMap F y) := by
  have hf := (IsMinkowskiNorm.contDiffOn_legendreMap hF).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ (legendreMap F) y
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := by
    change L.det ≠ 0; rw [hF.det_fderiv_legendreMap hy]
    exact (hF.fundamentalMatrix_posDef hy).det_pos.ne'
  let e := (L.toLinearMap.equivOfDetNeZero hdet).toContinuousLinearEquiv
  have he : (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = L := by ext u; rfl
  have hf' : HasFDerivAt (legendreMap F) (e : _ →L[ℝ] _) y :=
    he.symm ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  have hstrict := hf.hasStrictFDerivAt hf' (by simp)
  have hleft : ∀ᶠ x in 𝓝 y, legendreInv F (legendreMap F x) = x :=
    Eventually.of_forall hF.legendreInv_legendreMap
  exact ⟨e, he, hstrict, hstrict.to_local_left_inverse hleft,
    (hf.to_localInverse hf' (by simp)).congr_of_eventuallyEq (hstrict.localInverse_unique hleft)⟩

/-- For any Minkowski norm `F` on `EuclideanSpace ℝ (Fin n)`, `legendreInv F` is `C^∞` on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.contDiffOn_legendreInv {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (legendreInv F) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := fun ξ hξ ↦ by
  obtain ⟨_, _, _, _, hcd⟩ :=
    IsMinkowskiNorm.exists_equiv_fderiv_legendreMap hF (hF.legendreInv_ne_zero hξ)
  rw [hF.legendreMap_legendreInv ξ] at hcd; exact hcd.contDiffWithinAt

/-- Chain-rule inverse identity `D(ℒ_F)_{ℒ_F⁻¹(ξ)} ∘ D(ℒ_F⁻¹)_ξ = id` at every `ξ ≠ 0`. -/
theorem IsMinkowskiNorm.fderiv_legendreMap_comp_fderiv_legendreInv
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    fderiv ℝ (legendreMap F) (legendreInv F ξ) ∘L fderiv ℝ (legendreInv F) ξ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨e, he, _, hinv, _⟩ :=
    IsMinkowskiNorm.exists_equiv_fderiv_legendreMap hF (hF.legendreInv_ne_zero hξ)
  rw [hF.legendreMap_legendreInv ξ] at hinv; rw [← he, hinv.hasFDerivAt.fderiv]; ext w; simp

/-- Chain-rule inverse identity `D(ℒ_F⁻¹)_{ℒ_F(y)} ∘ D(ℒ_F)_y = id` at every `y ≠ 0`. -/
theorem IsMinkowskiNorm.fderiv_legendreInv_comp_fderiv_legendreMap
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    fderiv ℝ (legendreInv F) (legendreMap F y) ∘L fderiv ℝ (legendreMap F) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨e, he, _, hinv, _⟩ := IsMinkowskiNorm.exists_equiv_fderiv_legendreMap hF hy
  rw [← he, hinv.hasFDerivAt.fderiv]; ext w; simp

/-- For any Minkowski norm `F` on `EuclideanSpace ℝ (Fin n)`, `dualNorm F` is `C^∞` on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.contDiffOn_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (dualNorm F) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  rw [show dualNorm F = F ∘ legendreInv F from
    funext fun ξ ↦ (hF.apply_legendreInv_eq_dualNorm ξ).symm]
  exact hF.contDiffOn.comp (IsMinkowskiNorm.contDiffOn_legendreInv hF)
    fun _ hξ ↦ hF.legendreInv_ne_zero hξ

/-- At every `ξ ≠ 0`, `fundamentalTensor (dualNorm F) ξ u v = ⟪fderiv ℝ (legendreInv F) ξ u, v⟫`. -/
theorem IsMinkowskiNorm.fundamentalTensor_dualNorm_apply {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) :
    fundamentalTensor (dualNorm F) ξ u v = ⟪fderiv ℝ (legendreInv F) ξ u, v⟫ := by
  have hf1 : fderiv ℝ (halfSq (dualNorm F)) = (innerSL ℝ) ∘ legendreInv F :=
    funext fun ζ ↦ (hF.hasFDerivAt_halfSq_dualNorm ζ).fderiv
  have hd := ((IsMinkowskiNorm.contDiffOn_legendreInv hF).contDiffAt
    (isOpen_compl_singleton.mem_nhds hξ)).differentiableAt (by simp)
  rw [fundamentalTensor_apply, hf1, ((innerSL ℝ).hasFDerivAt.comp ξ hd.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]

/-- Strict positive definiteness of `fundamentalTensor (dualNorm F)` off `0`. -/
theorem IsMinkowskiNorm.fundamentalTensor_dualNorm_pos {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    0 < fundamentalTensor (dualNorm F) ξ w w := by
  have hy : legendreInv F ξ ≠ 0 := hF.legendreInv_ne_zero hξ
  have hcomp : fderiv ℝ (legendreMap F) (legendreInv F ξ) (fderiv ℝ (legendreInv F) ξ w) = w := by
    simpa using
      DFunLike.congr_fun (IsMinkowskiNorm.fderiv_legendreMap_comp_fderiv_legendreInv hF hξ) w
  set u := fderiv ℝ (legendreInv F) ξ w
  have hu : u ≠ 0 := fun h0 ↦
    hw (by rw [← hcomp, h0]; exact _root_.map_zero (fderiv ℝ (legendreMap F) (legendreInv F ξ)))
  rw [IsMinkowskiNorm.fundamentalTensor_dualNorm_apply hF hξ w w]; change 0 < ⟪u, w⟫
  rw [← hcomp, real_inner_comm, IsMinkowskiNorm.inner_fderiv_legendreMap hF hy u u]
  exact hF.fundamentalTensor_pos hy hu

/-- **Dual Minkowski Norm Theorem.** `IsMinkowskiNorm F → IsMinkowskiNorm (dualNorm F)`. -/
theorem IsMinkowskiNorm.dualNorm_isMinkowskiNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : IsMinkowskiNorm (dualNorm F) := by
  rw [isMinkowskiNorm_iff]
  refine ⟨hF.dualNorm_nonneg, dualNorm_zero F, fun _ hξ ↦ hF.dualNorm_pos_of_ne_zero hξ, ?_,
    IsMinkowskiNorm.contDiffOn_dualNorm hF,
    fun _ hξ _ hw ↦ IsMinkowskiNorm.fundamentalTensor_dualNorm_pos hF hξ hw⟩
  rw [LorentzFinsler.isPosHomogeneousOn_iff]
  intro ξ _ t ht; rw [Real.rpow_one, smul_eq_mul, hF.dualNorm_pos_smul ht ξ]

/-- **Dual Legendre Map Identity.** `legendreMap (dualNorm F) = legendreInv F` for Minkowski `F`. -/
theorem IsMinkowskiNorm.legendreMap_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : legendreMap (dualNorm F) = legendreInv F := by
  ext ξ : 1; refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_legendreMap, (hF.hasFDerivAt_halfSq_dualNorm ξ).fderiv, innerSL_apply_apply]

/-- **Dual Inverse Legendre Identity.** `legendreInv (dualNorm F) = legendreMap F`. -/
theorem IsMinkowskiNorm.legendreInv_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : legendreInv (dualNorm F) = legendreMap F := by
  ext y : 1
  rw [(IsMinkowskiNorm.dualNorm_isMinkowskiNorm hF).legendreInv_eq_iff,
    IsMinkowskiNorm.legendreMap_dualNorm hF, hF.legendreInv_legendreMap]

/-- **Bipolar Theorem for Minkowski Norms.** `dualNorm (dualNorm F) = F` for Minkowski `F`. -/
theorem IsMinkowskiNorm.dualNorm_dualNorm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : dualNorm (dualNorm F) = F := by
  ext y
  rw [← (IsMinkowskiNorm.dualNorm_isMinkowskiNorm hF).apply_legendreInv_eq_dualNorm,
    IsMinkowskiNorm.legendreInv_dualNorm hF]
  by_cases hy : y = 0
  · subst hy; rw [hF.legendreMap_zero, dualNorm_zero, hF.map_zero]
  · exact hF.dualNorm_legendreMap hy

end EuclideanDualMinkowski

/-! ### 2. Coordinate-Free Fiberwise Legendre Duality -/

section FiberLegendreDefs
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Coordinate-free fiberwise Legendre transform `ℒ_F(v) = D(½ F²)_v : V →L[ℝ] ℝ`. -/
noncomputable def fiberLegendre (F : V → ℝ) (v : V) : V →L[ℝ] ℝ := fderiv ℝ (halfSq F) v

theorem fiberLegendre_def (F : V → ℝ) (v : V) :
    fiberLegendre F v = fderiv ℝ (halfSq F) v := by rfl

theorem fiberLegendre_apply (F : V → ℝ) (v w : V) :
    fiberLegendre F v w = fderiv ℝ (halfSq F) v w := by rfl

/-- Coordinate-free dual Minkowski norm `F*(p) = sup {p v | F v = 1}` on `V →L[ℝ] ℝ`. -/
noncomputable def covectorDualNorm (F : V → ℝ) (p : V →L[ℝ] ℝ) : ℝ :=
  sSup ((fun v ↦ p v) '' {v : V | F v = 1})

theorem covectorDualNorm_def (F : V → ℝ) :
    covectorDualNorm F = fun p ↦ sSup ((fun v ↦ p v) '' {v : V | F v = 1}) := by rfl

theorem covectorDualNorm_apply (F : V → ℝ) (p : V →L[ℝ] ℝ) :
    covectorDualNorm F p = sSup ((fun v ↦ p v) '' {v : V | F v = 1}) := by rfl

/-- The dual norm of the zero covector vanishes. -/
theorem covectorDualNorm_zero (F : V → ℝ) : covectorDualNorm F 0 = 0 := by
  rw [covectorDualNorm_apply]
  set S : Set ℝ := (fun v : V ↦ (0 : V →L[ℝ] ℝ) v) '' {v : V | F v = 1}
  by_cases hne : S.Nonempty
  · have hmem : ∀ r ∈ S, r = 0 := by rintro _ ⟨_, _, rfl⟩; simp
    obtain ⟨r, hr⟩ := hne
    exact le_antisymm (csSup_le ⟨r, hr⟩ fun x hx ↦ (hmem x hx).le)
      (le_csSup ⟨0, fun x hx ↦ (hmem x hx).le⟩ (hmem r hr ▸ hr))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Coordinate-free fiberwise Hamiltonian `H(p) = ½ F*(p)²` on `V →L[ℝ] ℝ`. -/
noncomputable def fiberHamiltonian (F : V → ℝ) (p : V →L[ℝ] ℝ) : ℝ :=
  halfSq (covectorDualNorm F) p

theorem fiberHamiltonian_def (F : V → ℝ) :
    fiberHamiltonian F = halfSq (covectorDualNorm F) := by rfl

theorem fiberHamiltonian_apply (F : V → ℝ) (p : V →L[ℝ] ℝ) :
    fiberHamiltonian F p = halfSq (covectorDualNorm F) p := by rfl

/-- The fiberwise Hamiltonian vanishes at `0`. -/
theorem fiberHamiltonian_zero (F : V → ℝ) : fiberHamiltonian F 0 = 0 := by
  rw [fiberHamiltonian_apply, halfSq_apply, covectorDualNorm_zero, sq, mul_zero, mul_zero]

/-- Coordinate-free inverse fiberwise Legendre transform `ℒ_H : (V →L[ℝ] ℝ) → V`. -/
noncomputable def fiberLegendreH (F : V → ℝ) (p : V →L[ℝ] ℝ) : V := by
  classical
  exact if p = 0 then 0 else if hex : ∃ v ≠ 0, fiberLegendre F v = p then Classical.choose hex
    else 0

theorem fiberLegendreH_def (F : V → ℝ) : fiberLegendreH F = fun p ↦ (by
    classical
    exact if p = 0 then 0
      else if hex : ∃ v ≠ 0, fiberLegendre F v = p then Classical.choose hex else 0) := by rfl

theorem fiberLegendreH_apply (F : V → ℝ) (p : V →L[ℝ] ℝ) : fiberLegendreH F p = (by
    classical
    exact if p = 0 then 0
      else if hex : ∃ v ≠ 0, fiberLegendre F v = p then Classical.choose hex else 0) := by rfl

/-- `fiberLegendreH F` maps `0` to `0`. -/
@[simp, grind =] theorem fiberLegendreH_zero (F : V → ℝ) : fiberLegendreH F 0 = 0 := by
  simp [fiberLegendreH_apply]

/-- Smoothness of `fiberLegendre F` on `{0}ᶜ` for any Minkowski norm `F` on a real normed space. -/
theorem IsMinkowskiNorm.contDiffOn_fiberLegendre {F : V → ℝ} (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (fiberLegendre F) ({(0 : V)}ᶜ : Set V) := by
  rw [funext (fiberLegendre_def F)]
  exact hF.contDiffOn_halfSq.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)

/-- Homogeneous quotient characterization `covectorDualNorm F p = sSup {p v / F v | v ≠ 0}`. -/
theorem IsMinkowskiNorm.covectorDualNorm_eq_sSup_div {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (p : V →L[ℝ] ℝ) :
    covectorDualNorm F p = sSup ((fun v : V ↦ p v / F v) '' ({(0 : V)}ᶜ : Set V)) := by
  rw [covectorDualNorm_apply]; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [mem_ofPred_eq, h0, hF.map_zero] at hv; norm_num at hv
    exact ⟨v, hv0, by dsimp only; rw [show F v = 1 from hv, div_one]⟩
  · rintro ⟨v, hv, rfl⟩
    have hFv : 0 < F v := hF.pos_of_ne_zero hv
    exact ⟨(F v)⁻¹ • v,
      by rw [mem_ofPred_eq, hF.smul_pos (inv_pos.mpr hFv), inv_mul_cancel₀ hFv.ne'],
      by dsimp only; rw [map_smul, smul_eq_mul, inv_mul_eq_div]⟩

/-- For a reversible functional `F : V → ℝ`, `covectorDualNorm F` is also reversible. -/
theorem IsReversible.covectorDualNorm {F : V → ℝ} (hrev : IsReversible F) :
    IsReversible (covectorDualNorm F) := by
  rw [isReversible_iff]; intro p
  rw [covectorDualNorm_apply, covectorDualNorm_apply]; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨-v, by rw [mem_ofPred_eq, hrev v]; exact hv, by simp⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨-v, by rw [mem_ofPred_eq, hrev v]; exact hv, by simp⟩

private noncomputable def dualTransportEquiv {m : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V) :
    EuclideanSpace ℝ (Fin m) ≃L[ℝ] (V →L[ℝ] ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦ (innerSL ℝ ξ).comp (e.symm : V →L[ℝ] EuclideanSpace ℝ (Fin m))
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp
      invFun := fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (p.comp (e : EuclideanSpace ℝ (Fin m) →L[ℝ] V))
      left_inv := fun _ ↦ ext_inner_right ℝ fun _ ↦ by
        rw [InnerProductSpace.toDual_symm_apply]; simp
      right_inv := fun p ↦ by
        ext v; change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
          (p.comp (e : EuclideanSpace ℝ (Fin m) →L[ℝ] V)), e.symm v⟫ = p v
        rw [InnerProductSpace.toDual_symm_apply]; simp }

private lemma inner_dualTransportEquiv_symm {m : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V)
    (p : V →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪(dualTransportEquiv e).symm p, y⟫ = p (e y) := InnerProductSpace.toDual_symm_apply

private lemma dualTransportEquiv_apply {m : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V)
    (ξ : EuclideanSpace ℝ (Fin m)) (v : V) :
    dualTransportEquiv e ξ v = ⟪ξ, e.symm v⟫ := rfl

private lemma covectorDualNorm_eq_dualNorm_comp {m : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V)
    (F : V → ℝ) (p : V →L[ℝ] ℝ) :
    covectorDualNorm F p = dualNorm (fun y ↦ F (e y)) ((dualTransportEquiv e).symm p) := by
  rw [covectorDualNorm_apply, dualNorm_def]; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e.symm v, by simpa using hv,
      by dsimp only; rw [inner_dualTransportEquiv_symm, e.apply_symm_apply]⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨e y, hy, (inner_dualTransportEquiv_symm e p y).symm⟩

private lemma isMinkowskiNorm_comp_equiv {m : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V)
    {F : V → ℝ} (hF : IsMinkowskiNorm F) : IsMinkowskiNorm (fun y ↦ F (e y)) :=
  hF.comp_continuousLinearMap (L := e.toContinuousLinearMap) e.injective

end FiberLegendreDefs

section FiberLegendreFiniteDimensional
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
private noncomputable def stdEquiv : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin

private lemma hasFDerivAt_halfSq_zero_of_isMinkowskiNorm {F : V → ℝ} (hF : IsMinkowskiNorm F) :
    HasFDerivAt (halfSq F) (0 : V →L[ℝ] ℝ) 0 := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V := stdEquiv
  have hF₀ := isMinkowskiNorm_comp_equiv e hF
  obtain ⟨_, c₂, hc₁, hle, hb⟩ := hF₀.exists_norm_bounds
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hle
  have h0 : HasFDerivAt (halfSq (fun y ↦ F (e y)))
      (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
    have hK : 0 < (1 / 2 : ℝ) * c₂ ^ 2 + 1 := by positivity
    filter_upwards [Metric.ball_mem_nhds 0 (div_pos hε hK)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp only [zero_add, halfSq_apply, hF₀.map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero]
    change ‖2⁻¹ * F (e x) ^ 2 - 0‖ ≤ ε * ‖x‖
    rw [sub_zero, Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    have h1 : 2⁻¹ * F (e x) ^ 2 ≤ ((1 / 2 : ℝ) * c₂ ^ 2 + 1) * ‖x‖ * ‖x‖ := by
      nlinarith [sq_nonneg (c₂ * ‖x‖), (hb x).2, hF₀.nonneg x, sq_nonneg ‖x‖]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [((lt_div_iff₀ hK).mp hx).le])
      (norm_nonneg x))
  let esym : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := e.symm.toContinuousLinearMap
  have h0' : HasFDerivAt (halfSq (fun y ↦ F (e y))) (0 : _ →L[ℝ] ℝ) (esym 0) := by
    simpa [esym] using h0
  rw [show halfSq F = halfSq (fun y ↦ F (e y)) ∘ esym by ext v; simp [halfSq_apply, esym]]
  simpa using h0'.comp (0 : V) esym.hasFDerivAt

/-- For a Minkowski norm `F` on a finite-dimensional real normed space, `fiberLegendre F 0 = 0`. -/
theorem IsMinkowskiNorm.fiberLegendre_zero {F : V → ℝ} (hF : IsMinkowskiNorm F) :
    fiberLegendre F 0 = 0 := by
  rw [fiberLegendre_def]; exact (hasFDerivAt_halfSq_zero_of_isMinkowskiNorm hF).fderiv

/-- Directional derivative formula `d/dt|_{t=0} ½ F(v + t w)² = fiberLegendre F v w`. -/
theorem IsMinkowskiNorm.hasDerivAt_halfSq_line {F : V → ℝ} (hF : IsMinkowskiNorm F) (v w : V) :
    HasDerivAt (fun t : ℝ ↦ halfSq F (v + t • w)) (fiberLegendre F v w) 0 := by
  have hd : HasFDerivAt (halfSq F) (fiberLegendre F v) v := by
    by_cases hv : v = 0
    · subst hv
      rw [IsMinkowskiNorm.fiberLegendre_zero hF]
      exact hasFDerivAt_halfSq_zero_of_isMinkowskiNorm hF
    · rw [fiberLegendre_def]
      exact ((hF.contDiffAt_halfSq hv).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (halfSq F) (fiberLegendre F v) (v + (0 : ℝ) • w) := by simpa using hd
  have hγ : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v
  exact hd'.comp_hasDerivAt 0 hγ

private lemma fiberLegendre_eq_dualTransport {m : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V)
    {F : V → ℝ} (hF : IsMinkowskiNorm F) (v : V) :
    fiberLegendre F v = dualTransportEquiv e (legendreMap (fun y ↦ F (e y)) (e.symm v)) := by
  have hF₀ := isMinkowskiNorm_comp_equiv e hF
  by_cases hv : v = 0
  · subst hv
    rw [IsMinkowskiNorm.fiberLegendre_zero hF, _root_.map_zero, hF₀.legendreMap_zero,
      _root_.map_zero]
  · let eL : EuclideanSpace ℝ (Fin m) →L[ℝ] V := e.toContinuousLinearMap
    have hd : DifferentiableAt ℝ (halfSq F) (eL (e.symm v)) := by
      change DifferentiableAt ℝ (halfSq F) (e (e.symm v))
      rw [e.apply_symm_apply]; exact (hF.contDiffAt_halfSq hv).differentiableAt (by simp)
    have hcomp : fderiv ℝ (halfSq (fun y ↦ F (e y))) (e.symm v) =
        (fderiv ℝ (halfSq F) v).comp eL := by
      rw [show halfSq (fun y ↦ F (e y)) = halfSq F ∘ eL from rfl,
        (hd.hasFDerivAt.comp (e.symm v) eL.hasFDerivAt).fderiv]
      change (fderiv ℝ (halfSq F) (e (e.symm v))).comp eL = _; rw [e.apply_symm_apply]
    ext w; rw [fiberLegendre_apply, dualTransportEquiv_apply, inner_legendreMap, hcomp]; simp [eL]

private lemma fiberLegendreH_eq_dualTransport {m : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] V)
    {F : V → ℝ} (hF : IsMinkowskiNorm F) (p : V →L[ℝ] ℝ) :
    fiberLegendreH F p = e (legendreInv (fun y ↦ F (e y)) ((dualTransportEquiv e).symm p)) := by
  classical
  have hF₀ := isMinkowskiNorm_comp_equiv e hF
  by_cases hp : p = 0
  · subst hp; simp
  · have hξ : (dualTransportEquiv e).symm p ≠ 0 := fun h0 ↦
      hp (by simpa using congrArg (dualTransportEquiv e) h0)
    set y := legendreInv (fun z ↦ F (e z)) ((dualTransportEquiv e).symm p)
    have hey : e y ≠ 0 := fun h0 ↦ hF₀.legendreInv_ne_zero hξ (e.injective (by simpa using h0))
    have hLy : fiberLegendre F (e y) = p := by
      rw [fiberLegendre_eq_dualTransport e hF, e.symm_apply_apply, hF₀.legendreMap_legendreInv,
        ContinuousLinearEquiv.apply_symm_apply]
    have hex : ∃ v ≠ 0, fiberLegendre F v = p := ⟨e y, hey, hLy⟩
    rw [fiberLegendreH_apply, ite_eq_right_iff.mpr (fun h ↦ (hp h).elim), dite_eq_left hex]
    have hspec := hex.choose_spec.2; rw [fiberLegendre_eq_dualTransport e hF] at hspec
    have hleg : legendreMap (fun z ↦ F (e z)) (e.symm hex.choose) =
        (dualTransportEquiv e).symm p := by simpa using congrArg (dualTransportEquiv e).symm hspec
    exact (e.apply_symm_apply hex.choose).symm.trans
      (congrArg e ((hF₀.legendreInv_eq_iff _ _).mpr hleg).symm)

/-- **Coordinate-Free Dual Minkowski Norm Theorem.** `IsMinkowskiNorm (covectorDualNorm F)`. -/
theorem IsMinkowskiNorm.covectorDualNorm {F : V → ℝ} (hF : IsMinkowskiNorm F) :
    IsMinkowskiNorm (PaperLib.FinslerGeometry.covectorDualNorm F) := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V := stdEquiv
  let ψ : (V →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (dualTransportEquiv e).symm.toContinuousLinearMap
  rw [show PaperLib.FinslerGeometry.covectorDualNorm F = dualNorm (fun y ↦ F (e y)) ∘ ψ from
    funext (covectorDualNorm_eq_dualNorm_comp e F)]
  exact (IsMinkowskiNorm.dualNorm_isMinkowskiNorm
    (isMinkowskiNorm_comp_equiv e hF)).comp_continuousLinearMap
    (L := ψ) (dualTransportEquiv e).symm.injective

/-- Left-inverse identity `fiberLegendreH F (fiberLegendre F v) = v` for a Minkowski norm `F`. -/
theorem IsMinkowskiNorm.fiberLegendreH_fiberLegendre {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (v : V) : fiberLegendreH F (fiberLegendre F v) = v := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V := stdEquiv
  rw [fiberLegendre_eq_dualTransport e hF, fiberLegendreH_eq_dualTransport e hF,
    ContinuousLinearEquiv.symm_apply_apply,
    (isMinkowskiNorm_comp_equiv e hF).legendreInv_legendreMap, e.apply_symm_apply]

/-- Right-inverse identity `fiberLegendre F (fiberLegendreH F p) = p` for a Minkowski norm `F`. -/
theorem IsMinkowskiNorm.fiberLegendre_fiberLegendreH {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (p : V →L[ℝ] ℝ) : fiberLegendre F (fiberLegendreH F p) = p := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V := stdEquiv
  rw [fiberLegendreH_eq_dualTransport e hF, fiberLegendre_eq_dualTransport e hF,
    e.symm_apply_apply, (isMinkowskiNorm_comp_equiv e hF).legendreMap_legendreInv,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Characterization `fiberLegendreH F p = v ↔ fiberLegendre F v = p` for a Minkowski norm `F`. -/
theorem IsMinkowskiNorm.fiberLegendreH_eq_iff {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (p : V →L[ℝ] ℝ) (v : V) : fiberLegendreH F p = v ↔ fiberLegendre F v = p :=
  ⟨fun h ↦ h ▸ IsMinkowskiNorm.fiberLegendre_fiberLegendreH hF p,
   fun h ↦ h ▸ IsMinkowskiNorm.fiberLegendreH_fiberLegendre hF v⟩

/-- Positive `1`-homogeneity of `fiberLegendreH F` for `0 < t`. -/
theorem IsMinkowskiNorm.fiberLegendreH_pos_smul {F : V → ℝ} (hF : IsMinkowskiNorm F)
    {t : ℝ} (ht : 0 < t) (p : V →L[ℝ] ℝ) :
    fiberLegendreH F (t • p) = t • fiberLegendreH F p := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V := stdEquiv
  rw [fiberLegendreH_eq_dualTransport e hF, fiberLegendreH_eq_dualTransport e hF, map_smul,
    (isMinkowskiNorm_comp_equiv e hF).legendreInv_pos_smul ht, map_smul]

/-- Bundled bijection `V ≃ (V →L[ℝ] ℝ)` given by `fiberLegendre F` and `fiberLegendreH F`. -/
noncomputable def fiberLegendreEquiv {F : V → ℝ} (hF : IsMinkowskiNorm F) : V ≃ (V →L[ℝ] ℝ) where
  toFun := fiberLegendre F
  invFun := fiberLegendreH F
  left_inv := IsMinkowskiNorm.fiberLegendreH_fiberLegendre hF
  right_inv := IsMinkowskiNorm.fiberLegendre_fiberLegendreH hF

theorem fiberLegendreEquiv_def {F : V → ℝ} (hF : IsMinkowskiNorm F) : fiberLegendreEquiv hF =
    ⟨fiberLegendre F, fiberLegendreH F, IsMinkowskiNorm.fiberLegendreH_fiberLegendre hF,
      IsMinkowskiNorm.fiberLegendre_fiberLegendreH hF⟩ := by rfl

@[simp, grind =] theorem fiberLegendreEquiv_apply {F : V → ℝ} (hF : IsMinkowskiNorm F) (v : V) :
    fiberLegendreEquiv hF v = fiberLegendre F v := by rfl

@[simp, grind =] theorem fiberLegendreEquiv_symm_apply {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (p : V →L[ℝ] ℝ) : (fiberLegendreEquiv hF).symm p = fiberLegendreH F p := by rfl

/-- **Fiberwise Legendre Isometry.** `covectorDualNorm F (fiberLegendre F v) = F v` for `v : V`. -/
theorem IsMinkowskiNorm.covectorDualNorm_fiberLegendre {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (v : V) : PaperLib.FinslerGeometry.covectorDualNorm F (fiberLegendre F v) = F v := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V := stdEquiv
  have hF₀ := isMinkowskiNorm_comp_equiv e hF
  rw [covectorDualNorm_eq_dualNorm_comp e F, fiberLegendre_eq_dualTransport e hF,
    ContinuousLinearEquiv.symm_apply_apply]
  by_cases hv : v = 0
  · subst hv; simp [hF₀.legendreMap_zero, dualNorm_zero, hF.map_zero]
  · rw [hF₀.dualNorm_legendreMap (fun h0 ↦ hv (by simpa using congrArg e h0))]; simp

/-- Evaluating `F` on `fiberLegendreH F p` recovers `covectorDualNorm F p`. -/
theorem IsMinkowskiNorm.apply_fiberLegendreH_eq_covectorDualNorm {F : V → ℝ}
    (hF : IsMinkowskiNorm F) (p : V →L[ℝ] ℝ) :
    F (fiberLegendreH F p) = PaperLib.FinslerGeometry.covectorDualNorm F p := by
  conv_rhs => rw [← IsMinkowskiNorm.fiberLegendre_fiberLegendreH hF p]
  exact (IsMinkowskiNorm.covectorDualNorm_fiberLegendre hF (fiberLegendreH F p)).symm

/-- Canonical pairing identity `p (fiberLegendreH F p) = covectorDualNorm F p ^ 2`. -/
theorem IsMinkowskiNorm.apply_fiberLegendreH_self {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (p : V →L[ℝ] ℝ) :
    p (fiberLegendreH F p) = PaperLib.FinslerGeometry.covectorDualNorm F p ^ 2 := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V := stdEquiv
  rw [fiberLegendreH_eq_dualTransport e hF, ← inner_dualTransportEquiv_symm e p,
    (isMinkowskiNorm_comp_equiv e hF).inner_legendreInv_self, ← covectorDualNorm_eq_dualNorm_comp]

/-- **Legendre--Fenchel Pairing Formula.**
`fiberHamiltonian F p = p (fiberLegendreH F p) - halfSq F (fiberLegendreH F p)`. -/
theorem IsMinkowskiNorm.fiberHamiltonian_eq_pairing_sub {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (p : V →L[ℝ] ℝ) :
    fiberHamiltonian F p = p (fiberLegendreH F p) - halfSq F (fiberLegendreH F p) := by
  rw [fiberHamiltonian_apply, halfSq_apply, halfSq_apply,
    IsMinkowskiNorm.apply_fiberLegendreH_self hF p,
    IsMinkowskiNorm.apply_fiberLegendreH_eq_covectorDualNorm hF p]; ring

/-- **Fréchet Derivative of the Fiberwise Hamiltonian.** At every `p : V →L[ℝ] ℝ`,
`fiberHamiltonian F` has Fréchet derivative `q ↦ q (fiberLegendreH F p)`. -/
theorem IsMinkowskiNorm.hasFDerivAt_fiberHamiltonian {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (p : V →L[ℝ] ℝ) :
    HasFDerivAt (fiberHamiltonian F) (ContinuousLinearMap.apply ℝ ℝ (fiberLegendreH F p)) p := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V := stdEquiv
  let ψ : (V →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (dualTransportEquiv e).symm.toContinuousLinearMap
  have heq : fiberHamiltonian F = halfSq (dualNorm (fun y ↦ F (e y))) ∘ ψ := by
    ext q; rw [fiberHamiltonian_apply, Function.comp_apply, halfSq_apply, halfSq_apply,
      covectorDualNorm_eq_dualNorm_comp e F q]; rfl
  rw [heq]
  refine (((isMinkowskiNorm_comp_equiv e hF).hasFDerivAt_halfSq_dualNorm (ψ p)).comp p
    ψ.hasFDerivAt).congr_fderiv ?_
  ext q; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply, ψ]
  change ⟪legendreInv (fun y ↦ F (e y)) ((dualTransportEquiv e).symm p),
    (dualTransportEquiv e).symm q⟫ = q (fiberLegendreH F p)
  rw [real_inner_comm, inner_dualTransportEquiv_symm, fiberLegendreH_eq_dualTransport e hF]

/-- Pointwise evaluation of `fderiv ℝ (fiberHamiltonian F) p` on `q : V →L[ℝ] ℝ`. -/
theorem IsMinkowskiNorm.fderiv_fiberHamiltonian_apply {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (p q : V →L[ℝ] ℝ) : fderiv ℝ (fiberHamiltonian F) p q = q (fiberLegendreH F p) := by
  rw [(IsMinkowskiNorm.hasFDerivAt_fiberHamiltonian hF p).fderiv, ContinuousLinearMap.apply_apply]

/-- Smoothness of `fiberLegendreH F` on `{0}ᶜ` for any Minkowski norm `F`. -/
theorem IsMinkowskiNorm.contDiffOn_fiberLegendreH {F : V → ℝ} (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (fiberLegendreH F) ({(0 : V →L[ℝ] ℝ)}ᶜ : Set (V →L[ℝ] ℝ)) := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] V := stdEquiv
  let eL : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V := e.toContinuousLinearMap
  let ψ : (V →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (dualTransportEquiv e).symm.toContinuousLinearMap
  rw [show fiberLegendreH F = eL ∘ legendreInv (fun y ↦ F (e y)) ∘ ψ from
    funext fun p ↦ fiberLegendreH_eq_dualTransport e hF p]
  exact eL.contDiff.comp_contDiffOn
    ((IsMinkowskiNorm.contDiffOn_legendreInv (isMinkowskiNorm_comp_equiv e hF)).comp
      ψ.contDiff.contDiffOn fun _ hp h0 ↦
        hp ((dualTransportEquiv e).symm.injective (by simpa [ψ] using h0)))

/-- Smoothness of `fiberHamiltonian F` on `{0}ᶜ` for any Minkowski norm `F`. -/
theorem IsMinkowskiNorm.contDiffOn_fiberHamiltonian {F : V → ℝ} (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (fiberHamiltonian F) ({(0 : V →L[ℝ] ℝ)}ᶜ : Set (V →L[ℝ] ℝ)) := by
  rw [fiberHamiltonian_def]; exact (IsMinkowskiNorm.covectorDualNorm hF).contDiffOn_halfSq

end FiberLegendreFiniteDimensional

/-! ### 3. Non-Differentiability at Zero for Non-Linear Homogeneous Maps & Randers Witness -/

section NonDifferentiabilityAtZero
/-- **Linearity Criterion for Differentiability at `0` of Positively `1`-Homogeneous Maps.** -/
theorem differentiableAt_zero_iff_exists_continuousLinearMap_of_posHomogeneous
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {Φ : E₁ → E₂} (h0 : Φ 0 = 0)
    (hhom : ∀ (t : ℝ), 0 < t → ∀ x, Φ (t • x) = t • Φ x) :
    DifferentiableAt ℝ Φ 0 ↔ ∃ L : E₁ →L[ℝ] E₂, ∀ x, Φ x = L x := by
  constructor
  · intro hd; refine ⟨fderiv ℝ Φ 0, fun x ↦ ?_⟩; by_contra hne
    have hpos : 0 < ‖Φ x - fderiv ℝ Φ 0 x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hden : 0 < ‖x‖ + 1 := by positivity
    set ε : ℝ := ‖Φ x - fderiv ℝ Φ 0 x‖ / (‖x‖ + 1)
    have ho := hd.hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at ho
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (ho (div_pos hpos hden))
    set t : ℝ := δ / (2 * (‖x‖ + 1))
    have ht : 0 < t := div_pos hδ (by positivity)
    have hmem : t • x ∈ Metric.ball (0 : E₁) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      have h1 : t * ‖x‖ < t * (‖x‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖x‖) ht
      have h2 : t * (‖x‖ + 1) = δ / 2 := by dsimp only [t]; field_simp [hden.ne']
      linarith [h1, h2]
    have hb := hball (t • x) hmem
    simp only [zero_add, h0, sub_zero, hhom t ht x, map_smul, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht.le] at hb
    have hle : ‖Φ x - fderiv ℝ Φ 0 x‖ ≤ ε * ‖x‖ :=
      le_of_mul_le_mul_left (by linarith [hb] : t * ‖Φ x - fderiv ℝ Φ 0 x‖ ≤ t * (ε * ‖x‖)) ht
    have hlt : ε * ‖x‖ < ‖Φ x - fderiv ℝ Φ 0 x‖ := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
    linarith
  · rintro ⟨L, hL⟩; rw [show Φ = L from funext hL]; exact L.differentiableAt

/-- Differentiability of `fiberLegendreH F` at `0` forces `IsReversible F`. -/
theorem IsMinkowskiNorm.isReversible_of_differentiableAt_fiberLegendreH_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : V → ℝ} (hF : IsMinkowskiNorm F) (hd : DifferentiableAt ℝ (fiberLegendreH F) 0) :
    IsReversible F := by
  obtain ⟨L, hL⟩ := (differentiableAt_zero_iff_exists_continuousLinearMap_of_posHomogeneous
    (fiberLegendreH_zero F) (fun _ ht p ↦ IsMinkowskiNorm.fiberLegendreH_pos_smul hF ht p)).mp hd
  have hodd_L : ∀ v : V, fiberLegendre F (-v) = -fiberLegendre F v := fun v ↦ by
    apply (fiberLegendreEquiv hF).symm.injective
    simp only [fiberLegendreEquiv_symm_apply, IsMinkowskiNorm.fiberLegendreH_fiberLegendre hF]
    rw [hL (-fiberLegendre F v), map_neg, ← hL (fiberLegendre F v),
      IsMinkowskiNorm.fiberLegendreH_fiberLegendre hF]
  rw [isReversible_iff]; intro v
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
    have heul : ∀ {u : V}, u ≠ 0 → fiberLegendre F u u = F u ^ 2 := fun {u} hu ↦ by
      rw [fiberLegendre_apply]
      simpa only [two_mul_halfSq] using
        (isPosHomogeneousOn_halfSq hF.isPosHomogeneousOn).fderiv_apply_self_real hu
          ((hF.contDiffAt_halfSq hu).differentiableAt (by simp))
    have hsq : F (-v) ^ 2 = F v ^ 2 := by
      rw [← heul hnv, hodd_L v]
      change -(fiberLegendre F v (-v)) = F v ^ 2; rw [map_neg, neg_neg, heul hv]
    nlinarith [hF.nonneg (-v), hF.nonneg v]

private lemma isMinkowskiNorm_planarRanders :
    IsMinkowskiNorm (alphaBetaNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) (fun s ↦ 1 + s)) := by
  have hcov : covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 1 / 4 := by
    rw [covectorNormSq_one_single]; norm_num
  have hreg : IsRegularGenAlphaBetaProfile (fun _ s ↦ 1 + s)
      (covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ))) := by
    rw [hcov]; exact isRegularGenAlphaBetaProfile_randers (by norm_num) (by norm_num)
  exact isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile Matrix.PosDef.one _ hreg

private lemma not_isReversible_planarRanders :
    ¬ IsReversible (alphaBetaNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) (fun s ↦ 1 + s)) := by
  rw [isReversible_iff]; intro hrev
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hbe₀ : ⟪b, e₀⟫ = 1 / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [b, e₀, EuclideanSpace.single]
  have hpos_val : alphaBetaNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) b (fun s ↦ 1 + s) e₀ = 3 / 2 := by
    rw [alphaBetaNorm_apply, ite_eq_right_iff.mpr (fun h ↦ (he₀_ne h).elim), riemannianNorm_one,
      he₀_norm, hbe₀]; norm_num
  have hneg_val : alphaBetaNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) b (fun s ↦ 1 + s) (-e₀) = 1 / 2 := by
    rw [alphaBetaNorm_apply, ite_eq_right_iff.mpr (fun h ↦ (neg_ne_zero.mpr he₀_ne h).elim),
      riemannianNorm_one, norm_neg, he₀_norm, inner_neg_right, hbe₀]; norm_num
  have heq := hrev e₀
  change alphaBetaNorm 1 b (fun s ↦ 1 + s) (-e₀) = alphaBetaNorm 1 b (fun s ↦ 1 + s) e₀ at heq
  linarith

/-- For the planar Randers Minkowski norm `F(y) = ‖y‖ + ½ y₀`, `fiberLegendreH F` is **not**
differentiable at `0`. -/
theorem not_differentiableAt_fiberLegendreH_randers_zero :
    ¬ DifferentiableAt ℝ
      (fiberLegendreH (alphaBetaNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) (fun s ↦ 1 + s))) 0 := fun hd ↦
  not_isReversible_planarRanders
    (IsMinkowskiNorm.isReversible_of_differentiableAt_fiberLegendreH_zero
      isMinkowskiNorm_planarRanders hd)

/-- For the planar Randers Minkowski norm `F(y) = ‖y‖ + ½ y₀`, `legendreInv F` is **not**
differentiable at `0`. -/
theorem not_differentiableAt_legendreInv_randers_zero :
    ¬ DifferentiableAt ℝ
      (legendreInv (alphaBetaNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) (fun s ↦ 1 + s))) 0 := by
  set F := alphaBetaNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) (fun s ↦ 1 + s)
  intro hd; apply not_differentiableAt_fiberLegendreH_randers_zero
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap
  rw [show fiberLegendreH F = legendreInv F ∘ D from funext fun p ↦
    fiberLegendreH_eq_dualTransport (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
      isMinkowskiNorm_planarRanders p]
  exact (show DifferentiableAt ℝ (legendreInv F) (D 0) by simpa using hd).comp 0 D.differentiableAt

end NonDifferentiabilityAtZero

/-! ### 4. Induced Dual Fiber Metric and `0`-Homogeneous Orthonormal Frame Identity -/

section DualOrthonormalFrame
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
/-- Symmetry of `g*_p = fundamentalTensor (covectorDualNorm F) p` for `p ≠ 0`. -/
theorem IsMinkowskiNorm.fundamentalTensor_covectorDualNorm_symm {F : V → ℝ}
    (hF : IsMinkowskiNorm F) {p : V →L[ℝ] ℝ} (hp : p ≠ 0) (q r : V →L[ℝ] ℝ) :
    fundamentalTensor (PaperLib.FinslerGeometry.covectorDualNorm F) p q r =
      fundamentalTensor (PaperLib.FinslerGeometry.covectorDualNorm F) p r q :=
  (IsMinkowskiNorm.covectorDualNorm hF).fundamentalTensor_symm hp q r

/-- Positive definiteness of `g*_p = fundamentalTensor (covectorDualNorm F) p` for `p ≠ 0`. -/
theorem IsMinkowskiNorm.fundamentalTensor_covectorDualNorm_pos {F : V → ℝ}
    (hF : IsMinkowskiNorm F) {p : V →L[ℝ] ℝ} (hp : p ≠ 0) {q : V →L[ℝ] ℝ} (hq : q ≠ 0) :
    0 < fundamentalTensor (PaperLib.FinslerGeometry.covectorDualNorm F) p q q :=
  (IsMinkowskiNorm.covectorDualNorm hF).fundamentalTensor_pos hp hq

/-- Positive `0`-homogeneity of `fundamentalTensor (covectorDualNorm F)` on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.isPosHomogeneousOn_fundamentalTensor_covectorDualNorm {F : V → ℝ}
    (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 0 ({(0 : V →L[ℝ] ℝ)}ᶜ : Set (V →L[ℝ] ℝ))
      (fundamentalTensor (PaperLib.FinslerGeometry.covectorDualNorm F)) := by
  rw [funext (fundamentalTensor_def (PaperLib.FinslerGeometry.covectorDualNorm F))]
  exact LorentzFinsler.isPosHomogeneousOn_fundamentalTensor isOpen_compl_singleton
    LorentzFinsler.isPosCone_compl_singleton_zero
    ((IsMinkowskiNorm.covectorDualNorm hF).contDiffOn_halfSq.of_le (by simp))
    (isPosHomogeneousOn_halfSq (IsMinkowskiNorm.covectorDualNorm hF).isPosHomogeneousOn)

/-- Scaling invariance `g*_{t • p} = g*_p` for `p ≠ 0` and `0 < t`. -/
theorem IsMinkowskiNorm.fundamentalTensor_covectorDualNorm_smul {F : V → ℝ}
    (hF : IsMinkowskiNorm F) {p : V →L[ℝ] ℝ} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    fundamentalTensor (PaperLib.FinslerGeometry.covectorDualNorm F) (t • p) =
      fundamentalTensor (PaperLib.FinslerGeometry.covectorDualNorm F) p := by
  simpa using
    IsMinkowskiNorm.isPosHomogeneousOn_fundamentalTensor_covectorDualNorm hF hp ht

/-- **Euler's Quadratic Identity.** `fiberHamiltonian F p = ½ g*_p(p, p)` at every `p ≠ 0`. -/
theorem IsMinkowskiNorm.fiberHamiltonian_eq_half_fundamentalTensor_self {F : V → ℝ}
    (hF : IsMinkowskiNorm F) {p : V →L[ℝ] ℝ} (hp : p ≠ 0) :
    fiberHamiltonian F p =
      (1 / 2 : ℝ) * fundamentalTensor (PaperLib.FinslerGeometry.covectorDualNorm F) p p p := by
  rw [(IsMinkowskiNorm.covectorDualNorm hF).fundamentalTensor_apply_self_self hp,
    fiberHamiltonian_apply, halfSq_apply]; ring

/-- Nonnegative `2`-homogeneity `fiberHamiltonian F (t • p) = t ^ 2 * fiberHamiltonian F p`. -/
theorem IsMinkowskiNorm.fiberHamiltonian_smul_nonneg {F : V → ℝ} (hF : IsMinkowskiNorm F)
    {t : ℝ} (ht : 0 ≤ t) (p : V →L[ℝ] ℝ) :
    fiberHamiltonian F (t • p) = t ^ 2 * fiberHamiltonian F p := by
  rw [fiberHamiltonian_apply, fiberHamiltonian_apply, halfSq_apply, halfSq_apply,
    (IsMinkowskiNorm.covectorDualNorm hF).smul_nonneg ht p]; ring

/-- Full `2`-homogeneity of `fiberHamiltonian F` for all `t : ℝ` when `F` is reversible. -/
theorem IsMinkowskiNorm.fiberHamiltonian_smul_of_isReversible {F : V → ℝ} (hF : IsMinkowskiNorm F)
    (hrev : IsReversible F) (t : ℝ) (p : V →L[ℝ] ℝ) :
    fiberHamiltonian F (t • p) = t ^ 2 * fiberHamiltonian F p := by
  rcases le_or_gt 0 t with ht | ht
  · exact IsMinkowskiNorm.fiberHamiltonian_smul_nonneg hF ht p
  · rw [show t • p = (-t) • (-p) from (neg_smul_neg t p).symm,
      IsMinkowskiNorm.fiberHamiltonian_smul_nonneg hF (by linarith : 0 ≤ -t) (-p),
      fiberHamiltonian_apply, fiberHamiltonian_apply, halfSq_apply, halfSq_apply,
      isReversible_iff.mp (IsReversible.covectorDualNorm hrev) p]; ring

private noncomputable def dualModelEquiv :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃L[ℝ] (V →L[ℝ] ℝ) := dualTransportEquiv stdEquiv

private noncomputable def dualBilinMatrix (T : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) :
    Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
  Matrix.of fun i j ↦
    T (dualModelEquiv (EuclideanSpace.single i 1)) (dualModelEquiv (EuclideanSpace.single j 1))

private noncomputable def dualFrameMatrix (T : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) :
    Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ := by
  classical
  exact if hA : (dualBilinMatrix T).PosDef then
    (Classical.choose (exists_isUnit_transpose_mul_self_eq hA))⁻¹ else 0

private noncomputable def dualOrthonormalFrameAux (F : V → ℝ) (p : V →L[ℝ] ℝ)
    (i : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
  dualModelEquiv (WithLp.toLp 2 fun k ↦
    dualFrameMatrix (fundamentalTensor (covectorDualNorm F) p) k i)

private lemma dualBilinMatrix_dotProduct_mulVec (T : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (u w : Fin (Module.finrank ℝ V) → ℝ) :
    u ⬝ᵥ (dualBilinMatrix T *ᵥ w) =
      T (dualModelEquiv (WithLp.toLp 2 u)) (dualModelEquiv (WithLp.toLp 2 w)) := by
  have hexp : ∀ z : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      z = ∑ k : Fin (Module.finrank ℝ V), z k • EuclideanSpace.single k (1 : ℝ) := fun z ↦ by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hexp (WithLp.toLp 2 u), hexp (WithLp.toLp 2 w)]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct, mulVec, dualBilinMatrix, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_dualFrameMatrix_factor {F : V → ℝ} (hF : IsMinkowskiNorm F) {p : V →L[ℝ] ℝ}
    (hp : p ≠ 0) :
    ∃ M : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ,
      M * M⁻¹ = 1 ∧ Mᵀ * M = dualBilinMatrix (fundamentalTensor (covectorDualNorm F) p) ∧
      dualFrameMatrix (fundamentalTensor (covectorDualNorm F) p) = M⁻¹ := by
  classical
  set T := fundamentalTensor (covectorDualNorm F) p
  have hA : (dualBilinMatrix T).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; ext i j
      simp only [transpose_apply, dualBilinMatrix, of_apply]
      exact IsMinkowskiNorm.fundamentalTensor_covectorDualNorm_symm hF hp _ _
    · have hto : dualModelEquiv (V := V) (WithLp.toLp 2 v) ≠ 0 := fun h0 ↦
        hv (congrArg WithLp.ofLp (dualModelEquiv.injective (by simpa using h0)))
      simpa only [star_trivial, dualBilinMatrix_dotProduct_mulVec] using
        IsMinkowskiNorm.fundamentalTensor_covectorDualNorm_pos hF hp hto
  set M := Classical.choose (exists_isUnit_transpose_mul_self_eq hA)
  have hspec := Classical.choose_spec (exists_isUnit_transpose_mul_self_eq hA)
  exact ⟨M, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hspec.1), hspec.2,
    by simp [dualFrameMatrix, dite_eq_left hA, M]⟩

private lemma dualOrthonormalFrameAux_orthonormal {F : V → ℝ} (hF : IsMinkowskiNorm F)
    {p : V →L[ℝ] ℝ} (hp : p ≠ 0) (i j : Fin (Module.finrank ℝ V)) :
    fundamentalTensor (covectorDualNorm F) p
      (dualOrthonormalFrameAux F p i) (dualOrthonormalFrameAux F p j) =
      if i = j then 1 else 0 := by
  obtain ⟨M, hMN, hMM, hN⟩ := exists_dualFrameMatrix_factor hF hp
  simp only [dualOrthonormalFrameAux, ← dualBilinMatrix_dotProduct_mulVec, hN]
  set A := dualBilinMatrix (fundamentalTensor (covectorDualNorm F) p)
  have hNAN : (M⁻¹)ᵀ * A * M⁻¹ = 1 := by
    rw [← hMM, Matrix.mul_assoc, Matrix.mul_assoc Mᵀ M M⁻¹, hMN, Matrix.mul_one,
      ← transpose_mul, hMN, transpose_one]
  have hentry : (fun k ↦ M⁻¹ k i) ⬝ᵥ (A *ᵥ fun l ↦ M⁻¹ l j) = ((M⁻¹)ᵀ * A * M⁻¹) i j := by
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hentry, congrFun (congrFun hNAN i) j]; exact Matrix.one_apply

private lemma dualOrthonormalFrameAux_parseval {F : V → ℝ} (hF : IsMinkowskiNorm F)
    {p : V →L[ℝ] ℝ} (hp : p ≠ 0) (q r : V →L[ℝ] ℝ) :
    fundamentalTensor (covectorDualNorm F) p q r =
      ∑ i : Fin (Module.finrank ℝ V),
        fundamentalTensor (covectorDualNorm F) p q (dualOrthonormalFrameAux F p i) *
          fundamentalTensor (covectorDualNorm F) p r (dualOrthonormalFrameAux F p i) := by
  obtain ⟨M, hMN, hMM, hN⟩ := exists_dualFrameMatrix_factor hF hp
  let T := fundamentalTensor (covectorDualNorm F) p
  have hAN : dualBilinMatrix T * M⁻¹ = Mᵀ := by
    rw [← hMM, Matrix.mul_assoc, hMN, Matrix.mul_one]
  let u := (dualModelEquiv.symm q).ofLp; let w := (dualModelEquiv.symm r).ofLp
  have hq : q = dualModelEquiv (WithLp.toLp 2 u) := by simp [u]
  have hr : r = dualModelEquiv (WithLp.toLp 2 w) := by simp [w]
  have hcoeff : ∀ (z : Fin (Module.finrank ℝ V) → ℝ) (i : Fin (Module.finrank ℝ V)),
      T (dualModelEquiv (WithLp.toLp 2 z)) (dualOrthonormalFrameAux F p i) = (M *ᵥ z) i :=
    fun z i ↦ by
      change T (dualModelEquiv (WithLp.toLp 2 z))
        (dualModelEquiv (WithLp.toLp 2 fun k ↦ dualFrameMatrix T k i)) = (M *ᵥ z) i
      have hcol : (dualBilinMatrix T *ᵥ fun l ↦ M⁻¹ l i) =
          fun k ↦ (dualBilinMatrix T * M⁻¹) k i := rfl
      rw [← dualBilinMatrix_dotProduct_mulVec, hN, hcol, hAN]
      simp only [dotProduct, mulVec, transpose_apply, mul_comm]
  conv_lhs => rw [hq, hr, ← dualBilinMatrix_dotProduct_mulVec, ← hMM, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
  change (M *ᵥ u) ⬝ᵥ (M *ᵥ w) = _
  rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hq, hr, hcoeff u i, hcoeff w i]

/-- **Existence of a `0`-Homogeneous Dual Orthonormal Frame.** For any Minkowski norm `F` on a
finite-dimensional real normed space `V`, there exists a `0`-homogeneous `g*_p`-orthonormal frame
`X : (V →L[ℝ] ℝ) → Fin (Module.finrank ℝ V) → (V →L[ℝ] ℝ)` on `{0}ᶜ` satisfying
`fiberHamiltonian F p = (1 / 2) * ∑ i, (g*_p(p, X p i)) ^ 2`. -/
theorem IsMinkowskiNorm.exists_dualOrthonormalFrame {F : V → ℝ} (hF : IsMinkowskiNorm F) :
    ∃ X : (V →L[ℝ] ℝ) → Fin (Module.finrank ℝ V) → (V →L[ℝ] ℝ),
      (∀ p ≠ 0, ∀ t : ℝ, 0 < t → ∀ i, X (t • p) i = X p i) ∧
      (∀ p ≠ 0, ∀ i j,
        fundamentalTensor (PaperLib.FinslerGeometry.covectorDualNorm F) p (X p i) (X p j) =
          if i = j then 1 else 0) ∧
      (∀ p ≠ 0, fiberHamiltonian F p =
        (1 / 2 : ℝ) * ∑ i,
          (fundamentalTensor (PaperLib.FinslerGeometry.covectorDualNorm F) p p (X p i)) ^ 2) := by
  refine ⟨dualOrthonormalFrameAux F, ?_,
    fun _ hp i j ↦ dualOrthonormalFrameAux_orthonormal hF hp i j, fun p hp ↦ ?_⟩
  · intro p hp t ht i
    simp only [dualOrthonormalFrameAux,
      IsMinkowskiNorm.fundamentalTensor_covectorDualNorm_smul hF hp ht]
  · rw [IsMinkowskiNorm.fiberHamiltonian_eq_half_fundamentalTensor_self hF hp,
      dualOrthonormalFrameAux_parseval hF hp p p]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

end DualOrthonormalFrame

/-! ### 5. Sharpness Witness: Planar `ℓ⁴` Gauge (`lpFourNorm`) -/

section LpFourWitness
/-- The planar `ℓ⁴` norm `(y₀⁴ + y₁⁴)^{1/4}` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lpFourNorm (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (Real.sqrt (y 0 ^ 4 + y 1 ^ 4))

theorem lpFourNorm_def :
    lpFourNorm =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (Real.sqrt (y 0 ^ 4 + y 1 ^ 4)) := by rfl

theorem lpFourNorm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    lpFourNorm y = Real.sqrt (Real.sqrt (y 0 ^ 4 + y 1 ^ 4)) := by rfl

/-- Nonnegativity of `lpFourNorm`. -/
theorem lpFourNorm_nonneg (y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ lpFourNorm y := Real.sqrt_nonneg _

/-- Raising `lpFourNorm y` to the fourth power recovers `y 0 ^ 4 + y 1 ^ 4`. -/
theorem pow_four_lpFourNorm (y : EuclideanSpace ℝ (Fin 2)) :
    lpFourNorm y ^ 4 = y 0 ^ 4 + y 1 ^ 4 := by
  have h1 : 0 ≤ y 0 ^ 4 + y 1 ^ 4 := by positivity
  have h2 : lpFourNorm y ^ 2 = Real.sqrt (y 0 ^ 4 + y 1 ^ 4) := Real.sq_sqrt (Real.sqrt_nonneg _)
  calc lpFourNorm y ^ 4 = (lpFourNorm y ^ 2) ^ 2 := by ring
    _ = y 0 ^ 4 + y 1 ^ 4 := by rw [h2, Real.sq_sqrt h1]

/-- `lpFourNorm` vanishes at `0`. -/
theorem lpFourNorm_zero : lpFourNorm 0 = 0 := by simp [lpFourNorm_apply]

private lemma sum_pow_four_pos {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    0 < y 0 ^ 4 + y 1 ^ 4 := by
  have hex : ∃ i : Fin 2, y i ≠ 0 := by
    by_contra hall; push Not at hall; exact hy (by ext i; exact hall i)
  rcases Fin.exists_fin_two.mp hex with h0 | h1
  · have hpos : 0 < (y 0 ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_ne_zero h0)
    nlinarith [show (y 0 ^ 2) ^ 2 = y 0 ^ 4 by ring, show 0 ≤ y 1 ^ 4 by positivity]
  · have hpos : 0 < (y 1 ^ 2) ^ 2 := sq_pos_of_pos (sq_pos_of_ne_zero h1)
    nlinarith [show (y 1 ^ 2) ^ 2 = y 1 ^ 4 by ring, show 0 ≤ y 0 ^ 4 by positivity]

/-- `lpFourNorm` is strictly positive off `0`. -/
theorem lpFourNorm_pos {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) : 0 < lpFourNorm y :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sum_pow_four_pos hy))

/-- Absolute `1`-homogeneity of `lpFourNorm` under real scalar multiplication. -/
theorem lpFourNorm_smul (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    lpFourNorm (t • y) = |t| * lpFourNorm y := by
  have h1 : (t * y 0) ^ 4 + (t * y 1) ^ 4 = (t ^ 2) ^ 2 * (y 0 ^ 4 + y 1 ^ 4) := by ring
  rw [lpFourNorm_apply, lpFourNorm_apply]
  change Real.sqrt (Real.sqrt ((t * y 0) ^ 4 + (t * y 1) ^ 4)) = _
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg t),
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- Positive `1`-homogeneity of `lpFourNorm` on `{0}ᶜ`. -/
theorem isPosHomogeneousOn_lpFourNorm :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) lpFourNorm := by
  rw [LorentzFinsler.isPosHomogeneousOn_iff]
  intro y _ t ht; rw [Real.rpow_one, smul_eq_mul, lpFourNorm_smul, abs_of_pos ht]

/-- `lpFourNorm` is `C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_lpFourNorm :
    ContDiffOn ℝ ∞ lpFourNorm ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hq : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 4 + y 1 ^ 4)
      ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ : Set _) :=
    (p₀.contDiff.contDiffOn.pow 4).add (p₁.contDiff.contDiffOn.pow 4)
  have hs1 := hq.sqrt fun _ hy ↦ (sum_pow_four_pos hy).ne'
  rw [lpFourNorm_def]; exact hs1.sqrt fun _ hy ↦ (Real.sqrt_pos.mpr (sum_pow_four_pos hy)).ne'

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := by
  by_contra hlt; push Not at hlt; nlinarith

/-- **Subadditivity (Minkowski Inequality) for `lpFourNorm`.** For all `u, v ∈ ℝ²`,
`lpFourNorm (u + v) ≤ lpFourNorm u + lpFourNorm v`. -/
theorem lpFourNorm_add_le (u v : EuclideanSpace ℝ (Fin 2)) :
    lpFourNorm (u + v) ≤ lpFourNorm u + lpFourNorm v := by
  set U := lpFourNorm u; set V := lpFourNorm v
  have hU : 0 ≤ U := lpFourNorm_nonneg u; have hV : 0 ≤ V := lpFourNorm_nonneg v
  have hU4 : U ^ 4 = u 0 ^ 4 + u 1 ^ 4 := pow_four_lpFourNorm u
  have hV4 : V ^ 4 = v 0 ^ 4 + v 1 ^ 4 := pow_four_lpFourNorm v
  set a := u 0; set c := u 1; set b := v 0; set d := v 1
  have h22 : a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2 ≤ U ^ 2 * V ^ 2 := by
    refine le_of_sq_le_sq_nonneg ?_ (by positivity)
    have hid : U ^ 4 * V ^ 4 - (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) ^ 2 =
        (a ^ 2 * d ^ 2 - c ^ 2 * b ^ 2) ^ 2 := by rw [hU4, hV4]; ring
    nlinarith [sq_nonneg (a ^ 2 * d ^ 2 - c ^ 2 * b ^ 2),
      show (U ^ 2 * V ^ 2) ^ 2 = U ^ 4 * V ^ 4 by ring]
  have h31 : a ^ 3 * b + c ^ 3 * d ≤ U ^ 3 * V := by
    refine le_of_sq_le_sq_nonneg ?_ (by positivity)
    have hcs : U ^ 4 * (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) - (a ^ 3 * b + c ^ 3 * d) ^ 2 =
        (a ^ 2 * c * d - c ^ 2 * a * b) ^ 2 := by rw [hU4]; ring
    nlinarith [sq_nonneg (a ^ 2 * c * d - c ^ 2 * a * b),
      mul_le_mul_of_nonneg_left h22 (show 0 ≤ U ^ 4 by positivity),
      show U ^ 4 * (U ^ 2 * V ^ 2) = (U ^ 3 * V) ^ 2 by ring]
  have h13 : a * b ^ 3 + c * d ^ 3 ≤ U * V ^ 3 := by
    refine le_of_sq_le_sq_nonneg ?_ (by positivity)
    have hcs : V ^ 4 * (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) - (a * b ^ 3 + c * d ^ 3) ^ 2 =
        (b ^ 2 * c * d - d ^ 2 * a * b) ^ 2 := by rw [hV4]; ring
    nlinarith [sq_nonneg (b ^ 2 * c * d - d ^ 2 * a * b),
      mul_le_mul_of_nonneg_left h22 (show 0 ≤ V ^ 4 by positivity),
      show V ^ 4 * (U ^ 2 * V ^ 2) = (U * V ^ 3) ^ 2 by ring]
  have h4 : (lpFourNorm (u + v) ^ 2) ^ 2 ≤ ((U + V) ^ 2) ^ 2 := by
    calc (lpFourNorm (u + v) ^ 2) ^ 2 = lpFourNorm (u + v) ^ 4 := by ring
      _ = (a + b) ^ 4 + (c + d) ^ 4 := pow_four_lpFourNorm (u + v)
      _ = U ^ 4 + 4 * (a ^ 3 * b + c ^ 3 * d) + 6 * (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) +
            4 * (a * b ^ 3 + c * d ^ 3) + V ^ 4 := by rw [hU4, hV4]; ring
      _ ≤ U ^ 4 + 4 * (U ^ 3 * V) + 6 * (U ^ 2 * V ^ 2) + 4 * (U * V ^ 3) + V ^ 4 := by linarith
      _ = ((U + V) ^ 2) ^ 2 := by ring
  exact le_of_sq_le_sq_nonneg (le_of_sq_le_sq_nonneg h4 (by positivity)) (by positivity)

/-- At `y = e₀` and `w = e₁`, `fundamentalTensor lpFourNorm e₀ e₁ e₁ = 0`. -/
theorem fundamentalTensor_lpFourNorm_single_eq_zero :
    fundamentalTensor lpFourNorm
      (EuclideanSpace.single (0 : Fin 2) 1)
      (EuclideanSpace.single (1 : Fin 2) 1)
      (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e₀ + t • e₁
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [γ, e₀, e₁, EuclideanSpace.single] at h
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ e₁ t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e₁).const_add e₀
  have hg_cd : ∀ t : ℝ, ContDiffAt ℝ ∞ (halfSq lpFourNorm) (γ t) := fun t ↦
    (contDiffOn_halfSq contDiffOn_lpFourNorm).contDiffAt
      (isOpen_compl_singleton.mem_nhds (hγ_ne t))
  have hh_eq : ∀ t : ℝ, halfSq lpFourNorm (γ t) = (1 / 2 : ℝ) * Real.sqrt (1 + t ^ 4) := fun t ↦ by
    have hc0 : (γ t) 0 = 1 := by simp [γ, e₀, e₁, EuclideanSpace.single]
    have hc1 : (γ t) 1 = t := by simp [γ, e₀, e₁, EuclideanSpace.single]
    rw [halfSq_apply, lpFourNorm_apply, hc0, hc1, one_pow,
      Real.sq_sqrt (Real.sqrt_nonneg _), one_div]
  have hh_deriv1 : ∀ t : ℝ,
      HasDerivAt (fun s ↦ halfSq lpFourNorm (γ s)) (t ^ 3 * (Real.sqrt (1 + t ^ 4))⁻¹) t :=
    fun t ↦ by
      rw [funext hh_eq]
      have hp : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 4) (4 * t ^ 3) t := by
        simpa using (hasDerivAt_pow 4 t).const_add (1 : ℝ)
      have hpos : 0 < 1 + t ^ 4 := by positivity
      refine ((hp.sqrt hpos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
      have hsq_ne : Real.sqrt (1 + t ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsq_ne]; ring
  have hchain1 : ∀ t : ℝ,
      fderiv ℝ (halfSq lpFourNorm) (γ t) e₁ = t ^ 3 * (Real.sqrt (1 + t ^ 4))⁻¹ := fun t ↦
    (((hg_cd t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).unique
      (hh_deriv1 t)
  have hchain2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (halfSq lpFourNorm) (γ t) e₁)
      (fundamentalTensor lpFourNorm e₀ e₁ e₁) 0 := by
    have hdf : DifferentiableAt ℝ (fderiv ℝ (halfSq lpFourNorm)) (γ 0) :=
      (((hg_cd 0).of_le (by simp)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp_hasDerivAt 0
      (hdf.hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv 0))).congr_deriv (by simp [γ]; rfl)
  have hh_deriv2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 * (Real.sqrt (1 + t ^ 4))⁻¹) 0 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * (0 : ℝ) ^ (3 - 1)) 0 := hasDerivAt_pow 3 0
    have hd2 : DifferentiableAt ℝ (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 4))⁻¹) 0 :=
      (((differentiableAt_id.pow 4).const_add 1).sqrt (by positivity)).inv (by positivity)
    exact (hd1.mul hd2.hasDerivAt).congr_deriv (by norm_num)
  rw [funext hchain1] at hchain2; exact hchain2.unique hh_deriv2

/-- **Sharpness Witness.** Although `lpFourNorm` is nonnegative, strictly positive off `0`,
positively `1`-homogeneous, `C^∞` off `0`, and subadditive, it is **not** a Minkowski norm. -/
theorem not_isMinkowskiNorm_lpFourNorm : ¬ IsMinkowskiNorm lpFourNorm := fun hM ↦ by
  have he₀ : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [EuclideanSpace.single] at h
  have he₁ : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 1; simp [EuclideanSpace.single] at h
  have hpos := hM.fundamentalTensor_pos he₀ he₁
  rw [fundamentalTensor_lpFourNorm_single_eq_zero] at hpos; exact lt_irrefl 0 hpos

end LpFourWitness

end PaperLib.FinslerGeometry
