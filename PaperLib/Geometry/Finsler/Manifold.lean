module

public import PaperLib.Geometry.Finsler.Isoparametric
public import PaperLib.Geometry.Finsler.NormalComparison

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Coordinate-Free Fiber Calculus and Manifold-Level Finsler Rigidity

Coordinate-free Minkowski norms, dual norms, Legendre and inverse Legendre transforms, and
frame-independent Busemann--Hausdorff and Holmes--Thompson volume density ratios on general real
normed and inner-product spaces, together with manifold-level Finsler gradients, unit normals,
transnormal--CMC and reparametrization theorems, and global manifold all-normal hypersurface
rigidity and variational CMC equivalence on Riemannian manifolds `(M, I)`.

## Main declarations

- **Coordinate-free fiber Minkowski norms & Legendre duality** (`namespace FinslerGeometry`):
  `IsFiberMinkowskiNorm`, `isFiberMinkowskiNorm_iff_isMinkowskiNorm`,
  `isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv`, `isFiberMinkowskiNorm_norm`,
  `IsFiberMinkowskiNorm.const_mul`, `fiberDualNorm`, `fiberDualNorm_eq_dualNorm_comp`,
  `fiberDualNorm_norm`, `fiberLegendreMap`, `fiberLegendreMap_apply_eq_inner_legendreMap`,
  `fiberLegendreInv`, `IsFiberMinkowskiNorm.map_fiberLegendreInv`,
  `IsFiberMinkowskiNorm.fiberLegendreMap_fiberLegendreInv`,
  `IsFiberMinkowskiNorm.fiberLegendreInv_fiberLegendreMap`,
  `IsFiberMinkowskiNorm.apply_fiberLegendreInv_eq_fiberDualNorm`,
  `IsFiberMinkowskiNorm.eval_fiberLegendreInv`, `inner_fiberLegendreInv_norm`,
  `fiberLegendreInv_norm`.
- **Frame-independent BH/HT volume ratios & fiber all-normal rigidity**
  (`namespace FinslerGeometry`): `fiberBusemannHausdorffRatio`, `fiberHolmesThompsonRatio`,
  `FinslerVolumeChoice`, `FinslerVolumeChoice.densityRatio`,
  `fiberBusemannHausdorffRatio_eq_comp`, `fiberHolmesThompsonRatio_eq_comp`,
  `FinslerVolumeChoice.densityRatio_eq_comp`, `fiber_all_normal_rigidity`,
  `fiber_all_normal_rigidity_busemannHausdorff`, `fiber_all_normal_rigidity_holmesThompson`,
  `induced_volume_contraction_of_orthogonal`,
  `induced_volume_contraction_genAlphaBeta_of_orthogonal`.
- **Manifold Finsler gradient, unit normal, transnormal--CMC & reparametrization**
  (`namespace FinslerGeometry`): `manifoldFinslerGrad`, `manifoldFinslerUnitNormal`,
  `manifoldAmbientDensity`, `apply_manifoldFinslerGrad`, `mvfderiv_apply_manifoldFinslerGrad`,
  `apply_manifoldFinslerUnitNormal`, `mvfderiv_apply_manifoldFinslerUnitNormal`,
  `manifoldFinslerGrad_comp`, `manifoldFinslerUnitNormal_comp`, `manifoldFinslerGrad_riemannian`,
  `manifold_transnormal_cmc_characterization`,
  `manifold_isFinslerIsoparametricOn_reparametrization`.
- **Manifold all-normal hypersurface rigidity & variational CMC equivalence**
  (`namespace FinslerGeometry`): `all_normal_rigidity_manifold`,
  `all_normal_rigidity_manifold_busemannHausdorff`, `all_normal_rigidity_manifold_holmesThompson`,
  `all_normal_rigidity_exact_manifold`, `all_normal_rigidity_exact_manifold_busemannHausdorff`,
  `all_normal_rigidity_exact_manifold_holmesThompson`.
- **Non-vacuity & dimension-sharpness witnesses**:
  `all_normal_rigidity_manifold_euclideanTwo_witness`,
  `fiber_all_normal_rigidity_dim_one_counterexample`.
-/

@[expose] public section

open Bundle Filter Set Matrix MeasureTheory
open PaperLib
open scoped Bundle ContDiff Manifold RealInnerProductSpace Topology

/-! ### 1. Coordinate-Free Fiber Minkowski Norms, Legendre Duality, and BH/HT Volume Ratios -/

namespace FinslerGeometry

section FiberDualNormTop

variable {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]

/-- Coordinate-free dual Minkowski norm `F*(ξ) = sup {ξ y | F y = 1}` on `V →L[ℝ] ℝ`. -/
noncomputable def fiberDualNorm (F : V → ℝ) (ξ : V →L[ℝ] ℝ) : ℝ :=
  sSup ((fun y ↦ ξ y) '' {y | F y = 1})

/-- Definitional formula for `FinslerGeometry.fiberDualNorm`. -/
theorem fiberDualNorm_def (F : V → ℝ) (ξ : V →L[ℝ] ℝ) :
    fiberDualNorm F ξ = sSup ((fun y ↦ ξ y) '' {y | F y = 1}) := rfl

@[simp]
theorem fiberDualNorm_zero (F : V → ℝ) : fiberDualNorm F 0 = 0 := by
  rw [fiberDualNorm_def]
  set S : Set ℝ := (fun y : V ↦ (0 : V →L[ℝ] ℝ) y) '' {y | F y = 1}
  have him : S ⊆ {0} := by rintro _ ⟨y, _, rfl⟩; simp
  by_cases hne : S.Nonempty
  · obtain ⟨r, hr⟩ := hne
    exact le_antisymm (csSup_le ⟨r, hr⟩ fun x hx ↦ (him hx).le)
      (le_csSup ⟨0, fun x hx ↦ (him hx).le⟩ (Set.mem_singleton_iff.mp (him hr) ▸ hr))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

end FiberDualNormTop

section FiberMinkowskiNorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coordinate-free Minkowski norm predicate on a real normed space `V`: `F` vanishes at `0`, is
strictly positive off `0`, scales positively `1`-homogeneously, and has `C^∞` squared energy
`halfSq F` with strictly positive-definite fiber Hessian off `0`. -/
structure IsFiberMinkowskiNorm (F : V → ℝ) : Prop where
  /-- A fiber Minkowski norm vanishes at the zero vector. -/
  map_zero : F 0 = 0
  /-- A fiber Minkowski norm is strictly positive off the zero vector. -/
  pos_of_ne_zero : ∀ {y : V}, y ≠ 0 → 0 < F y
  /-- A fiber Minkowski norm is positively `1`-homogeneous for positive scalars. -/
  smul_pos : ∀ {t : ℝ}, 0 < t → ∀ y : V, F (t • y) = t * F y
  /-- The squared-energy functional `halfSq F` is `C^∞` at every nonzero vector. -/
  contDiffAt_halfSq : ∀ {y : V}, y ≠ 0 → ContDiffAt ℝ ∞ (halfSq F) y
  /-- The fiber Hessian of `halfSq F` is strictly positive definite off the zero vector. -/
  posDef_hessian : ∀ {y w : V}, y ≠ 0 → w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (halfSq F)) y w w

/-- Definitional characterization of `FinslerGeometry.IsFiberMinkowskiNorm`. -/
theorem isFiberMinkowskiNorm_def (F : V → ℝ) :
    IsFiberMinkowskiNorm F ↔
      F 0 = 0 ∧ (∀ {y : V}, y ≠ 0 → 0 < F y) ∧
        (∀ {t : ℝ}, 0 < t → ∀ y : V, F (t • y) = t * F y) ∧
        (∀ {y : V}, y ≠ 0 → ContDiffAt ℝ ∞ (halfSq F) y) ∧
        (∀ {y w : V}, y ≠ 0 → w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (halfSq F)) y w w) :=
  ⟨fun h ↦ ⟨h.map_zero, h.pos_of_ne_zero, h.smul_pos, h.contDiffAt_halfSq, h.posDef_hessian⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- A fiber Minkowski norm is everywhere nonnegative. -/
theorem IsFiberMinkowskiNorm.nonneg {F : V → ℝ} (hF : IsFiberMinkowskiNorm F) (y : V) :
    0 ≤ F y := by
  by_cases hy : y = 0
  · rw [hy, hF.map_zero]
  · exact (hF.pos_of_ne_zero hy).le

/-- A fiber Minkowski norm vanishes at `y` if and only if `y = 0`. -/
theorem IsFiberMinkowskiNorm.eq_zero_iff {F : V → ℝ} (hF : IsFiberMinkowskiNorm F) {y : V} :
    F y = 0 ↔ y = 0 :=
  ⟨fun hy ↦ by_contra fun hne ↦ (hF.pos_of_ne_zero hne).ne' hy, fun hy ↦ hy ▸ hF.map_zero⟩

/-- A fiber Minkowski norm scales linearly under nonnegative scalars. -/
theorem IsFiberMinkowskiNorm.smul_nonneg {F : V → ℝ} (hF : IsFiberMinkowskiNorm F) {t : ℝ}
    (ht : 0 ≤ t) (y : V) : F (t • y) = t * F y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_smul, zero_mul, hF.map_zero]
  · exact hF.smul_pos ht_pos y

/-- Equivalence between `IsFiberMinkowskiNorm` and `IsMinkowskiNorm` on any real normed space. -/
theorem isFiberMinkowskiNorm_iff_isMinkowskiNorm (F : V → ℝ) :
    IsFiberMinkowskiNorm F ↔ IsMinkowskiNorm F := by
  rw [isMinkowskiNorm_iff]
  constructor
  · intro hF
    have hsqrt : ∀ z : V, Real.sqrt (2 * halfSq F z) = F z := fun z ↦ by
      rw [two_mul_halfSq, Real.sqrt_sq (hF.nonneg z)]
    refine ⟨hF.nonneg, hF.map_zero, fun _ hy ↦ hF.pos_of_ne_zero hy, ?_, ?_, fun _ hy _ hw ↦ ?_⟩
    · rw [LorentzFinsler.isPosHomogeneousOn_iff]
      intro y _ t ht
      simpa only [Real.rpow_one, smul_eq_mul] using hF.smul_pos ht y
    · intro y hy
      have hne : 2 * halfSq F y ≠ 0 := by
        rw [two_mul_halfSq]; exact pow_ne_zero 2 (hF.pos_of_ne_zero hy).ne'
      have hcd : ContDiffAt ℝ ∞ (fun z ↦ Real.sqrt (2 * halfSq F z)) y :=
        (contDiffAt_const.mul (hF.contDiffAt_halfSq hy)).sqrt hne
      rw [funext hsqrt] at hcd
      exact hcd.contDiffWithinAt
    · rw [fundamentalTensor_apply]; exact hF.posDef_hessian hy hw
  · intro hM
    have hM' : IsMinkowskiNorm F := isMinkowskiNorm_iff.mpr hM
    refine ⟨hM'.map_zero, fun hy ↦ hM'.pos_of_ne_zero hy, fun ht y ↦ hM'.smul_pos ht y,
      fun hy ↦ hM'.contDiffAt_halfSq hy, fun hy hw ↦ ?_⟩
    rw [← fundamentalTensor_apply]; exact hM'.fundamentalTensor_pos hy hw

/-- Positive constant scaling preserves `IsFiberMinkowskiNorm`. -/
theorem IsFiberMinkowskiNorm.const_mul {F : V → ℝ} (hF : IsFiberMinkowskiNorm F) {c : ℝ}
    (hc : 0 < c) : IsFiberMinkowskiNorm (fun y ↦ c * F y) := by
  rw [isFiberMinkowskiNorm_iff_isMinkowskiNorm] at hF ⊢
  let L : V →L[ℝ] V := c • ContinuousLinearMap.id ℝ V
  have hLinj : Function.Injective L := fun u v huv ↦ by
    have h1 : c • u = c • v := huv
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using congrArg (c⁻¹ • ·) h1
  rw [show (fun y : V ↦ c * F y) = F ∘ L from funext fun y ↦ (hF.smul_pos hc y).symm]
  exact hF.comp_continuousLinearMap hLinj

/-- Coordinate-free Legendre map `ℒ_F : V → (V →L[ℝ] ℝ)` defined as `D(½ F²)_y`. -/
noncomputable def fiberLegendreMap (F : V → ℝ) (y : V) : V →L[ℝ] ℝ := fderiv ℝ (halfSq F) y

/-- Definitional formula for `FinslerGeometry.fiberLegendreMap`. -/
theorem fiberLegendreMap_def (F : V → ℝ) (y : V) :
    fiberLegendreMap F y = fderiv ℝ (halfSq F) y := rfl

@[simp, grind =]
theorem fiberLegendreMap_apply (F : V → ℝ) (y w : V) :
    fiberLegendreMap F y w = fderiv ℝ (halfSq F) y w := rfl

/-- Coordinate-free inverse Legendre map `ℒ_F⁻¹ : (V →L[ℝ] ℝ) → V`, sending `0 ↦ 0` and every
nonzero `ξ` in the image of `{0}ᶜ` under `fiberLegendreMap F` to its preimage. -/
noncomputable def fiberLegendreInv (F : V → ℝ) (ξ : V →L[ℝ] ℝ) : V := by
  classical
  exact if ξ = 0 then 0
    else if hex : ∃ y ≠ 0, fiberLegendreMap F y = ξ then Classical.choose hex else 0

/-- Definitional formula for `FinslerGeometry.fiberLegendreInv`. -/
theorem fiberLegendreInv_def (F : V → ℝ) (ξ : V →L[ℝ] ℝ) :
    fiberLegendreInv F ξ = (by
      classical
      exact if ξ = 0 then 0
        else if hex : ∃ y ≠ 0, fiberLegendreMap F y = ξ then Classical.choose hex else 0) := rfl

@[simp]
theorem fiberLegendreInv_zero (F : V → ℝ) : fiberLegendreInv F 0 = 0 := by
  simp [fiberLegendreInv_def]

end FiberMinkowskiNorm

/-! ### 1b. Isometric Coordinate Transport on Inner-Product Spaces -/

section FiberInnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every real inner-product space norm is a fiber Minkowski norm. -/
theorem isFiberMinkowskiNorm_norm : IsFiberMinkowskiNorm (fun y : V ↦ ‖y‖) :=
  (isFiberMinkowskiNorm_iff_isMinkowskiNorm _).mpr isMinkowskiNorm_norm

/-- Equivalence between `IsFiberMinkowskiNorm F` on `V` and `IsMinkowskiNorm (F ∘ e.symm)` under
any linear isometric equivalence `e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`. -/
theorem isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv {n : ℕ}
    (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (F : V → ℝ) :
    IsFiberMinkowskiNorm F ↔ IsMinkowskiNorm (F ∘ e.symm) := by
  rw [isFiberMinkowskiNorm_iff_isMinkowskiNorm]
  refine ⟨fun hF ↦ hF.comp_continuousLinearMap
    (L := e.symm.toLinearIsometry.toContinuousLinearMap) e.symm.injective, fun hFe ↦ ?_⟩
  rw [show F = (F ∘ e.symm) ∘ e.toLinearIsometry.toContinuousLinearMap from
    funext fun y ↦ congrArg F (e.symm_apply_apply y).symm]
  exact hFe.comp_continuousLinearMap e.injective

private noncomputable abbrev coordDualVec {n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : V →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (ξ.comp e.symm.toLinearIsometry.toContinuousLinearMap)

private lemma inner_coordDualVec {n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : V →L[ℝ] ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪coordDualVec e ξ, u⟫ = ξ (e.symm u) := by
  simp [coordDualVec, InnerProductSpace.toDual_symm_apply]

private lemma norm_coordDualVec {n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : V →L[ℝ] ℝ) : ‖coordDualVec e ξ‖ = ‖ξ‖ := by
  simp only [coordDualVec, LinearIsometryEquiv.norm_map]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun u ↦ by
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, e.symm.norm_map] using ξ.le_opNorm (e.symm u))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, e.symm_apply_apply, e.norm_map] using
        (ξ.comp e.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e v))

private lemma coordDualVec_eq_zero_iff {n : ℕ} (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {ξ : V →L[ℝ] ℝ} : coordDualVec e ξ = 0 ↔ ξ = 0 := by
  rw [← norm_eq_zero, norm_coordDualVec, norm_eq_zero]

/-- Isometric coordinate transport for `fiberDualNorm`. -/
theorem fiberDualNorm_eq_dualNorm_comp {n : ℕ}
    (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (F : V → ℝ) (ξ : V →L[ℝ] ℝ) :
    fiberDualNorm F ξ = dualNorm (F ∘ e.symm)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (ξ.comp e.symm.toLinearIsometry.toContinuousLinearMap)) := by
  rw [fiberDualNorm_def, dualNorm_def]; congr 1; ext r; constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e y, by simpa only [mem_ofPred_eq, Function.comp_apply, e.symm_apply_apply] using hy,
      ?_⟩
    change ⟪coordDualVec e ξ, e y⟫ = ξ y
    rw [inner_coordDualVec, e.symm_apply_apply]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨e.symm u, hu, ?_⟩
    change ξ (e.symm u) = ⟪coordDualVec e ξ, u⟫
    exact (inner_coordDualVec e ξ u).symm

/-- Isometric coordinate transport for `fiberLegendreMap`. -/
theorem fiberLegendreMap_apply_eq_inner_legendreMap {n : ℕ}
    (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (F : V → ℝ) (y w : V) :
    fiberLegendreMap F y w = ⟪legendreMap (F ∘ e.symm) (e y), e w⟫ := by
  have hhalf : halfSq (F ∘ e.symm) = halfSq F ∘ (e.symm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] V) :=
    funext fun _ ↦ by simp [halfSq_apply]
  rw [inner_legendreMap, hhalf,
    ContinuousLinearEquiv.comp_right_fderiv (iso := (e.symm : EuclideanSpace ℝ (Fin n) ≃L[ℝ] V)),
    ContinuousLinearMap.comp_apply]
  change fiberLegendreMap F y w = fderiv ℝ (halfSq F) (e.symm (e y)) (e.symm (e w))
  rw [e.symm_apply_apply, e.symm_apply_apply, fiberLegendreMap_apply]

private lemma fiberLegendreMap_eq_iff_legendreMap_eq {n : ℕ}
    (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (F : V → ℝ) (y : V) (ξ : V →L[ℝ] ℝ) :
    fiberLegendreMap F y = ξ ↔ legendreMap (F ∘ e.symm) (e y) = coordDualVec e ξ := by
  refine ⟨fun h ↦ ext_inner_right ℝ fun u ↦ ?_, fun h ↦ ?_⟩
  · rw [← e.apply_symm_apply u, ← fiberLegendreMap_apply_eq_inner_legendreMap e F y (e.symm u), h,
      inner_coordDualVec, e.symm_apply_apply]
  · ext w
    rw [fiberLegendreMap_apply_eq_inner_legendreMap e F y w, h, inner_coordDualVec,
      e.symm_apply_apply]

/-- Isometric coordinate transport for `fiberLegendreInv` of a fiber Minkowski norm. -/
theorem IsFiberMinkowskiNorm.map_fiberLegendreInv {n : ℕ} {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (ξ : V →L[ℝ] ℝ) :
    e (fiberLegendreInv F ξ) = legendreInv (F ∘ e.symm)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (ξ.comp e.symm.toLinearIsometry.toContinuousLinearMap)) := by
  classical
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  change e (fiberLegendreInv F ξ) = legendreInv (F ∘ e.symm) (coordDualVec e ξ)
  by_cases hξ : ξ = 0
  · subst hξ
    rw [fiberLegendreInv_zero, e.map_zero, (coordDualVec_eq_zero_iff e).mpr rfl, legendreInv_zero]
  · have hc_ne : coordDualVec e ξ ≠ 0 := mt (coordDualVec_eq_zero_iff e).mp hξ
    let u₀ := legendreInv (F ∘ e.symm) (coordDualVec e ξ)
    have hy₀_ne : e.symm u₀ ≠ 0 := fun h0 ↦
      hFe.legendreInv_ne_zero hc_ne (by simpa using congrArg e h0)
    have hy₀_eq : fiberLegendreMap F (e.symm u₀) = ξ := by
      rw [fiberLegendreMap_eq_iff_legendreMap_eq e, e.apply_symm_apply]
      exact hFe.legendreMap_legendreInv _
    have hex : ∃ y ≠ 0, fiberLegendreMap F y = ξ := ⟨e.symm u₀, hy₀_ne, hy₀_eq⟩
    have hdef : fiberLegendreInv F ξ = Classical.choose hex := by
      rw [fiberLegendreInv_def]; simp [hξ, hex]
    rw [hdef]
    exact ((hFe.legendreInv_eq_iff _ _).mpr
      ((fiberLegendreMap_eq_iff_legendreMap_eq e F _ ξ).mp (Classical.choose_spec hex).2)).symm

/-- Coordinate-free Busemann--Hausdorff ambient density ratio `σ_BH(F)` relative to the
inner-product volume on `V`. -/
noncomputable def fiberBusemannHausdorffRatio (F : V → ℝ) : ℝ := by
  classical
  exact if h : FiniteDimensional ℝ V then
    let _ : FiniteDimensional ℝ V := h
    busemannHausdorffSigma (F ∘ (stdOrthonormalBasis ℝ V).repr.symm)
  else 0

/-- Definitional formula for `FinslerGeometry.fiberBusemannHausdorffRatio`. -/
theorem fiberBusemannHausdorffRatio_def (F : V → ℝ) :
    fiberBusemannHausdorffRatio F = (by
      classical
      exact if h : FiniteDimensional ℝ V then
        let _ : FiniteDimensional ℝ V := h
        busemannHausdorffSigma (F ∘ (stdOrthonormalBasis ℝ V).repr.symm)
      else 0) := rfl

/-- Coordinate-free Holmes--Thompson ambient density ratio `σ_HT(F)` relative to the
inner-product volume on `V`. -/
noncomputable def fiberHolmesThompsonRatio (F : V → ℝ) : ℝ := by
  classical
  exact if h : FiniteDimensional ℝ V then
    let _ : FiniteDimensional ℝ V := h
    holmesThompsonSigma (F ∘ (stdOrthonormalBasis ℝ V).repr.symm)
  else 0

/-- Definitional formula for `FinslerGeometry.fiberHolmesThompsonRatio`. -/
theorem fiberHolmesThompsonRatio_def (F : V → ℝ) :
    fiberHolmesThompsonRatio F = (by
      classical
      exact if h : FiniteDimensional ℝ V then
        let _ : FiniteDimensional ℝ V := h
        holmesThompsonSigma (F ∘ (stdOrthonormalBasis ℝ V).repr.symm)
      else 0) := rfl

/-- Choice between the two canonical Finsler volume forms: Busemann--Hausdorff and
Holmes--Thompson. -/
inductive FinslerVolumeChoice : Type where
  /-- The Busemann--Hausdorff volume form `dV_BH`. -/
  | busemannHausdorff : FinslerVolumeChoice
  /-- The Holmes--Thompson volume form `dV_HT`. -/
  | holmesThompson : FinslerVolumeChoice
  deriving DecidableEq, Repr

/-- Coordinate-free ambient volume density ratio associated to `vol : FinslerVolumeChoice`. -/
noncomputable def FinslerVolumeChoice.densityRatio (vol : FinslerVolumeChoice)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : W → ℝ) : ℝ :=
  match vol with
  | .busemannHausdorff => fiberBusemannHausdorffRatio F
  | .holmesThompson => fiberHolmesThompsonRatio F

/-- Definitional formula for `FinslerVolumeChoice.densityRatio`. -/
theorem FinslerVolumeChoice.densityRatio_def (vol : FinslerVolumeChoice) (F : V → ℝ) :
    vol.densityRatio F =
      match vol with
      | .busemannHausdorff => fiberBusemannHausdorffRatio F
      | .holmesThompson => fiberHolmesThompsonRatio F := rfl

@[simp, grind =]
theorem FinslerVolumeChoice.densityRatio_busemannHausdorff (F : V → ℝ) :
    FinslerVolumeChoice.busemannHausdorff.densityRatio F = fiberBusemannHausdorffRatio F := rfl

@[simp, grind =]
theorem FinslerVolumeChoice.densityRatio_holmesThompson (F : V → ℝ) :
    FinslerVolumeChoice.holmesThompson.densityRatio F = fiberHolmesThompsonRatio F := rfl

private lemma exists_orth_matrix_of_linearIsometryEquiv {m : ℕ}
    (iso : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ, P.det ≠ 0 ∧ |P.det| = 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin m), WithLp.toLp 2 (P.mulVec u.ofLp) = iso u := by
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ iso (EuclideanSpace.single j 1) i
  have hmul : ∀ u : EuclideanSpace ℝ (Fin m), WithLp.toLp 2 (P.mulVec u.ofLp) = iso u := by
    intro u
    have hu : u = ∑ j : Fin m, u j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    ext i; conv_rhs => rw [hu]
    simp only [mulVec, dotProduct, P, of_apply, map_sum, map_smul, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have horth : Pᵀ * P = 1 := by
    ext i j
    have hinner := iso.inner_map_map (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul] at hinner
    change (iso (EuclideanSpace.single i 1)).ofLp ⬝ᵥ (iso (EuclideanSpace.single j 1)).ofLp =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j
    rw [hinner]
    simp [Matrix.one_apply, EuclideanSpace.single]
  have hdet_sq : P.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det horth
    rwa [Matrix.det_mul, det_transpose, Matrix.det_one, ← sq] at hd
  have habs : |P.det| = 1 := by rw [← Real.sqrt_sq_eq_abs, hdet_sq, Real.sqrt_one]
  exact ⟨P, fun h0 ↦ by simp [h0] at habs, habs, hmul⟩

/-- **Frame Independence of Busemann--Hausdorff Ratio.** For any orthonormal coordinate frame
`e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`, `fiberBusemannHausdorffRatio F` equals
`busemannHausdorffSigma (F ∘ e.symm)`. -/
theorem fiberBusemannHausdorffRatio_eq_comp {n : ℕ}
    (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (F : V → ℝ) :
    fiberBusemannHausdorffRatio F = busemannHausdorffSigma (F ∘ e.symm) := by
  classical
  have hfd : FiniteDimensional ℝ V := e.symm.toLinearEquiv.finiteDimensional
  let _ : FiniteDimensional ℝ V := hfd
  have hn : n = Module.finrank ℝ V :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm.trans e.symm.toLinearEquiv.finrank_eq
  subst hn
  let e₀ := (stdOrthonormalBasis ℝ V).repr
  obtain ⟨P, hPne, hPabs, hPmul⟩ := exists_orth_matrix_of_linearIsometryEquiv (e₀.symm.trans e)
  have hcomp : F ∘ e₀.symm = fun u ↦ (F ∘ e.symm) (WithLp.toLp 2 (P.mulVec u.ofLp)) :=
    funext fun u ↦ by rw [hPmul]; simp [Function.comp_apply]
  rw [fiberBusemannHausdorffRatio_def, dite_eq_left_of_eq_true (eq_true hfd)]
  change busemannHausdorffSigma (F ∘ e₀.symm) = _
  rw [hcomp, busemannHausdorffSigma_comp_mulVec (F ∘ e.symm) hPne, hPabs, one_mul]

/-- **Frame Independence of Holmes--Thompson Ratio.** For any orthonormal coordinate frame
`e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`, `fiberHolmesThompsonRatio F` equals
`holmesThompsonSigma (F ∘ e.symm)`. -/
theorem fiberHolmesThompsonRatio_eq_comp {n : ℕ}
    (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (F : V → ℝ) :
    fiberHolmesThompsonRatio F = holmesThompsonSigma (F ∘ e.symm) := by
  classical
  have hfd : FiniteDimensional ℝ V := e.symm.toLinearEquiv.finiteDimensional
  let _ : FiniteDimensional ℝ V := hfd
  have hn : n = Module.finrank ℝ V :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm.trans e.symm.toLinearEquiv.finrank_eq
  subst hn
  let e₀ := (stdOrthonormalBasis ℝ V).repr
  obtain ⟨P, hPne, hPabs, hPmul⟩ := exists_orth_matrix_of_linearIsometryEquiv (e₀.symm.trans e)
  have hcomp : F ∘ e₀.symm = fun u ↦ (F ∘ e.symm) (WithLp.toLp 2 (P.mulVec u.ofLp)) :=
    funext fun u ↦ by rw [hPmul]; simp [Function.comp_apply]
  rw [fiberHolmesThompsonRatio_def, dite_eq_left_of_eq_true (eq_true hfd)]
  change holmesThompsonSigma (F ∘ e₀.symm) = _
  rw [hcomp, holmesThompsonSigma_comp_mulVec (F ∘ e.symm) hPne, hPabs, one_mul]

/-- Unified frame independence for `FinslerVolumeChoice.densityRatio`. -/
theorem FinslerVolumeChoice.densityRatio_eq_comp (vol : FinslerVolumeChoice) {n : ℕ}
    (e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (F : V → ℝ) :
    vol.densityRatio F =
      match vol with
      | .busemannHausdorff => busemannHausdorffSigma (F ∘ e.symm)
      | .holmesThompson => holmesThompsonSigma (F ∘ e.symm) := by
  cases vol
  · exact fiberBusemannHausdorffRatio_eq_comp e F
  · exact fiberHolmesThompsonRatio_eq_comp e F

end FiberInnerProduct

/-! ### 1c. Coordinate-Free Consequences and Fiber All-Normal Rigidity -/

section FiberFiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Nonnegativity of `fiberDualNorm F` for a fiber Minkowski norm `F`. -/
theorem IsFiberMinkowskiNorm.fiberDualNorm_nonneg {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    (ξ : V →L[ℝ] ℝ) : 0 ≤ fiberDualNorm F ξ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  rw [fiberDualNorm_eq_dualNorm_comp e]
  exact ((isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF).dualNorm_nonneg _

/-- Strict positivity of `fiberDualNorm F ξ` for `ξ ≠ 0`. -/
theorem IsFiberMinkowskiNorm.fiberDualNorm_pos_of_ne_zero {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) {ξ : V →L[ℝ] ℝ} (hξ : ξ ≠ 0) : 0 < fiberDualNorm F ξ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  rw [fiberDualNorm_eq_dualNorm_comp e]
  exact ((isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF).dualNorm_pos_of_ne_zero
    (mt (coordDualVec_eq_zero_iff e).mp hξ)

/-- `fiberDualNorm F ξ = 0` if and only if `ξ = 0`. -/
theorem IsFiberMinkowskiNorm.fiberDualNorm_eq_zero_iff {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) {ξ : V →L[ℝ] ℝ} : fiberDualNorm F ξ = 0 ↔ ξ = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (hF.fiberDualNorm_pos_of_ne_zero hne).ne' h0,
    fun h0 ↦ h0 ▸ fiberDualNorm_zero F⟩

/-- Positive `1`-homogeneity of `fiberDualNorm F` for `0 < c`. -/
theorem IsFiberMinkowskiNorm.fiberDualNorm_pos_smul {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {c : ℝ} (hc : 0 < c) (ξ : V →L[ℝ] ℝ) :
    fiberDualNorm F (c • ξ) = c * fiberDualNorm F ξ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  have hsmul : coordDualVec e (c • ξ) = c • coordDualVec e ξ := ext_inner_right ℝ fun u ↦ by
    rw [inner_coordDualVec, real_inner_smul_left, inner_coordDualVec, smul_apply, smul_eq_mul]
  rw [fiberDualNorm_eq_dualNorm_comp e, fiberDualNorm_eq_dualNorm_comp e]
  change dualNorm (F ∘ e.symm) (coordDualVec e (c • ξ)) =
    c * dualNorm (F ∘ e.symm) (coordDualVec e ξ)
  rw [hsmul, hFe.dualNorm_pos_smul hc]

/-- Nonnegative `1`-homogeneity of `fiberDualNorm F` for `0 ≤ c`. -/
theorem IsFiberMinkowskiNorm.fiberDualNorm_smul_nonneg {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {c : ℝ} (hc : 0 ≤ c) (ξ : V →L[ℝ] ℝ) :
    fiberDualNorm F (c • ξ) = c * fiberDualNorm F ξ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · exact hF.fiberDualNorm_pos_smul hc_pos ξ

/-- Inverse scaling of `fiberDualNorm` under multiplying `F` by `c > 0`. -/
theorem IsFiberMinkowskiNorm.fiberDualNorm_const_mul {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {c : ℝ} (hc : 0 < c) (ξ : V →L[ℝ] ℝ) :
    fiberDualNorm (fun y ↦ c * F y) ξ = c⁻¹ * fiberDualNorm F ξ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  rw [fiberDualNorm_eq_dualNorm_comp e, fiberDualNorm_eq_dualNorm_comp e,
    show (fun y ↦ c * F y) ∘ e.symm = fun u ↦ c * (F ∘ e.symm) u from rfl,
    dualNorm_const_mul hc hFe]

/-- For the inner-product norm on `V`, `fiberDualNorm` equals the operator norm on `V →L[ℝ] ℝ`. -/
@[simp]
theorem fiberDualNorm_norm (ξ : V →L[ℝ] ℝ) : fiberDualNorm (fun y : V ↦ ‖y‖) ξ = ‖ξ‖ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  rw [fiberDualNorm_eq_dualNorm_comp e,
    show (fun y : V ↦ ‖y‖) ∘ e.symm = fun u ↦ ‖u‖ from funext e.symm.norm_map, dualNorm_norm]
  exact norm_coordDualVec e ξ

/-- Coordinate-free Finsler Cauchy--Schwarz inequality: `ξ y ≤ fiberDualNorm F ξ * F y`. -/
theorem IsFiberMinkowskiNorm.apply_le_fiberDualNorm_mul {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    (ξ : V →L[ℝ] ℝ) (y : V) : ξ y ≤ fiberDualNorm F ξ * F y := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  rw [fiberDualNorm_eq_dualNorm_comp e]
  simpa only [inner_coordDualVec, Function.comp_apply, e.symm_apply_apply] using
    hFe.inner_le_dualNorm_mul (coordDualVec e ξ) (e y)

/-- The coordinate-free Legendre map of a fiber Minkowski norm vanishes at `0`. -/
@[simp]
theorem IsFiberMinkowskiNorm.fiberLegendreMap_zero {F : V → ℝ} (hF : IsFiberMinkowskiNorm F) :
    fiberLegendreMap F 0 = 0 := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  ext w
  rw [fiberLegendreMap_apply_eq_inner_legendreMap e, e.map_zero, hFe.legendreMap_zero,
    inner_zero_left, zero_apply]

/-- For `y ≠ 0`, `fiberLegendreMap F y ≠ 0`. -/
theorem IsFiberMinkowskiNorm.fiberLegendreMap_ne_zero {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {y : V} (hy : y ≠ 0) : fiberLegendreMap F y ≠ 0 := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  have hey : e y ≠ 0 := fun h0 ↦ hy (e.injective (h0.trans e.map_zero.symm))
  intro h0
  have hl := (fiberLegendreMap_eq_iff_legendreMap_eq e F y 0).mp h0
  rw [(coordDualVec_eq_zero_iff e).mpr rfl] at hl
  exact hFe.legendreMap_ne_zero hey hl

/-- Positive `1`-homogeneity of `fiberLegendreMap F` for `0 < t`. -/
theorem IsFiberMinkowskiNorm.fiberLegendreMap_pos_smul {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {t : ℝ} (ht : 0 < t) (y : V) : fiberLegendreMap F (t • y) = t • fiberLegendreMap F y := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  ext w
  rw [fiberLegendreMap_apply_eq_inner_legendreMap e, map_smul, hFe.legendreMap_pos_smul ht,
    real_inner_smul_left, ← fiberLegendreMap_apply_eq_inner_legendreMap e, smul_apply, smul_eq_mul]

/-- Right-inverse identity `fiberLegendreMap F (fiberLegendreInv F ξ) = ξ`. -/
@[simp]
theorem IsFiberMinkowskiNorm.fiberLegendreMap_fiberLegendreInv {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) (ξ : V →L[ℝ] ℝ) :
    fiberLegendreMap F (fiberLegendreInv F ξ) = ξ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  rw [fiberLegendreMap_eq_iff_legendreMap_eq e, hF.map_fiberLegendreInv e]
  exact hFe.legendreMap_legendreInv _

/-- Left-inverse identity `fiberLegendreInv F (fiberLegendreMap F y) = y`. -/
@[simp]
theorem IsFiberMinkowskiNorm.fiberLegendreInv_fiberLegendreMap {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) (y : V) :
    fiberLegendreInv F (fiberLegendreMap F y) = y := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  apply e.injective
  rw [hF.map_fiberLegendreInv e]
  change legendreInv (F ∘ e.symm) (coordDualVec e (fiberLegendreMap F y)) = e y
  rw [← (fiberLegendreMap_eq_iff_legendreMap_eq e F y (fiberLegendreMap F y)).mp rfl]
  exact hFe.legendreInv_legendreMap (e y)

/-- Bijective characterization `fiberLegendreInv F ξ = y ↔ fiberLegendreMap F y = ξ`. -/
theorem IsFiberMinkowskiNorm.fiberLegendreInv_eq_iff {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    (ξ : V →L[ℝ] ℝ) (y : V) : fiberLegendreInv F ξ = y ↔ fiberLegendreMap F y = ξ :=
  ⟨fun h ↦ h ▸ hF.fiberLegendreMap_fiberLegendreInv ξ,
    fun h ↦ h ▸ hF.fiberLegendreInv_fiberLegendreMap y⟩

/-- For `ξ ≠ 0`, `fiberLegendreInv F ξ ≠ 0`. -/
theorem IsFiberMinkowskiNorm.fiberLegendreInv_ne_zero {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {ξ : V →L[ℝ] ℝ} (hξ : ξ ≠ 0) : fiberLegendreInv F ξ ≠ 0 := fun h0 ↦ by
  have := congrArg (fiberLegendreMap F) h0
  rw [hF.fiberLegendreMap_fiberLegendreInv, hF.fiberLegendreMap_zero] at this
  exact hξ this

/-- Norm-duality identity `F (fiberLegendreInv F ξ) = fiberDualNorm F ξ`. -/
theorem IsFiberMinkowskiNorm.apply_fiberLegendreInv_eq_fiberDualNorm {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) (ξ : V →L[ℝ] ℝ) :
    F (fiberLegendreInv F ξ) = fiberDualNorm F ξ := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  rw [← e.symm_apply_apply (fiberLegendreInv F ξ), hF.map_fiberLegendreInv e]
  exact (hFe.apply_legendreInv_eq_dualNorm _).trans (fiberDualNorm_eq_dualNorm_comp e F ξ).symm

/-- Euler pairing identity `ξ (fiberLegendreInv F ξ) = fiberDualNorm F ξ ^ 2`. -/
theorem IsFiberMinkowskiNorm.eval_fiberLegendreInv {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    (ξ : V →L[ℝ] ℝ) : ξ (fiberLegendreInv F ξ) = fiberDualNorm F ξ ^ 2 := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  rw [← e.symm_apply_apply (fiberLegendreInv F ξ), ← inner_coordDualVec e ξ,
    hF.map_fiberLegendreInv e]
  exact (hFe.inner_legendreInv_self _).trans
    (congrArg (· ^ 2) (fiberDualNorm_eq_dualNorm_comp e F ξ).symm)

/-- Positive `1`-homogeneity of `fiberLegendreInv F` for `0 < c`. -/
theorem IsFiberMinkowskiNorm.fiberLegendreInv_pos_smul {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {c : ℝ} (hc : 0 < c) (ξ : V →L[ℝ] ℝ) :
    fiberLegendreInv F (c • ξ) = c • fiberLegendreInv F ξ := by
  rw [hF.fiberLegendreInv_eq_iff, hF.fiberLegendreMap_pos_smul hc,
    hF.fiberLegendreMap_fiberLegendreInv]

/-- Nonnegative `1`-homogeneity of `fiberLegendreInv F` for `0 ≤ c`. -/
theorem IsFiberMinkowskiNorm.fiberLegendreInv_smul_nonneg {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) {c : ℝ} (hc : 0 ≤ c) (ξ : V →L[ℝ] ℝ) :
    fiberLegendreInv F (c • ξ) = c • fiberLegendreInv F ξ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · exact hF.fiberLegendreInv_pos_smul hc_pos ξ

/-- Inner-product Riesz characterization of `fiberLegendreInv (fun y : V ↦ ‖y‖) ξ`. -/
theorem inner_fiberLegendreInv_norm (ξ : V →L[ℝ] ℝ) (w : V) :
    ⟪fiberLegendreInv (fun y : V ↦ ‖y‖) ξ, w⟫ = ξ w := by
  have hhalf : halfSq (fun z : V ↦ ‖z‖) = (1 / 2 : ℝ) • fun z : V ↦ ‖z‖ ^ 2 :=
    funext fun _ ↦ by simp [halfSq_apply]
  have hleg : ∀ v : V, fiberLegendreMap (fun z : V ↦ ‖z‖) v = innerSL ℝ v := fun v ↦ by
    rw [fiberLegendreMap_def, hhalf, fderiv_const_smul_field, fderiv_norm_sq]
    ext u; simp [smul_eq_mul]
  simpa only [hleg, innerSL_apply_apply] using
    congrArg (fun L : V →L[ℝ] ℝ ↦ L w)
      (isFiberMinkowskiNorm_norm.fiberLegendreMap_fiberLegendreInv ξ)

/-- Explicit Riesz-dual formula for `fiberLegendreInv` of the inner-product norm on `V`. -/
theorem fiberLegendreInv_norm (ξ : V →L[ℝ] ℝ) :
    fiberLegendreInv (fun y : V ↦ ‖y‖) ξ =
      (let _ := FiniteDimensional.completeSpace ℝ V; (InnerProductSpace.toDual ℝ V).symm ξ) := by
  let _ := FiniteDimensional.completeSpace ℝ V
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_fiberLegendreInv_norm, InnerProductSpace.toDual_symm_apply]

/-- Strict positivity of `fiberBusemannHausdorffRatio F` for a fiber Minkowski norm `F`. -/
theorem IsFiberMinkowskiNorm.fiberBusemannHausdorffRatio_pos {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) : 0 < fiberBusemannHausdorffRatio F := by
  let e := (stdOrthonormalBasis ℝ V).repr
  rw [fiberBusemannHausdorffRatio_eq_comp e]
  exact ((isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF).busemannHausdorffSigma_pos

/-- Strict positivity of `fiberHolmesThompsonRatio F` for a fiber Minkowski norm `F`. -/
theorem IsFiberMinkowskiNorm.fiberHolmesThompsonRatio_pos {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) : 0 < fiberHolmesThompsonRatio F := by
  let e := (stdOrthonormalBasis ℝ V).repr
  rw [fiberHolmesThompsonRatio_eq_comp e]
  exact ((isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF).holmesThompsonSigma_pos

/-- Strict positivity of `vol.densityRatio F` for a fiber Minkowski norm `F`. -/
theorem IsFiberMinkowskiNorm.densityRatio_pos {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    (vol : FinslerVolumeChoice) : 0 < vol.densityRatio F := by
  cases vol
  · exact hF.fiberBusemannHausdorffRatio_pos
  · exact hF.fiberHolmesThompsonRatio_pos

/-- Riemannian normalization `fiberBusemannHausdorffRatio (fun y : V ↦ ‖y‖) = 1`. -/
@[simp]
theorem fiberBusemannHausdorffRatio_norm :
    fiberBusemannHausdorffRatio (fun y : V ↦ ‖y‖) = 1 := by
  let e := (stdOrthonormalBasis ℝ V).repr
  rw [fiberBusemannHausdorffRatio_eq_comp e,
    show (fun y : V ↦ ‖y‖) ∘ e.symm = fun u ↦ ‖u‖ from funext e.symm.norm_map,
    busemannHausdorffSigma_norm]

/-- Riemannian normalization `fiberHolmesThompsonRatio (fun y : V ↦ ‖y‖) = 1`. -/
@[simp]
theorem fiberHolmesThompsonRatio_norm :
    fiberHolmesThompsonRatio (fun y : V ↦ ‖y‖) = 1 := by
  let e := (stdOrthonormalBasis ℝ V).repr
  rw [fiberHolmesThompsonRatio_eq_comp e,
    show (fun y : V ↦ ‖y‖) ∘ e.symm = fun u ↦ ‖u‖ from funext e.symm.norm_map,
    holmesThompsonSigma_norm]

/-- Riemannian normalization `vol.densityRatio (fun y : V ↦ ‖y‖) = 1`. -/
@[simp]
theorem FinslerVolumeChoice.densityRatio_norm (vol : FinslerVolumeChoice) :
    vol.densityRatio (fun y : V ↦ ‖y‖) = 1 := by
  cases vol
  · exact fiberBusemannHausdorffRatio_norm (V := V)
  · exact fiberHolmesThompsonRatio_norm (V := V)

/-- Scaling homogeneity of `fiberBusemannHausdorffRatio` under multiplying `F` by `c > 0`. -/
theorem IsFiberMinkowskiNorm.fiberBusemannHausdorffRatio_const_mul {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) {c : ℝ} (hc : 0 < c) :
    fiberBusemannHausdorffRatio (fun y ↦ c * F y) =
      c ^ Module.finrank ℝ V * fiberBusemannHausdorffRatio F := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  rw [fiberBusemannHausdorffRatio_eq_comp e, fiberBusemannHausdorffRatio_eq_comp e,
    show (fun y ↦ c * F y) ∘ e.symm = fun u ↦ c * (F ∘ e.symm) u from rfl,
    busemannHausdorffSigma_const_mul hc hFe]

/-- Scaling homogeneity of `fiberHolmesThompsonRatio` under multiplying `F` by `c > 0`. -/
theorem IsFiberMinkowskiNorm.fiberHolmesThompsonRatio_const_mul {F : V → ℝ}
    (hF : IsFiberMinkowskiNorm F) {c : ℝ} (hc : 0 < c) :
    fiberHolmesThompsonRatio (fun y ↦ c * F y) =
      c ^ Module.finrank ℝ V * fiberHolmesThompsonRatio F := by
  let e := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  rw [fiberHolmesThompsonRatio_eq_comp e, fiberHolmesThompsonRatio_eq_comp e,
    show (fun y ↦ c * F y) ∘ e.symm = fun u ↦ c * (F ∘ e.symm) u from rfl,
    holmesThompsonSigma_const_mul hc hFe]

/-- Unified scaling homogeneity for `FinslerVolumeChoice.densityRatio`. -/
theorem IsFiberMinkowskiNorm.densityRatio_const_mul {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    (vol : FinslerVolumeChoice) {c : ℝ} (hc : 0 < c) :
    vol.densityRatio (fun y ↦ c * F y) = c ^ Module.finrank ℝ V * vol.densityRatio F := by
  cases vol
  · exact hF.fiberBusemannHausdorffRatio_const_mul hc
  · exact hF.fiberHolmesThompsonRatio_const_mul hc

/-- **Coordinate-Free Fiber All-Normal Hypersurface Volume Rigidity.** On a finite-dimensional real
inner-product space `V` of dimension `n = finrank ℝ V ≥ 2`, if a fiber Minkowski norm `F` has
constant hypersurface volume conversion factor `vol.densityRatio F * fiberDualNorm F νBar = L > 0`
on every unit covector `‖νBar‖ = 1`, then `F(y) = L ^ (1 / (n - 1)) * ‖y‖` for all `y : V` and
`vol.densityRatio F = L ^ (n / (n - 1))`. -/
theorem fiber_all_normal_rigidity (vol : FinslerVolumeChoice)
    (hn : 2 ≤ Module.finrank ℝ V) {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {L : ℝ} (hL : 0 < L)
    (hvol : ∀ νBar : V →L[ℝ] ℝ, ‖νBar‖ = 1 →
      vol.densityRatio F * fiberDualNorm F νBar = L) :
    (∀ y : V, F y = L ^ ((1 : ℝ) / ((Module.finrank ℝ V : ℝ) - 1)) * ‖y‖) ∧
      vol.densityRatio F =
        L ^ ((Module.finrank ℝ V : ℝ) / ((Module.finrank ℝ V : ℝ) - 1)) := by
  set n := Module.finrank ℝ V
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ V).repr
  have hFe := (isFiberMinkowskiNorm_iff_comp_linearIsometryEquiv e F).mp hF
  have hA : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  have hcoord_hyp : ∀ u : EuclideanSpace ℝ (Fin n),
      covectorNormSq (1 : Matrix (Fin n) (Fin n) ℝ) u = 1 →
      vol.densityRatio F * dualNorm (F ∘ e.symm) u = L := by
    intro u hu; rw [covectorNormSq_one] at hu
    have hunorm : ‖u‖ = 1 := (sq_eq_one_iff.mp hu).resolve_right (by linarith [norm_nonneg u])
    let νBar : V →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u).comp
      e.toLinearIsometry.toContinuousLinearMap
    have hcoord : coordDualVec e νBar = u := ext_inner_right ℝ fun w ↦ by
      rw [inner_coordDualVec]; simp [νBar, InnerProductSpace.toDual_apply_apply]
    have hνnorm : ‖νBar‖ = 1 := by rw [← norm_coordDualVec e νBar, hcoord, hunorm]
    have hv := hvol νBar hνnorm
    rw [fiberDualNorm_eq_dualNorm_comp e] at hv
    change vol.densityRatio F * dualNorm (F ∘ e.symm) (coordDualVec e νBar) = L at hv
    rwa [hcoord] at hv
  have hF_eq : ∀ y : V, F y = L ^ ((1 : ℝ) / ((n : ℝ) - 1)) * ‖y‖ := fun y ↦ by
    cases vol with
    | busemannHausdorff =>
      have hrig := all_normal_rigidity_busemannHausdorff hn hFe hA hL fun u hu ↦ by
        rw [Matrix.det_one, Real.sqrt_one, div_one, ← fiberBusemannHausdorffRatio_eq_comp e]
        exact hcoord_hyp u hu
      simpa only [Function.comp_apply, e.symm_apply_apply, riemannianNorm_one, e.norm_map] using
        hrig (e y)
    | holmesThompson =>
      have hrig := all_normal_rigidity_holmesThompson hn hFe hA hL fun u hu ↦ by
        rw [Matrix.det_one, Real.sqrt_one, div_one, ← fiberHolmesThompsonRatio_eq_comp e]
        exact hcoord_hyp u hu
      simpa only [Function.comp_apply, e.symm_apply_apply, riemannianNorm_one, e.norm_map] using
        hrig (e y)
  refine ⟨hF_eq, ?_⟩
  set k : ℝ := L ^ ((1 : ℝ) / ((n : ℝ) - 1))
  rw [funext hF_eq,
    isFiberMinkowskiNorm_norm.densityRatio_const_mul vol (Real.rpow_pos_of_pos hL _),
    vol.densityRatio_norm, mul_one, ← Real.rpow_natCast k n, ← Real.rpow_mul hL.le]
  congr 1; ring

/-- Busemann--Hausdorff specialization of `fiber_all_normal_rigidity`. -/
theorem fiber_all_normal_rigidity_busemannHausdorff
    (hn : 2 ≤ Module.finrank ℝ V) {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {L : ℝ} (hL : 0 < L)
    (hvol : ∀ νBar : V →L[ℝ] ℝ, ‖νBar‖ = 1 →
      fiberBusemannHausdorffRatio F * fiberDualNorm F νBar = L) :
    (∀ y : V, F y = L ^ ((1 : ℝ) / ((Module.finrank ℝ V : ℝ) - 1)) * ‖y‖) ∧
      fiberBusemannHausdorffRatio F =
        L ^ ((Module.finrank ℝ V : ℝ) / ((Module.finrank ℝ V : ℝ) - 1)) :=
  fiber_all_normal_rigidity .busemannHausdorff hn hF hL hvol

/-- Holmes--Thompson specialization of `fiber_all_normal_rigidity`. -/
theorem fiber_all_normal_rigidity_holmesThompson
    (hn : 2 ≤ Module.finrank ℝ V) {F : V → ℝ} (hF : IsFiberMinkowskiNorm F)
    {L : ℝ} (hL : 0 < L)
    (hvol : ∀ νBar : V →L[ℝ] ℝ, ‖νBar‖ = 1 →
      fiberHolmesThompsonRatio F * fiberDualNorm F νBar = L) :
    (∀ y : V, F y = L ^ ((1 : ℝ) / ((Module.finrank ℝ V : ℝ) - 1)) * ‖y‖) ∧
      fiberHolmesThompsonRatio F =
        L ^ ((Module.finrank ℝ V : ℝ) / ((Module.finrank ℝ V : ℝ) - 1)) :=
  fiber_all_normal_rigidity .holmesThompson hn hF hL hvol

/-- **Contracted Hypersurface Volume Comparison without Linear-Independence Hypothesis.**
If `e : Fin m → V` is orthogonal to `νBar ≠ 0` and `⟪νBar, B_top⟫ = 0`, then contracting
`ρ • Ω` with `ψ • nBar + ψ_r • B_top` on `e` yields `(ρ * ψ) * Ω (Fin.cons nBar e)`. -/
theorem induced_volume_contraction_of_orthogonal {m : ℕ}
    (hdim : Module.finrank ℝ V = m + 1) (Ω : V [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ)
    (ρ ψ ψ_r : ℝ) (νBar nBar B_top : V) (hν : νBar ≠ 0) (e : Fin m → V)
    (he_orth : ∀ i, ⟪νBar, e i⟫ = 0) (hB_orth : ⟪νBar, B_top⟫ = 0) :
    (ρ • Ω) (Fin.cons (ψ • nBar + ψ_r • B_top) e) = (ρ * ψ) * Ω (Fin.cons nBar e) := by
  by_cases he : LinearIndependent ℝ e
  · exact induced_volume_contraction hdim Ω ρ ψ ψ_r νBar nBar B_top hν e he he_orth hB_orth
  · have hdep : ∀ u : V, ¬ LinearIndependent ℝ (Fin.cons u e) := fun u hli ↦
      he (by simpa only [Function.comp_def, Fin.cons_succ] using
        hli.comp Fin.succ (Fin.succ_injective m))
    rw [smul_apply, smul_eq_mul, Ω.map_linearDependent _ (hdep _),
      Ω.map_linearDependent _ (hdep _), mul_zero, mul_zero]

end FiberFiniteDimensional

/-- **Generalized `(α, β)` Induced Volume Contraction without Linear-Independence Hypothesis.** -/
theorem induced_volume_contraction_genAlphaBeta_of_orthogonal {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin (m + 1))) {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b))
    (Ω : EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (ρ : ℝ)
    {νBar : EuclideanSpace ℝ (Fin (m + 1))} (hν : covectorNormSq A νBar = 1)
    (e : Fin m → EuclideanSpace ℝ (Fin (m + 1))) (he_orth : ∀ i, ⟪νBar, e i⟫ = 0) :
    let q := covectorNormSq A b
    let B := WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)
    let nBar := WithLp.toLp 2 (A⁻¹ *ᵥ νBar.ofLp)
    let r := ⟪νBar, B⟫
    let ψ := genAlphaBetaDualProfile Φ q r
    (ρ • Ω) (Fin.cons (legendreInv (alphaBetaNorm A b (Φ q)) (ψ⁻¹ • νBar)) e) =
      (ρ * ψ) * Ω (Fin.cons nBar e) := by
  intro q B nBar r ψ
  have hB_orth : ⟪νBar, B - r • nBar⟫ = 0 := by
    have h1 : ⟪νBar, nBar⟫ = 1 := by
      simpa only [nBar, inner_inv_mulVec_eq_covectorNormSq] using hν
    rw [inner_sub_right, real_inner_smul_right, h1, mul_one, sub_self]
  rw [normal_comparison hA b hΦ hν]
  exact induced_volume_contraction_of_orthogonal finrank_euclideanSpace_fin Ω ρ ψ
    (deriv (genAlphaBetaDualProfile Φ q) r) νBar nBar (B - r • nBar)
    (fun h0 ↦ by rw [h0, covectorNormSq_zero] at hν; norm_num at hν) e he_orth hB_orth

/-! ### 2. Manifold-Level Finsler Gradient, Unit Normal, Transnormal--CMC, and Reparametrization -/

section ManifoldCalculus

open TauCeti TauCeti.Manifold

section ManifoldDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **manifold Finsler gradient** `∇_F f(x) = ℒ_{F_x}⁻¹(df_x)` of `f : M → ℝ` at `x : M`. -/
noncomputable def manifoldFinslerGrad (F : Π x : M, TangentSpace I x → ℝ) (f : M → ℝ) (x : M) :
    TangentSpace I x :=
  FinslerGeometry.fiberLegendreInv (F x) (mvfderiv I f x)

/-- Definitional formula for `FinslerGeometry.manifoldFinslerGrad`. -/
theorem manifoldFinslerGrad_def (F : Π x : M, TangentSpace I x → ℝ) (f : M → ℝ) (x : M) :
    manifoldFinslerGrad I F f x = FinslerGeometry.fiberLegendreInv (F x) (mvfderiv I f x) := rfl

variable (I) in
/-- The **manifold Finsler unit normal** `n_F(x) = F_x*(df_x)⁻¹ • ∇_F f(x)` along level sets of
`f : M → ℝ`. -/
noncomputable def manifoldFinslerUnitNormal (F : Π x : M, TangentSpace I x → ℝ) (f : M → ℝ)
    (x : M) : TangentSpace I x :=
  (FinslerGeometry.fiberDualNorm (F x) (mvfderiv I f x))⁻¹ • manifoldFinslerGrad I F f x

/-- Definitional formula for `FinslerGeometry.manifoldFinslerUnitNormal`. -/
theorem manifoldFinslerUnitNormal_def (F : Π x : M, TangentSpace I x → ℝ) (f : M → ℝ) (x : M) :
    manifoldFinslerUnitNormal I F f x =
      (FinslerGeometry.fiberDualNorm (F x) (mvfderiv I f x))⁻¹ • manifoldFinslerGrad I F f x := rfl

/-- The **ambient Finsler volume density ratio** `ρ(x) = vol.densityRatio (F x)` relative to the
Riemannian volume on `(M, I)`. -/
noncomputable def manifoldAmbientDensity (vol : FinslerGeometry.FinslerVolumeChoice)
    (F : Π x : M, TangentSpace I x → ℝ) (x : M) : ℝ :=
  vol.densityRatio (F x)

/-- Definitional formula for `FinslerGeometry.manifoldAmbientDensity`. -/
theorem manifoldAmbientDensity_def (vol : FinslerGeometry.FinslerVolumeChoice)
    (F : Π x : M, TangentSpace I x → ℝ) (x : M) :
    manifoldAmbientDensity vol F x = vol.densityRatio (F x) := rfl

@[simp, grind =]
theorem manifoldAmbientDensity_apply (vol : FinslerGeometry.FinslerVolumeChoice)
    (F : Π x : M, TangentSpace I x → ℝ) (x : M) :
    manifoldAmbientDensity vol F x = vol.densityRatio (F x) := rfl

end ManifoldDefs

section ManifoldGradProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The `F x`-norm of `manifoldFinslerGrad I F f x` equals `fiberDualNorm (F x) (mvfderiv I f x)`.
-/
theorem apply_manifoldFinslerGrad {F : Π x : M, TangentSpace I x → ℝ} {x : M}
    (hF : FinslerGeometry.IsFiberMinkowskiNorm (F x)) (f : M → ℝ) :
    F x (manifoldFinslerGrad I F f x) = FinslerGeometry.fiberDualNorm (F x) (mvfderiv I f x) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [manifoldFinslerGrad_def]; exact hF.apply_fiberLegendreInv_eq_fiberDualNorm _

/-- Euler identity `df_x(∇_F f(x)) = F_x*(df_x)²` for `manifoldFinslerGrad`. -/
theorem mvfderiv_apply_manifoldFinslerGrad {F : Π x : M, TangentSpace I x → ℝ} {x : M}
    (hF : FinslerGeometry.IsFiberMinkowskiNorm (F x)) (f : M → ℝ) :
    mvfderiv I f x (manifoldFinslerGrad I F f x) =
      FinslerGeometry.fiberDualNorm (F x) (mvfderiv I f x) ^ 2 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [manifoldFinslerGrad_def]; exact hF.eval_fiberLegendreInv _

/-- `manifoldFinslerGrad I F f x = 0` if and only if `mvfderiv I f x = 0`. -/
theorem manifoldFinslerGrad_eq_zero_iff {F : Π x : M, TangentSpace I x → ℝ} {x : M}
    (hF : FinslerGeometry.IsFiberMinkowskiNorm (F x)) (f : M → ℝ) :
    manifoldFinslerGrad I F f x = 0 ↔ mvfderiv I f x = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [manifoldFinslerGrad_def, hF.fiberLegendreInv_eq_iff, hF.fiberLegendreMap_zero, eq_comm]

/-- `0 < fiberDualNorm (F x) (mvfderiv I f x)` if and only if `mvfderiv I f x ≠ 0`. -/
theorem fiberDualNorm_mvfderiv_pos_iff {F : Π x : M, TangentSpace I x → ℝ} {x : M}
    (hF : FinslerGeometry.IsFiberMinkowskiNorm (F x)) (f : M → ℝ) :
    0 < FinslerGeometry.fiberDualNorm (F x) (mvfderiv I f x) ↔ mvfderiv I f x ≠ 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  exact ⟨fun h h0 ↦ by rw [h0, FinslerGeometry.fiberDualNorm_zero] at h; exact lt_irrefl 0 h,
    fun hne ↦ hF.fiberDualNorm_pos_of_ne_zero hne⟩

/-- At any noncritical point (`mvfderiv I f x ≠ 0`), `manifoldFinslerUnitNormal` is `F x`-unit. -/
theorem apply_manifoldFinslerUnitNormal {F : Π x : M, TangentSpace I x → ℝ} {f : M → ℝ} {x : M}
    (hF : FinslerGeometry.IsFiberMinkowskiNorm (F x)) (hreg : mvfderiv I f x ≠ 0) :
    F x (manifoldFinslerUnitNormal I F f x) = 1 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hd := hF.fiberDualNorm_pos_of_ne_zero hreg
  rw [manifoldFinslerUnitNormal_def, hF.smul_pos (inv_pos.mpr hd), apply_manifoldFinslerGrad hF,
    inv_mul_cancel₀ hd.ne']

/-- At any noncritical point (`mvfderiv I f x ≠ 0`), `df_x(n_F(x)) = F_x*(df_x)`. -/
theorem mvfderiv_apply_manifoldFinslerUnitNormal {F : Π x : M, TangentSpace I x → ℝ} {f : M → ℝ}
    {x : M} (hF : FinslerGeometry.IsFiberMinkowskiNorm (F x)) (hreg : mvfderiv I f x ≠ 0) :
    mvfderiv I f x (manifoldFinslerUnitNormal I F f x) =
      FinslerGeometry.fiberDualNorm (F x) (mvfderiv I f x) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hd := hF.fiberDualNorm_pos_of_ne_zero hreg
  rw [manifoldFinslerUnitNormal_def, map_smul, smul_eq_mul, mvfderiv_apply_manifoldFinslerGrad hF,
    sq, inv_mul_cancel_left₀ hd.ne']

/-- Decomposition `∇_F f(x) = F_x*(df_x) • n_F(x)` for any fiber Minkowski norm `F x`. -/
theorem manifoldFinslerGrad_eq_smul_unitNormal {F : Π x : M, TangentSpace I x → ℝ} {x : M}
    (hF : FinslerGeometry.IsFiberMinkowskiNorm (F x)) (f : M → ℝ) :
    manifoldFinslerGrad I F f x =
      FinslerGeometry.fiberDualNorm (F x) (mvfderiv I f x) •
        manifoldFinslerUnitNormal I F f x := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  by_cases h0 : mvfderiv I f x = 0
  · rw [(manifoldFinslerGrad_eq_zero_iff hF f).mpr h0, h0, FinslerGeometry.fiberDualNorm_zero,
      zero_smul]
  · rw [manifoldFinslerUnitNormal_def, smul_smul,
      mul_inv_cancel₀ (hF.fiberDualNorm_pos_of_ne_zero h0).ne', one_smul]

/-- Chain rule `∇_F (χ ∘ f)(x) = χ'(f x) • ∇_F f(x)` for `0 ≤ χ'(f x)`. -/
theorem manifoldFinslerGrad_comp {F : Π x : M, TangentSpace I x → ℝ} {f : M → ℝ} {χ : ℝ → ℝ}
    {x : M} (hF : FinslerGeometry.IsFiberMinkowskiNorm (F x)) (hχ_nn : 0 ≤ deriv χ (f x))
    (hχ : DifferentiableAt ℝ χ (f x)) (hf : MDiffAt f x) :
    manifoldFinslerGrad I F (χ ∘ f) x = deriv χ (f x) • manifoldFinslerGrad I F f x := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hcomp : mvfderiv I (χ ∘ f) x = deriv χ (f x) • mvfderiv I f x := by
    ext v; exact mvfderiv_comp_real hχ hf v
  rw [manifoldFinslerGrad_def, manifoldFinslerGrad_def, hcomp,
    hF.fiberLegendreInv_smul_nonneg hχ_nn]

/-- Orientation-preserving reparametrization invariance `n_F(χ ∘ f)(x) = n_F(f)(x)` for
`0 < χ'(f x)`. -/
theorem manifoldFinslerUnitNormal_comp {F : Π x : M, TangentSpace I x → ℝ} {f : M → ℝ}
    {χ : ℝ → ℝ} {x : M} (hF : FinslerGeometry.IsFiberMinkowskiNorm (F x))
    (hχ_pos : 0 < deriv χ (f x)) (hχ : DifferentiableAt ℝ χ (f x)) (hf : MDiffAt f x) :
    manifoldFinslerUnitNormal I F (χ ∘ f) x = manifoldFinslerUnitNormal I F f x := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  have hcomp : mvfderiv I (χ ∘ f) x = deriv χ (f x) • mvfderiv I f x := by
    ext v; exact mvfderiv_comp_real hχ hf v
  rw [manifoldFinslerUnitNormal_def, manifoldFinslerUnitNormal_def,
    manifoldFinslerGrad_comp hF hχ_pos.le hχ hf, hcomp, hF.fiberDualNorm_pos_smul hχ_pos,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hχ_pos.ne', mul_one]

/-- When `F x` agrees with the Riemannian fiber norm `‖·‖`, `manifoldFinslerGrad` coincides with
the Riemannian gradient `mgradient`. -/
theorem manifoldFinslerGrad_riemannian {F : Π x : M, TangentSpace I x → ℝ} {f : M → ℝ} {x : M}
    (hriem : ∀ y : TangentSpace I x, F x y = ‖y‖) :
    manifoldFinslerGrad I F f x = mgradient I f x := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rw [manifoldFinslerGrad_def, funext hriem, eq_mgradient_iff]
  exact FinslerGeometry.inner_fiberLegendreInv_norm (mvfderiv I f x)

end ManifoldGradProperties

/-! ### 2b. Unconditional Manifold Transnormal--CMC and Reparametrization Theorems -/

section ManifoldIsoparametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Intrinsic Manifold Transnormal--CMC Characterization.** On an open subset `U ⊆ M` carrying
pointwise fiber Minkowski norms `F`, an `F`-transnormal function `f` with differentiable profile
`aF` satisfies `Δ_F f(x) = aF(f x) * aF'(f x) - aF(f x) * H_F(x)` on `U`, and is `F`-isoparametric
if and only if its weighted Finsler mean curvature `H_F` is constant along each level set in `U`. -/
theorem manifold_transnormal_cmc_characterization (ρ : M → ℝ)
    {F : Π x : M, TangentSpace I x → ℝ} {U : Set M} {f : M → ℝ} {aF : ℝ → ℝ}
    (hU : IsOpen U) (hF : ∀ x ∈ U, FinslerGeometry.IsFiberMinkowskiNorm (F x))
    (htrans : IsFinslerTransnormalOn I (fun x ↦ FinslerGeometry.fiberDualNorm (F x)) U f aF)
    (hf : ∀ x ∈ U, MDiffAt f x) (ha : ∀ x ∈ U, DifferentiableAt ℝ aF (f x))
    (hgrad : ∀ x ∈ U, MDiffAt (T% (manifoldFinslerGrad I F f)) x) :
    (∀ x ∈ U, finslerLaplacian I ρ (manifoldFinslerGrad I F) f x =
      aF (f x) * deriv aF (f x) -
        aF (f x) * weightedMeanCurvature I ρ (manifoldFinslerUnitNormal I F f) x) ∧
    ((∃ bF : ℝ → ℝ, IsFinslerIsoparametricOn I ρ (fun x ↦ FinslerGeometry.fiberDualNorm (F x))
        (manifoldFinslerGrad I F) U f aF bF) ↔
      ∀ t, ∀ x ∈ U, ∀ y ∈ U, f x = t → f y = t →
        weightedMeanCurvature I ρ (manifoldFinslerUnitNormal I F f) x =
          weightedMeanCurvature I ρ (manifoldFinslerUnitNormal I F f) y) := by
  have htrans' := (isFinslerTransnormalOn_iff _ U f aF).mp htrans
  have hn_eq : ∀ x ∈ U,
      manifoldFinslerUnitNormal I F f x = (aF (f x))⁻¹ • manifoldFinslerGrad I F f x :=
    fun x hx ↦ by rw [manifoldFinslerUnitNormal_def, (htrans' x hx).2]
  have heuler : ∀ x ∈ U, mvfderiv I f x (manifoldFinslerUnitNormal I F f x) = aF (f x) := by
    intro x hx
    obtain ⟨ha_pos, hd_eq⟩ := htrans' x hx
    rw [mvfderiv_apply_manifoldFinslerUnitNormal (hF x hx)
      ((fiberDualNorm_mvfderiv_pos_iff (hF x hx) f).mp (hd_eq.symm ▸ ha_pos)), hd_eq]
  refine ⟨fun x hx ↦ finslerLaplacian_eq_mul_deriv_sub_mul_weightedMeanCurvature (ρ := ρ)
    (hf x hx) (ha x hx) (htrans' x hx).1 (hgrad x hx)
    (Filter.eventually_of_mem (hU.mem_nhds hx) hn_eq) (heuler x hx),
    isFinslerIsoparametricOn_iff_const_meanCurvature hU htrans hf ha hgrad hn_eq heuler⟩

/-- **Intrinsic Manifold Reparametrization Invariance of `F`-Isoparametricity.** Any strictly
increasing `C^2` reparametrization `χ` on `f '' U` preserves `IsFinslerIsoparametricOn` for
`(manifoldFinslerGrad I F, fiberDualNorm ∘ F)` with transformed profiles
`aF'(χ(t)) = χ'(t) aF(t)` and `bF'(χ(t)) = χ''(t) aF(t)² + χ'(t) bF(t)`. -/
theorem manifold_isFinslerIsoparametricOn_reparametrization (ρ : M → ℝ)
    {F : Π x : M, TangentSpace I x → ℝ} {U : Set M} {f : M → ℝ} {aF bF χ : ℝ → ℝ}
    (hU : IsOpen U) (hF : ∀ x ∈ U, FinslerGeometry.IsFiberMinkowskiNorm (F x))
    (hiso : IsFinslerIsoparametricOn I ρ (fun x ↦ FinslerGeometry.fiberDualNorm (F x))
      (manifoldFinslerGrad I F) U f aF bF)
    (hf : ∀ x ∈ U, MDiffAt f x) (hgrad : ∀ x ∈ U, MDiffAt (T% (manifoldFinslerGrad I F f)) x)
    (hχ1 : ∀ x ∈ U, DifferentiableAt ℝ χ (f x))
    (hχ2 : ∀ x ∈ U, DifferentiableAt ℝ (deriv χ) (f x))
    (hχ_pos : ∀ x ∈ U, 0 < deriv χ (f x)) (hχ_inj : Set.InjOn χ (f '' U)) :
    ∃ aF' bF' : ℝ → ℝ,
      IsFinslerIsoparametricOn I ρ (fun x ↦ FinslerGeometry.fiberDualNorm (F x))
        (manifoldFinslerGrad I F) U (χ ∘ f) aF' bF' ∧
      (∀ x ∈ U, aF' (χ (f x)) = deriv χ (f x) * aF (f x)) ∧
      (∀ x ∈ U, bF' (χ (f x)) =
        deriv (deriv χ) (f x) * aF (f x) ^ 2 + deriv χ (f x) * bF (f x)) := by
  have htrans' := (isFinslerTransnormalOn_iff _ U f aF).mp
    ((isFinslerIsoparametricOn_iff _ _ _ U f aF bF).mp hiso).1
  refine hiso.comp hU hf hgrad hχ1 hχ2 hχ_pos hχ_inj
    (fun x hx _ hc ξ ↦ by
      let _ : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      exact (hF x hx).fiberDualNorm_pos_smul hc ξ)
    (fun x hx ↦ manifoldFinslerGrad_comp (hF x hx) (hχ_pos x hx).le (hχ1 x hx) (hf x hx))
    (fun x hx ↦ by rw [mvfderiv_apply_manifoldFinslerGrad (hF x hx), (htrans' x hx).2])

end ManifoldIsoparametric

/-! ### 3. Global Manifold All-Normal Hypersurface Rigidity and Variational CMC Equivalence -/

section ManifoldRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Global Manifold All-Normal Hypersurface Volume Rigidity.** On an open subset `U ⊆ M` of a
smooth Riemannian manifold of dimension `n = finrank ℝ E ≥ 2`, if a fiberwise Minkowski norm `F`
satisfies `vol.densityRatio (F x) * fiberDualNorm (F x) νBar = L x > 0` for every unit covector
`‖νBar‖ = 1` at every `x ∈ U`, then `F x y = L x ^ (1 / (n - 1)) * ‖y‖`,
`vol.densityRatio (F x) = L x ^ (n / (n - 1))`, and `C^∞` regularity of `L` on `U` implies `C^∞`
regularity of the conformal factor `L ^ (1 / (n - 1))` on `U`. -/
theorem all_normal_rigidity_manifold (vol : FinslerGeometry.FinslerVolumeChoice)
    (hn : 2 ≤ Module.finrank ℝ E) {U : Set M} (hU : IsOpen U)
    {F : Π x : M, TangentSpace I x → ℝ}
    (hF : ∀ x ∈ U, FinslerGeometry.IsFiberMinkowskiNorm (F x))
    {L : M → ℝ} (hL_pos : ∀ x ∈ U, 0 < L x)
    (hvol : ∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      vol.densityRatio (F x) * FinslerGeometry.fiberDualNorm (F x) νBar = L x) :
    (∀ x ∈ U, ∀ y : TangentSpace I x,
      F x y = L x ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * ‖y‖) ∧
    (∀ x ∈ U, vol.densityRatio (F x) =
      L x ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) ∧
    (ContMDiffOn I 𝓘(ℝ) ∞ L U →
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ L x ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) U) := by
  have hpt : ∀ x ∈ U,
      (∀ y : TangentSpace I x, F x y = L x ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * ‖y‖) ∧
      vol.densityRatio (F x) =
        L x ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) := fun x hx ↦ by
    let _ : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    have hnx : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by rwa [TauCeti.finrank_tangentSpace]
    simpa only [TauCeti.finrank_tangentSpace] using
      FinslerGeometry.fiber_all_normal_rigidity vol hnx (hF x hx) (hL_pos x hx) (hvol x hx)
  refine ⟨fun x hx ↦ (hpt x hx).1, fun x hx ↦ (hpt x hx).2, fun hL_smooth x hx ↦ ?_⟩
  exact ((Real.contDiffAt_rpow_const_of_ne (hL_pos x hx).ne').comp_contMDiffAt
    (hL_smooth.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- Busemann--Hausdorff specialization of `all_normal_rigidity_manifold`. -/
theorem all_normal_rigidity_manifold_busemannHausdorff
    (hn : 2 ≤ Module.finrank ℝ E) {U : Set M} (hU : IsOpen U)
    {F : Π x : M, TangentSpace I x → ℝ}
    (hF : ∀ x ∈ U, FinslerGeometry.IsFiberMinkowskiNorm (F x))
    {L : M → ℝ} (hL_pos : ∀ x ∈ U, 0 < L x)
    (hvol : ∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      FinslerGeometry.fiberBusemannHausdorffRatio (F x) *
        FinslerGeometry.fiberDualNorm (F x) νBar = L x) :
    (∀ x ∈ U, ∀ y : TangentSpace I x,
      F x y = L x ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * ‖y‖) ∧
    (∀ x ∈ U, FinslerGeometry.fiberBusemannHausdorffRatio (F x) =
      L x ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) ∧
    (ContMDiffOn I 𝓘(ℝ) ∞ L U →
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ L x ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) U) :=
  all_normal_rigidity_manifold .busemannHausdorff hn hU hF hL_pos hvol

/-- Holmes--Thompson specialization of `all_normal_rigidity_manifold`. -/
theorem all_normal_rigidity_manifold_holmesThompson
    (hn : 2 ≤ Module.finrank ℝ E) {U : Set M} (hU : IsOpen U)
    {F : Π x : M, TangentSpace I x → ℝ}
    (hF : ∀ x ∈ U, FinslerGeometry.IsFiberMinkowskiNorm (F x))
    {L : M → ℝ} (hL_pos : ∀ x ∈ U, 0 < L x)
    (hvol : ∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      FinslerGeometry.fiberHolmesThompsonRatio (F x) *
        FinslerGeometry.fiberDualNorm (F x) νBar = L x) :
    (∀ x ∈ U, ∀ y : TangentSpace I x,
      F x y = L x ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * ‖y‖) ∧
    (∀ x ∈ U, FinslerGeometry.fiberHolmesThompsonRatio (F x) =
      L x ^ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) ∧
    (ContMDiffOn I 𝓘(ℝ) ∞ L U →
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ L x ^ ((1 : ℝ) / ((Module.finrank ℝ E : ℝ) - 1))) U) :=
  all_normal_rigidity_manifold .holmesThompson hn hU hF hL_pos hvol

end ManifoldRigidity

section ManifoldExactRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Exact Unit-Ratio Manifold Rigidity and Variational CMC Equivalence.** When a fiberwise
Minkowski norm `F` on an open set `U ⊆ M` (`dim M = finrank ℝ E ≥ 2`) has unit hypersurface volume
factor `vol.densityRatio (F x) * fiberDualNorm (F x) νBar = 1` along every unit covector
`‖νBar‖ = 1`, `F` coincides identically with the Riemannian norm on `U`, its ambient density ratio
is `1`, its unit normal and weighted mean curvature agree with the Riemannian ones on `U`, and the
Finsler and Riemannian volume-preserving variational critical-point conditions are equivalent on
every immersed hypersurface in `U`. -/
theorem all_normal_rigidity_exact_manifold (vol : FinslerGeometry.FinslerVolumeChoice)
    (hn : 2 ≤ Module.finrank ℝ E) {U : Set M} (hU : IsOpen U)
    {F : Π x : M, TangentSpace I x → ℝ}
    (hF : ∀ x ∈ U, FinslerGeometry.IsFiberMinkowskiNorm (F x))
    (hvol : ∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      vol.densityRatio (F x) * FinslerGeometry.fiberDualNorm (F x) νBar = 1) :
    (∀ x ∈ U, ∀ y : TangentSpace I x, F x y = ‖y‖) ∧
    (∀ x ∈ U, vol.densityRatio (F x) = 1) ∧
    (∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      FinslerGeometry.fiberDualNorm (F x) νBar = 1 ∧
        FinslerGeometry.fiberLegendreInv (F x) νBar = Riemannian.Tensor.rieszDual (I := I) x νBar) ∧
    (∀ (nBar : Π x : M, TangentSpace I x), (∀ x ∈ U, ‖nBar x‖ = 1) →
      ∀ x ∈ U, MDiffAt (T% nBar) x →
        weightedMeanCurvature I (manifoldAmbientDensity vol F)
          (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
            ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) x =
          riemannianMeanCurvature I nBar x) ∧
    (∀ {S : Type*} [MeasurableSpace S] (μ_S : Measure S) (ι : S → M), (∀ p, ι p ∈ U) →
      ∀ (nBar : Π x : M, TangentSpace I x), (∀ x ∈ U, ‖nBar x‖ = 1) →
        (∀ x ∈ U, MDiffAt (T% nBar) x) → ∀ (𝒱 : Set (Π p : S, TangentSpace I (ι p))),
      let νBar : Π p : S, TangentSpace I (ι p) →L[ℝ] ℝ :=
        fun p ↦ (Riemannian.Tensor.rieszDual (I := I) (ι p)).symm (nBar (ι p))
      let ν_F : Π p : S, TangentSpace I (ι p) →L[ℝ] ℝ :=
        fun p ↦ (FinslerGeometry.fiberDualNorm (F (ι p)) (νBar p))⁻¹ • νBar p
      let Λ_F : S → ℝ :=
        fun p ↦ vol.densityRatio (F (ι p)) * FinslerGeometry.fiberDualNorm (F (ι p)) (νBar p)
      (∀ p : S, Λ_F p = 1) ∧
      (∀ X ∈ 𝒱, ∫ p, ν_F p (X p) * Λ_F p ∂μ_S = ∫ p, inner ℝ (nBar (ι p)) (X p) ∂μ_S) ∧
      (∀ X ∈ 𝒱, -∫ p, weightedMeanCurvature I (manifoldAmbientDensity vol F)
          (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
            ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) (ι p) *
          ν_F p (X p) * Λ_F p ∂μ_S =
        -∫ p, riemannianMeanCurvature I nBar (ι p) * inner ℝ (nBar (ι p)) (X p) ∂μ_S) ∧
      ((∀ X ∈ 𝒱, ∫ p, ν_F p (X p) * Λ_F p ∂μ_S = 0 →
          -∫ p, weightedMeanCurvature I (manifoldAmbientDensity vol F)
            (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
              ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) (ι p) *
            ν_F p (X p) * Λ_F p ∂μ_S = 0) ↔
        (∀ X ∈ 𝒱, ∫ p, inner ℝ (nBar (ι p)) (X p) ∂μ_S = 0 →
          -∫ p, riemannianMeanCurvature I nBar (ι p) * inner ℝ (nBar (ι p)) (X p) ∂μ_S = 0))) := by
  have hrig := all_normal_rigidity_manifold vol hn hU hF (L := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ one_pos) hvol
  have hF_norm : ∀ x ∈ U, ∀ y : TangentSpace I x, F x y = ‖y‖ := fun x hx y ↦ by
    simpa only [Real.one_rpow, one_mul] using hrig.1 x hx y
  have hratio_one : ∀ x ∈ U, vol.densityRatio (F x) = 1 := fun x hx ↦ by
    simpa only [Real.one_rpow] using hrig.2.1 x hx
  have hdual_leg : ∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      FinslerGeometry.fiberDualNorm (F x) νBar = 1 ∧
        FinslerGeometry.fiberLegendreInv (F x) νBar =
          Riemannian.Tensor.rieszDual (I := I) x νBar := by
    intro x hx νBar hν
    let _ : FiniteDimensional ℝ (TangentSpace I x) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
    rw [funext (hF_norm x hx)]
    refine ⟨(FinslerGeometry.fiberDualNorm_norm νBar).trans hν, ?_⟩
    rw [Riemannian.Tensor.eq_rieszDual_iff_inner_eq]
    exact FinslerGeometry.inner_fiberLegendreInv_norm νBar
  have hH_eq : ∀ (nBar : Π x : M, TangentSpace I x), (∀ x ∈ U, ‖nBar x‖ = 1) →
      ∀ x ∈ U, MDiffAt (T% nBar) x →
        weightedMeanCurvature I (manifoldAmbientDensity vol F)
          (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
            ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) x =
          riemannianMeanCurvature I nBar x := by
    intro nBar hnBar_unit x hx hnBar_md
    have hn_ev : ∀ᶠ y in 𝓝 x, nBar y =
        FinslerGeometry.fiberLegendreInv (F y)
          ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hνy : ‖(Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y)‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map, hnBar_unit y hy]
      exact ((hdual_leg y hy _ hνy).2.trans
        ((Riemannian.Tensor.rieszDual (I := I) y).apply_symm_apply (nBar y))).symm
    have hlog_ev : (fun y ↦ Real.log (manifoldAmbientDensity vol F y)) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [manifoldAmbientDensity_apply, hratio_one y hy, Real.log_one]
    rw [weightedMeanCurvature_apply,
      ← densityDivergence_congr_of_eventuallyEq hnBar_md hn_ev,
      densityDivergence_apply, hlog_ev.mvfderiv_eq, mvfderiv_const,
      zero_apply, add_zero, riemannianMeanCurvature_apply]
  refine ⟨hF_norm, hratio_one, hdual_leg, hH_eq, ?_⟩
  intro S _ μ_S ι hι nBar hnBar_unit hnBar_md 𝒱 νBar ν_F Λ_F
  have hνBar_norm : ∀ p : S, ‖νBar p‖ = 1 := fun p ↦ by
    dsimp only [νBar]; rw [LinearIsometryEquiv.norm_map, hnBar_unit (ι p) (hι p)]
  have hΛ : ∀ p : S, Λ_F p = 1 := fun p ↦ hvol (ι p) (hι p) (νBar p) (hνBar_norm p)
  have hν_apply : ∀ (p : S) (v : TangentSpace I (ι p)), ν_F p v = inner ℝ (nBar (ι p)) v := by
    intro p v
    dsimp only [ν_F]
    rw [(hdual_leg (ι p) (hι p) (νBar p) (hνBar_norm p)).1, inv_one, one_smul]
    dsimp only [νBar]
    have hinner := Riemannian.Tensor.inner_rieszDual (I := I)
      ((Riemannian.Tensor.rieszDual (I := I) (ι p)).symm (nBar (ι p))) v
    rw [LinearIsometryEquiv.apply_symm_apply] at hinner
    exact hinner.symm
  have hint1 : ∀ X ∈ 𝒱,
      ∫ p, ν_F p (X p) * Λ_F p ∂μ_S = ∫ p, inner ℝ (nBar (ι p)) (X p) ∂μ_S := fun X _ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [hΛ p, mul_one, hν_apply p (X p)])
  have hint2 : ∀ X ∈ 𝒱,
      -∫ p, weightedMeanCurvature I (manifoldAmbientDensity vol F)
          (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
            ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) (ι p) *
          ν_F p (X p) * Λ_F p ∂μ_S =
        -∫ p, riemannianMeanCurvature I nBar (ι p) * inner ℝ (nBar (ι p)) (X p) ∂μ_S := by
    intro X _; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [hH_eq nBar hnBar_unit (ι p) (hι p) (hnBar_md (ι p) (hι p)),
      hν_apply p (X p), hΛ p, mul_one]
  exact ⟨hΛ, hint1, hint2,
    ⟨fun hF_crit X hX hzero ↦ (hint2 X hX).symm.trans (hF_crit X hX ((hint1 X hX).trans hzero)),
      fun hR_crit X hX hzero ↦ (hint2 X hX).trans (hR_crit X hX ((hint1 X hX).symm.trans hzero))⟩⟩

/-- Busemann--Hausdorff specialization of `all_normal_rigidity_exact_manifold`. -/
theorem all_normal_rigidity_exact_manifold_busemannHausdorff
    (hn : 2 ≤ Module.finrank ℝ E) {U : Set M} (hU : IsOpen U)
    {F : Π x : M, TangentSpace I x → ℝ}
    (hF : ∀ x ∈ U, FinslerGeometry.IsFiberMinkowskiNorm (F x))
    (hvol : ∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      FinslerGeometry.fiberBusemannHausdorffRatio (F x) *
        FinslerGeometry.fiberDualNorm (F x) νBar = 1) :
    (∀ x ∈ U, ∀ y : TangentSpace I x, F x y = ‖y‖) ∧
    (∀ x ∈ U, FinslerGeometry.fiberBusemannHausdorffRatio (F x) = 1) ∧
    (∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      FinslerGeometry.fiberDualNorm (F x) νBar = 1 ∧
        FinslerGeometry.fiberLegendreInv (F x) νBar = Riemannian.Tensor.rieszDual (I := I) x νBar) ∧
    (∀ (nBar : Π x : M, TangentSpace I x), (∀ x ∈ U, ‖nBar x‖ = 1) →
      ∀ x ∈ U, MDiffAt (T% nBar) x →
        weightedMeanCurvature I (manifoldAmbientDensity .busemannHausdorff F)
          (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
            ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) x =
          riemannianMeanCurvature I nBar x) ∧
    (∀ {S : Type*} [MeasurableSpace S] (μ_S : Measure S) (ι : S → M), (∀ p, ι p ∈ U) →
      ∀ (nBar : Π x : M, TangentSpace I x), (∀ x ∈ U, ‖nBar x‖ = 1) →
        (∀ x ∈ U, MDiffAt (T% nBar) x) → ∀ (𝒱 : Set (Π p : S, TangentSpace I (ι p))),
      let νBar : Π p : S, TangentSpace I (ι p) →L[ℝ] ℝ :=
        fun p ↦ (Riemannian.Tensor.rieszDual (I := I) (ι p)).symm (nBar (ι p))
      let ν_F : Π p : S, TangentSpace I (ι p) →L[ℝ] ℝ :=
        fun p ↦ (FinslerGeometry.fiberDualNorm (F (ι p)) (νBar p))⁻¹ • νBar p
      let Λ_F : S → ℝ :=
        fun p ↦ FinslerGeometry.fiberBusemannHausdorffRatio (F (ι p)) *
          FinslerGeometry.fiberDualNorm (F (ι p)) (νBar p)
      (∀ p : S, Λ_F p = 1) ∧
      (∀ X ∈ 𝒱, ∫ p, ν_F p (X p) * Λ_F p ∂μ_S = ∫ p, inner ℝ (nBar (ι p)) (X p) ∂μ_S) ∧
      (∀ X ∈ 𝒱, -∫ p, weightedMeanCurvature I (manifoldAmbientDensity .busemannHausdorff F)
          (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
            ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) (ι p) *
          ν_F p (X p) * Λ_F p ∂μ_S =
        -∫ p, riemannianMeanCurvature I nBar (ι p) * inner ℝ (nBar (ι p)) (X p) ∂μ_S) ∧
      ((∀ X ∈ 𝒱, ∫ p, ν_F p (X p) * Λ_F p ∂μ_S = 0 →
          -∫ p, weightedMeanCurvature I (manifoldAmbientDensity .busemannHausdorff F)
            (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
              ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) (ι p) *
            ν_F p (X p) * Λ_F p ∂μ_S = 0) ↔
        (∀ X ∈ 𝒱, ∫ p, inner ℝ (nBar (ι p)) (X p) ∂μ_S = 0 →
          -∫ p, riemannianMeanCurvature I nBar (ι p) * inner ℝ (nBar (ι p)) (X p) ∂μ_S = 0))) :=
  all_normal_rigidity_exact_manifold .busemannHausdorff hn hU hF hvol

/-- Holmes--Thompson specialization of `all_normal_rigidity_exact_manifold`. -/
theorem all_normal_rigidity_exact_manifold_holmesThompson
    (hn : 2 ≤ Module.finrank ℝ E) {U : Set M} (hU : IsOpen U)
    {F : Π x : M, TangentSpace I x → ℝ}
    (hF : ∀ x ∈ U, FinslerGeometry.IsFiberMinkowskiNorm (F x))
    (hvol : ∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      FinslerGeometry.fiberHolmesThompsonRatio (F x) *
        FinslerGeometry.fiberDualNorm (F x) νBar = 1) :
    (∀ x ∈ U, ∀ y : TangentSpace I x, F x y = ‖y‖) ∧
    (∀ x ∈ U, FinslerGeometry.fiberHolmesThompsonRatio (F x) = 1) ∧
    (∀ x ∈ U, ∀ νBar : TangentSpace I x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      FinslerGeometry.fiberDualNorm (F x) νBar = 1 ∧
        FinslerGeometry.fiberLegendreInv (F x) νBar = Riemannian.Tensor.rieszDual (I := I) x νBar) ∧
    (∀ (nBar : Π x : M, TangentSpace I x), (∀ x ∈ U, ‖nBar x‖ = 1) →
      ∀ x ∈ U, MDiffAt (T% nBar) x →
        weightedMeanCurvature I (manifoldAmbientDensity .holmesThompson F)
          (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
            ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) x =
          riemannianMeanCurvature I nBar x) ∧
    (∀ {S : Type*} [MeasurableSpace S] (μ_S : Measure S) (ι : S → M), (∀ p, ι p ∈ U) →
      ∀ (nBar : Π x : M, TangentSpace I x), (∀ x ∈ U, ‖nBar x‖ = 1) →
        (∀ x ∈ U, MDiffAt (T% nBar) x) → ∀ (𝒱 : Set (Π p : S, TangentSpace I (ι p))),
      let νBar : Π p : S, TangentSpace I (ι p) →L[ℝ] ℝ :=
        fun p ↦ (Riemannian.Tensor.rieszDual (I := I) (ι p)).symm (nBar (ι p))
      let ν_F : Π p : S, TangentSpace I (ι p) →L[ℝ] ℝ :=
        fun p ↦ (FinslerGeometry.fiberDualNorm (F (ι p)) (νBar p))⁻¹ • νBar p
      let Λ_F : S → ℝ :=
        fun p ↦ FinslerGeometry.fiberHolmesThompsonRatio (F (ι p)) *
          FinslerGeometry.fiberDualNorm (F (ι p)) (νBar p)
      (∀ p : S, Λ_F p = 1) ∧
      (∀ X ∈ 𝒱, ∫ p, ν_F p (X p) * Λ_F p ∂μ_S = ∫ p, inner ℝ (nBar (ι p)) (X p) ∂μ_S) ∧
      (∀ X ∈ 𝒱, -∫ p, weightedMeanCurvature I (manifoldAmbientDensity .holmesThompson F)
          (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
            ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) (ι p) *
          ν_F p (X p) * Λ_F p ∂μ_S =
        -∫ p, riemannianMeanCurvature I nBar (ι p) * inner ℝ (nBar (ι p)) (X p) ∂μ_S) ∧
      ((∀ X ∈ 𝒱, ∫ p, ν_F p (X p) * Λ_F p ∂μ_S = 0 →
          -∫ p, weightedMeanCurvature I (manifoldAmbientDensity .holmesThompson F)
            (fun y ↦ FinslerGeometry.fiberLegendreInv (F y)
              ((Riemannian.Tensor.rieszDual (I := I) y).symm (nBar y))) (ι p) *
            ν_F p (X p) * Λ_F p ∂μ_S = 0) ↔
        (∀ X ∈ 𝒱, ∫ p, inner ℝ (nBar (ι p)) (X p) ∂μ_S = 0 →
          -∫ p, riemannianMeanCurvature I nBar (ι p) * inner ℝ (nBar (ι p)) (X p) ∂μ_S = 0))) :=
  all_normal_rigidity_exact_manifold .holmesThompson hn hU hF hvol

end ManifoldExactRigidity

/-! ### 4. Non-Vacuity and Dimension-Sharpness Witnesses -/

section Witnesses

local notation3 "E2" => EuclideanSpace ℝ (Fin 2)
local notation3 "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.** Instantiating
`all_normal_rigidity_manifold_busemannHausdorff` on `U = Set.univ` with `F x y = 2 * ‖y‖` and
`L x = 2` confirms joint satisfiability of all manifold-rigidity hypotheses and recovers both the
conformal factor `2 ^ (1 / (2 - 1)) = 2` and ambient density ratio `2 ^ (2 / (2 - 1)) = 4`. -/
theorem all_normal_rigidity_manifold_euclideanTwo_witness :
    let F : Π x : E2, TangentSpace I2 x → ℝ := fun _ y ↦ 2 * ‖y‖
    (∀ x ∈ (Set.univ : Set E2), ∀ y : TangentSpace I2 x,
      F x y = (2 : ℝ) ^ ((1 : ℝ) / ((Module.finrank ℝ E2 : ℝ) - 1)) * ‖y‖) ∧
    (∀ x ∈ (Set.univ : Set E2), FinslerGeometry.fiberBusemannHausdorffRatio (F x) =
      (2 : ℝ) ^ ((Module.finrank ℝ E2 : ℝ) / ((Module.finrank ℝ E2 : ℝ) - 1))) := by
  intro F
  have hn : 2 ≤ Module.finrank ℝ E2 := by rw [finrank_euclideanSpace_fin]
  have hF : ∀ x ∈ (Set.univ : Set E2), FinslerGeometry.IsFiberMinkowskiNorm (F x) := fun _ _ ↦
    FinslerGeometry.isFiberMinkowskiNorm_norm.const_mul two_pos
  have hvol : ∀ x ∈ (Set.univ : Set E2), ∀ νBar : TangentSpace I2 x →L[ℝ] ℝ, ‖νBar‖ = 1 →
      FinslerGeometry.fiberBusemannHausdorffRatio (F x) *
        FinslerGeometry.fiberDualNorm (F x) νBar = 2 := by
    intro x _ νBar hν
    let _ : FiniteDimensional ℝ (TangentSpace I2 x) :=
      VectorBundle.finiteDimensional ℝ E2 (TangentSpace I2) x
    rw [FinslerGeometry.isFiberMinkowskiNorm_norm.fiberBusemannHausdorffRatio_const_mul two_pos,
      FinslerGeometry.fiberBusemannHausdorffRatio_norm, TauCeti.finrank_tangentSpace,
      finrank_euclideanSpace_fin,
      FinslerGeometry.isFiberMinkowskiNorm_norm.fiberDualNorm_const_mul two_pos,
      FinslerGeometry.fiberDualNorm_norm, hν]
    norm_num
  have hres := all_normal_rigidity_manifold_busemannHausdorff (I := I2) hn isOpen_univ hF
    (L := fun _ ↦ (2 : ℝ)) (fun _ _ ↦ two_pos) hvol
  exact ⟨hres.1, hres.2.1⟩

end Witnesses

end ManifoldCalculus

/-- **Sharpness of `2 ≤ Module.finrank ℝ V` in `fiber_all_normal_rigidity`.** On
`EuclideanSpace ℝ (Fin 1)` (`finrank = 1`), the scaled norm `F(y) = 2 * ‖y‖` is a fiber Minkowski
norm satisfying `fiberBusemannHausdorffRatio F * fiberDualNorm F νBar = 1` (and likewise for
Holmes--Thompson) on every unit covector `‖νBar‖ = 1`, yet `F(e₀) = 2 ≠ 1 = ‖e₀‖`. -/
theorem fiber_all_normal_rigidity_dim_one_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 2 * ‖y‖
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 ∧ IsFiberMinkowskiNorm F ∧
      (∀ νBar : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, ‖νBar‖ = 1 →
        fiberBusemannHausdorffRatio F * fiberDualNorm F νBar = 1 ∧
          fiberHolmesThompsonRatio F * fiberDualNorm F νBar = 1) ∧
      F (EuclideanSpace.single 0 1) ≠ ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ := by
  intro F
  refine ⟨finrank_euclideanSpace_fin, isFiberMinkowskiNorm_norm.const_mul two_pos,
    fun νBar hν ↦ ?_, ?_⟩
  · rw [isFiberMinkowskiNorm_norm.fiberBusemannHausdorffRatio_const_mul two_pos,
      fiberBusemannHausdorffRatio_norm,
      isFiberMinkowskiNorm_norm.fiberHolmesThompsonRatio_const_mul two_pos,
      fiberHolmesThompsonRatio_norm, finrank_euclideanSpace_fin,
      isFiberMinkowskiNorm_norm.fiberDualNorm_const_mul two_pos, fiberDualNorm_norm, hν]
    norm_num
  · dsimp only [F]; rw [PiLp.norm_single, norm_one]; norm_num

end FinslerGeometry
