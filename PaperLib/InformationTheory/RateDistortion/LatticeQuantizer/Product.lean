module

public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Basic
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import TauCeti.Algebra.Module.ZLattice.OrthSum

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Algebra.Module.ZLattice.Scaling

/-!
# Isometric Invariance, Row Lattices, and Optimal Orthogonal Products

Builds product-lattice and row-generator theory on
`PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Basic`, `EuclideanMinkowski`, and
`ZLattice.orthSum`:

1. Isometric (`LinearIsometryEquiv`) and orthogonal-matrix invariance of Voronoi cells, second
   moments, correlation matrices, and normalized second moments (NSMs).
2. `PaperLib.Matrix.euclideanRowLattice` for generator matrices whose rows span a lattice, with
   covolumes, matrix right-multiplication, and existence of an invertible square generator matrix.
3. Orthogonal direct sums (`ZLattice.orthSum` and coordinate-split `orthSumFin`): product Voronoi
   cells, covolumes, second moments, correlation block diagonalization, and NSM decomposition.
4. Unique optimal product scale `optimalProductScale` minimizing `G(L₁ ⊕ a • L₂)` via weighted
   AM-GM (`G(a_opt) = G₁^(n₁/n) G₂^(n₂/n)`).

## Main declarations

- `PaperLib.InformationTheory.voronoiCell_comap_linearIsometryEquiv`,
  `PaperLib.InformationTheory.voronoiSecondMoment_comap_linearIsometryEquiv`,
  `PaperLib.InformationTheory.voronoiNSM_comap_linearIsometryEquiv`,
  `PaperLib.InformationTheory.orthogonalRowEquiv`,
  `PaperLib.InformationTheory.voronoiNSM_map_toEuclideanLin_of_orthogonal`,
  `PaperLib.InformationTheory.voronoiCorrelationMatrix_map_toEuclideanLin_of_orthogonal`
- `PaperLib.Matrix.euclideanRowLattice`, `PaperLib.Matrix.covolume_euclideanRowLattice`,
  `PaperLib.Matrix.euclideanRowLattice_mul`,
  `PaperLib.ZLattice.exists_matrix_euclideanRowLattice_eq`
- `PaperLib.InformationTheory.finAddProdIso`, `PaperLib.InformationTheory.orthSumFin`,
  `PaperLib.InformationTheory.voronoiCell_orthSum`,
  `PaperLib.InformationTheory.voronoiSecondMoment_orthSum`,
  `PaperLib.InformationTheory.voronoiNSM_orthSum_smul`,
  `PaperLib.InformationTheory.voronoiNSM_orthSum`,
  `PaperLib.InformationTheory.voronoiCorrelationMatrix_orthSumFin`
- `PaperLib.InformationTheory.optimalProductScale`,
  `PaperLib.InformationTheory.optimalProductScale_eq_sqrt`,
  `PaperLib.InformationTheory.voronoiNSM_orthSum_smul_optimalProductScale`,
  `PaperLib.InformationTheory.voronoiNSM_optimalProductScale_le`,
  `PaperLib.InformationTheory.voronoiNSM_optimalProductScale_eq_iff`
-/

public section

open Filter Function MeasureTheory Module Set Submodule
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.InformationTheory

section IsometryInvariance

section LinearIsometryTransport
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma map_linearIsometryEquiv_eq_comap (f : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    L.map (f.toLinearMap.restrictScalars ℤ) = ZLattice.comap ℝ L f.symm.toLinearMap := by
  ext y
  simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, ZLattice.mem_comap]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (by simpa using hx),
    fun hy ↦ ⟨f.symm y, hy, f.apply_symm_apply y⟩⟩

/-- Pulling back a lattice along a linear isometry equivalence pulls back its Voronoi cell. -/
theorem voronoiCell_comap_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (M : Submodule ℤ F) :
    ZLattice.voronoiCell (ZLattice.comap ℝ M f.toLinearMap) = f ⁻¹' ZLattice.voronoiCell M := by
  ext x; simp only [ZLattice.mem_voronoiCell_iff, Set.mem_preimage, ZLattice.mem_comap]
  refine ⟨fun h z hz ↦ ?_, fun h y hy ↦ ?_⟩
  · calc ‖f x‖ = ‖x‖ := f.norm_map x
      _ ≤ ‖x - f.symm z‖ := h (f.symm z) (by simpa using hz)
      _ = ‖f (x - f.symm z)‖ := (f.norm_map _).symm
      _ = ‖f x - z‖ := by rw [map_sub, f.apply_symm_apply]
  · calc ‖x‖ = ‖f x‖ := (f.norm_map x).symm
      _ ≤ ‖f x - f y‖ := h (f y) hy
      _ = ‖f (x - y)‖ := by rw [← map_sub]
      _ = ‖x - y‖ := f.norm_map _

/-- Pushing forward a lattice along a linear isometry equivalence maps its Voronoi cell
bijectively. -/
theorem voronoiCell_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    ZLattice.voronoiCell (L.map (f.toLinearMap.restrictScalars ℤ)) =
      f '' ZLattice.voronoiCell L := by
  rw [map_linearIsometryEquiv_eq_comap, voronoiCell_comap_linearIsometryEquiv f.symm L]
  ext y; exact ⟨fun hy ↦ ⟨f.symm y, hy, f.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (by simpa using hx)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- Transporting a minimum-distance quantizer across a linear isometry equivalence yields a
minimum-distance quantizer for the image lattice. -/
theorem isMinDistQuantizer_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) {L : Submodule ℤ E}
    {Q : E → E} (hQ : IsMinDistQuantizer L Q) :
    IsMinDistQuantizer (L.map (f.toLinearMap.restrictScalars ℤ))
      (fun y ↦ f (Q (f.symm y))) := by
  refine (isMinDistQuantizer_iff _ _).mpr ⟨(isLatticeQuantizer_iff _ _).mpr
    ⟨f.continuous.measurable.comp (hQ.measurable.comp f.symm.continuous.measurable),
      fun y ↦ ⟨Q (f.symm y), hQ.map_mem _, rfl⟩,
      fun y z ⟨x, hxL, hzx⟩ ↦ ?_⟩, fun y z ⟨x, hxL, hzx⟩ ↦ ?_⟩
  · have hzx' : f x = z := hzx
    rw [← hzx', map_add, f.symm_apply_apply, hQ.map_add_mem (f.symm y) hxL, map_add]
  · have hzx' : f x = z := hzx
    rw [← hzx']
    calc ‖y - f (Q (f.symm y))‖
        = ‖f (f.symm y) - f (Q (f.symm y))‖ := by rw [f.apply_symm_apply]
      _ = ‖f (f.symm y - Q (f.symm y))‖ := by rw [← map_sub]
      _ = ‖f.symm y - Q (f.symm y)‖ := f.norm_map _
      _ ≤ ‖f.symm y - x‖ := hQ.norm_sub_le (f.symm y) hxL
      _ = ‖f (f.symm y - x)‖ := (f.norm_map _).symm
      _ = ‖f (f.symm y) - f x‖ := by rw [map_sub]
      _ = ‖y - f x‖ := by rw [f.apply_symm_apply]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Linear isometry equivalence pullback preserves covolumes of full discrete lattices. -/
theorem covolume_comap_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (M : Submodule ℤ F)
    [DiscreteTopology M] [IsZLattice ℝ M] :
    ZLattice.covolume (ZLattice.comap ℝ M f.toLinearMap) volume = ZLattice.covolume M volume := by
  have hdisc : DiscreteTopology (ZLattice.comap ℝ M f.toLinearMap) :=
    ZLattice.comap_discreteTopology ℝ M f.continuous f.injective
  have hlat : IsZLattice ℝ (ZLattice.comap ℝ M f.toLinearMap) :=
    ZLattice.instIsZLatticeComapLinearIsometryEquiv M f
  rw [← ZLattice.volume_voronoiCell_eq_covolume, ← ZLattice.volume_voronoiCell_eq_covolume,
    voronoiCell_comap_linearIsometryEquiv, measureReal_def, measureReal_def,
    f.measurePreserving.measure_preimage
      (ZLattice.isClosed_voronoiCell M).measurableSet.nullMeasurableSet]

/-- Linear isometry equivalence pullback preserves the Voronoi second moment. -/
theorem voronoiSecondMoment_comap_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (M : Submodule ℤ F) :
    voronoiSecondMoment (ZLattice.comap ℝ M f.toLinearMap) = voronoiSecondMoment M := by
  rw [voronoiSecondMoment_def, voronoiSecondMoment_def, voronoiCell_comap_linearIsometryEquiv]
  have hint : ∫ x in f ⁻¹' ZLattice.voronoiCell M, ‖x‖ ^ 2 =
      ∫ y in ZLattice.voronoiCell M, ‖y‖ ^ 2 := by
    simpa only [f.norm_map] using f.measurePreserving.setIntegral_preimage_emb
      f.toMeasurableEquiv.measurableEmbedding (fun y : F ↦ ‖y‖ ^ 2) (ZLattice.voronoiCell M)
  have hvol : volume.real (f ⁻¹' ZLattice.voronoiCell M) =
      volume.real (ZLattice.voronoiCell M) := by
    rw [measureReal_def, measureReal_def, f.measurePreserving.measure_preimage
      (ZLattice.isClosed_voronoiCell M).measurableSet.nullMeasurableSet]
  rw [hint, hvol]

/-- Linear isometry equivalence pullback preserves the Voronoi normalized second moment. -/
theorem voronoiNSM_comap_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (M : Submodule ℤ F) :
    voronoiNSM (ZLattice.comap ℝ M f.toLinearMap) = voronoiNSM M := by
  rw [voronoiNSM_def, voronoiNSM_def, voronoiSecondMoment_comap_linearIsometryEquiv,
    voronoiCell_comap_linearIsometryEquiv, f.toLinearEquiv.finrank_eq, measureReal_def,
    measureReal_def, f.measurePreserving.measure_preimage
      (ZLattice.isClosed_voronoiCell M).measurableSet.nullMeasurableSet]

/-- Linear isometry equivalence pushforward preserves the Voronoi second moment. -/
theorem voronoiSecondMoment_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    voronoiSecondMoment (L.map (f.toLinearMap.restrictScalars ℤ)) = voronoiSecondMoment L := by
  rw [map_linearIsometryEquiv_eq_comap, voronoiSecondMoment_comap_linearIsometryEquiv]

/-- Linear isometry equivalence pushforward preserves the Voronoi normalized second moment. -/
theorem voronoiNSM_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    voronoiNSM (L.map (f.toLinearMap.restrictScalars ℤ)) = voronoiNSM L := by
  rw [map_linearIsometryEquiv_eq_comap, voronoiNSM_comap_linearIsometryEquiv]

end LinearIsometryTransport

section OrthogonalMatrixInvariance
variable {n : ℕ}

private lemma det_ne_zero_of_mul_transpose_eq_one {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) : U.det ≠ 0 := by
  intro h0
  have hdet := congrArg Matrix.det hU
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- Orthogonal right-multiplication `x ↦ x U` as a linear isometry equivalence of
`EuclideanSpace ℝ (Fin n)` when `U * Uᵀ = 1`. -/
def orthogonalRowEquiv {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv :=
    { toLinearMap := Matrix.toEuclideanLin Uᵀ
      invFun := Matrix.toEuclideanLin U
      left_inv := fun x ↦ by
        change (Matrix.toEuclideanLin U ∘ₗ Matrix.toEuclideanLin Uᵀ) x = x
        rw [← Matrix.toLpLin_mul_same, hU, Matrix.toLpLin_one, LinearMap.id_apply]
      right_inv := fun x ↦ by
        change (Matrix.toEuclideanLin Uᵀ ∘ₗ Matrix.toEuclideanLin U) x = x
        rw [← Matrix.toLpLin_mul_same, mul_eq_one_comm.mp hU, Matrix.toLpLin_one,
          LinearMap.id_apply] }
  norm_map' x := by
    change ‖Matrix.toEuclideanLin Uᵀ x‖ = ‖x‖
    have hadj : Matrix.toEuclideanLin Uᵀ = LinearMap.adjoint (Matrix.toEuclideanLin U) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hsq : ‖Matrix.toEuclideanLin Uᵀ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hadj,
        LinearMap.adjoint_inner_left, ← hadj, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hU, Matrix.toLpLin_one, LinearMap.id_apply]
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Uᵀ x), norm_nonneg x]

@[simp, grind =] theorem orthogonalRowEquiv_apply {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1)
    (x : EuclideanSpace ℝ (Fin n)) : orthogonalRowEquiv hU x = Matrix.toEuclideanLin Uᵀ x := by rfl

@[simp, grind =] theorem orthogonalRowEquiv_symm_apply {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    (orthogonalRowEquiv hU).symm x = Matrix.toEuclideanLin U x := by rfl

private lemma orthogonalRowEquiv_toLinearMap {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1) :
    (orthogonalRowEquiv hU).toLinearMap = Matrix.toEuclideanLin Uᵀ := by
  ext x; rfl

/-- Right-multiplication by an orthogonal matrix (`U * Uᵀ = 1`) preserves `voronoiNSM`. -/
theorem voronoiNSM_map_toEuclideanLin_of_orthogonal
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U * Uᵀ = 1) :
    voronoiNSM (L.map ((Matrix.toEuclideanLin Uᵀ).restrictScalars ℤ)) = voronoiNSM L := by
  rw [← orthogonalRowEquiv_toLinearMap hU]
  exact voronoiNSM_map_linearIsometryEquiv (orthogonalRowEquiv hU) L

/-- Right-multiplication by an orthogonal matrix (`U * Uᵀ = 1`) conjugates the Voronoi correlation
matrix: `R(L U) = Uᵀ * R(L) * U`. -/
theorem voronoiCorrelationMatrix_map_toEuclideanLin_of_orthogonal
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1) :
    voronoiCorrelationMatrix (L.map ((Matrix.toEuclideanLin Uᵀ).restrictScalars ℤ)) =
      Uᵀ * voronoiCorrelationMatrix L * U := by
  let e := orthogonalRowEquiv hU
  let L' : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
    L.map ((e.toContinuousLinearEquiv : _ →ₗ[ℝ] _).restrictScalars ℤ)
  have hL'_eq : L.map ((Matrix.toEuclideanLin Uᵀ).restrictScalars ℤ) = L' :=
    congrArg (fun g : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦
      L.map (g.restrictScalars ℤ)) (orthogonalRowEquiv_toLinearMap hU).symm
  have hdisc' : DiscreteTopology L' :=
    discreteTopology_map_continuousLinearEquiv L e.toContinuousLinearEquiv
  have hlat' : IsZLattice ℝ L' := isZLattice_map_continuousLinearEquiv L e.toContinuousLinearEquiv
  have hUdet : U.det ≠ 0 := det_ne_zero_of_mul_transpose_eq_one hU
  have hUinv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hU
  have hQ₀ : IsMinDistQuantizer L (lexVoronoiQuantizer L) :=
    isMinDistQuantizer_lexVoronoiQuantizer L
  have hQ' : IsMinDistQuantizer L'
      (fun y ↦ Matrix.toEuclideanLin Uᵀ
        (lexVoronoiQuantizer L (Matrix.toEuclideanLin (U⁻¹)ᵀ y))) := by
    have hq_fn : (fun y ↦ Matrix.toEuclideanLin Uᵀ
        (lexVoronoiQuantizer L (Matrix.toEuclideanLin (U⁻¹)ᵀ y))) =
        fun y ↦ e (lexVoronoiQuantizer L (e.symm y)) := by
      funext y; simp [e, hUinv]
    rw [hq_fn, hL'_eq.symm, ← orthogonalRowEquiv_toLinearMap hU]
    exact isMinDistQuantizer_map_linearIsometryEquiv e hQ₀
  rw [hL'_eq, ← hQ'.quantizerCorrelationMatrix_eq_voronoiCorrelationMatrix,
    ← hQ₀.quantizerCorrelationMatrix_eq_voronoiCorrelationMatrix]
  exact quantizerCorrelationMatrix_map_toEuclideanLin hQ₀.toIsLatticeQuantizer
    ((integrableOn_norm_sq_voronoiCell L).congr_set_ae hQ₀.quantizerRegion_ae_eq_voronoiCell)
    hUdet

end OrthogonalMatrixInvariance
end IsometryInvariance

end PaperLib.InformationTheory

section RowLattice
namespace PaperLib.Matrix

/-- The Euclidean row lattice `Λ(B) ⊆ ℝⁿ` spanned over `ℤ` by the rows of
`B : Matrix (Fin m) (Fin n) ℝ`, defined as `(Bᵀ).euclideanColLattice`. -/
def euclideanRowLattice {m n : ℕ} (B : _root_.Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Bᵀ.euclideanColLattice

/-- Definitional unfolding of `PaperLib.Matrix.euclideanRowLattice`. -/
theorem euclideanRowLattice_def {m n : ℕ} (B : _root_.Matrix (Fin m) (Fin n) ℝ) :
    euclideanRowLattice B = Bᵀ.euclideanColLattice := by rfl

/-- Membership in `euclideanRowLattice B` expressed via `Bᵀ *ᵥ z`. -/
@[grind =] theorem mem_euclideanRowLattice_iff {m n : ℕ}
    (B : _root_.Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ euclideanRowLattice B ↔
      ∃ z : Fin m → ℤ, WithLp.toLp 2 (Bᵀ *ᵥ fun i ↦ (z i : ℝ)) = x :=
  _root_.Matrix.mem_euclideanColLattice_iff Bᵀ x

/-- Membership in `euclideanRowLattice B` expressed via row multiplication `z ᵥ* B`. -/
theorem mem_euclideanRowLattice_iff_vecMul {m n : ℕ} (B : _root_.Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ euclideanRowLattice B ↔
      ∃ z : Fin m → ℤ, WithLp.toLp 2 ((fun i ↦ (z i : ℝ)) ᵥ* B) = x := by
  simp_rw [mem_euclideanRowLattice_iff, _root_.Matrix.mulVec_transpose]

/-- The Euclidean row lattice of an invertible square matrix is discrete. -/
theorem discreteTopology_euclideanRowLattice {n : ℕ} {B : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) : DiscreteTopology (euclideanRowLattice B) :=
  _root_.Matrix.discreteTopology_euclideanColLattice (by rwa [_root_.Matrix.det_transpose])

/-- The Euclidean row lattice of an invertible square matrix is a full `ℤ`-lattice. -/
theorem isZLattice_euclideanRowLattice {n : ℕ} {B : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) [DiscreteTopology (euclideanRowLattice B)] :
    IsZLattice ℝ (euclideanRowLattice B) := by
  have _ : DiscreteTopology Bᵀ.euclideanColLattice := ‹DiscreteTopology (euclideanRowLattice B)›
  exact _root_.Matrix.isZLattice_euclideanColLattice (by rwa [_root_.Matrix.det_transpose])

/-- The covolume of `euclideanRowLattice B` equals `|B.det|`. -/
theorem covolume_euclideanRowLattice {n : ℕ} {B : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) :
    ZLattice.covolume (euclideanRowLattice B) volume = |B.det| := by
  rw [euclideanRowLattice_def,
    _root_.Matrix.covolume_euclideanColLattice (by rwa [_root_.Matrix.det_transpose]),
    _root_.Matrix.det_transpose]

/-- Right-multiplication of generator matrices pushes forward row lattices:
`euclideanRowLattice (B * A) = (euclideanRowLattice B) A`. -/
theorem euclideanRowLattice_mul {m k n : ℕ} (B : _root_.Matrix (Fin m) (Fin k) ℝ)
    (A : _root_.Matrix (Fin k) (Fin n) ℝ) :
    euclideanRowLattice (B * A) =
      (euclideanRowLattice B).map ((_root_.Matrix.toEuclideanLin Aᵀ).restrictScalars ℤ) := by
  ext y
  simp only [mem_euclideanRowLattice_iff, Submodule.mem_map, LinearMap.restrictScalars_apply,
    _root_.Matrix.transpose_mul, ← _root_.Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨WithLp.toLp 2 (Bᵀ *ᵥ fun i ↦ (z i : ℝ)), ⟨z, rfl⟩, ?_⟩
    rw [_root_.Matrix.toLpLin_apply]
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    refine ⟨z, ?_⟩
    rw [_root_.Matrix.toLpLin_apply]

/-- The standard cubic lattice `ℤⁿ` equals the row lattice of the identity matrix. -/
theorem stdEuclideanLattice_eq_euclideanRowLattice_one (n : ℕ) :
    ZLattice.stdEuclideanLattice n =
      euclideanRowLattice (1 : _root_.Matrix (Fin n) (Fin n) ℝ) := by
  ext x; rw [ZLattice.mem_stdEuclideanLattice_iff, mem_euclideanRowLattice_iff]
  simp only [_root_.Matrix.transpose_one, _root_.Matrix.one_mulVec]
  constructor
  · intro hx; choose z hz using hx; exact ⟨z, by ext i; exact (hz i).symm⟩
  · rintro ⟨z, rfl⟩ i; exact ⟨z i, rfl⟩

/-- Scalar multiplication on a generator matrix scales the row lattice identically. -/
theorem euclideanRowLattice_smul {m n : ℕ} (a : ℝ) (B : _root_.Matrix (Fin m) (Fin n) ℝ) :
    euclideanRowLattice (a • B) = a • euclideanRowLattice B := by
  ext x; rw [mem_euclideanRowLattice_iff, Submodule.mem_smul_pointwise_iff_exists]
  simp only [_root_.Matrix.transpose_smul, _root_.Matrix.smul_mulVec]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨WithLp.toLp 2 (Bᵀ *ᵥ fun i ↦ (z i : ℝ)),
      (mem_euclideanRowLattice_iff B _).mpr ⟨z, rfl⟩, by ext i; simp⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_euclideanRowLattice_iff B _).mp hy
    exact ⟨z, by ext i; simp⟩

end PaperLib.Matrix

/-- Every full discrete lattice in `EuclideanSpace ℝ (Fin n)` is generated by an invertible square
matrix `B`. -/
theorem PaperLib.ZLattice.exists_matrix_euclideanRowLattice_eq {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 ∧ PaperLib.Matrix.euclideanRowLattice B = L := by
  obtain ⟨ι, hfin, _, b, rfl⟩ := ZLattice.exists_basis_span_eq ℝ L
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, finrank_euclideanSpace_fin])
  let b' : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b.reindex e
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ b' i j
  let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv b' (Equiv.refl _)
  have hT : (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanLin Bᵀ := by
    refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i ↦ ?_
    apply WithLp.ofLp_injective 2
    ext j
    have hTi : T ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i) = b' i :=
      Basis.equiv_apply _ _ _ _
    change (T ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)).ofLp j =
      ((Matrix.toEuclideanLin Bᵀ) ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)).ofLp j
    rw [hTi, Matrix.toLpLin_apply, WithLp.ofLp_toLp, EuclideanSpace.basisFun_toBasis,
      PiLp.basisFun_apply]
    simp [B, Matrix.mulVec, dotProduct]
  have hBdet : B.det ≠ 0 := by
    rw [← Matrix.det_transpose, ← LinearMap.det_toLpLin, ← hT]
    have hmul : (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det *
        (T.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det = 1 := by
      rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hmul
  refine ⟨B, hBdet, ?_⟩
  ext x
  have hspan_eq : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range b') := by
    congr 1
    rw [Basis.coe_reindex, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  rw [PaperLib.Matrix.mem_euclideanRowLattice_iff, hspan_eq,
    Submodule.mem_span_range_iff_exists_fun ℤ]
  refine exists_congr fun z ↦ ?_
  have hsum : ∑ i : Fin n, z i • b' i = WithLp.toLp 2 (Bᵀ *ᵥ fun i ↦ (z i : ℝ)) := by
    ext j; simp [B, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hsum]

end RowLattice

namespace PaperLib.InformationTheory

section OrthSumQuantization

section AbstractOrthSum
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

/-- The Voronoi cell of an orthogonal direct sum `L₁ ⊕ L₂` is the Cartesian product of the
component Voronoi cells. -/
theorem voronoiCell_orthSum (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    ZLattice.voronoiCell (ZLattice.orthSum L₁ L₂) =
      WithLp.ofLp ⁻¹' (ZLattice.voronoiCell L₁ ×ˢ ZLattice.voronoiCell L₂) := by
  ext x
  simp only [ZLattice.mem_voronoiCell_iff, Set.mem_preimage, Set.mem_prod, ZLattice.mem_orthSum,
    WithLp.ofLp_fst, WithLp.ofLp_snd]
  constructor
  · intro h
    refine ⟨fun y₁ hy₁ ↦ ?_, fun y₂ hy₂ ↦ ?_⟩
    · have h1 := h (WithLp.toLp 2 (y₁, 0)) ⟨hy₁, L₂.zero_mem⟩
      have hsq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 ≤ ‖x.fst - y₁‖ ^ 2 + ‖x.snd‖ ^ 2 := by
        simpa [WithLp.prod_norm_sq_eq_of_L2] using sq_le_sq' (by linarith [norm_nonneg x]) h1
      nlinarith [norm_nonneg x.fst, norm_nonneg (x.fst - y₁)]
    · have h2 := h (WithLp.toLp 2 (0, y₂)) ⟨L₁.zero_mem, hy₂⟩
      have hsq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 ≤ ‖x.fst‖ ^ 2 + ‖x.snd - y₂‖ ^ 2 := by
        simpa [WithLp.prod_norm_sq_eq_of_L2] using sq_le_sq' (by linarith [norm_nonneg x]) h2
      nlinarith [norm_nonneg x.snd, norm_nonneg (x.snd - y₂)]
  · rintro ⟨h₁, h₂⟩ y ⟨hy₁, hy₂⟩
    have hsq1 : ‖x.fst‖ ^ 2 ≤ ‖x.fst - y.fst‖ ^ 2 := by
      have := h₁ y.fst hy₁; nlinarith [norm_nonneg x.fst, norm_nonneg (x.fst - y.fst)]
    have hsq2 : ‖x.snd‖ ^ 2 ≤ ‖x.snd - y.snd‖ ^ 2 := by
      have := h₂ y.snd hy₂; nlinarith [norm_nonneg x.snd, norm_nonneg (x.snd - y.snd)]
    have hsq : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      exact add_le_add hsq1 hsq2
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]

variable [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace E₂] [BorelSpace E₂]

/-- Additivity of the Voronoi second moment under orthogonal direct sums:
`E(L₁ ⊕ L₂) = E(L₁) + E(L₂)`. -/
theorem voronoiSecondMoment_orthSum (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    voronoiSecondMoment (ZLattice.orthSum L₁ L₂) =
      voronoiSecondMoment L₁ + voronoiSecondMoment L₂ := by
  let V₁ := ZLattice.voronoiCell L₁
  let V₂ := ZLattice.voronoiCell L₂
  have hV₁ : MeasurableSet V₁ := (ZLattice.isClosed_voronoiCell L₁).measurableSet
  have hV₂ : MeasurableSet V₂ := (ZLattice.isClosed_voronoiCell L₂).measurableSet
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (E₁ × E₂)) := WithLp.volume_preserving_ofLp E₁ E₂
  have himg : ∫ z in ZLattice.voronoiCell (ZLattice.orthSum L₁ L₂), ‖z‖ ^ 2 =
      ∫ p in V₁ ×ˢ V₂, (‖p.1‖ ^ 2 * (1 : ℝ) + (1 : ℝ) * ‖p.2‖ ^ 2) := by
    rw [voronoiCell_orthSum]
    have hcongr : ∫ z in WithLp.ofLp ⁻¹' (V₁ ×ˢ V₂), ‖z‖ ^ 2 =
        ∫ z in WithLp.ofLp ⁻¹' (V₁ ×ˢ V₂),
          (‖z.ofLp.1‖ ^ 2 * (1 : ℝ) + (1 : ℝ) * ‖z.ofLp.2‖ ^ 2) :=
      setIntegral_congr_fun (hmp.measurable (hV₁.prod hV₂)) fun z _ ↦ by
        rw [WithLp.prod_norm_sq_eq_of_L2 z, mul_one, one_mul]; rfl
    rw [hcongr]
    exact hmp.setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (E₁ × E₂)).symm.measurableEmbedding
      (fun p : E₁ × E₂ ↦ ‖p.1‖ ^ 2 * (1 : ℝ) + (1 : ℝ) * ‖p.2‖ ^ 2) (V₁ ×ˢ V₂)
  have h1V₁ : IntegrableOn (fun _ : E₁ ↦ (1 : ℝ)) V₁ volume :=
    integrableOn_const (hs := (ZLattice.isCompact_voronoiCell L₁).measure_lt_top.ne)
  have h1V₂ : IntegrableOn (fun _ : E₂ ↦ (1 : ℝ)) V₂ volume :=
    integrableOn_const (hs := (ZLattice.isCompact_voronoiCell L₂).measure_lt_top.ne)
  have hInt₁ : IntegrableOn (fun p : E₁ × E₂ ↦ ‖p.1‖ ^ 2 * (1 : ℝ)) (V₁ ×ˢ V₂) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_norm_sq_voronoiCell L₁).mul_prod h1V₂
  have hInt₂ : IntegrableOn (fun p : E₁ × E₂ ↦ (1 : ℝ) * ‖p.2‖ ^ 2) (V₁ ×ˢ V₂) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h1V₁.mul_prod (integrableOn_norm_sq_voronoiCell L₂)
  have hvol_prod : volume.real (ZLattice.voronoiCell (ZLattice.orthSum L₁ L₂)) =
      volume.real V₁ * volume.real V₂ := by
    rw [ZLattice.volume_voronoiCell_eq_covolume, ZLattice.covolume_orthSum,
      ZLattice.volume_voronoiCell_eq_covolume, ZLattice.volume_voronoiCell_eq_covolume]
  have hv₁_ne : volume.real V₁ ≠ 0 := by
    rw [ZLattice.volume_voronoiCell_eq_covolume]; exact (ZLattice.covolume_pos L₁ volume).ne'
  have hv₂_ne : volume.real V₂ ≠ 0 := by
    rw [ZLattice.volume_voronoiCell_eq_covolume]; exact (ZLattice.covolume_pos L₂ volume).ne'
  rw [voronoiSecondMoment_def, himg, integral_add hInt₁ hInt₂,
    Measure.volume_eq_prod, setIntegral_prod_mul (fun x ↦ ‖x‖ ^ 2) (fun _ ↦ (1 : ℝ)),
    setIntegral_prod_mul (fun _ ↦ (1 : ℝ)) (fun y ↦ ‖y‖ ^ 2), hvol_prod]
  simp only [setIntegral_const, smul_eq_mul, mul_one, voronoiSecondMoment_def]
  change ((∫ x in V₁, ‖x‖ ^ 2) * volume.real V₂ + volume.real V₁ * ∫ y in V₂, ‖y‖ ^ 2) /
      (volume.real V₁ * volume.real V₂) =
    (∫ x in V₁, ‖x‖ ^ 2) / volume.real V₁ + (∫ y in V₂, ‖y‖ ^ 2) / volume.real V₂
  field_simp [hv₁_ne, hv₂_ne]

/-- Normalized second moment decomposition for scaled orthogonal direct sums `L₁ ⊕ a • L₂`
(`0 < a`, positive dimensions `n₁, n₂`). -/
theorem voronoiNSM_orthSum_smul (h₁ : 0 < Module.finrank ℝ E₁) (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] {a : ℝ} (ha : 0 < a) :
    voronoiNSM (ZLattice.orthSum L₁ (a • L₂)) =
      ((Module.finrank ℝ E₁ : ℝ) / ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          a ^ (-(2 * (Module.finrank ℝ E₂ : ℝ)) /
            ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₁ volume ^
            ((2 * (Module.finrank ℝ E₂ : ℝ)) /
              (((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ) *
                (Module.finrank ℝ E₁ : ℝ))) *
          ZLattice.covolume L₂ volume ^
            (-(2 : ℝ) / ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          voronoiNSM L₁ +
        ((Module.finrank ℝ E₂ : ℝ) / ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          a ^ ((2 * (Module.finrank ℝ E₁ : ℝ)) /
            ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₁ volume ^
            (-(2 : ℝ) / ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₂ volume ^
            ((2 * (Module.finrank ℝ E₁ : ℝ)) /
              (((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ) *
                (Module.finrank ℝ E₂ : ℝ))) *
          voronoiNSM L₂ := by
  have ha_ne : NeZero a := ⟨ha.ne'⟩
  have hdisc2 : DiscreteTopology ↥(a • L₂ : Submodule ℤ E₂) := inferInstance
  have hlat2 : IsZLattice ℝ (a • L₂ : Submodule ℤ E₂) := inferInstance
  let n₁ : ℝ := (Module.finrank ℝ E₁ : ℝ)
  let n₂ : ℝ := (Module.finrank ℝ E₂ : ℝ)
  let n : ℝ := ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)
  let V₁ : ℝ := ZLattice.covolume L₁ volume
  let V₂ : ℝ := ZLattice.covolume L₂ volume
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr h₁
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr h₂
  have hn : 0 < n := by positivity
  have hn_sum : n = n₁ + n₂ := by simp only [n, n₁, n₂, Nat.cast_add]
  have hV₁ : 0 < V₁ := ZLattice.covolume_pos L₁ volume
  have hV₂ : 0 < V₂ := ZLattice.covolume_pos L₂ volume
  have hn1_ne : (Module.finrank ℝ E₁ : ℝ) ≠ 0 := hn₁.ne'
  have hn2_ne : (Module.finrank ℝ E₂ : ℝ) ≠ 0 := hn₂.ne'
  have hr1_ne : ZLattice.covolume L₁ volume ^ ((2 : ℝ) / (Module.finrank ℝ E₁ : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hV₁ _).ne'
  have hr2_ne : ZLattice.covolume L₂ volume ^ ((2 : ℝ) / (Module.finrank ℝ E₂ : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hV₂ _).ne'
  have hfin : Module.finrank ℝ (WithLp 2 (E₁ × E₂)) =
      Module.finrank ℝ E₁ + Module.finrank ℝ E₂ :=
    (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).finrank_eq.trans Module.finrank_prod
  have hE1 : voronoiSecondMoment L₁ = n₁ * V₁ ^ ((2 : ℝ) / n₁) * voronoiNSM L₁ := by
    rw [voronoiNSM_def, ZLattice.volume_voronoiCell_eq_covolume]
    dsimp only [n₁, V₁]
    field_simp [hn1_ne, hr1_ne]
  have hE2 : voronoiSecondMoment L₂ = n₂ * V₂ ^ ((2 : ℝ) / n₂) * voronoiNSM L₂ := by
    rw [voronoiNSM_def, ZLattice.volume_voronoiCell_eq_covolume]
    dsimp only [n₂, V₂]
    field_simp [hn2_ne, hr2_ne]
  have hvol_smul : ZLattice.covolume (a • L₂ : Submodule ℤ E₂) volume =
      a ^ Module.finrank ℝ E₂ * V₂ := by
    rw [ZLattice.covolume_smul L₂ volume, abs_of_pos ha]
  have hvol_tot : volume.real (ZLattice.voronoiCell (ZLattice.orthSum L₁ (a • L₂))) =
      a ^ Module.finrank ℝ E₂ * (V₁ * V₂) := by
    rw [ZLattice.volume_voronoiCell_eq_covolume, ZLattice.covolume_orthSum, hvol_smul]; ring
  have hrpow_tot : (a ^ Module.finrank ℝ E₂ * (V₁ * V₂)) ^ ((2 : ℝ) / n) =
      a ^ ((2 * n₂) / n) * V₁ ^ ((2 : ℝ) / n) * V₂ ^ ((2 : ℝ) / n) := by
    rw [Real.mul_rpow (pow_nonneg ha.le _) (mul_nonneg hV₁.le hV₂.le),
      Real.mul_rpow hV₁.le hV₂.le, ← Real.rpow_natCast a, ← Real.rpow_mul ha.le,
      show (Module.finrank ℝ E₂ : ℝ) * ((2 : ℝ) / n) = (2 * n₂) / n by ring, mul_assoc]
  rw [voronoiNSM_def, hfin, voronoiSecondMoment_orthSum L₁ (a • L₂ : Submodule ℤ E₂),
    voronoiSecondMoment_smul L₂ ha, hvol_tot, hrpow_tot, hE1, hE2, ← Real.rpow_two a]
  have hdiv1 : V₁ ^ ((2 : ℝ) / n₁) / V₁ ^ ((2 : ℝ) / n) = V₁ ^ ((2 * n₂) / (n * n₁)) := by
    rw [← Real.rpow_sub hV₁]; congr 1
    rw [div_sub_div _ _ hn₁.ne' hn.ne', hn_sum]; ring
  have hdiv2 : V₂ ^ ((2 : ℝ) / n₂) / V₂ ^ ((2 : ℝ) / n) = V₂ ^ ((2 * n₁) / (n * n₂)) := by
    rw [← Real.rpow_sub hV₂]; congr 1
    rw [div_sub_div _ _ hn₂.ne' hn.ne', hn_sum]; ring
  have ha1 : (a ^ ((2 * n₂) / n))⁻¹ = a ^ (-(2 * n₂) / n) := by
    rw [← Real.rpow_neg ha.le, neg_div]
  have ha2 : a ^ (2 : ℝ) / a ^ ((2 * n₂) / n) = a ^ ((2 * n₁) / n) := by
    rw [← Real.rpow_sub ha]; congr 1; rw [hn_sum]; field_simp [hn.ne']; ring
  have hV1_inv : (V₁ ^ ((2 : ℝ) / n))⁻¹ = V₁ ^ (-(2 : ℝ) / n) := by
    rw [← Real.rpow_neg hV₁.le, neg_div]
  have hV2_inv : (V₂ ^ ((2 : ℝ) / n))⁻¹ = V₂ ^ (-(2 : ℝ) / n) := by
    rw [← Real.rpow_neg hV₂.le, neg_div]
  calc (n₁ * V₁ ^ ((2 : ℝ) / n₁) * voronoiNSM L₁ +
          (a ^ (2 : ℝ)) * (n₂ * V₂ ^ ((2 : ℝ) / n₂) * voronoiNSM L₂)) /
        (n * (a ^ ((2 * n₂) / n) * V₁ ^ ((2 : ℝ) / n) * V₂ ^ ((2 : ℝ) / n)))
      = (n₁ / n) * (a ^ ((2 * n₂) / n))⁻¹ * (V₁ ^ ((2 : ℝ) / n₁) / V₁ ^ ((2 : ℝ) / n)) *
            (V₂ ^ ((2 : ℝ) / n))⁻¹ * voronoiNSM L₁ +
          (n₂ / n) * (a ^ (2 : ℝ) / a ^ ((2 * n₂) / n)) * (V₁ ^ ((2 : ℝ) / n))⁻¹ *
            (V₂ ^ ((2 : ℝ) / n₂) / V₂ ^ ((2 : ℝ) / n)) * voronoiNSM L₂ := by ring
    _ = _ := by rw [ha1, ha2, hdiv1, hdiv2, hV1_inv, hV2_inv]

/-- Normalized second moment decomposition for unscaled orthogonal direct sums `L₁ ⊕ L₂`. -/
theorem voronoiNSM_orthSum (h₁ : 0 < Module.finrank ℝ E₁) (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    voronoiNSM (ZLattice.orthSum L₁ L₂) =
      ((Module.finrank ℝ E₁ : ℝ) / ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₁ volume ^
            ((2 * (Module.finrank ℝ E₂ : ℝ)) /
              (((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ) *
                (Module.finrank ℝ E₁ : ℝ))) *
          ZLattice.covolume L₂ volume ^
            (-(2 : ℝ) / ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          voronoiNSM L₁ +
        ((Module.finrank ℝ E₂ : ℝ) / ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₁ volume ^
            (-(2 : ℝ) / ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₂ volume ^
            ((2 * (Module.finrank ℝ E₁ : ℝ)) /
              (((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ) *
                (Module.finrank ℝ E₂ : ℝ))) *
          voronoiNSM L₂ := by
  simpa using voronoiNSM_orthSum_smul h₁ h₂ L₁ L₂ one_pos

end AbstractOrthSum

section CoordinateOrthSum
variable {n₁ n₂ : ℕ}

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin (n₁ + n₂))` with
the `L²`-product `WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))`. -/
def finAddProdIso (n₁ n₂ : ℕ) :
    EuclideanSpace ℝ (Fin (n₁ + n₂)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 _)

@[simp] theorem finAddProdIso_apply_fst_apply (x : EuclideanSpace ℝ (Fin (n₁ + n₂)))
    (i : Fin n₁) : (finAddProdIso n₁ n₂ x).fst i = x (Fin.castAdd n₂ i) := by
  dsimp [finAddProdIso, PiLp.sumPiLpEquivProdLpPiLp]
  simp [finSumFinEquiv]

@[simp] theorem finAddProdIso_apply_snd_apply (x : EuclideanSpace ℝ (Fin (n₁ + n₂)))
    (j : Fin n₂) : (finAddProdIso n₁ n₂ x).snd j = x (Fin.natAdd n₁ j) := by
  dsimp [finAddProdIso, PiLp.sumPiLpEquivProdLpPiLp]
  simp [finSumFinEquiv]

@[simp] theorem finAddProdIso_symm_apply_castAdd (x₁ : EuclideanSpace ℝ (Fin n₁))
    (x₂ : EuclideanSpace ℝ (Fin n₂)) (i : Fin n₁) :
    (finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (x₁, x₂)) (Fin.castAdd n₂ i) = x₁ i := by
  rw [← finAddProdIso_apply_fst_apply ((finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (x₁, x₂))) i,
    (finAddProdIso n₁ n₂).apply_symm_apply]
  rfl

@[simp] theorem finAddProdIso_symm_apply_natAdd (x₁ : EuclideanSpace ℝ (Fin n₁))
    (x₂ : EuclideanSpace ℝ (Fin n₂)) (j : Fin n₂) :
    (finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (x₁, x₂)) (Fin.natAdd n₁ j) = x₂ j := by
  rw [← finAddProdIso_apply_snd_apply ((finAddProdIso n₁ n₂).symm (WithLp.toLp 2 (x₁, x₂))) j,
    (finAddProdIso n₁ n₂).apply_symm_apply]
  rfl

/-- Coordinate product lattice `L₁ × L₂` inside `EuclideanSpace ℝ (Fin (n₁ + n₂))`, obtained by
pulling back `ZLattice.orthSum L₁ L₂` along `finAddProdIso n₁ n₂`. -/
def orthSumFin (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (n₁ + n₂))) :=
  ZLattice.comap ℝ (ZLattice.orthSum L₁ L₂) (finAddProdIso n₁ n₂).toLinearMap

/-- Definitional unfolding of `PaperLib.InformationTheory.orthSumFin`. -/
theorem orthSumFin_def (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) :
    orthSumFin L₁ L₂ = ZLattice.comap ℝ (ZLattice.orthSum L₁ L₂)
      (finAddProdIso n₁ n₂).toLinearMap := by rfl

@[simp, grind =] theorem mem_orthSumFin_iff (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) (x : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    x ∈ orthSumFin L₁ L₂ ↔
      (finAddProdIso n₁ n₂ x).fst ∈ L₁ ∧ (finAddProdIso n₁ n₂ x).snd ∈ L₂ := by
  simp [orthSumFin_def]

/-- The coordinate product lattice `orthSumFin L₁ L₂` of discrete lattices is discrete. -/
instance instDiscreteTopologyOrthSumFin (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    [DiscreteTopology L₁] (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] :
    DiscreteTopology (orthSumFin L₁ L₂) :=
  ZLattice.comap_discreteTopology ℝ (ZLattice.orthSum L₁ L₂)
    (finAddProdIso n₁ n₂).continuous (finAddProdIso n₁ n₂).injective

/-- The coordinate product lattice `orthSumFin L₁ L₂` of full discrete lattices is a full
`ℤ`-lattice. -/
instance instIsZLatticeOrthSumFin (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    IsZLattice ℝ (orthSumFin L₁ L₂) :=
  ZLattice.instIsZLatticeComapLinearIsometryEquiv (ZLattice.orthSum L₁ L₂) (finAddProdIso n₁ n₂)

/-- Voronoi cell of the coordinate product lattice `orthSumFin L₁ L₂`. -/
theorem voronoiCell_orthSumFin (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) :
    ZLattice.voronoiCell (orthSumFin L₁ L₂) =
      finAddProdIso n₁ n₂ ⁻¹' (WithLp.ofLp ⁻¹'
        (ZLattice.voronoiCell L₁ ×ˢ ZLattice.voronoiCell L₂)) := by
  rw [orthSumFin_def, voronoiCell_comap_linearIsometryEquiv, voronoiCell_orthSum]

/-- Multiplicativity of covolume for coordinate product lattices. -/
theorem covolume_orthSumFin (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁))) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂]
    [IsZLattice ℝ L₂] :
    ZLattice.covolume (orthSumFin L₁ L₂) volume =
      ZLattice.covolume L₁ volume * ZLattice.covolume L₂ volume := by
  rw [orthSumFin_def, covolume_comap_linearIsometryEquiv, ZLattice.covolume_orthSum]

/-- Additivity of the Voronoi second moment for coordinate product lattices. -/
theorem voronoiSecondMoment_orthSumFin (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    voronoiSecondMoment (orthSumFin L₁ L₂) = voronoiSecondMoment L₁ + voronoiSecondMoment L₂ := by
  rw [orthSumFin_def, voronoiSecondMoment_comap_linearIsometryEquiv, voronoiSecondMoment_orthSum]

/-- NSM decomposition for scaled coordinate product lattices `orthSumFin L₁ (a • L₂)`. -/
theorem voronoiNSM_orthSumFin_smul (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁))) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    {a : ℝ} (ha : 0 < a) :
    voronoiNSM (orthSumFin L₁ (a • L₂)) =
      ((n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) * a ^ (-(2 * (n₂ : ℝ)) / ((n₁ + n₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₁ volume ^ ((2 * (n₂ : ℝ)) / (((n₁ + n₂ : ℕ) : ℝ) * (n₁ : ℝ))) *
          ZLattice.covolume L₂ volume ^ (-(2 : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) * voronoiNSM L₁ +
        ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) * a ^ ((2 * (n₁ : ℝ)) / ((n₁ + n₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₁ volume ^ (-(2 : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₂ volume ^ ((2 * (n₁ : ℝ)) / (((n₁ + n₂ : ℕ) : ℝ) * (n₂ : ℝ))) *
          voronoiNSM L₂ := by
  rw [orthSumFin_def, voronoiNSM_comap_linearIsometryEquiv]
  simpa only [finrank_euclideanSpace_fin] using voronoiNSM_orthSum_smul
    (by simpa [finrank_euclideanSpace_fin] using hn₁)
    (by simpa [finrank_euclideanSpace_fin] using hn₂) L₁ L₂ ha

/-- NSM decomposition for unscaled coordinate product lattices `orthSumFin L₁ L₂`. -/
theorem voronoiNSM_orthSumFin (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁))) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    voronoiNSM (orthSumFin L₁ L₂) =
      ((n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₁ volume ^ ((2 * (n₂ : ℝ)) / (((n₁ + n₂ : ℕ) : ℝ) * (n₁ : ℝ))) *
          ZLattice.covolume L₂ volume ^ (-(2 : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) * voronoiNSM L₁ +
        ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₁ volume ^ (-(2 : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) *
          ZLattice.covolume L₂ volume ^ ((2 * (n₁ : ℝ)) / (((n₁ + n₂ : ℕ) : ℝ) * (n₂ : ℝ))) *
          voronoiNSM L₂ := by
  simpa using voronoiNSM_orthSumFin_smul hn₁ hn₂ L₁ L₂ one_pos

private lemma integral_voronoiCell_coord_eq_zero {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin d) : ∫ x in ZLattice.voronoiCell L, x i = 0 := by
  have hint := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i)
    (integrableOn_id_voronoiCell L).integrable
  simpa [EuclideanSpace.proj, integral_voronoiCell_eq_zero L] using hint

private lemma setIntegral_finAddProdIso_mul {n₁ n₂ : ℕ}
    (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂)))
    (f : EuclideanSpace ℝ (Fin n₁) → ℝ) (g : EuclideanSpace ℝ (Fin n₂) → ℝ) :
    (∫ x in ZLattice.voronoiCell (orthSumFin L₁ L₂),
        f (finAddProdIso n₁ n₂ x).fst * g (finAddProdIso n₁ n₂ x).snd) =
      (∫ x₁ in ZLattice.voronoiCell L₁, f x₁) *
        (∫ x₂ in ZLattice.voronoiCell L₂, g x₂) := by
  let φ : EuclideanSpace ℝ (Fin (n₁ + n₂)) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) :=
    WithLp.ofLp ∘ finAddProdIso n₁ n₂
  have hmp : MeasurePreserving φ volume volume :=
    (WithLp.volume_preserving_ofLp _ _).comp (finAddProdIso n₁ n₂).measurePreserving
  have hemb : MeasurableEmbedding φ :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))).symm
      |>.measurableEmbedding.comp (finAddProdIso n₁ n₂).toMeasurableEquiv.measurableEmbedding
  rw [voronoiCell_orthSumFin, ← Set.preimage_comp,
    show (fun x ↦ f (finAddProdIso n₁ n₂ x).fst * g (finAddProdIso n₁ n₂ x).snd) =
      fun x ↦ f (φ x).1 * g (φ x).2 from rfl,
    hmp.setIntegral_preimage_emb hemb (fun p ↦ f p.1 * g p.2), Measure.volume_eq_prod,
    setIntegral_prod_mul f g]

/-- Block diagonalization of the Voronoi correlation matrix for `orthSumFin L₁ L₂`:
`R(L₁ ⊕ L₂) = diag(R(L₁), R(L₂))`. -/
theorem voronoiCorrelationMatrix_orthSumFin (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    voronoiCorrelationMatrix (orthSumFin L₁ L₂) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (voronoiCorrelationMatrix L₁) 0 0 (voronoiCorrelationMatrix L₂)) := by
  have hvol : volume.real (ZLattice.voronoiCell (orthSumFin L₁ L₂)) =
      volume.real (ZLattice.voronoiCell L₁) * volume.real (ZLattice.voronoiCell L₂) := by
    rw [ZLattice.volume_voronoiCell_eq_covolume, covolume_orthSumFin,
      ZLattice.volume_voronoiCell_eq_covolume, ZLattice.volume_voronoiCell_eq_covolume]
  have hv₁_ne : volume.real (ZLattice.voronoiCell L₁) ≠ 0 := by
    rw [ZLattice.volume_voronoiCell_eq_covolume]; exact (ZLattice.covolume_pos L₁ volume).ne'
  have hv₂_ne : volume.real (ZLattice.voronoiCell L₂) ≠ 0 := by
    rw [ZLattice.volume_voronoiCell_eq_covolume]; exact (ZLattice.covolume_pos L₂ volume).ne'
  have hc₁ : ∫ _x₁ in ZLattice.voronoiCell L₁, (1 : ℝ) =
      volume.real (ZLattice.voronoiCell L₁) := by simp
  have hc₂ : ∫ _x₂ in ZLattice.voronoiCell L₂, (1 : ℝ) =
      volume.real (ZLattice.voronoiCell L₂) := by simp
  ext r s
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨l, rfl⟩ := finSumFinEquiv.surjective s
  rw [voronoiCorrelationMatrix_apply, hvol, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
  rcases k with i₁ | j₁ <;> rcases l with i₂ | j₂
  · simp only [finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
      voronoiCorrelationMatrix_apply]
    have hfun : (fun x : EuclideanSpace ℝ (Fin (n₁ + n₂)) ↦
        x (Fin.castAdd n₂ i₁) * x (Fin.castAdd n₂ i₂)) =
        fun x ↦ (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦ x₁ i₁ * x₁ i₂)
          (finAddProdIso n₁ n₂ x).fst *
          (fun _ : EuclideanSpace ℝ (Fin n₂) ↦ (1 : ℝ)) (finAddProdIso n₁ n₂ x).snd := by
      ext x; simp
    rw [hfun, setIntegral_finAddProdIso_mul L₁ L₂ (fun x₁ ↦ x₁ i₁ * x₁ i₂) (fun _ ↦ (1 : ℝ)),
      hc₂]; field_simp [hv₂_ne]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
    have hfun : (fun x : EuclideanSpace ℝ (Fin (n₁ + n₂)) ↦
        x (Fin.castAdd n₂ i₁) * x (Fin.natAdd n₁ j₂)) =
        fun x ↦ (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦ x₁ i₁) (finAddProdIso n₁ n₂ x).fst *
          (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦ x₂ j₂) (finAddProdIso n₁ n₂ x).snd := by
      ext x; simp
    rw [hfun, setIntegral_finAddProdIso_mul L₁ L₂ (fun x₁ ↦ x₁ i₁) (fun x₂ ↦ x₂ j₂),
      integral_voronoiCell_coord_eq_zero L₁ i₁, integral_voronoiCell_coord_eq_zero L₂ j₂]; simp
  · simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
    have hfun : (fun x : EuclideanSpace ℝ (Fin (n₁ + n₂)) ↦
        x (Fin.natAdd n₁ j₁) * x (Fin.castAdd n₂ i₂)) =
        fun x ↦ (fun x₁ : EuclideanSpace ℝ (Fin n₁) ↦ x₁ i₂) (finAddProdIso n₁ n₂ x).fst *
          (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦ x₂ j₁) (finAddProdIso n₁ n₂ x).snd := by
      ext x; simp [mul_comm]
    rw [hfun, setIntegral_finAddProdIso_mul L₁ L₂ (fun x₁ ↦ x₁ i₂) (fun x₂ ↦ x₂ j₁),
      integral_voronoiCell_coord_eq_zero L₁ i₂, integral_voronoiCell_coord_eq_zero L₂ j₁]; simp
  · simp only [finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
      voronoiCorrelationMatrix_apply]
    have hfun : (fun x : EuclideanSpace ℝ (Fin (n₁ + n₂)) ↦
        x (Fin.natAdd n₁ j₁) * x (Fin.natAdd n₁ j₂)) =
        fun x ↦ (fun _ : EuclideanSpace ℝ (Fin n₁) ↦ (1 : ℝ)) (finAddProdIso n₁ n₂ x).fst *
          (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦ x₂ j₁ * x₂ j₂) (finAddProdIso n₁ n₂ x).snd := by
      ext x; simp
    rw [hfun, setIntegral_finAddProdIso_mul L₁ L₂ (fun _ ↦ (1 : ℝ)) (fun x₂ ↦ x₂ j₁ * x₂ j₂),
      hc₁]; field_simp [hv₁_ne]

/-- Block diagonalization of the Voronoi correlation matrix for scaled coordinate product lattices:
`R(L₁ ⊕ a • L₂) = diag(R(L₁), a² • R(L₂))`. -/
theorem voronoiCorrelationMatrix_orthSumFin_smul (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁)))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    {a : ℝ} (ha : 0 < a) :
    voronoiCorrelationMatrix (orthSumFin L₁ (a • L₂)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (voronoiCorrelationMatrix L₁) 0 0
          ((a ^ 2) • voronoiCorrelationMatrix L₂)) := by
  have ha_ne : NeZero a := ⟨ha.ne'⟩
  have hdisc2 : DiscreteTopology ↥(a • L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) :=
    inferInstance
  have hlat2 : IsZLattice ℝ (a • L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) := inferInstance
  rw [voronoiCorrelationMatrix_orthSumFin L₁ (a • L₂), voronoiCorrelationMatrix_smul L₂ ha]

end CoordinateOrthSum
end OrthSumQuantization

section OptimalProductScale

section AbstractOptimalScale
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]

/-- Optimal relative scale factor `a_opt = (V₁^(1/n₁) / V₂^(1/n₂)) * sqrt (G₁ / G₂)` minimizing
`voronoiNSM (ZLattice.orthSum L₁ (a • L₂))` over `a > 0`. -/
def optimalProductScale (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) : ℝ :=
  (ZLattice.covolume L₁ volume ^ ((1 : ℝ) / (Module.finrank ℝ E₁ : ℝ)) /
    ZLattice.covolume L₂ volume ^ ((1 : ℝ) / (Module.finrank ℝ E₂ : ℝ))) *
    Real.sqrt (voronoiNSM L₁ / voronoiNSM L₂)

/-- Definitional unfolding of `PaperLib.InformationTheory.optimalProductScale`. -/
theorem optimalProductScale_def (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    optimalProductScale L₁ L₂ =
      (ZLattice.covolume L₁ volume ^ ((1 : ℝ) / (Module.finrank ℝ E₁ : ℝ)) /
        ZLattice.covolume L₂ volume ^ ((1 : ℝ) / (Module.finrank ℝ E₂ : ℝ))) *
        Real.sqrt (voronoiNSM L₁ / voronoiNSM L₂) := by rfl

/-- Strict positivity of `optimalProductScale L₁ L₂` in positive dimensions. -/
theorem optimalProductScale_pos (h₁ : 0 < Module.finrank ℝ E₁) (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    0 < optimalProductScale L₁ L₂ :=
  mul_pos
    (div_pos (Real.rpow_pos_of_pos (ZLattice.covolume_pos L₁ volume) _)
      (Real.rpow_pos_of_pos (ZLattice.covolume_pos L₂ volume) _))
    (Real.sqrt_pos.mpr (div_pos (voronoiNSM_pos h₁ L₁) (voronoiNSM_pos h₂ L₂)))

/-- Second-moment formula `a_opt = sqrt ((n₂ * E₁) / (n₁ * E₂))`. -/
theorem optimalProductScale_eq_sqrt (h₁ : 0 < Module.finrank ℝ E₁) (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    optimalProductScale L₁ L₂ =
      Real.sqrt (((Module.finrank ℝ E₂ : ℝ) * voronoiSecondMoment L₁) /
        ((Module.finrank ℝ E₁ : ℝ) * voronoiSecondMoment L₂)) := by
  let n₁ : ℝ := (Module.finrank ℝ E₁ : ℝ)
  let n₂ : ℝ := (Module.finrank ℝ E₂ : ℝ)
  let V₁ : ℝ := ZLattice.covolume L₁ volume
  let V₂ : ℝ := ZLattice.covolume L₂ volume
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr h₁
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr h₂
  have hV₁ : 0 < V₁ := ZLattice.covolume_pos L₁ volume
  have hV₂ : 0 < V₂ := ZLattice.covolume_pos L₂ volume
  have hr1 : (V₁ ^ ((1 : ℝ) / n₁)) ^ 2 = V₁ ^ ((2 : ℝ) / n₁) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV₁.le]; congr 1; ring
  have hr2 : (V₂ ^ ((1 : ℝ) / n₂)) ^ 2 = V₂ ^ ((2 : ℝ) / n₂) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV₂.le]; congr 1; ring
  have hsq : optimalProductScale L₁ L₂ ^ 2 =
      (n₂ * voronoiSecondMoment L₁) / (n₁ * voronoiSecondMoment L₂) := by
    rw [optimalProductScale_def, mul_pow, div_pow, hr1, hr2,
      Real.sq_sqrt (div_nonneg (voronoiNSM_nonneg L₁) (voronoiNSM_nonneg L₂)),
      voronoiNSM_def, voronoiNSM_def, ZLattice.volume_voronoiCell_eq_covolume,
      ZLattice.volume_voronoiCell_eq_covolume]
    have hn1_ne : (Module.finrank ℝ E₁ : ℝ) ≠ 0 := hn₁.ne'
    have hn2_ne : (Module.finrank ℝ E₂ : ℝ) ≠ 0 := hn₂.ne'
    have hr1_ne : ZLattice.covolume L₁ volume ^ ((2 : ℝ) / (Module.finrank ℝ E₁ : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hV₁ _).ne'
    have hr2_ne : ZLattice.covolume L₂ volume ^ ((2 : ℝ) / (Module.finrank ℝ E₂ : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hV₂ _).ne'
    dsimp only [n₁, n₂, V₁, V₂]
    field_simp [hn1_ne, hn2_ne, hr1_ne, hr2_ne, (voronoiSecondMoment_pos h₂ L₂).ne']
  rw [← hsq, Real.sqrt_sq (optimalProductScale_pos h₁ h₂ L₁ L₂).le]

/-- Squared identity `a_opt² = (n₂ * E₁) / (n₁ * E₂)`. -/
theorem optimalProductScale_sq (h₁ : 0 < Module.finrank ℝ E₁) (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    optimalProductScale L₁ L₂ ^ 2 =
      ((Module.finrank ℝ E₂ : ℝ) * voronoiSecondMoment L₁) /
        ((Module.finrank ℝ E₁ : ℝ) * voronoiSecondMoment L₂) := by
  rw [optimalProductScale_eq_sqrt h₁ h₂ L₁ L₂, Real.sq_sqrt]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (voronoiSecondMoment_nonneg L₁))
    (mul_nonneg (Nat.cast_nonneg _) (voronoiSecondMoment_nonneg L₂))

/-- Reciprocity `a_opt(L₁, L₂) * a_opt(L₂, L₁) = 1`. -/
theorem optimalProductScale_mul_symm (h₁ : 0 < Module.finrank ℝ E₁) (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    optimalProductScale L₁ L₂ * optimalProductScale L₂ L₁ = 1 := by
  rw [optimalProductScale_eq_sqrt h₁ h₂ L₁ L₂, optimalProductScale_eq_sqrt h₂ h₁ L₂ L₁,
    ← Real.sqrt_mul (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (voronoiSecondMoment_nonneg L₁))
      (mul_nonneg (Nat.cast_nonneg _) (voronoiSecondMoment_nonneg L₂)))]
  have hmul : (((Module.finrank ℝ E₂ : ℝ) * voronoiSecondMoment L₁) /
      ((Module.finrank ℝ E₁ : ℝ) * voronoiSecondMoment L₂)) *
      (((Module.finrank ℝ E₁ : ℝ) * voronoiSecondMoment L₂) /
        ((Module.finrank ℝ E₂ : ℝ) * voronoiSecondMoment L₁)) = 1 := by
    have hn₁ : (Module.finrank ℝ E₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr h₁).ne'
    have hn₂ : (Module.finrank ℝ E₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr h₂).ne'
    have hE₁ : voronoiSecondMoment L₁ ≠ 0 := (voronoiSecondMoment_pos h₁ L₁).ne'
    have hE₂ : voronoiSecondMoment L₂ ≠ 0 := (voronoiSecondMoment_pos h₂ L₂).ne'
    field_simp [hn₁, hn₂, hE₁, hE₂]
  rw [hmul, Real.sqrt_one]

private lemma rpow_prod4 {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (α β γ s : ℝ) :
    (x ^ α * y ^ β * z ^ γ * w) ^ s = x ^ (α * s) * y ^ (β * s) * z ^ (γ * s) * w ^ s := by
  rw [Real.mul_rpow (by positivity) hw, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    ← Real.rpow_mul hz]

private lemma voronoiNSM_orthSum_smul_amgm (h₁ : 0 < Module.finrank ℝ E₁)
    (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    {a : ℝ} (ha : 0 < a) :
    voronoiNSM L₁ ^ ((Module.finrank ℝ E₁ : ℝ) /
        ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
      voronoiNSM L₂ ^ ((Module.finrank ℝ E₂ : ℝ) /
        ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) ≤
      voronoiNSM (ZLattice.orthSum L₁ (a • L₂)) ∧
    (voronoiNSM (ZLattice.orthSum L₁ (a • L₂)) =
      voronoiNSM L₁ ^ ((Module.finrank ℝ E₁ : ℝ) /
        ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
      voronoiNSM L₂ ^ ((Module.finrank ℝ E₂ : ℝ) /
        ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) ↔
      a = optimalProductScale L₁ L₂) := by
  let n₁ : ℝ := Module.finrank ℝ E₁
  let n₂ : ℝ := Module.finrank ℝ E₂
  let n : ℝ := ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)
  let V₁ : ℝ := ZLattice.covolume L₁ volume
  let V₂ : ℝ := ZLattice.covolume L₂ volume
  let G₁ : ℝ := voronoiNSM L₁
  let G₂ : ℝ := voronoiNSM L₂
  let p₁ : ℝ := a ^ (-(2 * n₂) / n) * V₁ ^ ((2 * n₂) / (n * n₁)) * V₂ ^ (-(2 : ℝ) / n) * G₁
  let p₂ : ℝ := a ^ ((2 * n₁) / n) * V₁ ^ (-(2 : ℝ) / n) * V₂ ^ ((2 * n₁) / (n * n₂)) * G₂
  have hn₁ : 0 < n₁ := Nat.cast_pos.mpr h₁
  have hn₂ : 0 < n₂ := Nat.cast_pos.mpr h₂
  have hn : 0 < n := by positivity
  have hn_sum : n = n₁ + n₂ := by simp only [n, n₁, n₂, Nat.cast_add]
  have hw₁ : 0 < n₁ / n := div_pos hn₁ hn
  have hw₂ : 0 < n₂ / n := div_pos hn₂ hn
  have hw : n₁ / n + n₂ / n = 1 := by rw [← add_div, ← hn_sum, div_self hn.ne']
  have hV₁ : 0 < V₁ := ZLattice.covolume_pos L₁ volume
  have hV₂ : 0 < V₂ := ZLattice.covolume_pos L₂ volume
  have hG₁ : 0 < G₁ := voronoiNSM_pos h₁ L₁
  have hG₂ : 0 < G₂ := voronoiNSM_pos h₂ L₂
  have hp1_nn : 0 ≤ p₁ := by positivity
  have hp2_nn : 0 ≤ p₂ := by positivity
  have hgm : p₁ ^ (n₁ / n) * p₂ ^ (n₂ / n) = G₁ ^ (n₁ / n) * G₂ ^ (n₂ / n) := by
    rw [rpow_prod4 ha.le hV₁.le hV₂.le hG₁.le (-(2 * n₂) / n) ((2 * n₂) / (n * n₁))
        (-(2 : ℝ) / n) (n₁ / n),
      rpow_prod4 ha.le hV₁.le hV₂.le hG₂.le ((2 * n₁) / n) (-(2 : ℝ) / n)
        ((2 * n₁) / (n * n₂)) (n₂ / n)]
    have ha_exp : -(2 * n₂) / n * (n₁ / n) + (2 * n₁) / n * (n₂ / n) = 0 := by ring
    have hV1_exp : (2 * n₂) / (n * n₁) * (n₁ / n) + -(2 : ℝ) / n * (n₂ / n) = 0 := by
      field_simp [hn₁.ne', hn.ne']; ring
    have hV2_exp : -(2 : ℝ) / n * (n₁ / n) + (2 * n₁) / (n * n₂) * (n₂ / n) = 0 := by
      field_simp [hn₂.ne', hn.ne']; ring
    calc (a ^ (-(2 * n₂) / n * (n₁ / n)) * V₁ ^ ((2 * n₂) / (n * n₁) * (n₁ / n)) *
            V₂ ^ (-(2 : ℝ) / n * (n₁ / n)) * G₁ ^ (n₁ / n)) *
          (a ^ ((2 * n₁) / n * (n₂ / n)) * V₁ ^ (-(2 : ℝ) / n * (n₂ / n)) *
            V₂ ^ ((2 * n₁) / (n * n₂) * (n₂ / n)) * G₂ ^ (n₂ / n))
        = (a ^ (-(2 * n₂) / n * (n₁ / n)) * a ^ ((2 * n₁) / n * (n₂ / n))) *
          (V₁ ^ ((2 * n₂) / (n * n₁) * (n₁ / n)) * V₁ ^ (-(2 : ℝ) / n * (n₂ / n))) *
          (V₂ ^ (-(2 : ℝ) / n * (n₁ / n)) * V₂ ^ ((2 * n₁) / (n * n₂) * (n₂ / n))) *
          (G₁ ^ (n₁ / n) * G₂ ^ (n₂ / n)) := by ring
      _ = G₁ ^ (n₁ / n) * G₂ ^ (n₂ / n) := by
          rw [← Real.rpow_add ha, ha_exp, Real.rpow_zero, one_mul,
            ← Real.rpow_add hV₁, hV1_exp, Real.rpow_zero, one_mul,
            ← Real.rpow_add hV₂, hV2_exp, Real.rpow_zero, one_mul]
  have hpeq : p₁ = p₂ ↔ a = optimalProductScale L₁ L₂ := by
    have hp2_pos : 0 < p₂ := by positivity
    have hV1_eq : V₁ ^ ((2 * n₂) / (n * n₁)) / V₁ ^ (-(2 : ℝ) / n) = V₁ ^ ((2 : ℝ) / n₁) := by
      rw [← Real.rpow_sub hV₁]; congr 1; rw [hn_sum]; field_simp [hn₁.ne', hn.ne']; ring
    have hV2_eq : V₂ ^ (-(2 : ℝ) / n) / V₂ ^ ((2 * n₁) / (n * n₂)) = V₂ ^ (-(2 : ℝ) / n₂) := by
      rw [← Real.rpow_sub hV₂]; congr 1; rw [hn_sum]; field_simp [hn₂.ne', hn.ne']; ring
    have ha_eq : a ^ (-(2 * n₂) / n) / a ^ ((2 * n₁) / n) = (a ^ 2)⁻¹ := by
      rw [← Real.rpow_sub ha, ← Real.rpow_two a, ← Real.rpow_neg ha.le]
      congr 1; rw [hn_sum]; field_simp [hn.ne']; ring
    have hopt_sq : optimalProductScale L₁ L₂ ^ 2 =
        V₁ ^ ((2 : ℝ) / n₁) * V₂ ^ (-(2 : ℝ) / n₂) * (G₁ / G₂) := by
      rw [optimalProductScale_def, mul_pow, div_pow,
        ← Real.rpow_natCast (V₁ ^ ((1 : ℝ) / n₁)), ← Real.rpow_mul hV₁.le,
        ← Real.rpow_natCast (V₂ ^ ((1 : ℝ) / n₂)), ← Real.rpow_mul hV₂.le,
        Real.sq_sqrt (div_nonneg hG₁.le hG₂.le),
        show ((1 : ℝ) / n₁) * (2 : ℕ) = 2 / n₁ by push_cast; ring,
        show ((1 : ℝ) / n₂) * (2 : ℕ) = 2 / n₂ by push_cast; ring,
        div_eq_mul_inv (V₁ ^ _), ← Real.rpow_neg hV₂.le, neg_div]
    have hratio : p₁ / p₂ = (optimalProductScale L₁ L₂ / a) ^ 2 := by
      calc p₁ / p₂
          = (a ^ (-(2 * n₂) / n) / a ^ ((2 * n₁) / n)) *
              (V₁ ^ ((2 * n₂) / (n * n₁)) / V₁ ^ (-(2 : ℝ) / n)) *
              (V₂ ^ (-(2 : ℝ) / n) / V₂ ^ ((2 * n₁) / (n * n₂))) * (G₁ / G₂) := by
            simp only [p₁, p₂]; ring
        _ = (a ^ 2)⁻¹ * (V₁ ^ ((2 : ℝ) / n₁) * V₂ ^ (-(2 : ℝ) / n₂) * (G₁ / G₂)) := by
            rw [ha_eq, hV1_eq, hV2_eq]; ring
        _ = (optimalProductScale L₁ L₂ / a) ^ 2 := by
            rw [← hopt_sq, div_pow]; ring
    have hsq1 : (optimalProductScale L₁ L₂ / a) ^ 2 = 1 ↔ optimalProductScale L₁ L₂ / a = 1 :=
      ⟨fun h ↦ by nlinarith [div_pos (optimalProductScale_pos h₁ h₂ L₁ L₂) ha],
        fun h ↦ by rw [h, one_pow]⟩
    calc p₁ = p₂ ↔ p₁ / p₂ = 1 := (div_eq_one_iff_eq hp2_pos.ne').symm
      _ ↔ (optimalProductScale L₁ L₂ / a) ^ 2 = 1 := by rw [hratio]
      _ ↔ optimalProductScale L₁ L₂ / a = 1 := hsq1
      _ ↔ optimalProductScale L₁ L₂ = a := div_eq_one_iff_eq ha.ne'
      _ ↔ a = optimalProductScale L₁ L₂ := eq_comm
  have hsum_eq : voronoiNSM (ZLattice.orthSum L₁ (a • L₂)) = (n₁ / n) * p₁ + (n₂ / n) * p₂ := by
    rw [voronoiNSM_orthSum_smul h₁ h₂ L₁ L₂ ha]
    simp only [n₁, n₂, n, V₁, V₂, G₁, G₂, p₁, p₂]; ring
  rw [hsum_eq, ← hgm]
  exact ⟨Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp1_nn hp2_nn hw,
    (eq_comm.trans
      (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂ hp1_nn hp2_nn hw)).trans hpeq⟩

/-- **Optimal product NSM formula**: at `a = optimalProductScale L₁ L₂`, the product NSM equals the
dimension-weighted geometric mean `G₁^(n₁/n) G₂^(n₂/n)`. -/
theorem voronoiNSM_orthSum_smul_optimalProductScale (h₁ : 0 < Module.finrank ℝ E₁)
    (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    voronoiNSM (ZLattice.orthSum L₁ (optimalProductScale L₁ L₂ • L₂)) =
      voronoiNSM L₁ ^ ((Module.finrank ℝ E₁ : ℝ) /
        ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) *
      voronoiNSM L₂ ^ ((Module.finrank ℝ E₂ : ℝ) /
        ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ)) :=
  (voronoiNSM_orthSum_smul_amgm h₁ h₂ L₁ L₂ (optimalProductScale_pos h₁ h₂ L₁ L₂)).2.mpr rfl

/-- Power form of the optimal product NSM formula: `G(a_opt)^n = G₁^n₁ * G₂^n₂`. -/
theorem voronoiNSM_optimalProductScale_pow_eq (h₁ : 0 < Module.finrank ℝ E₁)
    (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    voronoiNSM (ZLattice.orthSum L₁ (optimalProductScale L₁ L₂ • L₂)) ^
        (Module.finrank ℝ E₁ + Module.finrank ℝ E₂) =
      voronoiNSM L₁ ^ Module.finrank ℝ E₁ * voronoiNSM L₂ ^ Module.finrank ℝ E₂ := by
  have hn : ((Module.finrank ℝ E₁ + Module.finrank ℝ E₂ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.add_pos_left h₁ _).ne'
  rw [voronoiNSM_orthSum_smul_optimalProductScale h₁ h₂ L₁ L₂,
    mul_pow, ← Real.rpow_natCast (voronoiNSM L₁ ^ _),
    ← Real.rpow_natCast (voronoiNSM L₂ ^ _),
    ← Real.rpow_mul (voronoiNSM_nonneg L₁), ← Real.rpow_mul (voronoiNSM_nonneg L₂),
    div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn, Real.rpow_natCast, Real.rpow_natCast]

/-- Optimality of `optimalProductScale L₁ L₂`: `G(a_opt) ≤ G(a)` for every `a > 0`. -/
theorem voronoiNSM_optimalProductScale_le (h₁ : 0 < Module.finrank ℝ E₁)
    (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] {a : ℝ} (ha : 0 < a) :
    voronoiNSM (ZLattice.orthSum L₁ (optimalProductScale L₁ L₂ • L₂)) ≤
      voronoiNSM (ZLattice.orthSum L₁ (a • L₂)) := by
  rw [voronoiNSM_orthSum_smul_optimalProductScale h₁ h₂ L₁ L₂]
  exact (voronoiNSM_orthSum_smul_amgm h₁ h₂ L₁ L₂ ha).1

/-- Uniqueness of the optimal product scale: `G(a) = G(a_opt) ↔ a = a_opt` for `a > 0`. -/
theorem voronoiNSM_optimalProductScale_eq_iff (h₁ : 0 < Module.finrank ℝ E₁)
    (h₂ : 0 < Module.finrank ℝ E₂)
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ E₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] {a : ℝ} (ha : 0 < a) :
    voronoiNSM (ZLattice.orthSum L₁ (a • L₂)) =
      voronoiNSM (ZLattice.orthSum L₁ (optimalProductScale L₁ L₂ • L₂)) ↔
        a = optimalProductScale L₁ L₂ := by
  rw [voronoiNSM_orthSum_smul_optimalProductScale h₁ h₂ L₁ L₂]
  exact (voronoiNSM_orthSum_smul_amgm h₁ h₂ L₁ L₂ ha).2

end AbstractOptimalScale

section CoordinateOptimalScale
variable {n₁ n₂ : ℕ}

/-- Coordinate-space optimal product NSM identity on `orthSumFin`. -/
theorem voronoiNSM_orthSumFin_smul_optimalProductScale (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁))) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    voronoiNSM (orthSumFin L₁ (optimalProductScale L₁ L₂ • L₂)) =
      voronoiNSM L₁ ^ ((n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) *
        voronoiNSM L₂ ^ ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) := by
  rw [orthSumFin_def, voronoiNSM_comap_linearIsometryEquiv]
  simpa only [finrank_euclideanSpace_fin] using voronoiNSM_orthSum_smul_optimalProductScale
    (by simpa [finrank_euclideanSpace_fin] using hn₁)
    (by simpa [finrank_euclideanSpace_fin] using hn₂) L₁ L₂

/-- Coordinate-space optimal product scale inequality on `orthSumFin`. -/
theorem voronoiNSM_orthSumFin_optimalProductScale_le (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁))) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    {a : ℝ} (ha : 0 < a) :
    voronoiNSM (orthSumFin L₁ (optimalProductScale L₁ L₂ • L₂)) ≤
      voronoiNSM (orthSumFin L₁ (a • L₂)) := by
  rw [orthSumFin_def, orthSumFin_def, voronoiNSM_comap_linearIsometryEquiv,
    voronoiNSM_comap_linearIsometryEquiv]
  exact voronoiNSM_optimalProductScale_le
    (by simpa [finrank_euclideanSpace_fin] using hn₁)
    (by simpa [finrank_euclideanSpace_fin] using hn₂) L₁ L₂ ha

/-- Coordinate-space uniqueness of the optimal product scale on `orthSumFin`. -/
theorem voronoiNSM_orthSumFin_optimalProductScale_eq_iff (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (L₁ : Submodule ℤ (EuclideanSpace ℝ (Fin n₁))) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin n₂))) [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    {a : ℝ} (ha : 0 < a) :
    voronoiNSM (orthSumFin L₁ (a • L₂)) =
      voronoiNSM (orthSumFin L₁ (optimalProductScale L₁ L₂ • L₂)) ↔
        a = optimalProductScale L₁ L₂ := by
  rw [orthSumFin_def, orthSumFin_def, voronoiNSM_comap_linearIsometryEquiv,
    voronoiNSM_comap_linearIsometryEquiv]
  exact voronoiNSM_optimalProductScale_eq_iff
    (by simpa [finrank_euclideanSpace_fin] using hn₁)
    (by simpa [finrank_euclideanSpace_fin] using hn₂) L₁ L₂ ha

end CoordinateOptimalScale
end OptimalProductScale

end PaperLib.InformationTheory
end
