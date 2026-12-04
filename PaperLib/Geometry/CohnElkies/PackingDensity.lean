module

public import PaperLib.Geometry.SpherePacking.ContactNumber
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Algebra.Module.ZLattice.Determinant
public import TauCeti.Algebra.Module.ZLattice.RealModel
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Minimum

/-!
# Sphere Packing Density, Periodic Packings, and the Euclidean Leech Lattice

This module develops the measure-theoretic density theory of congruent sphere packings in
finite-dimensional real inner product spaces, exact asymptotic density formulas for periodic
packings over full `ℤ`-lattices, and the canonical isometric realization of the Leech lattice in
`EuclideanSpace ℝ (Fin 24)`:

1. **Upper and centered sphere packing densities**: `EuclideanGeometry.ballCoveredVolume`,
   `EuclideanGeometry.localPackingDensity`, `EuclideanGeometry.centeredUpperPackingDensity`,
   `EuclideanGeometry.upperPackingDensity`, `EuclideanGeometry.optimalSpherePackingDensity`, and
   `EuclideanGeometry.euclideanSpherePackingConstant`, with invariance under translations, linear
   isometry equivalences, and positive homotheties.
2. **Periodic sphere packings**: `EuclideanGeometry.periodicPointSet`,
   `EuclideanGeometry.IsPeriodicCosetRep`, coset deduplication, and the exact uniform asymptotic
   density theorem proving that both `centeredUpperPackingDensity` and `upperPackingDensity` of a
   periodic radius-`r` sphere packing equal `|T| * volume.real (ball 0 r) / ZLattice.covolume Λ`.
3. **Euclidean Leech lattice (`EuclideanGeometry.leechEuclideanLattice`)**: canonical isometric
   embedding of `TauCeti.leechLattice` into `EuclideanSpace ℝ (Fin 24)` (`x_i = q_i / √2`), proving
   evenness, unimodularity (`covolume = 1`), minimum nonzero squared norm `4` (radius-`1` sphere
   packing), and exact packing density `π ^ 12 / 12!`.

## Main declarations

* `EuclideanGeometry.ballCoveredVolume`, `EuclideanGeometry.localPackingDensity`,
  `EuclideanGeometry.centeredUpperPackingDensity`, `EuclideanGeometry.upperPackingDensity`,
  `EuclideanGeometry.optimalSpherePackingDensity`,
  `EuclideanGeometry.euclideanSpherePackingConstant`.
* `EuclideanGeometry.periodicPointSet`, `EuclideanGeometry.IsPeriodicCosetRep`,
  `EuclideanGeometry.exists_isPeriodicCosetRep_eq`,
  `EuclideanGeometry.tendsto_localPackingDensity_periodicPointSet_uniform`,
  `EuclideanGeometry.upperPackingDensity_periodicPointSet`,
  `EuclideanGeometry.centeredUpperPackingDensity_periodicPointSet`.
* `EuclideanGeometry.leechRealSpaceEquiv`, `EuclideanGeometry.leechEuclideanLattice`,
  `EuclideanGeometry.mem_leechEuclideanLattice_iff`,
  `EuclideanGeometry.isEven_leechEuclideanLattice`,
  `EuclideanGeometry.isUnimodular_leechEuclideanLattice`,
  `EuclideanGeometry.four_le_norm_sq_leechEuclideanLattice`,
  `EuclideanGeometry.isSpherePacking_leechEuclideanLattice`,
  `EuclideanGeometry.upperPackingDensity_leechEuclideanLattice`.
-/

public section

open Filter Function MeasureTheory Metric Module Set Submodule
open scoped ENNReal Nat Pointwise Real RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### 1. Local, centered upper, and uniform upper sphere packing densities -/

section DensityDefinitions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Lebesgue volume of the portion of `Metric.ball z R` covered by open balls of radius `r`
centered at `S`. -/
noncomputable def ballCoveredVolume (r : ℝ) (S : Set E) (z : E) (R : ℝ) : ℝ :=
  volume.real (ball z R ∩ ⋃ x ∈ S, ball x r)

/-- Unfolding identity for `EuclideanGeometry.ballCoveredVolume`. -/
theorem ballCoveredVolume_def (r : ℝ) (S : Set E) (z : E) (R : ℝ) :
    ballCoveredVolume r S z R = volume.real (ball z R ∩ ⋃ x ∈ S, ball x r) := by rfl

/-- Fraction of `Metric.ball z R` covered by open balls of radius `r` centered at `S`, guarded to
equal `0` when `R ≤ 0`. -/
noncomputable def localPackingDensity (r : ℝ) (S : Set E) (z : E) (R : ℝ) : ℝ :=
  if 0 < R then ballCoveredVolume r S z R / volume.real (ball z R) else 0

/-- Unfolding identity for `EuclideanGeometry.localPackingDensity`. -/
theorem localPackingDensity_def (r : ℝ) (S : Set E) (z : E) (R : ℝ) :
    localPackingDensity r S z R =
      if 0 < R then ballCoveredVolume r S z R / volume.real (ball z R) else 0 := by rfl

/-- Evaluation of `localPackingDensity` at positive window radius `0 < R`. -/
@[simp]
theorem localPackingDensity_of_pos {r : ℝ} (S : Set E) (z : E) {R : ℝ} (hR : 0 < R) :
    localPackingDensity r S z R = ballCoveredVolume r S z R / volume.real (ball z R) := by
  simp [localPackingDensity_def, hR]

/-- `localPackingDensity` is nonnegative for all `r, S, z, R`. -/
theorem localPackingDensity_nonneg (r : ℝ) (S : Set E) (z : E) (R : ℝ) :
    0 ≤ localPackingDensity r S z R := by
  rw [localPackingDensity_def]
  split_ifs
  · exact div_nonneg measureReal_nonneg measureReal_nonneg
  · exact le_rfl

/-- `localPackingDensity` never exceeds `1`. -/
theorem localPackingDensity_le_one (r : ℝ) (S : Set E) (z : E) (R : ℝ) :
    localPackingDensity r S z R ≤ 1 := by
  rw [localPackingDensity_def]
  split_ifs with hR
  · have hpos : 0 < volume.real (ball z R) :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hR)).ne'
        measure_ball_lt_top.ne
    refine (div_le_one hpos).mpr ?_
    rw [ballCoveredVolume_def]
    exact measureReal_mono inter_subset_left measure_ball_lt_top.ne
  · exact zero_le_one

/-- Centered upper sphere packing density `limsup_{R → ∞} localPackingDensity r S 0 R`. -/
noncomputable def centeredUpperPackingDensity (r : ℝ) (S : Set E) : ℝ :=
  limsup (fun R : ℝ ↦ localPackingDensity r S 0 R) atTop

/-- Unfolding identity for `EuclideanGeometry.centeredUpperPackingDensity`. -/
theorem centeredUpperPackingDensity_def (r : ℝ) (S : Set E) :
    centeredUpperPackingDensity r S =
      limsup (fun R : ℝ ↦ localPackingDensity r S 0 R) atTop := by rfl

/-- Translation-uniform upper sphere packing density
`limsup_{R → ∞} ⨆ z : E, localPackingDensity r S z R`. -/
noncomputable def upperPackingDensity (r : ℝ) (S : Set E) : ℝ :=
  limsup (fun R : ℝ ↦ ⨆ z : E, localPackingDensity r S z R) atTop

/-- Unfolding identity for `EuclideanGeometry.upperPackingDensity`. -/
theorem upperPackingDensity_def (r : ℝ) (S : Set E) :
    upperPackingDensity r S =
      limsup (fun R : ℝ ↦ ⨆ z : E, localPackingDensity r S z R) atTop := by rfl

private theorem bddAbove_localPackingDensity (r : ℝ) (S : Set E) (R : ℝ) :
    BddAbove (range fun z : E ↦ localPackingDensity r S z R) :=
  ⟨1, by rintro _ ⟨z, rfl⟩; exact localPackingDensity_le_one r S z R⟩

private theorem isBoundedUnder_sup_localPackingDensity (r : ℝ) (S : Set E) :
    IsBoundedUnder (· ≤ ·) atTop (fun R : ℝ ↦ ⨆ z : E, localPackingDensity r S z R) :=
  isBoundedUnder_of ⟨1, fun R ↦ ciSup_le fun z ↦ localPackingDensity_le_one r S z R⟩

private theorem isCoboundedUnder_sup_localPackingDensity (r : ℝ) (S : Set E) :
    IsCoboundedUnder (· ≤ ·) atTop (fun R : ℝ ↦ ⨆ z : E, localPackingDensity r S z R) :=
  IsCoboundedUnder.of_frequently_ge
    (Frequently.of_forall fun R ↦ (localPackingDensity_nonneg r S 0 R).trans
      (le_ciSup (bddAbove_localPackingDensity r S R) 0))

private theorem isBoundedUnder_centered_localPackingDensity (r : ℝ) (S : Set E) :
    IsBoundedUnder (· ≤ ·) atTop (fun R : ℝ ↦ localPackingDensity r S 0 R) :=
  isBoundedUnder_of ⟨1, fun R ↦ localPackingDensity_le_one r S 0 R⟩

private theorem isCoboundedUnder_centered_localPackingDensity (r : ℝ) (S : Set E) :
    IsCoboundedUnder (· ≤ ·) atTop (fun R : ℝ ↦ localPackingDensity r S 0 R) :=
  IsCoboundedUnder.of_frequently_ge
    (Frequently.of_forall fun R ↦ localPackingDensity_nonneg r S 0 R)

/-- `centeredUpperPackingDensity` is nonnegative. -/
theorem centeredUpperPackingDensity_nonneg (r : ℝ) (S : Set E) :
    0 ≤ centeredUpperPackingDensity r S :=
  le_limsup_of_frequently_le (Frequently.of_forall fun R ↦ localPackingDensity_nonneg r S 0 R)
    (isBoundedUnder_centered_localPackingDensity r S)

/-- `centeredUpperPackingDensity` is at most `upperPackingDensity`. -/
theorem centeredUpperPackingDensity_le_upperPackingDensity (r : ℝ) (S : Set E) :
    centeredUpperPackingDensity r S ≤ upperPackingDensity r S :=
  limsup_le_limsup
    (Eventually.of_forall fun R ↦ le_ciSup (bddAbove_localPackingDensity r S R) 0)
    (isCoboundedUnder_centered_localPackingDensity r S)
    (isBoundedUnder_sup_localPackingDensity r S)

/-- `upperPackingDensity` never exceeds `1`. -/
theorem upperPackingDensity_le_one (r : ℝ) (S : Set E) :
    upperPackingDensity r S ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_sup_localPackingDensity r S)
    (Eventually.of_forall fun R ↦ ciSup_le fun z ↦ localPackingDensity_le_one r S z R)

/-- `upperPackingDensity` is nonnegative. -/
theorem upperPackingDensity_nonneg (r : ℝ) (S : Set E) :
    0 ≤ upperPackingDensity r S :=
  (centeredUpperPackingDensity_nonneg r S).trans
    (centeredUpperPackingDensity_le_upperPackingDensity r S)

/-- Monotonicity of `upperPackingDensity` in the center set `S ⊆ T`. -/
theorem upperPackingDensity_mono {r : ℝ} {S T : Set E} (hST : S ⊆ T) :
    upperPackingDensity r S ≤ upperPackingDensity r T := by
  refine limsup_le_limsup (Eventually.of_forall fun R ↦ ?_)
    (isCoboundedUnder_sup_localPackingDensity r S)
    (isBoundedUnder_sup_localPackingDensity r T)
  refine ciSup_mono (bddAbove_localPackingDensity r T R) fun z ↦ ?_
  rw [localPackingDensity_def, localPackingDensity_def]
  split_ifs
  · refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
    rw [ballCoveredVolume_def, ballCoveredVolume_def]
    have hfin : volume (ball z R ∩ ⋃ x ∈ T, ball x r) ≠ ⊤ :=
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact measureReal_mono (inter_subset_inter_right _ (biUnion_subset_biUnion_left hST)) hfin
  · exact le_rfl

/-- Translation invariance of `localPackingDensity`: shifting centers and window by `v` preserves
the local density. -/
theorem localPackingDensity_vadd (r : ℝ) (S : Set E) (v z : E) (R : ℝ) :
    localPackingDensity r ((v + ·) '' S) (v + z) R = localPackingDensity r S z R := by
  rw [localPackingDensity_def, localPackingDensity_def]
  split_ifs
  · rw [ballCoveredVolume_def, ballCoveredVolume_def]
    have hpre1 : (-v + ·) ⁻¹' (ball z R ∩ ⋃ x ∈ S, ball x r) =
        ball (v + z) R ∩ ⋃ x ∈ (v + ·) '' S, ball x r := by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_ball, mem_iUnion, mem_image, dist_eq_norm]
      constructor
      · rintro ⟨hyR, x, hxS, hyx⟩
        refine ⟨?_, v + x, ⟨x, hxS, rfl⟩, ?_⟩
        · have : y - (v + z) = -v + y - z := by abel
          rwa [this]
        · have : y - (v + x) = -v + y - x := by abel
          rwa [this]
      · rintro ⟨hyR, _, ⟨x, hxS, rfl⟩, hyx⟩
        refine ⟨?_, x, hxS, ?_⟩
        · have : -v + y - z = y - (v + z) := by abel
          rwa [this]
        · have : -v + y - x = y - (v + x) := by abel
          rwa [this]
    have hpre2 : (-v + ·) ⁻¹' ball z R = ball (v + z) R := by
      ext y
      simp only [mem_preimage, mem_ball, dist_eq_norm]
      have : -v + y - z = y - (v + z) := by abel
      rw [this]
    rw [← hpre1, ← hpre2, measureReal_def, measureReal_def,
      measure_preimage_add volume (-v), measure_preimage_add volume (-v),
      ← measureReal_def, ← measureReal_def]
  · rfl

/-- Translation invariance of `upperPackingDensity`. -/
theorem upperPackingDensity_vadd (r : ℝ) (S : Set E) (v : E) :
    upperPackingDensity r ((v + ·) '' S) = upperPackingDensity r S := by
  rw [upperPackingDensity_def, upperPackingDensity_def]
  congr 1 with R
  exact (Equiv.iSup_congr (Equiv.addLeft v) fun z ↦
    localPackingDensity_vadd r S v z R).symm

/-- Linear-isometry invariance of `localPackingDensity`. -/
theorem localPackingDensity_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (r : ℝ) (S : Set E)
    (z : E) (R : ℝ) :
    localPackingDensity r (e '' S) (e z) R = localPackingDensity r S z R := by
  rw [localPackingDensity_def, localPackingDensity_def]
  split_ifs
  · rw [ballCoveredVolume_def, ballCoveredVolume_def]
    have hmp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
    have hpre1 : e.symm ⁻¹' (ball z R ∩ ⋃ x ∈ S, ball x r) =
        ball (e z) R ∩ ⋃ w ∈ e '' S, ball w r := by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_ball, mem_iUnion, mem_image]
      constructor
      · rintro ⟨hyR, x, hxS, hyx⟩
        refine ⟨?_, e x, ⟨x, hxS, rfl⟩, ?_⟩
        · have h := e.dist_map (e.symm y) z
          rw [e.apply_symm_apply] at h
          exact h ▸ hyR
        · have h := e.dist_map (e.symm y) x
          rw [e.apply_symm_apply] at h
          exact h ▸ hyx
      · rintro ⟨hyR, _, ⟨x, hxS, rfl⟩, hyx⟩
        refine ⟨?_, x, hxS, ?_⟩
        · have h := e.dist_map (e.symm y) z
          rw [e.apply_symm_apply] at h
          exact h.symm ▸ hyR
        · have h := e.dist_map (e.symm y) x
          rw [e.apply_symm_apply] at h
          exact h.symm ▸ hyx
    have hpre2 : e.symm ⁻¹' ball z R = ball (e z) R := by
      ext y
      simp only [mem_preimage, mem_ball]
      have := e.dist_map (e.symm y) z
      rw [e.apply_symm_apply] at this
      rw [this]
    have hm1 : MeasurableSet (ball z R ∩ ⋃ x ∈ S, ball x r) :=
      measurableSet_ball.inter (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet
    rw [← hpre1, ← hpre2, measureReal_def, measureReal_def,
      hmp.measure_preimage hm1.nullMeasurableSet,
      hmp.measure_preimage measurableSet_ball.nullMeasurableSet,
      ← measureReal_def, ← measureReal_def]
  · rfl

/-- Linear-isometry invariance of `upperPackingDensity`. -/
@[simp]
theorem upperPackingDensity_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (r : ℝ)
    (S : Set E) :
    upperPackingDensity r (e '' S) = upperPackingDensity r S := by
  rw [upperPackingDensity_def, upperPackingDensity_def]
  congr 1 with R
  exact (Equiv.iSup_congr e.toEquiv fun z ↦
    localPackingDensity_image_linearIsometryEquiv e r S z R).symm

/-- Homothety invariance of `localPackingDensity`: scaling `S`, `z`, `r`, and `R` by `c > 0`
preserves the local packing fraction. -/
theorem localPackingDensity_smul {c : ℝ} (hc : 0 < c) (r : ℝ) (S : Set E)
    (z : E) (R : ℝ) :
    localPackingDensity (c * r) (c • S) (c • z) (c * R) = localPackingDensity r S z R := by
  have hR_iff : 0 < c * R ↔ 0 < R := mul_pos_iff_of_pos_left hc
  rw [localPackingDensity_def, localPackingDensity_def]
  by_cases hR : 0 < R
  · have hcR : 0 < c * R := hR_iff.mpr hR
    simp only [hR, hcR, ↓reduceIte, ballCoveredVolume_def]
    have hset : ball (c • z) (c * R) ∩ (⋃ x ∈ c • S, ball x (c * r)) =
        c • (ball z R ∩ ⋃ x ∈ S, ball x r) := by
      ext y
      simp only [mem_inter_iff, mem_ball, mem_iUnion, mem_smul_set, dist_eq_norm]
      constructor
      · rintro ⟨hyR, _, ⟨x, hxS, rfl⟩, hyx⟩
        refine ⟨c⁻¹ • y, ⟨?_, x, hxS, ?_⟩, smul_inv_smul₀ hc.ne' y⟩
        · have : c⁻¹ • y - z = c⁻¹ • (y - c • z) := by rw [smul_sub, inv_smul_smul₀ hc.ne']
          rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
          exact (inv_mul_lt_iff₀ hc).mpr hyR
        · have : c⁻¹ • y - x = c⁻¹ • (y - c • x) := by rw [smul_sub, inv_smul_smul₀ hc.ne']
          rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
          exact (inv_mul_lt_iff₀ hc).mpr hyx
      · rintro ⟨w, ⟨hwR, x, hxS, hwx⟩, rfl⟩
        refine ⟨?_, c • x, ⟨x, hxS, rfl⟩, ?_⟩
        · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
          exact mul_lt_mul_of_pos_left hwR hc
        · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
          exact mul_lt_mul_of_pos_left hwx hc
    have hball : ball (c • z) (c * R) = c • ball z R := by
      ext y
      simp only [mem_ball, mem_smul_set, dist_eq_norm]
      constructor
      · intro hy
        refine ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩
        have : c⁻¹ • y - z = c⁻¹ • (y - c • z) := by rw [smul_sub, inv_smul_smul₀ hc.ne']
        rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        exact (inv_mul_lt_iff₀ hc).mpr hy
      · rintro ⟨w, hw, rfl⟩
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
        exact mul_lt_mul_of_pos_left hw hc
    have hc_pow : 0 < |c ^ finrank ℝ E| := abs_pos.mpr (pow_ne_zero _ hc.ne')
    rw [hset, hball, measureReal_def, measureReal_def, Measure.addHaar_smul volume c,
      Measure.addHaar_smul volume c, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), mul_div_mul_left _ _ hc_pow.ne',
      ← measureReal_def, ← measureReal_def]
  · have hncR : ¬ 0 < c * R := mt hR_iff.mp hR
    simp [hR, hncR]

/-- Positive homothety invariance of `upperPackingDensity`. -/
@[simp]
theorem upperPackingDensity_smul {c : ℝ} (hc : 0 < c) (r : ℝ) (S : Set E) :
    upperPackingDensity (c * r) (c • S) = upperPackingDensity r S := by
  let g : ℝ → ℝ := fun R ↦ ⨆ z : E, localPackingDensity r S z R
  let e_smul : E ≃ E :=
    { toFun := fun z ↦ c • z
      invFun := fun z ↦ c⁻¹ • z
      left_inv := fun z ↦ inv_smul_smul₀ hc.ne' z
      right_inv := fun z ↦ smul_inv_smul₀ hc.ne' z }
  have hcomp : (fun R : ℝ ↦ ⨆ z : E, localPackingDensity (c * r) (c • S) z R) =
      fun R ↦ g (c⁻¹ * R) := by
    ext R
    dsimp [g]
    refine (Equiv.iSup_congr e_smul fun z ↦ ?_).symm
    have h1 := localPackingDensity_smul hc r S z (c⁻¹ * R)
    simpa [e_smul, mul_inv_cancel_left₀ hc.ne'] using h1
  rw [upperPackingDensity_def, upperPackingDensity_def, hcomp,
    Filter.limsup_eq, Filter.limsup_eq]
  congr 1
  ext a
  simp only [mem_ofPred_eq, eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨c⁻¹ * N, fun R hR ↦ ?_⟩
    have hNR : g R ≤ a := by
      rw [← inv_mul_cancel_left₀ hc.ne' R]
      exact hN (c * R) ((inv_mul_le_iff₀ hc).mp hR)
    exact hNR
  · rintro ⟨N, hN⟩
    exact ⟨c * N, fun R hR ↦ hN (c⁻¹ * R) ((le_inv_mul_iff₀ hc).mpr hR)⟩

end DensityDefinitions

/-- Optimal sphere packing density in a finite-dimensional real inner product space `E`:
the supremum of `upperPackingDensity r S` over all sphere packings `IsSpherePacking r S`. -/
noncomputable def optimalSpherePackingDensity (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  sSup {δ : ℝ | ∃ (r : ℝ) (S : Set E), IsSpherePacking r S ∧ δ = upperPackingDensity r S}

/-- Unfolding identity for `EuclideanGeometry.optimalSpherePackingDensity`. -/
theorem optimalSpherePackingDensity_def (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    optimalSpherePackingDensity E =
      sSup {δ : ℝ | ∃ (r : ℝ) (S : Set E), IsSpherePacking r S ∧ δ = upperPackingDensity r S} := by
  rfl

/-- Optimal sphere packing constant in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanSpherePackingConstant (d : ℕ) : ℝ :=
  optimalSpherePackingDensity (EuclideanSpace ℝ (Fin d))

/-- Unfolding identity for `EuclideanGeometry.euclideanSpherePackingConstant`. -/
theorem euclideanSpherePackingConstant_def (d : ℕ) :
    euclideanSpherePackingConstant d =
      optimalSpherePackingDensity (EuclideanSpace ℝ (Fin d)) := by rfl

section OptimalBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every sphere packing in `E` has `upperPackingDensity` bounded by
`optimalSpherePackingDensity E`. -/
theorem IsSpherePacking.upperPackingDensity_le {r : ℝ} {S : Set E}
    (hS : IsSpherePacking r S) :
    upperPackingDensity r S ≤ optimalSpherePackingDensity E := by
  rw [optimalSpherePackingDensity_def]
  refine le_csSup ?_ ⟨r, S, hS, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨r', S', -, rfl⟩
  exact upperPackingDensity_le_one r' S'

/-- Upper bound criterion for `optimalSpherePackingDensity E`: if every sphere packing has
`upperPackingDensity ≤ B`, then `optimalSpherePackingDensity E ≤ B`. -/
theorem optimalSpherePackingDensity_le_of_forall {B : ℝ}
    (h : ∀ (r : ℝ) (S : Set E), IsSpherePacking r S → upperPackingDensity r S ≤ B) :
    optimalSpherePackingDensity E ≤ B := by
  rw [optimalSpherePackingDensity_def]
  refine csSup_le ⟨upperPackingDensity 1 (∅ : Set E), 1, ∅, isSpherePacking_empty_iff.mpr
    zero_lt_one, rfl⟩ ?_
  rintro _ ⟨r, S, hS, rfl⟩
  exact h r S hS

end OptimalBounds

/-! ### 2. Periodic sphere packings and exact uniform asymptotic density -/

section PeriodicAlgebraic

variable {E : Type*} [AddCommGroup E]

/-- The periodic point set `⋃ v ∈ T, (v + Λ)` generated by a finite set of translates `T` of a
`ℤ`-submodule `Λ` of `E`. -/
def periodicPointSet (Λ : Submodule ℤ E) (T : Finset E) : Set E :=
  {x : E | ∃ v ∈ T, x - v ∈ Λ}

/-- Unfolding identity for `EuclideanGeometry.periodicPointSet`. -/
theorem periodicPointSet_def (Λ : Submodule ℤ E) (T : Finset E) :
    periodicPointSet Λ T = {x : E | ∃ v ∈ T, x - v ∈ Λ} := by rfl

/-- Membership criterion for `EuclideanGeometry.periodicPointSet`. -/
@[simp]
theorem mem_periodicPointSet {Λ : Submodule ℤ E} {T : Finset E} {x : E} :
    x ∈ periodicPointSet Λ T ↔ ∃ v ∈ T, x - v ∈ Λ := by
  rw [periodicPointSet_def]
  rfl

/-- Singleton translate `{0}` yields the underlying lattice carrier `(Λ : Set E)`. -/
@[simp]
theorem periodicPointSet_singleton_zero (Λ : Submodule ℤ E) :
    periodicPointSet Λ {0} = (Λ : Set E) := by
  ext x
  simp

/-- `T : Finset E` consists of pairwise `Λ`-inequivalent coset representatives when distinct
elements of `T` lie in distinct `Λ`-cosets. -/
def IsPeriodicCosetRep (Λ : Submodule ℤ E) (T : Finset E) : Prop :=
  (T : Set E).Pairwise fun u v ↦ u - v ∉ Λ

/-- Unfolding identity for `EuclideanGeometry.IsPeriodicCosetRep`. -/
theorem isPeriodicCosetRep_def (Λ : Submodule ℤ E) (T : Finset E) :
    IsPeriodicCosetRep Λ T ↔ (T : Set E).Pairwise fun u v ↦ u - v ∉ Λ := by
  rfl

/-- Singleton `{v}` is always a `Λ`-inequivalent coset representative set. -/
theorem isPeriodicCosetRep_singleton (Λ : Submodule ℤ E) (v : E) :
    IsPeriodicCosetRep Λ {v} := by
  simp [isPeriodicCosetRep_def]

/-- Any finite translate set `T₀ : Finset E` admits a subset `T ⊆ T₀` of pairwise `Λ`-inequivalent
representatives generating the exact same `periodicPointSet`. -/
theorem exists_isPeriodicCosetRep_eq (Λ : Submodule ℤ E) (T₀ : Finset E) :
    ∃ T ⊆ T₀, IsPeriodicCosetRep Λ T ∧ periodicPointSet Λ T = periodicPointSet Λ T₀ ∧
      (T₀.Nonempty → T.Nonempty) := by
  classical
  induction T₀ using Finset.induction with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, by simp [isPeriodicCosetRep_def], rfl, id⟩
  | @insert a s ha ih =>
    obtain ⟨T, hTs, hrep, hset, _⟩ := ih
    by_cases hmem : ∃ v ∈ T, a - v ∈ Λ
    · refine ⟨T, hTs.trans (Finset.subset_insert a s), hrep, ?_, fun _ ↦ ?_⟩
      · ext x
        simp only [mem_periodicPointSet, Finset.mem_insert]
        constructor
        · rintro ⟨v, hvT, hxv⟩
          exact ⟨v, Or.inr (hTs hvT), hxv⟩
        · rintro ⟨v, rfl | hvs, hxv⟩
          · obtain ⟨w, hwT, haw⟩ := hmem
            refine ⟨w, hwT, ?_⟩
            simpa [sub_add_sub_cancel] using Λ.add_mem hxv haw
          · exact (Set.ext_iff.mp hset x).mpr ⟨v, hvs, hxv⟩
      · obtain ⟨w, hwT, -⟩ := hmem
        exact ⟨w, hwT⟩
    · refine ⟨insert a T, Finset.insert_subset_insert a hTs, ?_, ?_, fun _ ↦
        Finset.insert_nonempty a T⟩
      · rw [isPeriodicCosetRep_def] at hrep ⊢
        rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hrep, fun v hvT _ ↦ ⟨fun hav ↦ hmem ⟨v, hvT, hav⟩, fun hva ↦ hmem ⟨v, hvT, ?_⟩⟩⟩
        have hneg := Λ.neg_mem hva
        simpa [neg_sub] using hneg
      · ext x
        simp only [mem_periodicPointSet, Finset.mem_insert]
        constructor
        · rintro ⟨v, rfl | hvT, hxv⟩
          · exact ⟨v, Or.inl rfl, hxv⟩
          · exact ⟨v, Or.inr (hTs hvT), hxv⟩
        · rintro ⟨v, rfl | hvs, hxv⟩
          · exact ⟨v, Or.inl rfl, hxv⟩
          · obtain ⟨w, hwT, hxw⟩ := (Set.ext_iff.mp hset x).mpr ⟨v, hvs, hxv⟩
            exact ⟨w, Or.inr hwT, hxw⟩

end PeriodicAlgebraic

section PeriodicAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_norm_le_fundamentalDomain {ι : Type*} [Finite ι] (b : Basis ι ℝ E) :
    ∃ DF > 0, ∀ y ∈ ZSpan.fundamentalDomain b, ‖y‖ ≤ DF := by
  cases nonempty_fintype ι
  refine ⟨1 + ∑ i : ι, ‖b i‖, by positivity, fun y hy ↦ ?_⟩
  have hmem := (ZSpan.mem_fundamentalDomain b).mp hy
  have hy_eq : y = ∑ i : ι, b.repr y i • b i := (b.sum_repr y).symm
  rw [hy_eq]
  calc ‖∑ i : ι, b.repr y i • b i‖
      ≤ ∑ i : ι, ‖b.repr y i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, 1 * ‖b i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hmem i).1]
        exact mul_le_mul_of_nonneg_right (hmem i).2.le (norm_nonneg _)
    _ ≤ 1 + ∑ i : ι, ‖b i‖ := by simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma finite_lattice_closedBall (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (z : E) (B : ℝ) :
    {ℓ : Λ | (ℓ : E) ∈ closedBall z B}.Finite := by
  have : DiscreteTopology Λ.toAddSubgroup := ‹DiscreteTopology Λ›
  have hclosed : IsClosed (Λ : Set E) :=
    AddSubgroup.isClosed_of_discreteTopology (U := Λ.toAddSubgroup)
  have hc : IsCompact (closedBall z B ∩ (Λ : Set E)) :=
    (ProperSpace.isCompact_closedBall z B).inter_right hclosed
  have himg : (Subtype.val : Λ → E) '' {ℓ : Λ | (ℓ : E) ∈ closedBall z B} =
      closedBall z B ∩ (Λ : Set E) := by
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_inter_iff, SetLike.mem_coe]
    exact ⟨by rintro ⟨y, hyL, hyB, rfl⟩; exact ⟨hyB, hyL⟩,
      fun ⟨hxB, hxL⟩ ↦ ⟨x, hxL, hxB, rfl⟩⟩
  have hc_sub : IsCompact {ℓ : Λ | (ℓ : E) ∈ closedBall z B} :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg ▸ hc)
  exact hc_sub.finite_of_discrete

private lemma localPackingDensity_periodicPointSet_le_of_pos [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {T : Finset E} {r : ℝ}
    {F : Set E} (hF_fund : IsAddFundamentalDomain Λ F volume) (hF_meas : MeasurableSet F)
    {DF : ℝ} (hDF : ∀ y ∈ F, ‖y‖ ≤ DF) {M : ℝ}
    (hM_eq : M = (∑ v ∈ T, ‖v‖) + DF + r) {R : ℝ} (hR : 0 < R) (hRpM : 0 < R + M) (z : E) :
    localPackingDensity r (periodicPointSet Λ T) z R ≤
      ((T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ volume) *
        ((R + M) / R) ^ finrank ℝ E := by
  classical
  let d := finrank ℝ E
  let Mmax : ℝ := ∑ v ∈ T, ‖v‖
  have hv_le : ∀ v ∈ T, ‖v‖ ≤ Mmax := fun v hv ↦
    Finset.single_le_sum (f := fun x : E ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) hv
  have hcov_eq : ZLattice.covolume Λ volume = volume.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hF_fund
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hvolR_pos : 0 < volume.real (ball z R) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hR)).ne'
      measure_ball_lt_top.ne
  let L_hit : Finset Λ := (finite_lattice_closedBall Λ z (R + M - DF)).toFinset
  have hcell_sub_closed : ∀ ℓ ∈ L_hit, (ℓ : E) +ᵥ F ⊆ closedBall z (R + M) := by
    intro ℓ hℓ w hw
    rcases mem_vadd_set.mp hw with ⟨y, hyF, rfl⟩
    have hℓz : ‖(ℓ : E) - z‖ ≤ R + M - DF := by
      have hmem : ℓ ∈ {ℓ : Λ | (ℓ : E) ∈ closedBall z (R + M - DF)} :=
        (Set.Finite.mem_toFinset _).mp hℓ
      simpa [mem_ofPred_eq, mem_closedBall, dist_eq_norm] using hmem
    rw [vadd_eq_add, mem_closedBall, dist_eq_norm]
    have hy : ‖y‖ ≤ DF := hDF y hyF
    have htri : ‖(ℓ : E) + y - z‖ ≤ ‖(ℓ : E) - z‖ + ‖y‖ := by
      simpa [add_sub_right_comm] using norm_add_le ((ℓ : E) - z) y
    linarith
  have hhit_card :
      (L_hit.card : ℝ) * ZLattice.covolume Λ volume ≤ volume.real (ball z (R + M)) := by
    have hdisj : (L_hit : Set Λ).Pairwise
        (AEDisjoint volume on fun ℓ : Λ ↦ (ℓ : E) +ᵥ F) :=
      fun ℓ₁ _ ℓ₂ _ hne ↦ hF_fund.aedisjoint hne
    have hunion_le : volume (⋃ ℓ ∈ L_hit, ((ℓ : E) +ᵥ F)) ≤ volume (closedBall z (R + M)) :=
      measure_mono (iUnion₂_subset hcell_sub_closed)
    have hm_eq := measure_biUnion_finset₀ hdisj
      (fun ℓ _ ↦ (hF_meas.const_vadd (ℓ : E)).nullMeasurableSet)
    rw [hm_eq, (volume : Measure E).addHaar_closedBall_eq_addHaar_ball] at hunion_le
    have hterm : ∀ ℓ : Λ, volume ((ℓ : E) +ᵥ F) = volume F :=
      fun ℓ ↦ measure_vadd volume (ℓ : E) F
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul] at hunion_le
    have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne hunion_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
    change (L_hit.card : ℝ) * volume.real F ≤ volume.real (ball z (R + M)) at hreal
    rwa [← hcov_eq] at hreal
  have hcov_sub : ball z R ∩ (⋃ x ∈ periodicPointSet Λ T, ball x r) ⊆
      ⋃ v ∈ T, ⋃ ℓ ∈ L_hit, ball (v + (ℓ : E)) r := by
    rintro w ⟨hwR, hwU⟩
    obtain ⟨x, hxP, hwx⟩ := mem_iUnion₂.mp hwU
    obtain ⟨v, hvT, hxv⟩ := (mem_periodicPointSet (Λ := Λ)).mp hxP
    let ℓ : Λ := ⟨x - v, hxv⟩
    have hx_eq : x = v + (ℓ : E) := by simp [ℓ]
    rw [hx_eq] at hwx
    refine mem_biUnion hvT (mem_biUnion ?_ hwx)
    dsimp only [L_hit]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq, mem_closedBall, dist_eq_norm]
    have h1 : ‖w - z‖ < R := by simpa [dist_eq_norm] using hwR
    have h2 : ‖w - (v + (ℓ : E))‖ < r := by simpa [dist_eq_norm] using hwx
    calc ‖(ℓ : E) - z‖ = ‖(w - z) - (w - (v + (ℓ : E))) - v‖ := by abel_nf
      _ ≤ ‖w - z - (w - (v + (ℓ : E)))‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ ‖w - z‖ + ‖w - (v + (ℓ : E))‖ + ‖v‖ := by
          linarith [norm_sub_le (w - z) (w - (v + (ℓ : E)))]
      _ ≤ R + r + Mmax := by linarith [hv_le v hvT]
      _ = R + M - DF := by rw [hM_eq]; dsimp [Mmax]; ring
  rw [localPackingDensity_of_pos _ _ hR, ballCoveredVolume_def]
  have hm1 : volume (ball z R ∩ ⋃ x ∈ periodicPointSet Λ T, ball x r) ≤
      ∑ v ∈ T, ∑ ℓ ∈ L_hit, volume (ball (v + (ℓ : E)) r) :=
    (measure_mono hcov_sub).trans
      ((measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun v _ ↦ measure_biUnion_finset_le _ _))
  have hball_tr : ∀ x : E, volume (ball x r) = volume (ball (0 : E) r) := fun x ↦ by
    have hpre : (-x + ·) ⁻¹' ball (0 : E) r = ball x r := by
      ext y; simp [dist_eq_norm, add_comm]
    rw [← hpre, measure_preimage_add volume (-x)]
  simp_rw [hball_tr, Finset.sum_const, nsmul_eq_mul] at hm1
  have hfin_rhs : ((T.card : ℝ≥0∞) * ((L_hit.card : ℝ≥0∞) * volume (ball (0 : E) r))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)
  have hm_real := ENNReal.toReal_mono hfin_rhs hm1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hm_real
  have hscale : volume.real (ball z (R + M)) = ((R + M) / R) ^ d * volume.real (ball z R) := by
    simp only [measureReal_def, InnerProductSpace.volume_ball z R,
      InnerProductSpace.volume_ball z (R + M), d]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hRpM.le, div_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero d hR.ne')]
  have hcard_le : (L_hit.card : ℝ) ≤ ((R + M) / R) ^ d * volume.real (ball z R) /
      ZLattice.covolume Λ volume := by
    rw [le_div_iff₀ hcov_pos]
    linarith [hhit_card, hscale]
  calc volume.real (ball z R ∩ ⋃ x ∈ periodicPointSet Λ T, ball x r) / volume.real (ball z R)
      ≤ ((T.card : ℝ) * ((L_hit.card : ℝ) * volume.real (ball (0 : E) r))) /
          volume.real (ball z R) := div_le_div_of_nonneg_right hm_real hvolR_pos.le
    _ ≤ ((T.card : ℝ) *
          ((((R + M) / R) ^ d * volume.real (ball z R) / ZLattice.covolume Λ volume) *
          volume.real (ball (0 : E) r))) / volume.real (ball z R) := by
        gcongr
    _ = ((T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ volume) *
          ((R + M) / R) ^ finrank ℝ E := by
        dsimp only [d]
        field_simp [hvolR_pos.ne', hcov_pos.ne']

private lemma le_localPackingDensity_periodicPointSet_of_pos [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {T : Finset E} {r : ℝ}
    (hrep : IsPeriodicCosetRep Λ T) (hpack : IsSpherePacking r (periodicPointSet Λ T))
    {F : Set E} (hF_fund : IsAddFundamentalDomain Λ F volume)
    {DF : ℝ} (hDF : ∀ y ∈ F, ‖y‖ ≤ DF) {M : ℝ}
    (hM_eq : M = (∑ v ∈ T, ‖v‖) + DF + r) {R : ℝ} (hMR : M < R) (hR : 0 < R) (z : E) :
    ((T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ volume) *
        ((R - M) / R) ^ finrank ℝ E ≤
      localPackingDensity r (periodicPointSet Λ T) z R := by
  classical
  let d := finrank ℝ E
  let Mmax : ℝ := ∑ v ∈ T, ‖v‖
  have hv_le : ∀ v ∈ T, ‖v‖ ≤ Mmax := fun v hv ↦
    Finset.single_le_sum (f := fun x : E ↦ ‖x‖) (fun _ _ ↦ norm_nonneg _) hv
  have hcov_eq : ZLattice.covolume Λ volume = volume.real F :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hF_fund
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hRM : 0 < R - M := sub_pos.mpr hMR
  have hvolR_pos : 0 < volume.real (ball z R) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hR)).ne'
      measure_ball_lt_top.ne
  let L_in : Finset Λ := (finite_lattice_closedBall Λ z (R - M + DF)).toFinset
  have hmem_Lin : ∀ ℓ : Λ, (((ℓ : E) +ᵥ F) ∩ ball z (R - M)).Nonempty → ℓ ∈ L_in := by
    rintro ℓ ⟨w, hwF, hwB⟩
    rcases mem_vadd_set.mp hwF with ⟨y, hyF, rfl⟩
    dsimp only [L_in]
    rw [Set.Finite.mem_toFinset, mem_ofPred_eq, mem_closedBall, dist_eq_norm]
    have hw1 : ‖(ℓ : E) + y - z‖ < R - M := by simpa [vadd_eq_add, dist_eq_norm] using hwB
    have hy1 : ‖y‖ ≤ DF := hDF y hyF
    have htri : ‖(ℓ : E) - z‖ ≤ ‖(ℓ : E) + y - z‖ + ‖y‖ := by
      calc ‖(ℓ : E) - z‖ = ‖((ℓ : E) + y - z) - y‖ := by abel_nf
        _ ≤ ‖(ℓ : E) + y - z‖ + ‖y‖ := norm_sub_le _ _
    linarith
  let L_sub : Finset Λ := L_in.filter fun ℓ ↦ ∀ v ∈ T, ball (v + (ℓ : E)) r ⊆ ball z R
  have hmem_Lsub : ∀ ℓ : Λ, (((ℓ : E) +ᵥ F) ∩ ball z (R - M)).Nonempty → ℓ ∈ L_sub := by
    intro ℓ hne
    refine Finset.mem_filter.mpr ⟨hmem_Lin ℓ hne, fun v hv w hw ↦ ?_⟩
    rcases hne with ⟨u, huF, huB⟩
    rcases mem_vadd_set.mp huF with ⟨y, hyF, rfl⟩
    rw [mem_ball, dist_eq_norm] at hw huB ⊢
    rw [vadd_eq_add] at huB
    have hy1 : ‖y‖ ≤ DF := hDF y hyF
    have hv1 : ‖v‖ ≤ Mmax := hv_le v hv
    calc ‖w - z‖ = ‖(w - (v + (ℓ : E))) + v + ((ℓ : E) + y - z) - y‖ := by abel_nf
      _ ≤ ‖w - (v + (ℓ : E)) + v + ((ℓ : E) + y - z)‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ ‖w - (v + (ℓ : E)) + v‖ + ‖(ℓ : E) + y - z‖ + ‖y‖ := by
          linarith [norm_add_le (w - (v + (ℓ : E)) + v) ((ℓ : E) + y - z)]
      _ ≤ ‖w - (v + (ℓ : E))‖ + ‖v‖ + ‖(ℓ : E) + y - z‖ + ‖y‖ := by
          linarith [norm_add_le (w - (v + (ℓ : E))) v]
      _ < r + Mmax + (R - M) + DF := by linarith
      _ = R := by rw [hM_eq]; dsimp [Mmax]; ring
  have hae_cover : ball z (R - M) ≤ᵐ[volume] ⋃ ℓ ∈ L_sub, ((ℓ : E) +ᵥ F) := by
    filter_upwards [hF_fund.ae_covers] with w ⟨g, hg⟩ hwB
    have hw_mem : w ∈ ((-g : Λ) : E) +ᵥ F := by
      refine ⟨(g : E) + w, hg, ?_⟩
      simp [vadd_eq_add]
    exact mem_biUnion (hmem_Lsub (-g) ⟨w, hw_mem, hwB⟩) hw_mem
  have hsub_card :
      volume.real (ball z (R - M)) ≤ (L_sub.card : ℝ) * ZLattice.covolume Λ volume := by
    have hm := (measure_mono_ae hae_cover).trans (measure_biUnion_finset_le L_sub _)
    have hterm : ∀ ℓ : Λ, volume ((ℓ : E) +ᵥ F) = volume F :=
      fun ℓ ↦ measure_vadd volume (ℓ : E) F
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul] at hm
    have hF_lt_top : volume F < ⊤ := by
      have hsub_ball : F ⊆ closedBall 0 DF := fun y hy ↦ by
        simpa [mem_closedBall_zero_iff] using hDF y hy
      exact (measure_mono hsub_ball).trans_lt measure_closedBall_lt_top
    have hm_real := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF_lt_top.ne) hm
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hm_real
    change volume.real (ball z (R - M)) ≤ (L_sub.card : ℝ) * volume.real F at hm_real
    rwa [← hcov_eq] at hm_real
  rw [localPackingDensity_of_pos _ _ hR, ballCoveredVolume_def]
  let P_pairs : Finset (E × Λ) := T ×ˢ L_sub
  have hsub_in : (⋃ p ∈ P_pairs, ball (p.1 + (p.2 : E)) r) ⊆
      ball z R ∩ ⋃ x ∈ periodicPointSet Λ T, ball x r := by
    refine iUnion₂_subset fun p hp ↦ subset_inter ?_ ?_
    · obtain ⟨hvT, hℓS⟩ := Finset.mem_product.mp hp
      exact (Finset.mem_filter.mp hℓS).2 p.1 hvT
    · obtain ⟨hvT, -⟩ := Finset.mem_product.mp hp
      exact subset_biUnion_of_mem (u := fun x ↦ ball x r) (x := p.1 + (p.2 : E))
        ((mem_periodicPointSet (Λ := Λ)).mpr ⟨p.1, hvT, by simp⟩)
  have hp_disj : (P_pairs : Set (E × Λ)).PairwiseDisjoint fun p ↦ ball (p.1 + (p.2 : E)) r := by
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨hv₁, -⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hv₂, -⟩ := Finset.mem_product.mp hp₂
    have hne_pt : p₁.1 + (p₁.2 : E) ≠ p₂.1 + (p₂.2 : E) := by
      intro heq
      by_cases hv_eq : p₁.1 = p₂.1
      · apply hne
        ext
        · exact hv_eq
        · exact add_left_cancel (hv_eq ▸ heq)
      · have hdiff : p₁.1 - p₂.1 = (p₂.2 : E) - (p₁.2 : E) := by
          calc p₁.1 - p₂.1 = (p₁.1 + (p₁.2 : E)) - p₂.1 - (p₁.2 : E) := by abel
            _ = (p₂.1 + (p₂.2 : E)) - p₂.1 - (p₁.2 : E) := by rw [heq]
            _ = (p₂.2 : E) - (p₁.2 : E) := by abel
        exact (isPeriodicCosetRep_def Λ T).mp hrep hv₁ hv₂ hv_eq
          (hdiff ▸ Λ.sub_mem p₂.2.2 p₁.2.2)
    refine Metric.ball_disjoint_ball ?_
    have := hpack.dist_le
      ((mem_periodicPointSet (Λ := Λ)).mpr ⟨p₁.1, hv₁, by simp⟩)
      ((mem_periodicPointSet (Λ := Λ)).mpr ⟨p₂.1, hv₂, by simp⟩) hne_pt
    linarith
  have hm_lo : volume (⋃ p ∈ P_pairs, ball (p.1 + (p.2 : E)) r) ≤
      volume (ball z R ∩ ⋃ x ∈ periodicPointSet Λ T, ball x r) := measure_mono hsub_in
  rw [measure_biUnion_finset hp_disj (fun _ _ ↦ measurableSet_ball)] at hm_lo
  have hball_tr : ∀ x : E, volume (ball x r) = volume (ball (0 : E) r) := fun x ↦ by
    have hpre : (-x + ·) ⁻¹' ball (0 : E) r = ball x r := by
      ext y; simp [dist_eq_norm, add_comm]
    rw [← hpre, measure_preimage_add volume (-x)]
  have hsum_eq : (∑ p ∈ P_pairs, volume (ball (p.1 + (p.2 : E)) r)) =
      ((T.card * L_sub.card : ℕ) : ℝ≥0∞) * volume (ball (0 : E) r) := by
    simp [hball_tr, P_pairs]
  rw [hsum_eq] at hm_lo
  have hinter_ne_top : volume (ball z R ∩ ⋃ x ∈ periodicPointSet Λ T, ball x r) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hm_real := ENNReal.toReal_mono hinter_ne_top hm_lo
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_mul,
    ← measureReal_def] at hm_real
  have hscale : volume.real (ball z (R - M)) = ((R - M) / R) ^ d * volume.real (ball z R) := by
    simp only [measureReal_def, InnerProductSpace.volume_ball z R,
      InnerProductSpace.volume_ball z (R - M), d]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hRM.le, div_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero d hR.ne')]
  have hcard_ge : ((R - M) / R) ^ d * volume.real (ball z R) / ZLattice.covolume Λ volume ≤
      (L_sub.card : ℝ) := by
    rw [div_le_iff₀ hcov_pos]
    linarith [hsub_card, hscale]
  calc ((T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ volume) *
        ((R - M) / R) ^ finrank ℝ E
      = ((T.card : ℝ) *
          (((R - M) / R) ^ d * volume.real (ball z R) / ZLattice.covolume Λ volume) *
          volume.real (ball (0 : E) r)) / volume.real (ball z R) := by
        dsimp only [d]
        field_simp [hvolR_pos.ne', hcov_pos.ne']
    _ ≤ ((T.card : ℝ) * (L_sub.card : ℝ) * volume.real (ball (0 : E) r)) /
          volume.real (ball z R) := by
        gcongr
    _ ≤ volume.real (ball z R ∩ ⋃ x ∈ periodicPointSet Λ T, ball x r) /
          volume.real (ball z R) := div_le_div_of_nonneg_right hm_real hvolR_pos.le

/-- For a full lattice `Λ` in a nontrivial inner product space `E`, any periodic sphere packing
`periodicPointSet Λ T` with `IsPeriodicCosetRep Λ T` has `localPackingDensity` converging uniformly
in the window center `z : E` as `R → ∞` to
`T.card * volume.real (ball 0 r) / ZLattice.covolume Λ`. -/
theorem tendsto_localPackingDensity_periodicPointSet_uniform [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {T : Finset E} {r : ℝ}
    (hrep : IsPeriodicCosetRep Λ T) (hpack : IsSpherePacking r (periodicPointSet Λ T)) :
    Tendsto (fun R : ℝ ↦ ⨆ z : E,
      |localPackingDensity r (periodicPointSet Λ T) z R -
        (T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ|) atTop (𝓝 0) := by
  have hr : 0 < r := hpack.pos
  let d := finrank ℝ E
  let bℤ := Free.chooseBasis ℤ Λ
  let bℝ := bℤ.ofZLatticeBasis ℝ Λ
  let F := ZSpan.fundamentalDomain bℝ
  have hF_fund : IsAddFundamentalDomain Λ F volume := ZLattice.isAddFundamentalDomain bℤ volume
  have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet bℝ
  obtain ⟨DF, hDF_pos, hDF⟩ := exists_norm_le_fundamentalDomain bℝ
  have hMmax_nonneg : 0 ≤ ∑ v ∈ T, ‖v‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M : ℝ := (∑ v ∈ T, ‖v‖) + DF + r
  have hM_pos : 0 < M := by linarith
  let ρ₀ := (T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ
  have htend_plus : Tendsto (fun R : ℝ ↦ ρ₀ * (((R + M) / R) ^ d - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ 1 + M * R⁻¹) atTop (𝓝 (1 + M * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simp only [mul_zero, add_zero] at h1
    have h2 : (fun R : ℝ ↦ (R + M) / R) =ᶠ[atTop] fun R : ℝ ↦ 1 + M * R⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with R hR
      field_simp [hR.ne']
    have hpow := ((h1.congr' h2.symm).pow d).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (tendsto_const_nhds (x := ρ₀)).mul hpow
  have htend_minus : Tendsto (fun R : ℝ ↦ ρ₀ * (1 - ((R - M) / R) ^ d)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ 1 - M * R⁻¹) atTop (𝓝 (1 - M * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simp only [mul_zero, sub_zero] at h1
    have h2 : (fun R : ℝ ↦ (R - M) / R) =ᶠ[atTop] fun R : ℝ ↦ 1 - M * R⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with R hR
      field_simp [hR.ne']
    have hpow := (tendsto_const_nhds (x := (1 : ℝ))).sub ((h1.congr' h2.symm).pow d)
    simpa using (tendsto_const_nhds (x := ρ₀)).mul hpow
  refine squeeze_zero' (Eventually.of_forall fun R ↦ Real.iSup_nonneg fun z ↦ abs_nonneg _) ?_
    (by simpa using htend_plus.max htend_minus)
  filter_upwards [eventually_gt_atTop M] with R hMR
  have hR : 0 < R := hM_pos.trans hMR
  have hRpM : 0 < R + M := by linarith
  refine ciSup_le fun z ↦ ?_
  have hlo : ρ₀ * ((R - M) / R) ^ d ≤ localPackingDensity r (periodicPointSet Λ T) z R :=
    le_localPackingDensity_periodicPointSet_of_pos Λ hrep hpack hF_fund hDF rfl hMR hR z
  have hhi : localPackingDensity r (periodicPointSet Λ T) z R ≤ ρ₀ * ((R + M) / R) ^ d :=
    localPackingDensity_periodicPointSet_le_of_pos Λ hF_fund hF_meas hDF rfl hR hRpM z
  rw [abs_le]
  constructor
  · have hm_le := le_max_right (ρ₀ * (((R + M) / R) ^ d - 1)) (ρ₀ * (1 - ((R - M) / R) ^ d))
    dsimp only [ρ₀] at hlo hhi hm_le ⊢
    linarith
  · have hm_le := le_max_left (ρ₀ * (((R + M) / R) ^ d - 1)) (ρ₀ * (1 - ((R - M) / R) ^ d))
    dsimp only [ρ₀] at hlo hhi hm_le ⊢
    linarith

/-- Exact `upperPackingDensity` formula for any periodic sphere packing `periodicPointSet Λ T`
with pairwise `Λ`-inequivalent coset shifts `T`. -/
theorem upperPackingDensity_periodicPointSet [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {T : Finset E} {r : ℝ}
    (hrep : IsPeriodicCosetRep Λ T) (hpack : IsSpherePacking r (periodicPointSet Λ T)) :
    upperPackingDensity r (periodicPointSet Λ T) =
      (T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ := by
  let ρ₀ := (T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ
  have hunif := tendsto_localPackingDensity_periodicPointSet_uniform Λ hrep hpack
  have htend : Tendsto (fun R : ℝ ↦ ⨆ z : E, localPackingDensity r (periodicPointSet Λ T) z R)
      atTop (𝓝 ρ₀) := by
    rw [Metric.tendsto_nhds] at hunif ⊢
    intro ε hε
    filter_upwards [hunif (ε / 2) (half_pos hε)] with R hR
    rw [Real.dist_eq, sub_zero] at hR
    have hsup_lt : (⨆ z : E, |localPackingDensity r (periodicPointSet Λ T) z R - ρ₀|) < ε / 2 :=
      (le_abs_self _).trans_lt hR
    have hb : BddAbove (range fun z : E ↦
        |localPackingDensity r (periodicPointSet Λ T) z R - ρ₀|) := by
      refine ⟨1 + |ρ₀|, ?_⟩
      rintro _ ⟨z, rfl⟩
      have h0 := localPackingDensity_nonneg r (periodicPointSet Λ T) z R
      have h1 := localPackingDensity_le_one r (periodicPointSet Λ T) z R
      have ha : |localPackingDensity r (periodicPointSet Λ T) z R| ≤ 1 := by
        rw [abs_of_nonneg h0]; exact h1
      exact (abs_sub _ _).trans (by linarith)
    have hz_all : ∀ z : E, |localPackingDensity r (periodicPointSet Λ T) z R - ρ₀| < ε / 2 :=
      fun z ↦ (le_ciSup hb z).trans_lt hsup_lt
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h0 := (abs_lt.mp (hz_all 0)).1
      have hle := le_ciSup (bddAbove_localPackingDensity r (periodicPointSet Λ T) R) 0
      linarith
    · have hle : (⨆ z : E, localPackingDensity r (periodicPointSet Λ T) z R) ≤ ρ₀ + ε / 2 :=
        ciSup_le fun z ↦ by linarith [(abs_lt.mp (hz_all z)).2]
      linarith
  rw [upperPackingDensity_def]
  exact htend.limsup_eq

/-- Exact `centeredUpperPackingDensity` formula for any periodic sphere packing
`periodicPointSet Λ T` with pairwise `Λ`-inequivalent coset shifts `T`. -/
theorem centeredUpperPackingDensity_periodicPointSet [Nontrivial E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {T : Finset E} {r : ℝ}
    (hrep : IsPeriodicCosetRep Λ T) (hpack : IsSpherePacking r (periodicPointSet Λ T)) :
    centeredUpperPackingDensity r (periodicPointSet Λ T) =
      (T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ := by
  let ρ₀ := (T.card : ℝ) * volume.real (ball (0 : E) r) / ZLattice.covolume Λ
  have hunif := tendsto_localPackingDensity_periodicPointSet_uniform Λ hrep hpack
  have htend : Tendsto (fun R : ℝ ↦ localPackingDensity r (periodicPointSet Λ T) 0 R)
      atTop (𝓝 ρ₀) := by
    rw [Metric.tendsto_nhds] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with R hR
    rw [Real.dist_eq, sub_zero] at hR
    have hsup_lt : (⨆ z : E, |localPackingDensity r (periodicPointSet Λ T) z R - ρ₀|) < ε :=
      (le_abs_self _).trans_lt hR
    have hb : BddAbove (range fun z : E ↦
        |localPackingDensity r (periodicPointSet Λ T) z R - ρ₀|) := by
      refine ⟨1 + |ρ₀|, ?_⟩
      rintro _ ⟨z, rfl⟩
      have h0 := localPackingDensity_nonneg r (periodicPointSet Λ T) z R
      have h1 := localPackingDensity_le_one r (periodicPointSet Λ T) z R
      have ha : |localPackingDensity r (periodicPointSet Λ T) z R| ≤ 1 := by
        rw [abs_of_nonneg h0]; exact h1
      exact (abs_sub _ _).trans (by linarith)
    rw [Real.dist_eq]
    exact (le_ciSup hb 0).trans_lt hsup_lt
  rw [centeredUpperPackingDensity_def]
  exact htend.limsup_eq

end PeriodicAsymptotics

/-! ### 3. Canonical isometric realization of the Leech lattice in `EuclideanSpace ℝ (Fin 24)` -/

section EuclideanLeechLattice

private noncomputable def leechOrthonormalVec (i : Fin 24) :
    TauCeti.leechLattice.RealModelSpace TauCeti.isPosDef_leechLattice :=
  (√2 : ℝ) • TauCeti.leechLattice.realModelMap TauCeti.isPosDef_leechLattice (Pi.single i 1)

private theorem orthonormal_leechOrthonormalVec :
    Orthonormal ℝ leechOrthonormalVec := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [leechOrthonormalVec, real_inner_smul_left, real_inner_smul_right,
    TauCeti.IntegralLattice.inner_realModelMap, TauCeti.leechLattice_form,
    TauCeti.ConstructionA.form_apply]
  have hsq : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hdot : Pi.single i (1 : ℚ) ⬝ᵥ Pi.single j (1 : ℚ) = if i = j then 1 else 0 := by
    rw [single_dotProduct]
    simp [Pi.single_apply]
  rw [hdot]
  split_ifs <;> simp [← mul_assoc, hsq]

private noncomputable def leechOrthonormalBasis :
    OrthonormalBasis (Fin 24) ℝ
      (TauCeti.leechLattice.RealModelSpace TauCeti.isPosDef_leechLattice) :=
  (basisOfOrthonormalOfCardEqFinrank orthonormal_leechOrthonormalVec
    (by rw [TauCeti.IntegralLattice.RealModelSpace.finrank_eq, TauCeti.finrank_leechLattice,
      Fintype.card_fin])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_leechOrthonormalVec)

/-- Canonical linear isometry equivalence from the real model space of `TauCeti.leechLattice` onto
`EuclideanSpace ℝ (Fin 24)`, sending `realModelMap q` to `i ↦ q_i / √2`. -/
noncomputable def leechRealSpaceEquiv :
    TauCeti.leechLattice.RealModelSpace TauCeti.isPosDef_leechLattice ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 24) :=
  leechOrthonormalBasis.repr

/-- Coordinate formula for `leechRealSpaceEquiv` on rational vectors embedded via `realModelMap`. -/
@[simp]
theorem leechRealSpaceEquiv_realModelMap (q : Fin 24 → ℚ) (i : Fin 24) :
    leechRealSpaceEquiv
      (TauCeti.leechLattice.realModelMap TauCeti.isPosDef_leechLattice q) i =
      (q i : ℝ) / √2 := by
  have hrepr : leechRealSpaceEquiv
      (TauCeti.leechLattice.realModelMap TauCeti.isPosDef_leechLattice q) i =
      ⟪leechOrthonormalVec i,
        TauCeti.leechLattice.realModelMap TauCeti.isPosDef_leechLattice q⟫ := by
    change leechOrthonormalBasis.repr _ i = _
    rw [OrthonormalBasis.repr_apply_apply]
    simp [leechOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  rw [hrepr, leechOrthonormalVec, real_inner_smul_left,
    TauCeti.IntegralLattice.inner_realModelMap, TauCeti.leechLattice_form,
    TauCeti.ConstructionA.form_apply, single_dotProduct, one_mul, Rat.cast_div]
  push_cast
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]
  rw [hsq, mul_comm]

/-- Canonical Euclidean realization of the Leech lattice in `EuclideanSpace ℝ (Fin 24)`. -/
noncomputable def leechEuclideanLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 24)) :=
  ZLattice.comap ℝ (TauCeti.leechLattice.realModel TauCeti.isPosDef_leechLattice)
    leechRealSpaceEquiv.symm.toLinearEquiv.toLinearMap

/-- Unfolding identity for `EuclideanGeometry.leechEuclideanLattice`. -/
theorem leechEuclideanLattice_def :
    leechEuclideanLattice =
      ZLattice.comap ℝ (TauCeti.leechLattice.realModel TauCeti.isPosDef_leechLattice)
        leechRealSpaceEquiv.symm.toLinearEquiv.toLinearMap := by rfl

/-- `leechEuclideanLattice` carries the induced discrete topology. -/
noncomputable instance instDiscreteTopologyLeechEuclideanLattice :
    DiscreteTopology leechEuclideanLattice :=
  inferInstanceAs (DiscreteTopology
    (ZLattice.comap ℝ (TauCeti.leechLattice.realModel TauCeti.isPosDef_leechLattice)
      leechRealSpaceEquiv.symm.toLinearEquiv.toLinearMap))

/-- `leechEuclideanLattice` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin 24)`. -/
noncomputable instance instIsZLatticeLeechEuclideanLattice :
    IsZLattice ℝ leechEuclideanLattice :=
  inferInstanceAs (IsZLattice ℝ
    (ZLattice.comap ℝ (TauCeti.leechLattice.realModel TauCeti.isPosDef_leechLattice)
      leechRealSpaceEquiv.symm.toLinearEquiv.toLinearMap))

/-- Explicit rational-coordinate membership criterion for `leechEuclideanLattice`. -/
theorem mem_leechEuclideanLattice_iff {x : EuclideanSpace ℝ (Fin 24)} :
    x ∈ leechEuclideanLattice ↔
      ∃ q ∈ TauCeti.leechLattice.carrier, ∀ i : Fin 24, x i = (q i : ℝ) / √2 := by
  rw [leechEuclideanLattice_def, ZLattice.mem_comap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, TauCeti.IntegralLattice.mem_realModel_iff]
  constructor
  · rintro ⟨q, hq, hsymm⟩
    refine ⟨q, hq, fun i ↦ ?_⟩
    have hx : x = leechRealSpaceEquiv
        (TauCeti.leechLattice.realModelMap TauCeti.isPosDef_leechLattice q) := by
      simpa using (congrArg leechRealSpaceEquiv hsymm).symm
    rw [hx, leechRealSpaceEquiv_realModelMap]
  · rintro ⟨q, hq, hcoord⟩
    refine ⟨q, hq, ?_⟩
    apply leechRealSpaceEquiv.injective
    ext i
    rw [leechRealSpaceEquiv.apply_symm_apply, leechRealSpaceEquiv_realModelMap, hcoord i]

/-- `leechEuclideanLattice` is an even `ℤ`-lattice (`∀ x ∈ Λ, ‖x‖² ∈ 2ℤ`). -/
theorem isEven_leechEuclideanLattice : ZLattice.IsEven leechEuclideanLattice := by
  rw [leechEuclideanLattice_def, ZLattice.isEven_comap_iff,
    TauCeti.IntegralLattice.isEven_realModel_iff]
  exact TauCeti.isEven_leechLattice

/-- `leechEuclideanLattice` is unimodular (`leechEuclideanLattice = ZLattice.dual ...`). -/
theorem isUnimodular_leechEuclideanLattice : ZLattice.IsUnimodular leechEuclideanLattice := by
  rw [leechEuclideanLattice_def, ZLattice.isUnimodular_comap_iff,
    TauCeti.IntegralLattice.isUnimodular_realModel_iff]
  exact TauCeti.isUnimodular_leechLattice

/-- `leechEuclideanLattice` has covolume `1`. -/
@[simp]
theorem covolume_leechEuclideanLattice : ZLattice.covolume leechEuclideanLattice = 1 :=
  isUnimodular_leechEuclideanLattice.covolume_eq_one

/-- Every nonzero vector in `leechEuclideanLattice` has squared Euclidean norm at least `4`
(in particular `leechEuclideanLattice` is rootless). -/
theorem four_le_norm_sq_leechEuclideanLattice {x : EuclideanSpace ℝ (Fin 24)}
    (hx : x ∈ leechEuclideanLattice) (hx0 : x ≠ 0) : 4 ≤ ‖x‖ ^ 2 := by
  obtain ⟨q, hq, hcoord⟩ := mem_leechEuclideanLattice_iff.mp hx
  have hq0 : q ≠ 0 := by
    intro h0
    apply hx0
    ext i
    simp [hcoord i, h0]
  have hq4 : (4 : ℚ) ≤ TauCeti.leechLattice.norm q :=
    TauCeti.four_le_norm_leechLattice hq hq0
  have hnorm : ‖x‖ ^ 2 = (TauCeti.leechLattice.norm q : ℝ) := by
    have hx_eq : x = leechRealSpaceEquiv
        (TauCeti.leechLattice.realModelMap TauCeti.isPosDef_leechLattice q) := by
      ext i
      rw [hcoord i, leechRealSpaceEquiv_realModelMap]
    rw [hx_eq, leechRealSpaceEquiv.norm_map, TauCeti.IntegralLattice.norm_sq_realModelMap]
  rw [hnorm]
  exact_mod_cast hq4

/-- `leechEuclideanLattice` is a unit-radius congruent sphere packing in
`EuclideanSpace ℝ (Fin 24)`. -/
theorem isSpherePacking_leechEuclideanLattice :
    IsSpherePacking 1 (leechEuclideanLattice : Set (EuclideanSpace ℝ (Fin 24))) := by
  rw [isSpherePacking_iff]
  refine ⟨zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
  dsimp only
  rw [dist_eq_norm, mul_one]
  have h4 : 4 ≤ ‖x - y‖ ^ 2 :=
    four_le_norm_sq_leechEuclideanLattice (leechEuclideanLattice.sub_mem hx hy)
      (sub_ne_zero.mpr hxy)
  nlinarith [norm_nonneg (x - y)]

/-- Volume of the unit open ball in `EuclideanSpace ℝ (Fin 24)` equals `π ^ 12 / 12!`. -/
theorem volume_real_unitBall_fin24 :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 24)) 1) = Real.pi ^ 12 / (12 ! : ℝ) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 24)) = 2 * 12 := by
    rw [finrank_euclideanSpace_fin]
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even hdim, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Exact `upperPackingDensity` of the unit-radius Leech lattice packing in `ℝ^24`:
`upperPackingDensity 1 leechEuclideanLattice = π ^ 12 / 12!`. -/
theorem upperPackingDensity_leechEuclideanLattice :
    upperPackingDensity 1 (leechEuclideanLattice : Set (EuclideanSpace ℝ (Fin 24))) =
      Real.pi ^ 12 / (12 ! : ℝ) := by
  rw [← periodicPointSet_singleton_zero,
    upperPackingDensity_periodicPointSet leechEuclideanLattice
      (isPeriodicCosetRep_singleton _ 0)
      (by simpa using isSpherePacking_leechEuclideanLattice),
    Finset.card_singleton, Nat.cast_one, one_mul, covolume_leechEuclideanLattice, div_one,
    volume_real_unitBall_fin24]

/-- Exact `centeredUpperPackingDensity` of the unit-radius Leech lattice packing in `ℝ^24`:
`centeredUpperPackingDensity 1 leechEuclideanLattice = π ^ 12 / 12!`. -/
theorem centeredUpperPackingDensity_leechEuclideanLattice :
    centeredUpperPackingDensity 1 (leechEuclideanLattice : Set (EuclideanSpace ℝ (Fin 24))) =
      Real.pi ^ 12 / (12 ! : ℝ) := by
  rw [← periodicPointSet_singleton_zero,
    centeredUpperPackingDensity_periodicPointSet leechEuclideanLattice
      (isPeriodicCosetRep_singleton _ 0)
      (by simpa using isSpherePacking_leechEuclideanLattice),
    Finset.card_singleton, Nat.cast_one, one_mul, covolume_leechEuclideanLattice, div_one,
    volume_real_unitBall_fin24]

end EuclideanLeechLattice

end EuclideanGeometry
