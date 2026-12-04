module

public import PaperLib.NumericalAnalysis.PolyhedralFEM.FractionalSobolev

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic Homothetic Ball-Averaging and Mesh-Uniform Telescoping Trace Bounds

Develops the dyadic homothetic ball-averaging operators interpolating from a boundary face point
`z` to an interior cell ball center `xK` on a three-dimensional polyhedral mesh, together with a
mesh-uniform telescoping $H^\sigma(K)$ ($\sigma \in (1/2, 1)$) face trace estimate under standard
Lean axioms.

## Main definitions

* `PaperLib.NumericalAnalysis.FiniteElement.dyadicTraceBallAvg`: dyadic homothetic ball average
  interpolating between the inscribed ball `Metric.ball xK rB` at level `0` and the boundary
  point `z` as `j → ∞`.

## Main results

* `PaperLib.NumericalAnalysis.FiniteElement.dyadicTraceBallAvg_zero`: at level `0`,
  `dyadicTraceBallAvg` agrees with the zero-order averaged Taylor polynomial `ballAvgTaylorPoly 0`.
* `PaperLib.NumericalAnalysis.FiniteElement.continuousOn_dyadicTraceBallAvg`: continuity of
  `dyadicTraceBallAvg` along every cell face for `ContDiff ℝ 1` functions.
* `PaperLib.NumericalAnalysis.FiniteElement.exists_nat_abs_sub_dyadicTraceBallAvg_le`: uniform
  pointwise convergence of `dyadicTraceBallAvg` to `u` along a cell face.
* `PaperLib.NumericalAnalysis.FiniteElement.exists_dyadicTraceBallAvg_telescoping_le`:
  mesh-uniform telescoping $H^\sigma(K)$ ($\sigma \in (1/2, 1)$) face trace estimate for
  `dyadicTraceBallAvg`.

## References

* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  I: xviii+500 pp., Vol. II: xiv+575, Chapter 3 (Fubini's theorem) and Chapter 4 (Lebesgue spaces),
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of
  functions*][lawrenceronald2025] (2025), CRC Press, Chapters 1, 4, and 5,
  doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module NumericalAnalysis.PolyhedralFEM Set
  TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis.FiniteElement

private lemma integrableOn_ball_of_continuous (x₀ : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball x₀ r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
    ball_subset_closedBall

private lemma integrable_prod_restrict_of_ball
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 3))} {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} {r₁ r₂ : ℝ}
    (hA₁ : A₁ ⊆ Metric.closedBall x₁ r₁) (hA₂ : A₂ ⊆ Metric.closedBall x₂ r₂)
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g) :
    Integrable g ((volume.restrict A₁).prod (volume.restrict A₂)) := by
  rw [Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact
    ((isCompact_closedBall x₁ r₁).prod (isCompact_closedBall x₂ r₂))).mono_set
    (Set.prod_mono hA₁ hA₂)

private lemma sq_integral_le_measureReal_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ := by
  by_cases hμ : μ.real Set.univ = 0
  · have hμ0 : μ Set.univ = 0 := by
      rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hμ
      exact hμ.resolve_right (measure_ne_top μ Set.univ)
    simp [Measure.measure_univ_eq_zero.mp hμ0]
  · have hμ_pos : 0 < μ.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
    let c : ℝ := (μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ
    have hnonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x) ^ 2 - (2 * c) * f x + c ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x ↦ (f x) ^ 2 - (2 * c) * f x) μ :=
      hf2.sub (hf1.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
      smul_eq_mul] at hnonneg
    have hmul := mul_le_mul_of_nonneg_left hnonneg hμ_pos.le
    have hc_mul : μ.real Set.univ * c = ∫ x, f x ∂μ := by dsimp [c]; field_simp [hμ_pos.ne']
    nlinarith

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (MeasureTheory.integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
    (sub_le_self 1 (pow_nonneg hq0 N))

private lemma half_pow_rpow_eq (j : ℕ) (c : ℝ) : ((1 / 2 : ℝ) ^ j) ^ c = ((1 / 2 : ℝ) ^ c) ^ j := by
  rw [← Real.rpow_natCast (1 / 2 : ℝ) j, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((1 / 2 : ℝ) ^ c) j, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private lemma rpow_sub_three_div_six {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    x ^ (3 + 2 * σ) * (x ^ 3 * x ^ 3)⁻¹ = x ^ (2 * σ - 3) := by
  have h6 : x ^ 3 * x ^ 3 = x ^ (6 : ℝ) := by
    rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx]; norm_num
  rw [h6, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; congr 1; ring

private lemma rpow_sub_three_mul_sq {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    x ^ (2 * σ - 3) * x ^ 2 = x ^ (2 * σ - 1) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; congr 1; ring

private abbrev dyadicCenter (xK : EuclideanSpace ℝ (Fin 3)) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - (1 / 2 : ℝ) ^ j) • z + (1 / 2 : ℝ) ^ j • xK

private abbrev dyadicRadius (rB : ℝ) (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j * rB

private abbrev dyadicBall (xK : EuclideanSpace ℝ (Fin 3)) (rB : ℝ) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball (dyadicCenter xK j z) (dyadicRadius rB j)

/-- Dyadic homothetic ball average of `u` at level `j` centered at the convex combination
`(1 - (1 / 2 : ℝ) ^ j) • z + (1 / 2 : ℝ) ^ j • xK` with radius `(1 / 2 : ℝ) ^ j * rB`. -/
def dyadicTraceBallAvg (xK : EuclideanSpace ℝ (Fin 3)) (rB : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (j : ℕ) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let B := Metric.ball ((1 - (1 / 2 : ℝ) ^ j) • z + (1 / 2 : ℝ) ^ j • xK)
    ((1 / 2 : ℝ) ^ j * rB)
  (volume.real B)⁻¹ * ∫ w in B, u w

private lemma dyadicTraceBallAvg_eq (xK : EuclideanSpace ℝ (Fin 3)) (rB : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (j : ℕ) (z : EuclideanSpace ℝ (Fin 3)) :
    dyadicTraceBallAvg xK rB u j z =
      (volume.real (dyadicBall xK rB j z))⁻¹ * ∫ w in dyadicBall xK rB j z, u w := rfl

/-- At level `0`, `dyadicTraceBallAvg` agrees with the zero-order averaged Taylor polynomial
`ballAvgTaylorPoly 0 xK rB u z`. -/
@[simp]
theorem dyadicTraceBallAvg_zero (xK : EuclideanSpace ℝ (Fin 3)) (rB : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    dyadicTraceBallAvg xK rB u 0 z = ballAvgTaylorPoly 0 xK rB u z := by
  dsimp only [dyadicTraceBallAvg]
  rw [ballAvgTaylorPoly_def]
  simp only [pow_zero, sub_self, zero_smul, one_smul, zero_add, one_mul,
    Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    iteratedFDeriv_zero_apply]

private lemma dyadicRadius_pos {rB : ℝ} (hrB : 0 < rB) (j : ℕ) : 0 < dyadicRadius rB j := by
  dsimp [dyadicRadius]; positivity

private lemma volume_real_dyadicBall (xK : EuclideanSpace ℝ (Fin 3)) {rB : ℝ} (hrB : 0 < rB)
    (j : ℕ) (z : EuclideanSpace ℝ (Fin 3)) :
    volume.real (dyadicBall xK rB j z) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * rB ^ 3 *
        ((1 / 2 : ℝ) ^ j) ^ 3 := by
  dsimp [dyadicBall]
  rw [Measure.real_def,
    Measure.addHaar_ball volume (dyadicCenter xK j z) (dyadicRadius_pos hrB j).le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (dyadicRadius_pos hrB j).le 3), ← Measure.real_def, mul_comm]
  dsimp [dyadicRadius]; ring

private lemma volume_real_dyadicBall_pos (xK : EuclideanSpace ℝ (Fin 3)) {rB : ℝ} (hrB : 0 < rB)
    (j : ℕ) (z : EuclideanSpace ℝ (Fin 3)) : 0 < volume.real (dyadicBall xK rB j z) := by
  have hω₃ : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  rw [volume_real_dyadicBall xK hrB j z]; positivity

private lemma dyadicBall_subset_cell {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : PolyhedralMesh 3 Ω) {K : M.Cell} {xK : EuclideanSpace ℝ (Fin 3)} {rB : ℝ}
    (hball : Metric.ball xK rB ⊆ M.cell K) {e : M.Face} (he : e ∈ M.cellFaces K)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ M.face e) (j : ℕ) :
    dyadicBall xK rB j z ⊆ M.cell K := by
  intro w hw
  rw [dyadicBall, Metric.mem_ball, dist_eq_norm] at hw
  let y : EuclideanSpace ℝ (Fin 3) := xK + (2 : ℝ) ^ j • (w - dyadicCenter xK j z)
  have hyB : y ∈ Metric.ball xK rB := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have h1 : (2 : ℝ) ^ j * ‖w - dyadicCenter xK j z‖ < (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * rB) :=
      mul_lt_mul_of_pos_left hw (by positivity)
    have h2 : (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * rB) = rB := by rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  have hw_combo : w = (1 - (1 / 2 : ℝ) ^ j) • z + (1 / 2 : ℝ) ^ j • y := by
    have hpow2 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    dsimp [y, dyadicCenter]
    calc w = z + ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j) • (w - ((1 - (1 / 2 : ℝ) ^ j) • z +
            (1 / 2 : ℝ) ^ j • xK)) - (1 / 2 : ℝ) ^ j • (z - xK) := by
          rw [hpow2, one_smul]; module
      _ = _ := by rw [mul_smul]; module
  have ha_le : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [hw_combo, ← (M.isOpen_cell K).interior_eq]
  exact (M.convex_cell K).combo_closure_interior_mem_interior
    (M.face_subset_closure_cell he hz) ((M.isOpen_cell K).interior_eq.symm ▸ hball hyB)
    (by linarith) (by positivity) (by ring)

private lemma norm_sub_le_of_mem_dyadicBall {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : PolyhedralMesh 3 Ω) {ρ : ℝ} (hρ : 0 < ρ) {K : M.Cell}
    {xK : EuclideanSpace ℝ (Fin 3)} (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K)
    {e : M.Face} (he : e ∈ M.cellFaces K) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ M.face e)
    (j : ℕ) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ dyadicBall xK (ρ * M.cellDiam K) j z) :
    ‖w - z‖ ≤ (1 / 2 : ℝ) ^ j * (ρ + 1) * M.cellDiam K := by
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  rw [dyadicBall, Metric.mem_ball, dist_eq_norm] at hw
  have hxz : ‖xK - z‖ ≤ hK := by
    simpa [dist_eq_norm] using M.dist_le_cellDiam_of_mem_closure
      (subset_closure (hball (Metric.mem_ball_self (mul_pos hρ hhK))))
      (M.face_subset_closure_cell he hz)
  have hcz : dyadicCenter xK j z - z = (1 / 2 : ℝ) ^ j • (xK - z) := by
    dsimp [dyadicCenter]; module
  calc ‖w - z‖ = ‖(w - dyadicCenter xK j z) + (dyadicCenter xK j z - z)‖ := by congr 1; abel
    _ ≤ ‖w - dyadicCenter xK j z‖ + ‖dyadicCenter xK j z - z‖ := norm_add_le _ _
    _ ≤ dyadicRadius (ρ * hK) j + (1 / 2 : ℝ) ^ j * ‖xK - z‖ := by
        rw [hcz, norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr
    _ ≤ (1 / 2 : ℝ) ^ j * (ρ * hK) + (1 / 2 : ℝ) ^ j * hK := by dsimp [dyadicRadius]; gcongr
    _ = (1 / 2 : ℝ) ^ j * (ρ + 1) * hK := by ring

/-- For `u ∈ C¹(ℝ³)`, the dyadic homothetic ball average `dyadicTraceBallAvg` at every level `n`
is continuous on every face `M.face e` of `M.cell K`. -/
theorem continuousOn_dyadicTraceBallAvg
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3))
    (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K)
    {e : M.Face} (he : e ∈ M.cellFaces K)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 1 u) (n : ℕ) :
    ContinuousOn (dyadicTraceBallAvg xK (ρ * M.cellDiam K) u n) (M.face e) := by
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK
  have hrB : 0 < rB := mul_pos hρ hhK
  suffices h_cb : ContinuousOn (dyadicTraceBallAvg xK rB u n) (Metric.closedBall xK hK) from
    h_cb.mono ((M.face_subset_closure_cell he).trans (M.closure_cell_subset_closedBall hρ hball))
  rw [continuousOn_iff_continuous_domRestrict]
  let ω₃ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have heq : (Metric.closedBall xK hK).domRestrict (dyadicTraceBallAvg xK rB u n) =
      fun z : Metric.closedBall xK hK ↦ (ω₃ * rB ^ 3 * ((1 / 2 : ℝ) ^ n) ^ 3)⁻¹ *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n),
          u (dyadicCenter xK n z.1 + w) := by
    ext z; change dyadicTraceBallAvg xK rB u n z.1 = _
    rw [dyadicTraceBallAvg_eq, volume_real_dyadicBall xK hrB n z.1]; congr 1
    have hmp := measurePreserving_add_left volume (dyadicCenter xK n z.1)
    have hpre : (fun w ↦ dyadicCenter xK n z.1 + w) ⁻¹' dyadicBall xK rB n z.1 =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n) := by
      ext w; simp [dyadicBall, Metric.mem_ball, dist_eq_norm]
    rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft _) _ _]
  rw [heq]
  have huc_cb : UniformContinuousOn u (Metric.closedBall xK (hK + rB)) :=
    (isCompact_closedBall xK (hK + rB)).uniformContinuousOn_of_continuous hu.continuous.continuousOn
  refine continuous_const.mul (Metric.continuous_iff.mpr fun z₀ ε hε ↦ ?_)
  let M_b : ℝ :=
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n)) + 1
  have hMb_pos : 0 < M_b := by dsimp [M_b]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp huc_cb (ε / M_b) (div_pos hε hMb_pos)
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  have hmem_cb : ∀ (y : Metric.closedBall xK hK) (w : EuclideanSpace ℝ (Fin 3)),
      w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n) →
      dyadicCenter xK n y.1 + w ∈ Metric.closedBall xK (hK + rB) := fun y w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show dyadicCenter xK n y.1 + w - xK = (1 - (1 / 2 : ℝ) ^ n) • (y.1 - xK) + w by
        dsimp [dyadicCenter]; module]
    have hy_le : ‖y.1 - xK‖ ≤ hK := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp y.2
    have ha_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ n := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have ha_le : 1 - (1 / 2 : ℝ) ^ n ≤ 1 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hr_le : dyadicRadius rB n ≤ rB :=
      mul_le_of_le_one_left hrB.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hw' : ‖w‖ ≤ dyadicRadius rB n := by
      simpa [dist_zero_right] using (Metric.mem_ball.mp hw).le
    calc ‖(1 - (1 / 2 : ℝ) ^ n) • (y.1 - xK) + w‖
        ≤ ‖(1 - (1 / 2 : ℝ) ^ n) • (y.1 - xK)‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 1 * hK + dyadicRadius rB n := by
          rw [norm_smul, Real.norm_of_nonneg ha_nn]; nlinarith
      _ ≤ hK + rB := by linarith
  have hint_c : ∀ y : Metric.closedBall xK hK,
      IntegrableOn (fun w ↦ u (dyadicCenter xK n y.1 + w))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n)) := fun y ↦
    integrableOn_ball_of_continuous _ _ (hu.continuous.comp (continuous_const.add continuous_id))
  rw [Real.dist_eq, ← integral_sub (hint_c z) (hint_c z₀)]
  calc |∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n),
          (u (dyadicCenter xK n z.1 + w) - u (dyadicCenter xK n z₀.1 + w))|
      = ‖∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n),
          (u (dyadicCenter xK n z.1 + w) - u (dyadicCenter xK n z₀.1 + w))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n),
          ‖u (dyadicCenter xK n z.1 + w) - u (dyadicCenter xK n z₀.1 + w)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n), ε / M_b := by
        refine setIntegral_mono_on ((hint_c z).sub (hint_c z₀)).norm
          (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball fun w hw ↦ ?_
        have hdist_pt :
            dist (dyadicCenter xK n z.1 + w) (dyadicCenter xK n z₀.1 + w) < δ := by
          rw [dist_eq_norm, show (dyadicCenter xK n z.1 + w) - (dyadicCenter xK n z₀.1 + w) =
              (1 - (1 / 2 : ℝ) ^ n) • (z.1 - z₀.1) by dsimp [dyadicCenter]; module,
            norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num)
              (by norm_num)))]
          have ha_le : 1 - (1 / 2 : ℝ) ^ n ≤ 1 := by
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
          have hz_dist : ‖z.1 - z₀.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hz
          nlinarith [norm_nonneg (z.1 - z₀.1)]
        exact (hδ _ (hmem_cb z w hw) _ (hmem_cb z₀ w hw) hdist_pt).le
    _ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (dyadicRadius rB n)) *
          (ε / M_b) := by
        rw [setIntegral_const, smul_eq_mul]
    _ < M_b * (ε / M_b) := by gcongr; dsimp [M_b]; linarith
    _ = ε := mul_div_cancel₀ ε hMb_pos.ne'

/-- For `u ∈ C¹(ℝ³)`, the dyadic ball averages `dyadicTraceBallAvg` converge uniformly to `u`
along any face `M.face e` of `M.cell K`. -/
theorem exists_nat_abs_sub_dyadicTraceBallAvg_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3))
    (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K)
    {e : M.Face} (he : e ∈ M.cellFaces K)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 1 u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ z ∈ M.face e,
      |u z - dyadicTraceBallAvg xK (ρ * M.cellDiam K) u N z| ≤ ε := by
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK
  have hrB : 0 < rB := mul_pos hρ hhK
  have huc : UniformContinuousOn u (closure (M.cell K)) :=
    (M.isCompact_closure_cell K).uniformContinuousOn_of_continuous hu.continuous.continuousOn
  obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos hδu_pos (mul_pos (by positivity : (0 : ℝ) < ρ + 1) hhK))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hN_rad : (1 / 2 : ℝ) ^ N * (ρ + 1) * hK < δ_u := by
    rw [lt_div_iff₀ (mul_pos (by positivity : (0 : ℝ) < ρ + 1) hhK)] at hN; linarith
  refine ⟨N, fun z hz ↦ ?_⟩
  let BN := dyadicBall xK rB N z
  have hvN_pos : 0 < volume.real BN := volume_real_dyadicBall_pos xK hrB N z
  have hdiff_N : u z - dyadicTraceBallAvg xK rB u N z =
      (volume.real BN)⁻¹ * ∫ w in BN, (u z - u w) := by
    rw [integral_sub (integrableOn_const (hs := measure_ball_lt_top.ne))
      (integrableOn_ball_of_continuous _ _ hu.continuous), setIntegral_const, smul_eq_mul,
      dyadicTraceBallAvg_eq]
    dsimp [BN] at hvN_pos ⊢
    field_simp [hvN_pos.ne']
  have hint_abs : |∫ w in BN, (u z - u w)| ≤ volume.real BN * ε := by
    calc |∫ w in BN, (u z - u w)|
        = ‖∫ w in BN, (u z - u w)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ w in BN, ‖u z - u w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _w in BN, ε := by
          refine setIntegral_mono_on
            (integrableOn_ball_of_continuous _ _ (continuous_const.sub hu.continuous).norm)
            (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball fun w hw ↦ ?_
          have hd_lt : dist z w < δ_u := by
            rw [dist_eq_norm, norm_sub_rev]
            exact (norm_sub_le_of_mem_dyadicBall M hρ hball he hz N hw).trans_lt hN_rad
          exact (hδu z (M.face_subset_closure_cell he hz) w
            (subset_closure (dyadicBall_subset_cell M hball he hz N hw)) hd_lt).le
      _ = volume.real BN * ε := by rw [setIntegral_const, smul_eq_mul]
  rw [hdiff_N, abs_mul, abs_of_pos (inv_pos.mpr hvN_pos)]
  exact (mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hvN_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hvN_pos.ne', one_mul])

private def slobodeckijKer (σ : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (u w₂ - u w₁) ^ 2 / ‖w₂ - w₁‖ ^ (3 + 2 * σ)

private lemma slobodeckijKer_nonneg (σ : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin 3)) : 0 ≤ slobodeckijKer σ u w₁ w₂ :=
  div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

private lemma slobodeckijKer_symm (σ : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (w₁ w₂ : EuclideanSpace ℝ (Fin 3)) :
    slobodeckijKer σ u w₁ w₂ = (u w₁ - u w₂) ^ 2 / ‖w₁ - w₂‖ ^ (3 + 2 * σ) := by
  dsimp [slobodeckijKer]; rw [sub_sq (u w₁), sub_sq (u w₂), norm_sub_rev]; ring

private lemma slobodeckijKer_le_of_dist {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {w₁ w₂ z : EuclideanSpace ℝ (Fin 3)} {R D σ : ℝ}
    (hσ0 : 0 < σ) (h1 : dist z w₁ ≤ R) (h2 : ‖w₂ - z‖ ≤ R) (hD : D = 2 * R) :
    (u w₂ - u w₁) ^ 2 ≤ D ^ (3 + 2 * σ) * slobodeckijKer σ u w₁ w₂ := by
  by_cases h12 : w₂ = w₁
  · simp [h12, slobodeckijKer]
  · have hpos : 0 < ‖w₂ - w₁‖ := norm_sub_pos_iff.mpr h12
    have hle : ‖w₂ - w₁‖ ≤ D := by
      calc ‖w₂ - w₁‖ = ‖(w₂ - z) + (z - w₁)‖ := by congr 1; abel
        _ ≤ ‖w₂ - z‖ + ‖z - w₁‖ := norm_add_le _ _
        _ ≤ R + R := by rw [← dist_eq_norm]; exact add_le_add h2 h1
        _ = D := by linarith
    have hrpow := Real.rpow_le_rpow hpos.le hle (by linarith : 0 ≤ 3 + 2 * σ)
    dsimp [slobodeckijKer]
    calc (u w₂ - u w₁) ^ 2
        = ‖w₂ - w₁‖ ^ (3 + 2 * σ) * ((u w₂ - u w₁) ^ 2 / ‖w₂ - w₁‖ ^ (3 + 2 * σ)) := by
          rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne']
      _ ≤ D ^ (3 + 2 * σ) * ((u w₂ - u w₁) ^ 2 / ‖w₂ - w₁‖ ^ (3 + 2 * σ)) :=
          mul_le_mul_of_nonneg_right hrpow (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _))

private def faceBallInd {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    (e : M.Face) (R : ℝ) (w z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (M.face e ∩ Metric.closedBall w R).indicator (fun _ ↦ (1 : ℝ)) z

private def faceBallProdSet {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    (e : M.Face) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :=
  ((M.face e) ×ˢ Set.univ) ∩ {p | dist p.1 p.2.1 ≤ R}

private lemma faceBallProdSet_measurableSet {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : PolyhedralMesh 3 Ω) (e : M.Face) (R : ℝ) : MeasurableSet (faceBallProdSet M e R) :=
  ((M.measurableSet_face e).prod MeasurableSet.univ).inter
    (isClosed_le (continuous_fst.dist (continuous_fst.comp continuous_snd))
      continuous_const).measurableSet

private lemma faceBallInd_eq_indicator {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : PolyhedralMesh 3 Ω) (e : M.Face) (R : ℝ) (z : EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    faceBallInd M e R q.1 z = (faceBallProdSet M e R).indicator (fun _ ↦ (1 : ℝ)) (z, q) := by
  by_cases hzq : z ∈ M.face e ∩ Metric.closedBall q.1 R
  · have h' : (z, q) ∈ faceBallProdSet M e R := ⟨⟨hzq.1, trivial⟩, Metric.mem_closedBall.mp hzq.2⟩
    simp [faceBallInd, hzq, h']
  · have h' : (z, q) ∉ faceBallProdSet M e R := fun h ↦ hzq ⟨h.1.1, Metric.mem_closedBall.mpr h.2⟩
    simp [faceBallInd, hzq, h']

private lemma setIntegral_faceBallInd {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : PolyhedralMesh 3 Ω) (e : M.Face) (R : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    ∫ z in M.face e, faceBallInd M e R w z ∂μHE[2] =
      (μHE[2]).real (M.face e ∩ Metric.closedBall w R) := by
  have hmeas_q : MeasurableSet (M.face e ∩ Metric.closedBall w R) :=
    (M.measurableSet_face e).inter isClosed_closedBall.measurableSet
  dsimp [faceBallInd]
  rw [integral_indicator hmeas_q, Measure.restrict_restrict hmeas_q,
    Set.inter_eq_left.mpr Set.inter_subset_left, setIntegral_const, smul_eq_mul, mul_one]

private lemma integrableOn_face_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (M : PolyhedralMesh 3 Ω) (e : M.Face) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContinuousOn f (M.face e)) : IntegrableOn f (M.face e) (μHE[2]) := by
  have hfin_e : IsFiniteMeasure (μHE[2].restrict (M.face e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact M.euclideanHausdorffMeasure_face_lt_top e⟩
  obtain ⟨C, hC⟩ := (M.isCompact_face e).exists_bound_of_continuousOn hf
  exact Integrable.of_bound (hf.aestronglyMeasurable (M.measurableSet_face e)) C
    ((ae_restrict_mem (M.measurableSet_face e)).mono hC)

private lemma dyadicTraceBallAvg_step_face_integral_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω) {ρ : ℝ} (hρ : 0 < ρ)
    {σ : ℝ} (hσ0 : 0 < σ) (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3))
    (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K)
    {e : M.Face} (he : e ∈ M.cellFaces K) {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 1 u)
    (hKer_int : Integrable (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      slobodeckijKer σ u q.1 q.2)
      ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K))))
    (hKer_eq_slob : ∫ q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      slobodeckijKer σ u q.1 q.2
      ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)) =
      sobolevSlobodeckijSq σ (M.cell K) u)
    (hstep_int : ∀ n : ℕ, IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (dyadicTraceBallAvg xK (ρ * M.cellDiam K) u (n + 1) z -
        dyadicTraceBallAvg xK (ρ * M.cellDiam K) u n z) ^ 2) (M.face e) (μHE[2]))
    (j : ℕ) :
    M.cellDiam K * ∫ z in M.face e,
        (dyadicTraceBallAvg xK (ρ * M.cellDiam K) u (j + 1) z -
          dyadicTraceBallAvg xK (ρ * M.cellDiam K) u j z) ^ 2 ∂μHE[2] ≤
      (8 * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ ^ 2 * ρ⁻¹ ^ 6 *
        (2 * (ρ + 1)) ^ (3 + 2 * σ) *
        (4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) * (ρ + 1) ^ 2) *
        ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * M.cellDiam K ^ (2 * σ) *
        sobolevSlobodeckijSq σ (M.cell K) u := by
  let hK := M.cellDiam K; have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK; have hrB : 0 < rB := mul_pos hρ hhK
  let ω₃ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hω₃_pos : 0 < ω₃ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let C_face := 4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let R_j : ℝ := (1 / 2 : ℝ) ^ j * (ρ + 1) * hK
  let D_j : ℝ := 2 * R_j
  let K_c : ℝ := 8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)
  let C_j : ℝ := K_c * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3)
  let m := fun n z ↦ dyadicTraceBallAvg xK rB u n z
  let S := sobolevSlobodeckijSq σ (M.cell K) u
  have hRj_nn : 0 ≤ R_j := by dsimp [R_j]; positivity
  have hDj_pos : 0 < D_j := by dsimp [D_j, R_j]; positivity
  have hu_meas : Measurable u := hu.continuous.measurable
  have hKer_meas : Measurable (fun q : EuclideanSpace ℝ (Fin 3) × _ ↦
      slobodeckijKer σ u q.1 q.2) := by
    dsimp [slobodeckijKer]; fun_prop
  have hfin_e : IsFiniteMeasure (μHE[2].restrict (M.face e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact M.euclideanHausdorffMeasure_face_lt_top e⟩
  have hstep_pt : ∀ z ∈ M.face e, (m (j + 1) z - m j z) ^ 2 ≤ C_j *
      ∫ q in (M.cell K) ×ˢ (M.cell K),
        faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2 := by
    intro z hz
    let A₁ := dyadicBall xK rB j z; let A₂ := dyadicBall xK rB (j + 1) z
    let μ₁₂ := (volume.restrict A₁).prod (volume.restrict A₂)
    have hfin₁ : IsFiniteMeasure (volume.restrict A₁) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hfin₂ : IsFiniteMeasure (volume.restrict A₂) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hμ₁₂_real : μ₁₂.real Set.univ = volume.real A₁ * volume.real A₂ := by
      dsimp [μ₁₂]; rw [Measure.real_def, Measure.real_def, Measure.real_def, ← Set.univ_prod_univ,
        Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        ENNReal.toReal_mul]
    have hA_int1 : Integrable (fun q : EuclideanSpace ℝ (Fin 3) × _ ↦ u q.2 - u q.1) μ₁₂ :=
      integrable_prod_restrict_of_ball ball_subset_closedBall ball_subset_closedBall
        ((hu.continuous.comp continuous_snd).sub (hu.continuous.comp continuous_fst))
    have hA_int2 :
        Integrable (fun q : EuclideanSpace ℝ (Fin 3) × _ ↦ (u q.2 - u q.1) ^ 2) μ₁₂ :=
      integrable_prod_restrict_of_ball ball_subset_closedBall ball_subset_closedBall
        (((hu.continuous.comp continuous_snd).sub (hu.continuous.comp continuous_fst)).pow 2)
    have hv1 : 0 < volume.real A₁ := volume_real_dyadicBall_pos xK hrB j z
    have hv2 : 0 < volume.real A₂ := volume_real_dyadicBall_pos xK hrB (j + 1) z
    have hdiff_prod : m (j + 1) z - m j z =
        (volume.real A₁ * volume.real A₂)⁻¹ * ∫ q, (u q.2 - u q.1) ∂μ₁₂ := by
      rw [MeasureTheory.integral_prod _ hA_int1]; dsimp only
      have h1 : ∀ w₁ : EuclideanSpace ℝ (Fin 3), ∫ w₂ in A₂, (u w₂ - u w₁) =
          (∫ w₂ in A₂, u w₂) - volume.real A₂ * u w₁ := fun w₁ ↦ by
        rw [integral_sub (integrableOn_ball_of_continuous _ _ hu.continuous)
          (integrableOn_const (hs := measure_ball_lt_top.ne)), setIntegral_const, smul_eq_mul]
      simp_rw [h1]
      rw [integral_sub (integrableOn_const (hs := measure_ball_lt_top.ne))
        ((integrableOn_ball_of_continuous _ _ hu.continuous).const_mul _),
        setIntegral_const, smul_eq_mul, integral_const_mul]
      dsimp [m]; rw [dyadicTraceBallAvg_eq, dyadicTraceBallAvg_eq]
      rw [show dyadicBall xK rB j z = A₁ from rfl,
        show dyadicBall xK rB (j + 1) z = A₂ from rfl,
        show Metric.ball (dyadicCenter xK j z) (dyadicRadius rB j) = A₁ from rfl]
      field_simp [hv1.ne', hv2.ne']
    have hcs := sq_integral_le_measureReal_mul_integral_sq hA_int1 hA_int2
    rw [hμ₁₂_real] at hcs
    have hint_A_le : ∫ q, (u q.2 - u q.1) ^ 2 ∂μ₁₂ ≤
        D_j ^ (3 + 2 * σ) * ∫ q in (M.cell K) ×ˢ (M.cell K),
          faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2 := by
      rw [show μ₁₂ = volume.restrict (A₁ ×ˢ A₂) from Measure.prod_restrict A₁ A₂,
        ← integral_const_mul]
      have hsub_KK : A₁ ×ˢ A₂ ⊆ (M.cell K) ×ˢ (M.cell K) :=
        Set.prod_mono (dyadicBall_subset_cell M hball he hz j)
          (dyadicBall_subset_cell M hball he hz (j + 1))
      have hint_rhs : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) × _ ↦ D_j ^ (3 + 2 * σ) *
            (faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2))
          ((M.cell K) ×ˢ (M.cell K)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        simp_rw [faceBallInd_eq_indicator M e R_j z]
        refine (hKer_int.const_mul (D_j ^ (3 + 2 * σ))).mono' ((measurable_const.mul
          (((measurable_const.indicator (faceBallProdSet_measurableSet M e R_j)).comp
            (measurable_const.prodMk measurable_id)).mul hKer_meas)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun q ↦ ?_)
        have hKer_nn := slobodeckijKer_nonneg σ u q.1 q.2
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hDj_pos.le _)
          (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hKer_nn))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hKer_nn
          (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _))
          (Real.rpow_nonneg hDj_pos.le _)
      have hint_lhs_A :
          IntegrableOn (fun q : EuclideanSpace ℝ (Fin 3) × _ ↦ (u q.2 - u q.1) ^ 2)
            (A₁ ×ˢ A₂) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hA_int2
      calc ∫ q in A₁ ×ˢ A₂, (u q.2 - u q.1) ^ 2
          ≤ ∫ q in A₁ ×ˢ A₂, D_j ^ (3 + 2 * σ) *
              (faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2) := by
            refine setIntegral_mono_on hint_lhs_A (hint_rhs.mono_set hsub_KK)
              (measurableSet_ball.prod measurableSet_ball) fun q hq ↦ ?_
            have hq1_dist : dist z q.1 ≤ R_j := by
              rw [dist_eq_norm, norm_sub_rev]
              exact norm_sub_le_of_mem_dyadicBall M hρ hball he hz j hq.1
            have hz_mem : z ∈ M.face e ∩ Metric.closedBall q.1 R_j :=
              ⟨hz, Metric.mem_closedBall.mpr hq1_dist⟩
            rw [faceBallInd, Set.indicator_of_mem hz_mem, one_mul]
            refine slobodeckijKer_le_of_dist hσ0 hq1_dist ?_ rfl
            have h1 := norm_sub_le_of_mem_dyadicBall M hρ hball he hz (j + 1) hq.2
            have h2 : (1 / 2 : ℝ) ^ (j + 1) * (ρ + 1) * hK ≤ R_j := by
              dsimp [R_j]; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
            exact h1.trans h2
        _ ≤ ∫ q in (M.cell K) ×ˢ (M.cell K), D_j ^ (3 + 2 * σ) *
              (faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2) :=
            setIntegral_mono_set hint_rhs (Filter.Eventually.of_forall fun q ↦
              mul_nonneg (Real.rpow_nonneg hDj_pos.le _) (mul_nonneg
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                (slobodeckijKer_nonneg σ u q.1 q.2))) hsub_KK.eventuallySubset
    have hcoeff_j : (volume.real A₁ * volume.real A₂)⁻¹ * D_j ^ (3 + 2 * σ) = C_j := by
      have ha_pos : 0 < (1 / 2 : ℝ) ^ j := by positivity
      have hDj_pow : D_j ^ (3 + 2 * σ) = (2 * (ρ + 1)) ^ (3 + 2 * σ) *
          ((1 / 2 : ℝ) ^ j) ^ (3 + 2 * σ) * hK ^ (3 + 2 * σ) := by
        rw [show D_j = (2 * (ρ + 1)) * ((1 / 2 : ℝ) ^ j * hK) by dsimp [D_j, R_j]; ring,
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ha_pos.le hhK.le, mul_assoc]
      calc (volume.real A₁ * volume.real A₂)⁻¹ * D_j ^ (3 + 2 * σ)
          = K_c * (((1 / 2 : ℝ) ^ j) ^ (3 + 2 * σ) * (((1 / 2 : ℝ) ^ j) ^ 3 *
              ((1 / 2 : ℝ) ^ j) ^ 3)⁻¹) * (hK ^ (3 + 2 * σ) * (hK ^ 3 * hK ^ 3)⁻¹) := by
            rw [volume_real_dyadicBall xK hrB j z, volume_real_dyadicBall xK hrB (j + 1) z,
              hDj_pow, pow_succ (1 / 2 : ℝ) j]
            dsimp [K_c, rB, ω₃]; field_simp [hω₃_pos.ne', hρ.ne', hhK.ne', ha_pos.ne']; ring
        _ = C_j := by rw [rpow_sub_three_div_six ha_pos σ, rpow_sub_three_div_six hhK σ]
    have hmul := mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hint_A_le
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
      (sq_nonneg ((volume.real A₁ * volume.real A₂)⁻¹))
    rw [hdiff_prod, mul_pow]
    exact hmul.trans_eq (by rw [← hcoeff_j]; field_simp [hv1.ne', hv2.ne'])
  have hjoint_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × _ ↦
      faceBallInd M e R_j p.2.1 p.1 * slobodeckijKer σ u p.2.1 p.2.2)
      ((μHE[2].restrict (M.face e)).prod
        ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)))) := by
    simp_rw [faceBallInd_eq_indicator]
    refine (hKer_int.comp_snd (μ := μHE[2].restrict (M.face e))).mono'
      (((measurable_const.indicator (faceBallProdSet_measurableSet M e R_j)).mul
        (hKer_meas.comp continuous_snd.measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hKer_nn := slobodeckijKer_nonneg σ u p.2.1 p.2.2
    rw [Real.norm_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hKer_nn)]
    exact mul_le_of_le_one_left hKer_nn
      (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _)
  have hfub_eq : ∫ z in M.face e, (∫ q in (M.cell K) ×ˢ (M.cell K),
        faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2) ∂μHE[2] =
      ∫ q in (M.cell K) ×ˢ (M.cell K),
        (∫ z in M.face e, faceBallInd M e R_j q.1 z ∂μHE[2]) * slobodeckijKer σ u q.1 q.2 := by
    have h1 : ∀ z, ∫ q in (M.cell K) ×ˢ (M.cell K),
          faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2 =
        ∫ q, faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2
          ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)) :=
      fun z ↦ by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [integral_congr_ae (Filter.Eventually.of_forall h1),
      MeasureTheory.integral_integral_swap hjoint_int, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ integral_mul_const _ _)
  have hinner_le : ∫ q in (M.cell K) ×ˢ (M.cell K),
      (∫ z in M.face e, faceBallInd M e R_j q.1 z ∂μHE[2]) * slobodeckijKer σ u q.1 q.2 ≤
      C_face * R_j ^ 2 * S := by
    dsimp [S]
    rw [← hKer_eq_slob, Measure.prod_restrict, ← Measure.volume_eq_prod, ← integral_const_mul]
    have hKer_mul_int : Integrable (fun q ↦ C_face * R_j ^ 2 * slobodeckijKer σ u q.1 q.2)
        (volume.restrict ((M.cell K) ×ˢ (M.cell K))) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hKer_int.const_mul _
    refine integral_mono_ae ?_ hKer_mul_int (Filter.Eventually.of_forall fun q ↦ ?_)
    · refine hKer_mul_int.mono' ?_ (Filter.Eventually.of_forall fun q ↦ ?_)
      · have h_eq : (fun p : EuclideanSpace ℝ (Fin 3) × _ ↦ faceBallInd M e R_j p.2.1 p.1) =
            (faceBallProdSet M e R_j).indicator (fun _ ↦ (1 : ℝ)) :=
          funext fun p ↦ faceBallInd_eq_indicator M e R_j p.1 p.2
        exact (((MeasureTheory.StronglyMeasurable.integral_prod_left'
          (μ := μHE[2].restrict (M.face e))
          (h_eq ▸ (measurable_const.indicator
            (faceBallProdSet_measurableSet M e R_j)).stronglyMeasurable)).measurable).mul
          hKer_meas).aestronglyMeasurable
      · have hKer_nn := slobodeckijKer_nonneg σ u q.1 q.2
        rw [setIntegral_faceBallInd, Real.norm_of_nonneg (mul_nonneg measureReal_nonneg hKer_nn)]
        exact mul_le_mul_of_nonneg_right
          (M.hausdorffMeasure_face_inter_closedBall_le e q.1 hRj_nn) hKer_nn
    · dsimp only
      rw [setIntegral_faceBallInd]
      exact mul_le_mul_of_nonneg_right
        (M.hausdorffMeasure_face_inter_closedBall_le e q.1 hRj_nn)
        (slobodeckijKer_nonneg σ u q.1 q.2)
  have hrhs_int : IntegrableOn (fun z ↦ C_j * ∫ q in (M.cell K) ×ˢ (M.cell K),
      faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2) (M.face e) (μHE[2]) := by
    refine Integrable.const_mul ?_ _
    have heq_f : (fun z ↦ ∫ q in (M.cell K) ×ˢ (M.cell K),
          faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2) = fun z ↦
        ∫ q, faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2
          ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)) :=
      funext fun z ↦ by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [heq_f]; exact hjoint_int.integral_prod_left
  have hstep_j : IntegrableOn (fun z ↦ (m (j + 1) z - m j z) ^ 2) (M.face e) (μHE[2]) := by
    dsimp [m, rB, hK]; exact hstep_int j
  have hint_z_le : ∫ z in M.face e, (m (j + 1) z - m j z) ^ 2 ∂μHE[2] ≤
      C_j * (C_face * R_j ^ 2 * S) := by
    calc ∫ z in M.face e, (m (j + 1) z - m j z) ^ 2 ∂μHE[2]
        ≤ ∫ z in M.face e, (C_j * ∫ q in (M.cell K) ×ˢ (M.cell K),
            faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2) ∂μHE[2] :=
          setIntegral_mono_on hstep_j hrhs_int (M.measurableSet_face e) hstep_pt
      _ = C_j * ∫ z in M.face e, (∫ q in (M.cell K) ×ˢ (M.cell K),
            faceBallInd M e R_j q.1 z * slobodeckijKer σ u q.1 q.2) ∂μHE[2] :=
          integral_const_mul _ _
      _ ≤ C_j * (C_face * R_j ^ 2 * S) :=
          mul_le_mul_of_nonneg_left (hfub_eq.trans_le hinner_le) (by dsimp [C_j, K_c]; positivity)
  have hpow_j : ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) * R_j ^ 2 * hK =
      (ρ + 1) ^ 2 * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) := by
    have hh_eq : hK ^ (2 * σ - 3) * hK ^ 2 * hK = hK ^ (2 * σ) := by
      rw [rpow_sub_three_mul_sq hhK σ]; nth_rw 2 [← Real.rpow_one hK]
      rw [← Real.rpow_add hhK]; congr 1; ring
    calc ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) * R_j ^ 2 * hK
        = (ρ + 1) ^ 2 * (((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * ((1 / 2 : ℝ) ^ j) ^ 2) *
            (hK ^ (2 * σ - 3) * hK ^ 2 * hK) := by dsimp [R_j]; ring
      _ = (ρ + 1) ^ 2 * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) := by
          rw [rpow_sub_three_mul_sq (by positivity) σ, hh_eq]
  refine (mul_le_mul_of_nonneg_left hint_z_le hhK.le).trans_eq ?_
  calc hK * (C_j * (C_face * R_j ^ 2 * S))
      = (K_c * C_face) * (((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) * R_j ^ 2 * hK) *
          S := by dsimp [C_j]; ring
    _ = _ := by rw [hpow_j]; ring

private lemma dyadicTraceBallAvg_sub_zero_sq_pointwise_le (xK : EuclideanSpace ℝ (Fin 3)) (rB : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) {δ : ℝ} (hδ_pos : 0 < δ) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    (dyadicTraceBallAvg xK rB u N z - dyadicTraceBallAvg xK rB u 0 z) ^ 2 ≤
      (1 - (1 / 2 : ℝ) ^ (2 * δ))⁻¹ * ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) ^ (-2 * δ) *
        (dyadicTraceBallAvg xK rB u (j + 1) z - dyadicTraceBallAvg xK rB u j z) ^ 2 := by
  let m := fun j ↦ dyadicTraceBallAvg xK rB u j z
  let q₁ : ℝ := (1 / 2 : ℝ) ^ (2 * δ)
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hsum_eq : m N - m 0 = ∑ j ∈ Finset.range N,
      (((1 / 2 : ℝ) ^ j) ^ δ) * (((1 / 2 : ℝ) ^ j) ^ (-δ) * (m (j + 1) - m j)) := by
    have h1 : ∀ j : ℕ, (((1 / 2 : ℝ) ^ j) ^ δ) *
        (((1 / 2 : ℝ) ^ j) ^ (-δ) * (m (j + 1) - m j)) = m (j + 1) - m j := fun j ↦ by
      rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
    simp_rw [h1]; exact (Finset.sum_range_sub m N).symm
  change (m N - m 0) ^ 2 ≤ _; rw [hsum_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun j ↦ ((1 / 2 : ℝ) ^ j) ^ δ) (fun j ↦ ((1 / 2 : ℝ) ^ j) ^ (-δ) * (m (j + 1) - m j))
  have hq1_sum : ∑ j ∈ Finset.range N, (((1 / 2 : ℝ) ^ j) ^ δ) ^ 2 ≤ (1 - q₁)⁻¹ := by
    have hterm : ∀ j : ℕ, (((1 / 2 : ℝ) ^ j) ^ δ) ^ 2 = q₁ ^ j := fun j ↦ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show δ * ((2 : ℕ) : ℝ) = 2 * δ by norm_num; ring, half_pow_rpow_eq j (2 * δ)]
    simp_rw [hterm]; exact geom_sum_le_inv (by dsimp [q₁]; positivity) hq₁_lt N
  have hterm2 : ∀ j : ℕ, (((1 / 2 : ℝ) ^ j) ^ (-δ) * (m (j + 1) - m j)) ^ 2 =
      (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) * (m (j + 1) - m j) ^ 2 := fun j ↦ by
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 2; ring
  simp_rw [hterm2] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hq1_sum
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))

/-- Mesh-uniform telescoping $H^\sigma(K)$ ($\sigma \in (1/2, 1)$) face trace estimate for the
dyadic homothetic ball averages `dyadicTraceBallAvg`. The constant `C_tel > 0` depends only on
the shape-regularity ratio `ρ > 0` and the Sobolev order `σ ∈ (1/2, 1)`. -/
theorem exists_dyadicTraceBallAvg_telescoping_le
    {ρ : ℝ} (hρ : 0 < ρ) {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∃ C_tel > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 u → ∀ N : ℕ,
        M.cellDiam K *
          ∫ z in M.face e,
            (dyadicTraceBallAvg xK (ρ * M.cellDiam K) u N z -
              dyadicTraceBallAvg xK (ρ * M.cellDiam K) u 0 z) ^ 2 ∂μHE[2] ≤
        C_tel * M.cellDiam K ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
  let ω₃ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let C_face := 4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let δ : ℝ := (2 * σ - 1) / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let q₁ : ℝ := (1 / 2 : ℝ) ^ (2 * δ)
  let q₂ : ℝ := (1 / 2 : ℝ) ^ (2 * σ - 1 - 2 * δ)
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq₂_lt : q₂ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by dsimp [δ]; linarith)
  let C_geom : ℝ := (1 - q₁)⁻¹ * (1 - q₂)⁻¹
  let C_step : ℝ :=
    8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ) * C_face * (ρ + 1) ^ 2
  let C_tel : ℝ := C_geom * C_step
  have hω₃_pos : 0 < ω₃ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hω₂_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have h1q₁_pos : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt
  have h1q₂_pos : 0 < 1 - q₂ := sub_pos.mpr hq₂_lt
  refine ⟨C_tel, by positivity, fun {Ω} M K xK hball e he u hu N ↦ ?_⟩
  let hK := M.cellDiam K; have hhK : 0 < hK := M.cellDiam_pos K
  let m := fun n z ↦ dyadicTraceBallAvg xK (ρ * hK) u n z
  let S := sobolevSlobodeckijSq σ (M.cell K) u
  have hKer_int : Integrable (fun q : EuclideanSpace ℝ (Fin 3) × _ ↦ slobodeckijKer σ u q.1 q.2)
      ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K))) :=
    (M.integrable_slobodeckij_prod K (by linarith) hσ1 hu).congr
      (Filter.Eventually.of_forall fun q ↦ (slobodeckijKer_symm σ u q.1 q.2).symm)
  have hKer_eq_slob : ∫ q, slobodeckijKer σ u q.1 q.2
      ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)) = S := by
    dsimp [S]; rw [sobolevSlobodeckijSq_def, MeasureTheory.integral_prod _ hKer_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w₁ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun w₂ ↦ slobodeckijKer_symm σ u w₁ w₂))
  have hm_contOn : ∀ n : ℕ, ContinuousOn (m n) (M.face e) :=
    fun n ↦ continuousOn_dyadicTraceBallAvg M hρ K xK hball he hu n
  have hm_step_int : ∀ n : ℕ, IntegrableOn (fun z ↦ (m (n + 1) z - m n z) ^ 2)
      (M.face e) (μHE[2]) := fun n ↦
    integrableOn_face_of_continuousOn M e (((hm_contOn (n + 1)).sub (hm_contOn n)).pow 2)
  have hint_lhs : IntegrableOn (fun z ↦ (m N z - m 0 z) ^ 2) (M.face e) (μHE[2]) :=
    integrableOn_face_of_continuousOn M e (((hm_contOn N).sub (hm_contOn 0)).pow 2)
  have hint_rhs : IntegrableOn (fun z ↦ (1 - q₁)⁻¹ * ∑ j ∈ Finset.range N,
      (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) * (m (j + 1) z - m j z) ^ 2) (M.face e) (μHE[2]) :=
    (MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hm_step_int j).const_mul _).const_mul _
  have hS_nn : 0 ≤ S := by
    dsimp [S]; rw [sobolevSlobodeckijSq_def]
    exact setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
      setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc hK * ∫ z in M.face e, (m N z - m 0 z) ^ 2 ∂μHE[2]
      ≤ hK * ∫ z in M.face e, (1 - q₁)⁻¹ * ∑ j ∈ Finset.range N,
          (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) * (m (j + 1) z - m j z) ^ 2 ∂μHE[2] :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_lhs hint_rhs (M.measurableSet_face e)
          fun z _ ↦ dyadicTraceBallAvg_sub_zero_sq_pointwise_le xK (ρ * hK) u hδ_pos N z) hhK.le
    _ = (1 - q₁)⁻¹ * ∑ j ∈ Finset.range N, (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) *
          (hK * ∫ z in M.face e, (m (j + 1) z - m j z) ^ 2 ∂μHE[2]) := by
        rw [integral_const_mul, integral_finset_sum_real _ _ fun j _ ↦
          (hm_step_int j).const_mul _]
        simp_rw [integral_const_mul]
        rw [← mul_assoc, mul_comm hK (1 - q₁)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    _ ≤ (1 - q₁)⁻¹ * ∑ j ∈ Finset.range N, (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) *
          (C_step * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) * S) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (dyadicTraceBallAvg_step_face_integral_le M hρ (by linarith) K xK hball he hu
            hKer_int hKer_eq_slob hm_step_int j)
          (Real.rpow_nonneg (by positivity) _)) (inv_nonneg.mpr h1q₁_pos.le)
    _ = ((1 - q₁)⁻¹ * C_step * hK ^ (2 * σ) * S) * ∑ j ∈ Finset.range N, q₂ ^ j := by
        have hq2_term : ∀ j : ℕ, (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) *
            (C_step * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) * S) =
            (C_step * hK ^ (2 * σ) * S) * q₂ ^ j := fun j ↦ by
          have hpow : ((1 / 2 : ℝ) ^ j) ^ (-2 * δ) * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) =
              q₂ ^ j := by
            rw [← Real.rpow_add (by positivity),
              show (-2 * δ + (2 * σ - 1)) = (2 * σ - 1 - 2 * δ) by ring,
              half_pow_rpow_eq j (2 * σ - 1 - 2 * δ)]
          rw [← hpow]; ring
        simp_rw [hq2_term, ← Finset.mul_sum]; ring
    _ ≤ ((1 - q₁)⁻¹ * C_step * hK ^ (2 * σ) * S) * (1 - q₂)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv (by dsimp [q₂]; positivity) hq₂_lt N)
          (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr h1q₁_pos.le) (by positivity))
            (Real.rpow_nonneg hhK.le _)) hS_nn)
    _ = C_tel * hK ^ (2 * σ) * S := by dsimp [C_tel, C_geom]; ring

end PaperLib.NumericalAnalysis.FiniteElement

end
