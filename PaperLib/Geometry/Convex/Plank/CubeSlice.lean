module

public import PaperLib.Geometry.Convex.Plank.Basic
public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Planar Plank Fubini Slicing and Coordinate-Plane / Coordinate-Tube Slicing

Euclidean slicing and Fubini volume-estimation infrastructure for planks in $\mathbb{R}^2$ and
$\mathbb{R}^3$:

- **Planar plank orthogonal-slice Fubini**: `Convex.planarOrthVec` yields a volume-preserving
  orthogonal frame establishing the Fubini integral identity, open-plank vs closed-plank measure
  equality, and area bound $\mathrm{vol}_2(S \cap P) \le M \cdot w(P)$ whenever a.e. line parallel
  to $u^\perp$ within $[t - w/2, t + w/2]$ meets $S$ in 1D measure at most $M$, with `volume.real`
  and finite-union corollaries.
- **Coordinate-plane slicing of 3D planks and coordinate-tube Fubini**: `Convex.insertCoord3`,
  `Convex.removeCoord3`, `Convex.coordSplit3Equiv`, `Convex.Plank.sliceCoordPlane` ($|u_k| < 1$),
  the Fubini identity and a.e. bound on `Convex.coordTube3`, and spatial plank tube corollaries for
  both $|u_k| < 1$ and $|u_k| = 1$.

## Main declarations

- `Convex.planarOrthVec`, `Convex.Plank.volume_inter_closedSet_eq_lintegral`,
  `Convex.Plank.volume_inter_openSet_eq_lintegral`,
  `Convex.Plank.volume_inter_openSet_eq_closedSet`,
  `Convex.Plank.volume_inter_closedSet_le_of_ae_lineSlice_le`,
  `Convex.Plank.volume_inter_closedSet_le_of_lineSlice_le`,
  `Convex.Plank.volume_real_inter_closedSet_le_of_lineSlice_le`,
  `Convex.Plank.volume_real_inter_closedUnion_le`, `Convex.Plank.volume_real_inter_openUnion_le`.
- `Convex.insertCoord3`, `Convex.removeCoord3`, `Convex.coordSplit3Equiv`,
  `Convex.measurePreserving_coordSplit3Equiv`, `Convex.Plank.sliceCoordPlane`,
  `Convex.coordTube3`, `Convex.volume_coordTube_inter_eq_lintegral`,
  `Convex.volume_coordTube_inter_le_of_ae`, `Convex.volume_coordTube_inter_le`,
  `Convex.Plank.volume_coordTube_inter_openSet_eq_closedSet`,
  `Convex.Plank.volume_coordTube_inter_closedSet_le_of_abs_lt_one`,
  `Convex.Plank.volume_coordTube_inter_closedSet_le_of_abs_eq_one`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Planar plank orthogonal-slice Fubini integration -/

/-- Counterclockwise $90^\circ$ rotation $(-u_1, u_0)$ of a planar vector $u \in \mathbb{R}^2$. -/
def planarOrthVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u 1, u 0]

lemma planarOrthVec_def (u : EuclideanSpace ℝ (Fin 2)) :
    planarOrthVec u = WithLp.toLp 2 ![-u 1, u 0] := rfl

@[simp, grind =] lemma planarOrthVec_apply_zero (u : EuclideanSpace ℝ (Fin 2)) :
    planarOrthVec u 0 = -u 1 := rfl

@[simp, grind =] lemma planarOrthVec_apply_one (u : EuclideanSpace ℝ (Fin 2)) :
    planarOrthVec u 1 = u 0 := rfl

/-- The counterclockwise $90^\circ$ rotation `planarOrthVec` preserves Euclidean norm. -/
@[simp] lemma norm_planarOrthVec (u : EuclideanSpace ℝ (Fin 2)) : ‖planarOrthVec u‖ = ‖u‖ := by
  have hsq : ‖planarOrthVec u‖ ^ 2 = ‖u‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planarOrthVec_apply_zero,
      planarOrthVec_apply_one, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (planarOrthVec u), norm_nonneg u]

/-- Every vector $u \in \mathbb{R}^2$ is orthogonal to `planarOrthVec u`. -/
@[simp] lemma inner_planarOrthVec (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, planarOrthVec u⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    planarOrthVec_apply_zero, planarOrthVec_apply_one]; ring

@[simp] lemma inner_planarOrthVec_left (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarOrthVec u, u⟫ = 0 := by rw [real_inner_comm, inner_planarOrthVec]

private noncomputable def planarFrameEquiv (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := v 0 • u + v 1 • planarOrthVec u
  invFun x := WithLp.toLp 2 ![⟪x, u⟫, ⟪x, planarOrthVec u⟫]
  map_add' v w := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
  left_inv v := by
    ext i; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, inner_planarOrthVec,
      inner_planarOrthVec_left, norm_planarOrthVec, mul_zero, add_zero, zero_add]
    fin_cases i <;> simp
  right_inv x := by
    ext i; have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hu; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, planarOrthVec_apply_zero, planarOrthVec_apply_one]
    fin_cases i
    · simp only [Fin.zero_eta, planarOrthVec_apply_zero]; linear_combination (x 0) * hsq
    · simp only [Fin.mk_one, planarOrthVec_apply_one]; linear_combination (x 1) * hsq
  norm_map' v := by
    change ‖v 0 • u + v 1 • planarOrthVec u‖ = ‖v‖
    have h1 : ‖v 0 • u + v 1 • planarOrthVec u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu,
        norm_planarOrthVec, hu, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left,
        inner_smul_right, inner_planarOrthVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (v 0 • u + v 1 • planarOrthVec u), norm_nonneg v]

private lemma lintegral_indicator_slice {β : Type*} [MeasurableSpace β] (μ : Measure β)
    {I : Set ℝ} (hI : MeasurableSet I) {P : ℝ → β → Prop} {T : Set (ℝ × β)}
    (hT : ∀ r y, (r, y) ∈ T ↔ r ∈ I ∧ P r y) :
    ∫⁻ r, μ (Prod.mk r ⁻¹' T) = ∫⁻ r in I, μ {y | P r y} := by
  rw [show (fun r : ℝ ↦ μ (Prod.mk r ⁻¹' T)) = I.indicator (fun r ↦ μ {y | P r y}) by
    funext r; by_cases hr : r ∈ I
    · rw [Set.indicator_of_mem hr]; congr 1; ext y; simp [hT, hr]
    · rw [Set.indicator_of_notMem hr, show Prod.mk r ⁻¹' T = ∅ by ext y; simp [hT, hr],
        measure_empty], lintegral_indicator hI]

private lemma inner_planarFrame_unitNormal (P : Plank (EuclideanSpace ℝ (Fin 2))) (r s : ℝ) :
    ⟪r • P.unitNormal + s • planarOrthVec P.unitNormal, P.unitNormal⟫ = r := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, P.norm_unitNormal,
    inner_planarOrthVec_left]; ring

namespace Plank

/-- Fubini orthogonal-slice integral identity for a closed planar plank `P` and measurable set `S`.
-/
theorem volume_inter_closedSet_eq_lintegral (P : Plank (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    volume (S ∩ P.closedSet) =
      ∫⁻ r in Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2),
        volume {s : ℝ | r • P.unitNormal + s • planarOrthVec P.unitNormal ∈ S} := by
  let U := planarFrameEquiv P.unitNormal P.norm_unitNormal
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving (U ∘ e.symm) := U.measurePreserving.comp
    (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).symm _)
  rw [← hmp.measure_preimage (hS.inter P.measurableSet_closedSet).nullMeasurableSet,
    Measure.volume_eq_prod,
    Measure.prod_apply ((hS.inter P.measurableSet_closedSet).preimage hmp.measurable)]
  refine lintegral_indicator_slice volume measurableSet_Icc fun r s ↦ ?_
  have hUe : (U ∘ e.symm) (r, s) = r • P.unitNormal + s • planarOrthVec P.unitNormal := rfl
  simp only [Set.mem_preimage, Set.mem_inter_iff, hUe, Plank.mem_closedSet_iff,
    inner_planarFrame_unitNormal, abs_le, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1⟩,
    fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩

/-- Fubini orthogonal-slice integral identity for an open planar plank `P` and measurable set `S`.
-/
theorem volume_inter_openSet_eq_lintegral (P : Plank (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    volume (S ∩ P.openSet) =
      ∫⁻ r in Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2),
        volume {s : ℝ | r • P.unitNormal + s • planarOrthVec P.unitNormal ∈ S} := by
  let U := planarFrameEquiv P.unitNormal P.norm_unitNormal
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving (U ∘ e.symm) := U.measurePreserving.comp
    (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).symm _)
  rw [← hmp.measure_preimage (hS.inter P.measurableSet_openSet).nullMeasurableSet,
    Measure.volume_eq_prod,
    Measure.prod_apply ((hS.inter P.measurableSet_openSet).preimage hmp.measurable),
    ← setLIntegral_congr Ioo_ae_eq_Icc]
  refine lintegral_indicator_slice volume measurableSet_Ioo fun r s ↦ ?_
  have hUe : (U ∘ e.symm) (r, s) = r • P.unitNormal + s • planarOrthVec P.unitNormal := rfl
  simp only [Set.mem_preimage, Set.mem_inter_iff, hUe, Plank.mem_openSet_iff,
    inner_planarFrame_unitNormal, abs_lt, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1⟩,
    fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩

/-- Boundary-measure-zero equality for planar planks: intersecting a measurable set `S` with the
open plank `P.openSet` or closed plank `P.closedSet` gives the same planar Lebesgue measure. -/
theorem volume_inter_openSet_eq_closedSet (P : Plank (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    volume (S ∩ P.openSet) = volume (S ∩ P.closedSet) :=
  (P.volume_inter_openSet_eq_lintegral hS).trans (P.volume_inter_closedSet_eq_lintegral hS).symm

/-- Almost-everywhere planar plank orthogonal-slice Fubini bound: if for a.e.
`r ∈ [P.shift - P.width / 2, P.shift + P.width / 2]` the orthogonal line slice meets `S` in 1D
measure at most `M`, then $\mathrm{vol}_2(S \cap \overline{P}) \le M \cdot w(P)$. -/
theorem volume_inter_closedSet_le_of_ae_lineSlice_le (P : Plank (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ᵐ r ∂volume.restrict (Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2)),
      volume {s : ℝ | r • P.unitNormal + s • planarOrthVec P.unitNormal ∈ S} ≤ ENNReal.ofReal M) :
    volume (S ∩ P.closedSet) ≤ ENNReal.ofReal (M * P.width) := by
  rw [P.volume_inter_closedSet_eq_lintegral hS]
  refine (lintegral_mono_ae hslice).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hM]; congr 1; ring

/-- Planar plank orthogonal-slice Fubini bound for closed planks over
`r ∈ [P.shift - P.width / 2, P.shift + P.width / 2]`. -/
theorem volume_inter_closedSet_le_of_lineSlice_le (P : Plank (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ r ∈ Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2),
      volume {s : ℝ | r • P.unitNormal + s • planarOrthVec P.unitNormal ∈ S} ≤ ENNReal.ofReal M) :
    volume (S ∩ P.closedSet) ≤ ENNReal.ofReal (M * P.width) :=
  P.volume_inter_closedSet_le_of_ae_lineSlice_le hS hM
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hslice))

/-- Planar plank orthogonal-slice Fubini bound for open planks over
`r ∈ [P.shift - P.width / 2, P.shift + P.width / 2]`. -/
theorem volume_inter_openSet_le_of_lineSlice_le (P : Plank (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ r ∈ Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2),
      volume {s : ℝ | r • P.unitNormal + s • planarOrthVec P.unitNormal ∈ S} ≤ ENNReal.ofReal M) :
    volume (S ∩ P.openSet) ≤ ENNReal.ofReal (M * P.width) :=
  (P.volume_inter_openSet_eq_closedSet hS).trans_le
    (P.volume_inter_closedSet_le_of_lineSlice_le hS hM hslice)

/-- Real-valued planar plank Fubini bound for closed planks. -/
theorem volume_real_inter_closedSet_le_of_lineSlice_le (P : Plank (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ r ∈ Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2),
      volume {s : ℝ | r • P.unitNormal + s • planarOrthVec P.unitNormal ∈ S} ≤ ENNReal.ofReal M) :
    volume.real (S ∩ P.closedSet) ≤ M * P.width := by
  rw [Measure.real, ← ENNReal.toReal_ofReal (mul_nonneg hM P.width_nonneg)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (P.volume_inter_closedSet_le_of_lineSlice_le hS hM hslice)

/-- Real-valued planar plank Fubini bound for open planks. -/
theorem volume_real_inter_openSet_le_of_lineSlice_le (P : Plank (EuclideanSpace ℝ (Fin 2)))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ r ∈ Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2),
      volume {s : ℝ | r • P.unitNormal + s • planarOrthVec P.unitNormal ∈ S} ≤ ENNReal.ofReal M) :
    volume.real (S ∩ P.openSet) ≤ M * P.width := by
  rw [Measure.real, ← ENNReal.toReal_ofReal (mul_nonneg hM P.width_nonneg)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (P.volume_inter_openSet_le_of_lineSlice_le hS hM hslice)

/-- Finite-union planar plank Fubini bound for closed planks. -/
theorem volume_real_inter_closedUnion_le (C : Finset (Plank (EuclideanSpace ℝ (Fin 2))))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ P ∈ C, ∀ r ∈ Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2),
      volume {s : ℝ | r • P.unitNormal + s • planarOrthVec P.unitNormal ∈ S} ≤ ENNReal.ofReal M) :
    volume.real (S ∩ closedUnion C) ≤ M * totalWidth C := by
  rw [show S ∩ closedUnion C = ⋃ P ∈ C, (S ∩ P.closedSet) by ext; simp [Plank.mem_closedUnion_iff],
    Plank.totalWidth_def, Finset.mul_sum]
  exact (measureReal_biUnion_finset_le C (fun P ↦ S ∩ P.closedSet)).trans
    (Finset.sum_le_sum fun P hP ↦
      P.volume_real_inter_closedSet_le_of_lineSlice_le hS hM (hslice P hP))

/-- Finite-union planar plank Fubini bound for open planks. -/
theorem volume_real_inter_openUnion_le (C : Finset (Plank (EuclideanSpace ℝ (Fin 2))))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ P ∈ C, ∀ r ∈ Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2),
      volume {s : ℝ | r • P.unitNormal + s • planarOrthVec P.unitNormal ∈ S} ≤ ENNReal.ofReal M) :
    volume.real (S ∩ openUnion C) ≤ M * totalWidth C := by
  rw [show S ∩ openUnion C = ⋃ P ∈ C, (S ∩ P.openSet) by ext; simp [Plank.mem_openUnion_iff],
    Plank.totalWidth_def, Finset.mul_sum]
  exact (measureReal_biUnion_finset_le C (fun P ↦ S ∩ P.openSet)).trans
    (Finset.sum_le_sum fun P hP ↦
      P.volume_real_inter_openSet_le_of_lineSlice_le hS hM (hslice P hP))

end Plank

/-! ### 2. Coordinate-plane slicing of 3D planks and coordinate-tube Fubini -/

/-- Insert a scalar coordinate `z` at axis `k : Fin 3` into `q : EuclideanSpace ℝ (Fin 2)`. -/
def insertCoord3 (k : Fin 3) (z : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (k.insertNth z q.ofLp)

lemma insertCoord3_def (k : Fin 3) (z : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    insertCoord3 k z q = WithLp.toLp 2 (k.insertNth z q.ofLp) := rfl

/-- Delete coordinate `k : Fin 3` from a 3D vector `x : EuclideanSpace ℝ (Fin 3)`. -/
def removeCoord3 (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (k.removeNth x.ofLp)

lemma removeCoord3_def (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    removeCoord3 k x = WithLp.toLp 2 (k.removeNth x.ofLp) := rfl

@[simp, grind =] lemma insertCoord3_apply_self (k : Fin 3) (z : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : insertCoord3 k z q k = z :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) k z q.ofLp

@[simp, grind =] lemma insertCoord3_apply_succAbove (k : Fin 3) (z : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : insertCoord3 k z q (k.succAbove j) = q j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) k z q.ofLp j

@[simp, grind =] lemma removeCoord3_apply (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 2) :
    removeCoord3 k x j = x (k.succAbove j) := rfl

@[simp, grind =] lemma removeCoord3_insertCoord3 (k : Fin 3) (z : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : removeCoord3 k (insertCoord3 k z q) = q := by ext j; simp

@[simp, grind =] lemma insertCoord3_removeCoord3 (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    insertCoord3 k (x k) (removeCoord3 k x) = x := by
  have h : k.insertNth (x k) (k.removeNth x.ofLp) = x.ofLp :=
    (Fin.insertNth_eq_iff (α := fun _ ↦ ℝ) (p := k) (a := x k)
      (f := k.removeNth x.ofLp) (g := x.ofLp)).mpr ⟨rfl, rfl⟩
  ext i; exact congrFun h i

/-- Inner product decomposition along coordinate axis `k : Fin 3`. -/
lemma inner_insertCoord3 (k : Fin 3) (z : ℝ) (q : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪insertCoord3 k z q, x⟫ = ⟪q, removeCoord3 k x⟫ + z * x k := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Fin.sum_univ_succAbove _ k]
  simp only [insertCoord3_apply_self, insertCoord3_apply_succAbove, removeCoord3_apply]; ring

/-- Pythagorean norm decomposition along coordinate axis `k : Fin 3`. -/
lemma norm_removeCoord3_sq_add (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖removeCoord3 k x‖ ^ 2 + (x k) ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_succAbove _ k]; simp only [removeCoord3_apply]; ring

/-- Measure-preserving equivalence splitting `EuclideanSpace ℝ (Fin 3)` into the `k`-th
coordinate and the remaining `EuclideanSpace ℝ (Fin 2)` coordinates. -/
def coordSplit3Equiv (k : Fin 3) : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

@[simp] lemma coordSplit3Equiv_apply (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordSplit3Equiv k x = (x k, removeCoord3 k x) := by ext <;> rfl

@[simp] lemma coordSplit3Equiv_symm_apply (k : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (coordSplit3Equiv k).symm p = insertCoord3 k p.1 p.2 := rfl

/-- `coordSplit3Equiv k` preserves Lebesgue volume. -/
theorem measurePreserving_coordSplit3Equiv (k : Fin 3) : MeasurePreserving (coordSplit3Equiv k) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) k)).trans
    ((MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm)

namespace Plank

lemma one_sub_unitNormal_sq_pos (P : Plank (EuclideanSpace ℝ (Fin 3))) {k : Fin 3}
    (hk : |P.unitNormal k| < 1) : 0 < 1 - (P.unitNormal k) ^ 2 := by
  have habs := abs_lt.mp hk; nlinarith

lemma norm_removeCoord3_unitNormal (P : Plank (EuclideanSpace ℝ (Fin 3))) (k : Fin 3) :
    ‖removeCoord3 k P.unitNormal‖ = Real.sqrt (1 - (P.unitNormal k) ^ 2) := by
  have h := norm_removeCoord3_sq_add k P.unitNormal
  rw [P.norm_unitNormal, one_pow] at h
  rw [show 1 - P.unitNormal k ^ 2 = ‖removeCoord3 k P.unitNormal‖ ^ 2 by linarith,
    Real.sqrt_sq (norm_nonneg _)]

/-- The planar plank obtained by intersecting a 3D plank `P` (with $|u_k| < 1$) with the
coordinate plane $\{x \in \mathbb{R}^3 : x_k = z\}$. -/
noncomputable def sliceCoordPlane (P : Plank (EuclideanSpace ℝ (Fin 3))) (k : Fin 3) (z : ℝ)
    (hk : |P.unitNormal k| < 1) : Plank (EuclideanSpace ℝ (Fin 2)) :=
  Plank.ofUnitNormal ((1 / Real.sqrt (1 - (P.unitNormal k) ^ 2)) • removeCoord3 k P.unitNormal)
    (by
      have hpos := Real.sqrt_pos.mpr (one_sub_unitNormal_sq_pos P hk)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_removeCoord3_unitNormal,
        one_div_mul_cancel hpos.ne'])
    (P.width / Real.sqrt (1 - (P.unitNormal k) ^ 2))
    (div_pos P.width_pos (Real.sqrt_pos.mpr (one_sub_unitNormal_sq_pos P hk)))
    ((P.shift - z * P.unitNormal k) / Real.sqrt (1 - (P.unitNormal k) ^ 2))

/-- Unit normal formula for the coordinate-plane slice `P.sliceCoordPlane k z hk`. -/
@[simp] theorem unitNormal_sliceCoordPlane (P : Plank (EuclideanSpace ℝ (Fin 3))) (k : Fin 3)
    (z : ℝ) (hk : |P.unitNormal k| < 1) :
    (P.sliceCoordPlane k z hk).unitNormal =
      (1 / Real.sqrt (1 - (P.unitNormal k) ^ 2)) • removeCoord3 k P.unitNormal :=
  Plank.unitNormal_ofUnitNormal _ _ _ _ _

/-- Width formula for the coordinate-plane slice `P.sliceCoordPlane k z hk`. -/
@[simp] theorem width_sliceCoordPlane (P : Plank (EuclideanSpace ℝ (Fin 3))) (k : Fin 3) (z : ℝ)
    (hk : |P.unitNormal k| < 1) :
    (P.sliceCoordPlane k z hk).width = P.width / Real.sqrt (1 - (P.unitNormal k) ^ 2) :=
  Plank.width_ofUnitNormal _ _ _ _ _

@[simp] lemma shift_sliceCoordPlane (P : Plank (EuclideanSpace ℝ (Fin 3))) (k : Fin 3) (z : ℝ)
    (hk : |P.unitNormal k| < 1) :
    (P.sliceCoordPlane k z hk).shift =
      (P.shift - z * P.unitNormal k) / Real.sqrt (1 - (P.unitNormal k) ^ 2) :=
  Plank.shift_ofUnitNormal _ _ _ _ _

private lemma abs_sliceCoordPlane_eq (P : Plank (EuclideanSpace ℝ (Fin 3))) (k : Fin 3) (z : ℝ)
    (hk : |P.unitNormal k| < 1) (q : EuclideanSpace ℝ (Fin 2)) :
    |⟪q, (P.sliceCoordPlane k z hk).unitNormal⟫ - (P.sliceCoordPlane k z hk).shift| =
      |⟪insertCoord3 k z q, P.unitNormal⟫ - P.shift| / Real.sqrt (1 - (P.unitNormal k) ^ 2) := by
  have hpos := Real.sqrt_pos.mpr (one_sub_unitNormal_sq_pos P hk)
  rw [unitNormal_sliceCoordPlane, shift_sliceCoordPlane, inner_smul_right, inner_insertCoord3,
    show 1 / Real.sqrt (1 - (P.unitNormal k) ^ 2) * ⟪q, removeCoord3 k P.unitNormal⟫ -
      (P.shift - z * P.unitNormal k) / Real.sqrt (1 - (P.unitNormal k) ^ 2) =
      (⟪q, removeCoord3 k P.unitNormal⟫ + z * P.unitNormal k - P.shift) /
        Real.sqrt (1 - (P.unitNormal k) ^ 2) by ring, abs_div, abs_of_pos hpos]

/-- Membership in the closed coordinate-plane slice plank is equivalent to membership of the
lifted 3D point in the closed 3D plank. -/
@[grind =] theorem mem_closedSet_sliceCoordPlane_iff (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (k : Fin 3) (z : ℝ) (hk : |P.unitNormal k| < 1) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ (P.sliceCoordPlane k z hk).closedSet ↔ insertCoord3 k z q ∈ P.closedSet := by
  have hpos := Real.sqrt_pos.mpr (one_sub_unitNormal_sq_pos P hk)
  rw [Plank.mem_closedSet_iff, Plank.mem_closedSet_iff, abs_sliceCoordPlane_eq,
    width_sliceCoordPlane, div_div, div_le_iff₀ hpos]
  rw [show P.width / (Real.sqrt (1 - (P.unitNormal k) ^ 2) * 2) *
      Real.sqrt (1 - (P.unitNormal k) ^ 2) = P.width / 2 by field_simp [hpos.ne']]

/-- Membership in the open coordinate-plane slice plank is equivalent to membership of the
lifted 3D point in the open 3D plank. -/
@[grind =] theorem mem_openSet_sliceCoordPlane_iff (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (k : Fin 3) (z : ℝ) (hk : |P.unitNormal k| < 1) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ (P.sliceCoordPlane k z hk).openSet ↔ insertCoord3 k z q ∈ P.openSet := by
  have hpos := Real.sqrt_pos.mpr (one_sub_unitNormal_sq_pos P hk)
  rw [Plank.mem_openSet_iff, Plank.mem_openSet_iff, abs_sliceCoordPlane_eq,
    width_sliceCoordPlane, div_div, div_lt_iff₀ hpos]
  rw [show P.width / (Real.sqrt (1 - (P.unitNormal k) ^ 2) * 2) *
      Real.sqrt (1 - (P.unitNormal k) ^ 2) = P.width / 2 by field_simp [hpos.ne']]

end Plank

/-- The 3D coordinate tube $\{x \in \mathbb{R}^3 : x_k \in [0, 1] \text{ and } \pi_k(x) \in A\}$
over a planar base set `A : Set (EuclideanSpace ℝ (Fin 2))`. -/
def coordTube3 (k : Fin 3) (A : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x k ∈ Set.Icc (0 : ℝ) 1 ∧ removeCoord3 k x ∈ A}

lemma coordTube3_def (k : Fin 3) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    coordTube3 k A = {x | x k ∈ Set.Icc (0 : ℝ) 1 ∧ removeCoord3 k x ∈ A} := rfl

@[simp, grind =] lemma mem_coordTube3_iff (k : Fin 3) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ coordTube3 k A ↔ x k ∈ Set.Icc (0 : ℝ) 1 ∧ removeCoord3 k x ∈ A := Iff.rfl

lemma measurableSet_coordTube3 (k : Fin 3) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) : MeasurableSet (coordTube3 k A) := by
  rw [show coordTube3 k A = coordSplit3Equiv k ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ A) by ext x; simp]
  exact (measurableSet_Icc.prod hA).preimage (coordSplit3Equiv k).measurable

/-- Fubini integral identity for 3D coordinate tubes: the 3D Lebesgue measure of
`coordTube3 k A ∩ S` equals $\int_0^1 \mathrm{vol}_2(\{q \in A : \iota_k(z, q) \in S\})\,dz$. -/
theorem volume_coordTube_inter_eq_lintegral (k : Fin 3) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S) :
    volume (coordTube3 k A ∩ S) =
      ∫⁻ z in Set.Icc (0 : ℝ) 1,
        volume {q : EuclideanSpace ℝ (Fin 2) | q ∈ A ∧ insertCoord3 k z q ∈ S} := by
  have hmp : MeasurePreserving (coordSplit3Equiv k).symm :=
    (measurePreserving_coordSplit3Equiv k).symm _
  have hmem : ∀ z q, (z, q) ∈ (coordSplit3Equiv k).symm ⁻¹' (coordTube3 k A ∩ S) ↔
      z ∈ Set.Icc (0 : ℝ) 1 ∧ (q ∈ A ∧ insertCoord3 k z q ∈ S) := fun z q ↦ by
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_coordTube3_iff, coordSplit3Equiv_symm_apply,
      insertCoord3_apply_self, removeCoord3_insertCoord3, and_assoc]
  rw [← hmp.measure_preimage ((measurableSet_coordTube3 k hA).inter hS).nullMeasurableSet,
    Measure.volume_eq_prod,
    Measure.prod_apply (((measurableSet_coordTube3 k hA).inter hS).preimage hmp.measurable),
    lintegral_indicator_slice volume measurableSet_Icc hmem]

/-- Almost-everywhere 3D coordinate-tube Fubini bound: if for a.e. $z \in [0, 1]$ the slice
$\{q \in A : \iota_k(z, q) \in S\}$ has 2D volume at most $M$, then
$\mathrm{vol}_3(\mathrm{tube}_k(A) \cap S) \le M$. -/
theorem volume_coordTube_inter_le_of_ae (k : Fin 3) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S) {M : ℝ}
    (hslice : ∀ᵐ z ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      volume {q : EuclideanSpace ℝ (Fin 2) | q ∈ A ∧ insertCoord3 k z q ∈ S} ≤ ENNReal.ofReal M) :
    volume (coordTube3 k A ∩ S) ≤ ENNReal.ofReal M := by
  rw [volume_coordTube_inter_eq_lintegral k hA hS]
  exact (lintegral_mono_ae hslice).trans_eq (by rw [setLIntegral_const]; simp)

/-- 3D coordinate-tube Fubini bound: if every slice $\{q \in A : \iota_k(z, q) \in S\}$ for
$z \in [0, 1]$ has 2D volume at most $M$, then $\mathrm{vol}_3(\mathrm{tube}_k(A) \cap S) \le M$. -/
theorem volume_coordTube_inter_le (k : Fin 3) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S) {M : ℝ}
    (hslice : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      volume {q : EuclideanSpace ℝ (Fin 2) | q ∈ A ∧ insertCoord3 k z q ∈ S} ≤ ENNReal.ofReal M) :
    volume (coordTube3 k A ∩ S) ≤ ENNReal.ofReal M :=
  volume_coordTube_inter_le_of_ae k hA hS
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hslice))

/-- Real-valued 3D coordinate-tube Fubini bound. -/
theorem volume_real_coordTube_inter_le (k : Fin 3) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S)
    {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      volume {q : EuclideanSpace ℝ (Fin 2) | q ∈ A ∧ insertCoord3 k z q ∈ S} ≤ ENNReal.ofReal M) :
    volume.real (coordTube3 k A ∩ S) ≤ M := by
  rw [Measure.real, ← ENNReal.toReal_ofReal hM]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_coordTube_inter_le k hA hS hslice)

namespace Plank

private lemma removeCoord3_eq_zero_of_abs_eq_one (P : Plank (EuclideanSpace ℝ (Fin 3)))
    {k : Fin 3} (hk : |P.unitNormal k| = 1) : removeCoord3 k P.unitNormal = 0 := by
  have h := norm_removeCoord3_unitNormal P k
  rw [← sq_abs, hk, one_pow, sub_self, Real.sqrt_zero] at h
  exact norm_eq_zero.mp h

/-- Open-vs-closed volume equality for a spatial plank `P` intersected with `coordTube3 k A`. -/
theorem volume_coordTube_inter_openSet_eq_closedSet (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (k : Fin 3) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    volume (coordTube3 k A ∩ P.openSet) = volume (coordTube3 k A ∩ P.closedSet) := by
  have hle : |P.unitNormal k| ≤ 1 := by
    have h := norm_removeCoord3_sq_add k P.unitNormal
    rw [P.norm_unitNormal, one_pow] at h
    nlinarith [sq_nonneg ‖removeCoord3 k P.unitNormal‖, abs_nonneg (P.unitNormal k),
      sq_abs (P.unitNormal k)]
  rcases lt_or_eq_of_le hle with hk | hk
  · rw [volume_coordTube_inter_eq_lintegral k hA P.measurableSet_openSet,
      volume_coordTube_inter_eq_lintegral k hA P.measurableSet_closedSet]
    refine setLIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
    have ho : {q : EuclideanSpace ℝ (Fin 2) | q ∈ A ∧ insertCoord3 k z q ∈ P.openSet} =
        A ∩ (P.sliceCoordPlane k z hk).openSet := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ← mem_openSet_sliceCoordPlane_iff P k z hk]
    have hc : {q : EuclideanSpace ℝ (Fin 2) | q ∈ A ∧ insertCoord3 k z q ∈ P.closedSet} =
        A ∩ (P.sliceCoordPlane k z hk).closedSet := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ← mem_closedSet_sliceCoordPlane_iff P k z hk]
    rw [ho, hc, (P.sliceCoordPlane k z hk).volume_inter_openSet_eq_closedSet hA]
  · have hmp : MeasurePreserving (coordSplit3Equiv k).symm :=
      (measurePreserving_coordSplit3Equiv k).symm _
    have hrem := removeCoord3_eq_zero_of_abs_eq_one P hk
    let Io : Set ℝ := {z ∈ Set.Icc (0 : ℝ) 1 | |z * P.unitNormal k - P.shift| < P.width / 2}
    let Ic : Set ℝ := {z ∈ Set.Icc (0 : ℝ) 1 | |z * P.unitNormal k - P.shift| ≤ P.width / 2}
    have hpre_o : (coordSplit3Equiv k).symm ⁻¹' (coordTube3 k A ∩ P.openSet) = Io ×ˢ A := by
      ext ⟨z, q⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, mem_coordTube3_iff,
        coordSplit3Equiv_symm_apply, insertCoord3_apply_self, removeCoord3_insertCoord3,
        Plank.mem_openSet_iff, inner_insertCoord3, hrem, inner_zero_right, zero_add,
        Set.mem_prod, Io, Set.mem_ofPred_eq]; tauto
    have hpre_c : (coordSplit3Equiv k).symm ⁻¹' (coordTube3 k A ∩ P.closedSet) = Ic ×ˢ A := by
      ext ⟨z, q⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, mem_coordTube3_iff,
        coordSplit3Equiv_symm_apply, insertCoord3_apply_self, removeCoord3_insertCoord3,
        Plank.mem_closedSet_iff, inner_insertCoord3, hrem, inner_zero_right, zero_add,
        Set.mem_prod, Ic, Set.mem_ofPred_eq]; tauto
    have hm_o := (measurableSet_coordTube3 k hA).inter P.measurableSet_openSet
    have hm_c := (measurableSet_coordTube3 k hA).inter P.measurableSet_closedSet
    rw [← hmp.measure_preimage hm_o.nullMeasurableSet,
      ← hmp.measure_preimage hm_c.nullMeasurableSet,
      hpre_o, hpre_c, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
    congr 1; rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hk with hu | hu
    · have ho : Io = Set.Icc 0 1 ∩ Set.Ioo (P.shift - P.width / 2) (P.shift + P.width / 2) := by
        ext z
        simp only [Io, hu, mul_one, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo, abs_lt]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
      have hc : Ic = Set.Icc 0 1 ∩ Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2) := by
        ext z
        simp only [Ic, hu, mul_one, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, abs_le]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
      rw [ho, hc]
      exact measure_congr
        (Filter.EventuallyEqSet.inter (.of_forall fun _ ↦ Iff.rfl) Ioo_ae_eq_Icc)
    · have ho : Io = Set.Icc 0 1 ∩ Set.Ioo (-P.shift - P.width / 2) (-P.shift + P.width / 2) := by
        ext z; simp only [Io, hu, mul_neg, mul_one, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_Ioo, abs_lt]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
      have hc : Ic = Set.Icc 0 1 ∩ Set.Icc (-P.shift - P.width / 2) (-P.shift + P.width / 2) := by
        ext z; simp only [Ic, hu, mul_neg, mul_one, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_Icc, abs_le]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
      rw [ho, hc]
      exact measure_congr
        (Filter.EventuallyEqSet.inter (.of_forall fun _ ↦ Iff.rfl) Ioo_ae_eq_Icc)

/-- Coordinate-tube plank volume bound when $|u_k| < 1$: if every slice $P_z$ ($z \in [0, 1]$)
meets `A` in 2D volume at most $B \cdot w(P_z)$, then
$\mathrm{vol}_3(T_k(A) \cap \overline{P}) \le \frac{B}{\sqrt{1 - u_k^2}}\, w(P)$. -/
theorem volume_coordTube_inter_closedSet_le_of_abs_lt_one (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (k : Fin 3) (hk : |P.unitNormal k| < 1) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) {B : ℝ}
    (hslice : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      volume (A ∩ (P.sliceCoordPlane k z hk).closedSet) ≤
        ENNReal.ofReal (B * (P.sliceCoordPlane k z hk).width)) :
    volume (coordTube3 k A ∩ P.closedSet) ≤
      ENNReal.ofReal (B / Real.sqrt (1 - (P.unitNormal k) ^ 2) * P.width) := by
  refine volume_coordTube_inter_le k hA P.measurableSet_closedSet fun z hz ↦ ?_
  have hc : {q : EuclideanSpace ℝ (Fin 2) | q ∈ A ∧ insertCoord3 k z q ∈ P.closedSet} =
      A ∩ (P.sliceCoordPlane k z hk).closedSet := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ← mem_closedSet_sliceCoordPlane_iff P k z hk]
  rw [hc]
  refine (hslice z hz).trans_eq ?_
  rw [width_sliceCoordPlane]; congr 1; ring

/-- Coordinate-tube plank volume bound when $|u_k| = 1$: an axis-parallel plank satisfies
$\mathrm{vol}_3(T_k(A) \cap \overline{P}) \le \mathrm{vol}_2(A) \cdot w(P)$. -/
theorem volume_coordTube_inter_closedSet_le_of_abs_eq_one (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (k : Fin 3) (hk : |P.unitNormal k| = 1) {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) :
    volume (coordTube3 k A ∩ P.closedSet) ≤ volume A * ENNReal.ofReal P.width := by
  have hmp : MeasurePreserving (coordSplit3Equiv k).symm :=
    (measurePreserving_coordSplit3Equiv k).symm _
  have hrem := removeCoord3_eq_zero_of_abs_eq_one P hk
  let Ic : Set ℝ := {z ∈ Set.Icc (0 : ℝ) 1 | |z * P.unitNormal k - P.shift| ≤ P.width / 2}
  have hpre : (coordSplit3Equiv k).symm ⁻¹' (coordTube3 k A ∩ P.closedSet) = Ic ×ˢ A := by
    ext ⟨z, q⟩; simp only [Set.mem_preimage, Set.mem_inter_iff, mem_coordTube3_iff,
      coordSplit3Equiv_symm_apply, insertCoord3_apply_self, removeCoord3_insertCoord3,
      Plank.mem_closedSet_iff, inner_insertCoord3, hrem, inner_zero_right, zero_add,
      Set.mem_prod, Ic, Set.mem_ofPred_eq]; tauto
  have hm_c := (measurableSet_coordTube3 k hA).inter P.measurableSet_closedSet
  rw [← hmp.measure_preimage hm_c.nullMeasurableSet,
    hpre, Measure.volume_eq_prod, Measure.prod_prod, mul_comm]
  refine mul_le_mul_right ?_ (volume A)
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hk with hu | hu
  · refine (measure_mono (t := Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2))
      fun z hz ↦ ?_).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
    simp only [Ic, hu, mul_one, Set.mem_ofPred_eq, abs_le] at hz
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  · refine (measure_mono (t := Set.Icc (-P.shift - P.width / 2) (-P.shift + P.width / 2))
      fun z hz ↦ ?_).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
    simp only [Ic, hu, mul_neg, mul_one, Set.mem_ofPred_eq, abs_le] at hz
    exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩

end Plank

end Convex
