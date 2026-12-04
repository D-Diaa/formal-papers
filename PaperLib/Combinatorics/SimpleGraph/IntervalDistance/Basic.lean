module

public import PaperLib.Combinatorics.SmallUnitDistance.Basic

/-!
# Ambient Interval-Distance Graphs, Scaling, 1D Chromatic Numbers, and Polychromatic Points

This module develops foundational metric, homothetic, chromatic, and topological-boundary theory
for ambient interval-distance graphs on metric spaces and real normed spaces, extending
`PaperLib.Combinatorics.SmallUnitDistance.Basic`:

1. **Ambient interval-distance graphs and isometry functoriality**:
   `PaperLib.SimpleGraph.intervalDistGraph`, `PaperLib.SimpleGraph.intervalDistGraph_def`,
   `PaperLib.SimpleGraph.intervalDistGraph_adj`,
   `PaperLib.SimpleGraph.intervalDistGraph_adj_of_pos`,
   `PaperLib.SimpleGraph.intervalDistGraph_mono`,
   `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_mono`,
   `PaperLib.SimpleGraph.intervalDistGraph_one_one_eq_unitDistGraph`,
   `PaperLib.Isometry.intervalDistGraphEmbedding`, and
   `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_le_of_isometry`.
2. **Homothetic scaling and symmetric/asymmetric interval equivalence** on real normed spaces:
   `PaperLib.SimpleGraph.intervalDistGraphSmulIso`,
   `PaperLib.SimpleGraph.intervalDistGraphSymIsoUnitLeft`,
   `PaperLib.SimpleGraph.intervalDistGraphUnitLeftIsoSym`,
   `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_sym_eq`,
   `PaperLib.SimpleGraph.colorable_intervalDistGraph_sym_iff`,
   `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_smul_eq`,
   `PaperLib.SimpleGraph.colorable_intervalDistGraph_smul_iff`,
   `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_unit_left_eq`, and
   `PaperLib.SimpleGraph.colorable_intervalDistGraph_unit_left_iff`.
3. **One-dimensional interval-distance chromatic numbers**:
   `PaperLib.SimpleGraph.not_colorable_two_intervalDistGraph_real_of_pos`,
   `PaperLib.SimpleGraph.three_le_chromaticNumber_intervalDistGraph_real_of_pos`,
   `PaperLib.SimpleGraph.three_le_chromaticNumber_intervalDistGraph_real_of_one_lt`,
   `PaperLib.SimpleGraph.colorable_three_intervalDistGraph_real`,
   `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_real_eq_three`, and the unit-distance
   contrast `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_real_one_one`.
4. **Polychromatic points, neighborhood exclusion, and connected-set bi-chromatic boundaries**:
   `PaperLib.Metric.IsPolychromaticOn`, `PaperLib.Metric.IsPolychromatic`,
   `PaperLib.Metric.isPolychromaticOn_def`, `PaperLib.Metric.isPolychromaticOn_iff`,
   `PaperLib.Metric.isPolychromatic_def`, `PaperLib.Metric.IsPolychromaticOn.mono_card`,
   `PaperLib.Metric.IsPolychromaticOn.mono_radius`, `PaperLib.Metric.IsPolychromaticOn.mono_set`,
   `PaperLib.Metric.IsPolychromaticOn.exists_finset_colors`,
   `PaperLib.Metric.IsPolychromaticOn.notMem_image_of_forall_adj`,
   `PaperLib.Metric.IsPolychromaticOn.notMem_of_ball_dist_subset_Icc`,
   `PaperLib.Metric.exists_isPolychromaticOn_two_of_isConnected`, and
   `PaperLib.Metric.exists_isPolychromatic_two_of_connectedSpace`.

## Main declarations

- `PaperLib.SimpleGraph.intervalDistGraph`, `PaperLib.SimpleGraph.intervalDistGraph_def`,
  `PaperLib.SimpleGraph.intervalDistGraph_adj`,
  `PaperLib.SimpleGraph.intervalDistGraph_adj_of_pos`,
  `PaperLib.SimpleGraph.intervalDistGraph_mono`,
  `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_mono`,
  `PaperLib.SimpleGraph.intervalDistGraph_one_one_eq_unitDistGraph`
- `PaperLib.Isometry.intervalDistGraphEmbedding`,
  `PaperLib.Isometry.intervalDistGraphEmbedding_apply`,
  `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_le_of_isometry`
- `PaperLib.SimpleGraph.intervalDistGraphSmulIso`,
  `PaperLib.SimpleGraph.intervalDistGraphSymIsoUnitLeft`,
  `PaperLib.SimpleGraph.intervalDistGraphUnitLeftIsoSym`,
  `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_sym_eq`,
  `PaperLib.SimpleGraph.colorable_intervalDistGraph_sym_iff`,
  `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_smul_eq`,
  `PaperLib.SimpleGraph.colorable_intervalDistGraph_smul_iff`,
  `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_unit_left_eq`,
  `PaperLib.SimpleGraph.colorable_intervalDistGraph_unit_left_iff`
- `PaperLib.SimpleGraph.not_colorable_two_intervalDistGraph_real_of_pos`,
  `PaperLib.SimpleGraph.three_le_chromaticNumber_intervalDistGraph_real_of_pos`,
  `PaperLib.SimpleGraph.three_le_chromaticNumber_intervalDistGraph_real_of_one_lt`,
  `PaperLib.SimpleGraph.colorable_three_intervalDistGraph_real`,
  `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_real_eq_three`,
  `PaperLib.SimpleGraph.chromaticNumber_intervalDistGraph_real_one_one`
- `PaperLib.Metric.IsPolychromaticOn`, `PaperLib.Metric.IsPolychromatic`,
  `PaperLib.Metric.isPolychromaticOn_def`, `PaperLib.Metric.isPolychromaticOn_iff`,
  `PaperLib.Metric.isPolychromatic_def`, `PaperLib.Metric.IsPolychromaticOn.mono_card`,
  `PaperLib.Metric.IsPolychromaticOn.mono_radius`, `PaperLib.Metric.IsPolychromaticOn.mono_set`,
  `PaperLib.Metric.IsPolychromaticOn.exists_finset_colors`,
  `PaperLib.Metric.IsPolychromaticOn.notMem_image_of_forall_adj`,
  `PaperLib.Metric.IsPolychromaticOn.notMem_of_ball_dist_subset_Icc`,
  `PaperLib.Metric.exists_isPolychromaticOn_two_of_isConnected`,
  `PaperLib.Metric.exists_isPolychromatic_two_of_connectedSpace`

## References

- D. G. Larman and C. A. Rogers, *The realization of distances within sets in Euclidean space*,
  Mathematika (1972), doi:10.1112/s0025579300004903.
- P. Erdős, R. L. Graham, P. Montgomery, B. L. Rothschild, J. Spencer, and E. G. Straus,
  *Euclidean Ramsey theorems. I*, Journal of Combinatorial Theory, Series A (1973),
  doi:10.1016/0097-3165(73)90011-3.
- G. Exoo and D. Ismailescu, *The Chromatic Number of the Plane is At Least 5: A New Proof*,
  Discrete & Computational Geometry (2020), doi:10.1007/s00454-019-00058-1.
- S. Shelah and A. Soifer, *Axiom of choice and chromatic number of the plane*,
  Journal of Combinatorial Theory, Series A (2003), doi:10.1016/s0097-3165(03)00102-x.
- A. Soifer, *The Mathematical Coloring Book*, Springer (2009),
  doi:10.1007/978-0-387-74642-5.
- J. Matoušek, *Lectures on Discrete Geometry*, Springer (2002),
  doi:10.1007/978-1-4613-0039-7.
-/

public section

namespace PaperLib

open _root_.SimpleGraph (unitDistGraph unitDistGraph_adj chromaticNumber_unitDistGraph_real
  chromaticNumber_mono chromaticNumber_congr colorable_congr le_chromaticNumber_iff_colorable
  Coloring)

namespace SimpleGraph

/-! ### Ambient interval-distance graphs -/

section AmbientIntervalGraph

variable {E : Type*} [MetricSpace E]

variable (E) in
/-- The ambient interval-distance graph on a metric space `E` for closed distance interval
`[a, b]`, joining distinct points `x ≠ y` whose metric distance lies in `Set.Icc a b`. -/
def intervalDistGraph (a b : ℝ) : _root_.SimpleGraph E where
  Adj x y := x ≠ y ∧ Dist.dist x y ∈ Set.Icc a b
  symm.symm _ _ h := ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

variable (E) in
/-- Definitional expansion of `PaperLib.SimpleGraph.intervalDistGraph`. -/
theorem intervalDistGraph_def (a b : ℝ) :
    intervalDistGraph E a b =
      _root_.SimpleGraph.mk (fun x y ↦ x ≠ y ∧ Dist.dist x y ∈ Set.Icc a b)
        ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [_root_.dist_comm]; exact h.2⟩⟩ ⟨fun _ h ↦ h.1 rfl⟩ := by
  rfl

/-- Two points in `E` are adjacent in `intervalDistGraph E a b` iff they are distinct and their
distance lies in `Set.Icc a b`. -/
@[simp, grind =]
theorem intervalDistGraph_adj {a b : ℝ} {x y : E} :
    (intervalDistGraph E a b).Adj x y ↔ x ≠ y ∧ Dist.dist x y ∈ Set.Icc a b :=
  Iff.rfl

/-- When the lower threshold `a` is strictly positive, distinctness is automatic from
`Dist.dist x y ∈ Set.Icc a b`. -/
theorem intervalDistGraph_adj_of_pos {a b : ℝ} (ha : 0 < a) {x y : E} :
    (intervalDistGraph E a b).Adj x y ↔ Dist.dist x y ∈ Set.Icc a b := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact dist_pos.mp (ha.trans_le h.1)

/-- Monotonicity of `intervalDistGraph` under interval inclusion `[a, b] ⊆ [a', b']`. -/
theorem intervalDistGraph_mono {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    intervalDistGraph E a b ≤ intervalDistGraph E a' b' := by
  intro x y hxy
  exact ⟨hxy.1, ha.trans hxy.2.1, hxy.2.2.trans hb⟩

/-- Monotonicity of the chromatic number of `intervalDistGraph` under interval inclusion. -/
theorem chromaticNumber_intervalDistGraph_mono {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (intervalDistGraph E a b).chromaticNumber ≤
      (intervalDistGraph E a' b').chromaticNumber :=
  chromaticNumber_mono _ (intervalDistGraph_mono ha hb)

/-- At `a = 1` and `b = 1`, `intervalDistGraph E 1 1` coincides with `unitDistGraph E`. -/
theorem intervalDistGraph_one_one_eq_unitDistGraph :
    intervalDistGraph E 1 1 = unitDistGraph E := by
  ext x y
  rw [intervalDistGraph_adj_of_pos zero_lt_one, unitDistGraph_adj]
  simp

end AmbientIntervalGraph

end SimpleGraph

/-! ### Isometry functoriality -/

section IsometryFunctor

variable {E E' : Type*} [MetricSpace E] [MetricSpace E']

/-- Any metric isometry `f : E → E'` induces an induced graph embedding between the ambient
interval-distance graphs `intervalDistGraph E a b` and `intervalDistGraph E' a b`. -/
def Isometry.intervalDistGraphEmbedding {a b : ℝ} {f : E → E'} (hf : Isometry f) :
    SimpleGraph.intervalDistGraph E a b ↪g SimpleGraph.intervalDistGraph E' a b where
  toFun := f
  inj' := hf.injective
  map_rel_iff' {x y} := by simp [hf.dist_eq, hf.injective.ne_iff]

/-- Evaluation of `PaperLib.Isometry.intervalDistGraphEmbedding` on a point `x : E`. -/
@[simp, grind =]
theorem Isometry.intervalDistGraphEmbedding_apply {a b : ℝ} {f : E → E'} (hf : Isometry f)
    (x : E) :
    Isometry.intervalDistGraphEmbedding hf (a := a) (b := b) x = f x := by
  rfl

/-- Chromatic monotonicity along a metric isometry `f : E → E'` for interval-distance graphs. -/
theorem SimpleGraph.chromaticNumber_intervalDistGraph_le_of_isometry {a b : ℝ} {f : E → E'}
    (hf : Isometry f) :
    (SimpleGraph.intervalDistGraph E a b).chromaticNumber ≤
      (SimpleGraph.intervalDistGraph E' a b).chromaticNumber :=
  _root_.SimpleGraph.chromaticNumber_mono_of_hom (Isometry.intervalDistGraphEmbedding hf).toHom

end IsometryFunctor

namespace SimpleGraph

/-! ### Homothetic scaling and symmetric/asymmetric interval equivalence -/

section HomotheticScaling

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Positive scalar multiplication `x ↦ c • x` (`0 < c`) defines a graph isomorphism between
`intervalDistGraph X a b` and `intervalDistGraph X (c * a) (c * b)`. -/
noncomputable def intervalDistGraphSmulIso {a b c : ℝ} (hc : 0 < c) :
    intervalDistGraph X a b ≃g intervalDistGraph X (c * a) (c * b) where
  toFun x := c • x
  invFun x := c⁻¹ • x
  left_inv x := by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  right_inv x := by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  map_rel_iff' {x y} := by
    change c • x ≠ c • y ∧ Dist.dist (c • x) (c • y) ∈ Set.Icc (c * a) (c * b) ↔
      x ≠ y ∧ Dist.dist x y ∈ Set.Icc a b
    rw [dist_smul₀, Real.norm_of_nonneg hc.le, Set.mem_Icc, Set.mem_Icc,
      mul_le_mul_iff_right₀ hc, mul_le_mul_iff_right₀ hc]
    have hinj : c • x ≠ c • y ↔ x ≠ y := not_congr
      ⟨fun h ↦ by simpa [smul_smul, hc.ne'] using congrArg (c⁻¹ • ·) h, congrArg (c • ·)⟩
    exact and_congr hinj Iff.rfl

/-- Forward evaluation of `PaperLib.SimpleGraph.intervalDistGraphSmulIso`. -/
@[simp, grind =]
theorem intervalDistGraphSmulIso_apply {a b c : ℝ} (hc : 0 < c) (x : X) :
    intervalDistGraphSmulIso (a := a) (b := b) hc x = c • x := by
  rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.intervalDistGraphSmulIso`. -/
@[simp, grind =]
theorem intervalDistGraphSmulIso_symm_apply {a b c : ℝ} (hc : 0 < c) (x : X) :
    (intervalDistGraphSmulIso (a := a) (b := b) hc).symm x = c⁻¹ • x := by
  rfl

/-- For `ε < 1`, scaling by `(1 - ε)⁻¹` transforms the symmetric interval-distance graph
`intervalDistGraph X (1 - ε) (1 + ε)` into `intervalDistGraph X 1 ((1 + ε) / (1 - ε))`. -/
noncomputable def intervalDistGraphSymIsoUnitLeft {ε : ℝ} (hε1 : ε < 1) :
    intervalDistGraph X (1 - ε) (1 + ε) ≃g intervalDistGraph X 1 ((1 + ε) / (1 - ε)) where
  toFun x := (1 - ε)⁻¹ • x
  invFun x := (1 - ε) • x
  left_inv x := by dsimp only; rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hε1).ne', one_smul]
  right_inv x := by dsimp only; rw [smul_smul, inv_mul_cancel₀ (sub_pos.mpr hε1).ne', one_smul]
  map_rel_iff' {x y} := by
    change (intervalDistGraph X 1 ((1 + ε) / (1 - ε))).Adj ((1 - ε)⁻¹ • x) ((1 - ε)⁻¹ • y) ↔
      (intervalDistGraph X (1 - ε) (1 + ε)).Adj x y
    have hc : 0 < (1 - ε)⁻¹ := inv_pos.mpr (sub_pos.mpr hε1)
    have hmul := (intervalDistGraphSmulIso (X := X) (a := 1 - ε) (b := 1 + ε) hc).map_rel_iff
      (a := x) (b := y)
    have h1 : (1 - ε)⁻¹ * (1 - ε) = 1 := inv_mul_cancel₀ (sub_pos.mpr hε1).ne'
    have h2 : (1 - ε)⁻¹ * (1 + ε) = (1 + ε) / (1 - ε) := inv_mul_eq_div _ _
    simpa only [intervalDistGraphSmulIso_apply, h1, h2] using hmul

/-- Forward evaluation of `PaperLib.SimpleGraph.intervalDistGraphSymIsoUnitLeft`. -/
@[simp, grind =]
theorem intervalDistGraphSymIsoUnitLeft_apply {ε : ℝ} (hε1 : ε < 1) (x : X) :
    intervalDistGraphSymIsoUnitLeft hε1 x = (1 - ε)⁻¹ • x := by
  rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.intervalDistGraphSymIsoUnitLeft`. -/
@[simp, grind =]
theorem intervalDistGraphSymIsoUnitLeft_symm_apply {ε : ℝ} (hε1 : ε < 1) (x : X) :
    (intervalDistGraphSymIsoUnitLeft hε1).symm x = (1 - ε) • x := by
  rfl

/-- For `1 ≤ d`, scaling by `2 / (d + 1)` transforms the asymmetric interval-distance graph
`intervalDistGraph X 1 d` into `intervalDistGraph X (1 - ε) (1 + ε)` with
`ε = (d - 1) / (d + 1)`. -/
noncomputable def intervalDistGraphUnitLeftIsoSym {d : ℝ} (hd : 1 ≤ d) :
    intervalDistGraph X 1 d ≃g
      intervalDistGraph X (1 - (d - 1) / (d + 1)) (1 + (d - 1) / (d + 1)) where
  toFun x := (2 / (d + 1)) • x
  invFun x := ((d + 1) / 2) • x
  left_inv x := by
    dsimp only
    have hd1 : (0 : ℝ) < d + 1 := by linarith
    rw [smul_smul, show (d + 1) / 2 * (2 / (d + 1)) = 1 by field_simp [hd1.ne'], one_smul]
  right_inv x := by
    dsimp only
    have hd1 : (0 : ℝ) < d + 1 := by linarith
    rw [smul_smul, show 2 / (d + 1) * ((d + 1) / 2) = 1 by field_simp [hd1.ne'], one_smul]
  map_rel_iff' {x y} := by
    change (intervalDistGraph X (1 - (d - 1) / (d + 1)) (1 + (d - 1) / (d + 1))).Adj
        ((2 / (d + 1)) • x) ((2 / (d + 1)) • y) ↔
      (intervalDistGraph X 1 d).Adj x y
    have hd1 : (0 : ℝ) < d + 1 := by linarith
    have hc : 0 < 2 / (d + 1) := div_pos zero_lt_two hd1
    have hmul := (intervalDistGraphSmulIso (X := X) (a := 1) (b := d) hc).map_rel_iff
      (a := x) (b := y)
    have h1 : 2 / (d + 1) * 1 = 1 - (d - 1) / (d + 1) := by field_simp [hd1.ne']; ring
    have h2 : 2 / (d + 1) * d = 1 + (d - 1) / (d + 1) := by field_simp [hd1.ne']; ring
    simpa only [intervalDistGraphSmulIso_apply, h1, h2] using hmul

/-- Forward evaluation of `PaperLib.SimpleGraph.intervalDistGraphUnitLeftIsoSym`. -/
@[simp, grind =]
theorem intervalDistGraphUnitLeftIsoSym_apply {d : ℝ} (hd : 1 ≤ d) (x : X) :
    intervalDistGraphUnitLeftIsoSym hd x = (2 / (d + 1)) • x := by
  rfl

/-- Inverse evaluation of `PaperLib.SimpleGraph.intervalDistGraphUnitLeftIsoSym`. -/
@[simp, grind =]
theorem intervalDistGraphUnitLeftIsoSym_symm_apply {d : ℝ} (hd : 1 ≤ d) (x : X) :
    (intervalDistGraphUnitLeftIsoSym hd).symm x = ((d + 1) / 2) • x := by
  rfl

/-- Chromatic numbers of symmetric and unit-left asymmetric interval-distance graphs agree on any
real normed space for `ε < 1`. -/
theorem chromaticNumber_intervalDistGraph_sym_eq {ε : ℝ} (hε1 : ε < 1) :
    (intervalDistGraph X (1 - ε) (1 + ε)).chromaticNumber =
      (intervalDistGraph X 1 ((1 + ε) / (1 - ε))).chromaticNumber :=
  chromaticNumber_congr (intervalDistGraphSymIsoUnitLeft hε1)

/-- Colorability of symmetric and unit-left asymmetric interval-distance graphs is equivalent on
any real normed space for `ε < 1`. -/
theorem colorable_intervalDistGraph_sym_iff {ε : ℝ} (hε1 : ε < 1) {n : ℕ} :
    (intervalDistGraph X (1 - ε) (1 + ε)).Colorable n ↔
      (intervalDistGraph X 1 ((1 + ε) / (1 - ε))).Colorable n :=
  colorable_congr (intervalDistGraphSymIsoUnitLeft hε1)

/-- Positive homothetic scaling preserves the chromatic number of `intervalDistGraph` on any real
normed space. -/
theorem chromaticNumber_intervalDistGraph_smul_eq {a b c : ℝ} (hc : 0 < c) :
    (intervalDistGraph X a b).chromaticNumber =
      (intervalDistGraph X (c * a) (c * b)).chromaticNumber :=
  chromaticNumber_congr (intervalDistGraphSmulIso hc)

/-- Positive homothetic scaling preserves `n`-colorability of `intervalDistGraph` on any real
normed space. -/
theorem colorable_intervalDistGraph_smul_iff {a b c : ℝ} (hc : 0 < c) {n : ℕ} :
    (intervalDistGraph X a b).Colorable n ↔
      (intervalDistGraph X (c * a) (c * b)).Colorable n :=
  colorable_congr (intervalDistGraphSmulIso hc)

/-- Chromatic numbers of unit-left asymmetric and symmetric interval-distance graphs agree on any
real normed space for `1 ≤ d`. -/
theorem chromaticNumber_intervalDistGraph_unit_left_eq {d : ℝ} (hd : 1 ≤ d) :
    (intervalDistGraph X 1 d).chromaticNumber =
      (intervalDistGraph X (1 - (d - 1) / (d + 1)) (1 + (d - 1) / (d + 1))).chromaticNumber :=
  chromaticNumber_congr (intervalDistGraphUnitLeftIsoSym hd)

/-- Colorability of unit-left asymmetric and symmetric interval-distance graphs is equivalent on
any real normed space for `1 ≤ d`. -/
theorem colorable_intervalDistGraph_unit_left_iff {d : ℝ} (hd : 1 ≤ d) {n : ℕ} :
    (intervalDistGraph X 1 d).Colorable n ↔
      (intervalDistGraph X (1 - (d - 1) / (d + 1)) (1 + (d - 1) / (d + 1))).Colorable n :=
  colorable_congr (intervalDistGraphUnitLeftIsoSym hd)

end HomotheticScaling

/-! ### One-dimensional interval-distance chromatic numbers -/

section OneDimensionalInterval

private lemma odd_cycle_not_two_colorable_real {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ (intervalDistGraph ℝ (1 - ε) (1 + ε)).Colorable 2 := by
  rintro ⟨C⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / ε)
  have hk_one : 1 ≤ k := by
    have h1 : (1 : ℝ) < 1 / ε := (one_lt_div hε0).mpr hε1
    exact_mod_cast (h1.trans hk_gt).le
  have hk_eps : 1 ≤ (2 * (k : ℝ) + 1) * ε := by
    have hke : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε0).mp hk_gt
    nlinarith
  let a : ℝ := 1 + ε
  let b : ℝ := (k : ℝ) * a / ((k : ℝ) + 1)
  have ha_pos : 0 < a := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ha_mem : a ∈ Set.Icc (1 - ε) (1 + ε) := ⟨by linarith, le_rfl⟩
  have hb_mem : b ∈ Set.Icc (1 - ε) (1 + ε) := by
    refine ⟨(le_div_iff₀ hk1_pos).mpr ?_, (div_le_iff₀ hk1_pos).mpr ?_⟩
    · dsimp only [a]
      linarith
    · nlinarith
  have hb_pos : 0 < b := lt_of_lt_of_le (sub_pos.mpr hε1) hb_mem.1
  let v : Fin (2 * k + 1) → ℝ := fun i ↦
    if (i : ℕ) ≤ k then ((i : ℕ) : ℝ) * a else ((2 * k + 1 - (i : ℕ) : ℕ) : ℝ) * b
  have hv_inj : Function.Injective v := by
    have hcross : ∀ (i m : ℕ), i ≤ k → 1 ≤ m → m ≤ k → (i : ℝ) * a ≠ (m : ℝ) * b := by
      intro i m hik hm1 hmk him
      have hmul_real : (i : ℝ) * ((k : ℝ) + 1) = (m : ℝ) * (k : ℝ) := by
        dsimp only [b] at him
        have him' : (i : ℝ) * ((k : ℝ) + 1) * a = (m : ℝ) * (k : ℝ) * a := by
          calc (i : ℝ) * ((k : ℝ) + 1) * a = (i : ℝ) * a * ((k : ℝ) + 1) := by ring
            _ = (m : ℝ) * ((k : ℝ) * a / ((k : ℝ) + 1)) * ((k : ℝ) + 1) := by rw [him]
            _ = (m : ℝ) * (k : ℝ) * a := by field_simp [hk1_pos.ne']
        exact mul_right_cancel₀ ha_pos.ne' him'
      have hmul_nat : i * (k + 1) = m * k := by exact_mod_cast hmul_real
      have hi_pos : 1 ≤ i := by
        by_contra hi0
        have hi_eq : i = 0 := by omega
        rw [hi_eq, zero_mul] at hmul_nat
        have hmk : 0 < m * k := Nat.mul_pos hm1 hk_one
        omega
      have hcop : Nat.Coprime k (k + 1) :=
        Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
      have hdvd : k ∣ i := hcop.dvd_of_dvd_mul_right ⟨m, by rw [hmul_nat, mul_comm]⟩
      have hi_eq_k : i = k := le_antisymm hik (Nat.le_of_dvd hi_pos hdvd)
      rw [hi_eq_k, mul_comm] at hmul_nat
      have hm_eq : k + 1 = m := Nat.eq_of_mul_eq_mul_right hk_one hmul_nat
      omega
    intro i j hij
    dsimp only [v] at hij
    by_cases hi : (i : ℕ) ≤ k <;> by_cases hj : (j : ℕ) ≤ k
    · simp only [hi, hj, ↓reduceIte] at hij
      have heq : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := mul_right_cancel₀ ha_pos.ne' hij
      exact Fin.ext (Nat.cast_injective heq)
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd hij (hcross i (2 * k + 1 - j) hi (by omega) (by omega))
    · simp only [hi, hj, ↓reduceIte] at hij
      exact absurd hij.symm (hcross j (2 * k + 1 - i) hj (by omega) (by omega))
    · simp only [hi, hj, ↓reduceIte] at hij
      have heq : ((2 * k + 1 - (i : ℕ) : ℕ) : ℝ) = ((2 * k + 1 - (j : ℕ) : ℕ) : ℝ) :=
        mul_right_cancel₀ hb_pos.ne' hij
      have hnat : 2 * k + 1 - (i : ℕ) = 2 * k + 1 - (j : ℕ) := Nat.cast_injective heq
      exact Fin.ext (by omega)
  have hadj_step : ∀ t : ℕ, (ht : t < 2 * k) →
      (intervalDistGraph ℝ (1 - ε) (1 + ε)).Adj
        (v ⟨t, by omega⟩) (v ⟨t + 1, by omega⟩) := by
    intro t ht
    refine ⟨hv_inj.ne (Fin.ne_of_val_ne (by dsimp; omega)), ?_⟩
    rw [Real.dist_eq]
    rcases lt_trichotomy t k with htk | rfl | hkt
    · have h1 : t ≤ k := htk.le
      have h2 : t + 1 ≤ k := htk
      simp only [v, h1, h2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      rw [show (t : ℝ) * a - ((t : ℝ) + 1) * a = -a by ring, abs_neg, abs_of_pos ha_pos]
      exact ha_mem
    · have h1 : t ≤ t := le_rfl
      have h2 : ¬ (t + 1 ≤ t) := by omega
      simp only [v, h1, h2, ↓reduceIte]
      have hsub : (t : ℝ) * a - ((2 * t + 1 - (t + 1) : ℕ) : ℝ) * b = b := by
        rw [show 2 * t + 1 - (t + 1) = t by omega]
        dsimp only [b]
        field_simp [hk1_pos.ne']
        ring
      rw [hsub, abs_of_pos hb_pos]
      exact hb_mem
    · have h1 : ¬ (t ≤ k) := by omega
      have h2 : ¬ (t + 1 ≤ k) := by omega
      simp only [v, h1, h2, ↓reduceIte]
      have hsub : ((2 * k + 1 - t : ℕ) : ℝ) * b - ((2 * k + 1 - (t + 1) : ℕ) : ℝ) * b = b := by
        have hcast : ((2 * k + 1 - t : ℕ) : ℝ) = ((2 * k + 1 - (t + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : 2 * k + 1 - t = 2 * k + 1 - (t + 1) + 1)
        rw [hcast]
        ring
      rw [hsub, abs_of_pos hb_pos]
      exact hb_mem
  have hadj_wrap :
      (intervalDistGraph ℝ (1 - ε) (1 + ε)).Adj
        (v ⟨2 * k, by omega⟩) (v ⟨0, by omega⟩) := by
    refine ⟨hv_inj.ne (Fin.ne_of_val_ne (by dsimp; omega)), ?_⟩
    have h1 : ¬ (2 * k ≤ k) := by omega
    have h2 : 0 ≤ k := Nat.zero_le k
    simp only [v, h1, h2, ↓reduceIte, Nat.cast_zero, zero_mul]
    rw [show 2 * k + 1 - 2 * k = 1 by omega, Nat.cast_one, one_mul, Real.dist_eq, sub_zero,
      abs_of_pos hb_pos]
    exact hb_mem
  let f : ℕ → Fin 2 := fun t ↦ if ht : t < 2 * k + 1 then C (v ⟨t, ht⟩) else 0
  have hparity : ∀ t ≤ 2 * k, (t % 2 = 0 → f t = f 0) ∧ (t % 2 = 1 → f t ≠ f 0) := by
    intro t ht
    induction t with
    | zero => exact ⟨fun _ ↦ rfl, fun h ↦ by omega⟩
    | succ t ih =>
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      have hstep : f t ≠ f (t + 1) := by
        have hlt1 : t < 2 * k + 1 := by omega
        have hlt2 : t + 1 < 2 * k + 1 := by omega
        simp only [f, hlt1, hlt2, ↓reduceDIte]
        exact C.valid (hadj_step t (by omega))
      have hfin2 : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y = z := by decide
      refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩
      · have ht1 : t % 2 = 1 := by omega
        exact hfin2 (f t) (f (t + 1)) (f 0) hstep (ih1 ht1)
      · have ht0 : t % 2 = 0 := by omega
        rw [← ih0 ht0]
        exact hstep.symm
  have hwrap_eq : f (2 * k) = f 0 := (hparity (2 * k) le_rfl).1 (by omega)
  have hwrap_ne : f (2 * k) ≠ f 0 := by
    have hlt1 : 2 * k < 2 * k + 1 := by omega
    have hlt2 : 0 < 2 * k + 1 := by omega
    simp only [f, hlt1, hlt2, ↓reduceDIte]
    exact C.valid hadj_wrap
  exact hwrap_ne hwrap_eq

/-- For every `ε > 0`, the ambient interval-distance graph `intervalDistGraph ℝ (1 - ε) (1 + ε)`
is not `2`-colorable. -/
theorem not_colorable_two_intervalDistGraph_real_of_pos {ε : ℝ} (hε : 0 < ε) :
    ¬ (intervalDistGraph ℝ (1 - ε) (1 + ε)).Colorable 2 := by
  rcases le_or_gt 1 ε with hle | hlt
  · intro hcol
    let p : Fin 3 → ℝ := ![0, 1 / 2, 1]
    have hp : Pairwise fun i j : Fin 3 ↦
        (intervalDistGraph ℝ (1 - ε) (1 + ε)).Adj (p i) (p j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij ⊢
      all_goals
        refine ⟨by norm_num [p], ?_⟩
        rw [Real.dist_eq]
        constructor <;> (norm_num [p]; linarith)
    have hle3 : Nat.card (Fin 3) ≤ 2 := hcol.card_le_of_pairwise_adj p hp
    norm_num at hle3
  · exact odd_cycle_not_two_colorable_real hε hlt

/-- For every `ε > 0`, `3 ≤ (intervalDistGraph ℝ (1 - ε) (1 + ε)).chromaticNumber`. -/
theorem three_le_chromaticNumber_intervalDistGraph_real_of_pos {ε : ℝ} (hε : 0 < ε) :
    3 ≤ (intervalDistGraph ℝ (1 - ε) (1 + ε)).chromaticNumber := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra! hlt
  exact not_colorable_two_intervalDistGraph_real_of_pos hε (hm.mono (by omega))

/-- For every `d > 1`, `3 ≤ (intervalDistGraph ℝ 1 d).chromaticNumber`. -/
theorem three_le_chromaticNumber_intervalDistGraph_real_of_one_lt {d : ℝ} (hd : 1 < d) :
    3 ≤ (intervalDistGraph ℝ 1 d).chromaticNumber := by
  have hd1 : 0 < d + 1 := by linarith
  have hε : 0 < (d - 1) / (d + 1) := div_pos (by linarith) hd1
  rw [chromaticNumber_congr (intervalDistGraphUnitLeftIsoSym hd.le)]
  exact three_le_chromaticNumber_intervalDistGraph_real_of_pos hε

/-- For `ε < 1 / 3`, the interval-distance graph `intervalDistGraph ℝ (1 - ε) (1 + ε)` is
`3`-colorable via `x ↦ ⌊x / ((3 - ε) / 4)⌋ % 3`. -/
theorem colorable_three_intervalDistGraph_real {ε : ℝ} (hε1 : ε < 1 / 3) :
    (intervalDistGraph ℝ (1 - ε) (1 + ε)).Colorable 3 := by
  let w : ℝ := (3 - ε) / 4
  have hw : 0 < w := by dsimp [w]; linarith
  refine ⟨Coloring.mk (fun x : ℝ ↦ ⟨(⌊x / w⌋ % 3).toNat, by
    have hnn : 0 ≤ ⌊x / w⌋ % 3 := Int.emod_nonneg _ (by norm_num)
    have hlt : ⌊x / w⌋ % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩) ?_⟩
  intro x y hxy heq
  have hval : (⌊x / w⌋ % 3).toNat = (⌊y / w⌋ % 3).toNat := congrArg Fin.val heq
  have hmod : ⌊x / w⌋ % 3 = ⌊y / w⌋ % 3 := by
    have hx : 0 ≤ ⌊x / w⌋ % 3 := Int.emod_nonneg _ (by norm_num)
    have hy : 0 ≤ ⌊y / w⌋ % 3 := Int.emod_nonneg _ (by norm_num)
    omega
  have hdist := (intervalDistGraph_adj.mp hxy).2
  rw [Real.dist_eq, Set.mem_Icc] at hdist
  have hxm : (⌊x / w⌋ : ℝ) * w ≤ x := (le_div_iff₀ hw).mp (Int.floor_le (x / w))
  have hxM : x < ((⌊x / w⌋ : ℝ) + 1) * w := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x / w))
  have hym : (⌊y / w⌋ : ℝ) * w ≤ y := (le_div_iff₀ hw).mp (Int.floor_le (y / w))
  have hyM : y < ((⌊y / w⌋ : ℝ) + 1) * w := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (y / w))
  have hcases : ⌊x / w⌋ = ⌊y / w⌋ ∨ ⌊x / w⌋ + 3 ≤ ⌊y / w⌋ ∨ ⌊y / w⌋ + 3 ≤ ⌊x / w⌋ := by omega
  rcases hcases with hm | hm | hm
  · rw [hm] at hxm hxM
    have habs : |x - y| < w := abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp [w] at habs
    linarith
  · have hm_real : (⌊x / w⌋ : ℝ) + 3 ≤ (⌊y / w⌋ : ℝ) := by exact_mod_cast hm
    have hmul : ((⌊x / w⌋ : ℝ) + 3) * w ≤ (⌊y / w⌋ : ℝ) * w :=
      mul_le_mul_of_nonneg_right hm_real hw.le
    have hsub : 2 * w < y - x := by linarith
    have habs : 2 * w < |x - y| := hsub.trans_le (neg_le_abs (x - y) |>.trans_eq' (by ring))
    dsimp [w] at habs
    linarith
  · have hm_real : (⌊y / w⌋ : ℝ) + 3 ≤ (⌊x / w⌋ : ℝ) := by exact_mod_cast hm
    have hmul : ((⌊y / w⌋ : ℝ) + 3) * w ≤ (⌊x / w⌋ : ℝ) * w :=
      mul_le_mul_of_nonneg_right hm_real hw.le
    have hsub : 2 * w < x - y := by linarith
    have habs : 2 * w < |x - y| := hsub.trans_le (le_abs_self (x - y))
    dsimp [w] at habs
    linarith

/-- For `0 < ε < 1 / 3`, the chromatic number of `intervalDistGraph ℝ (1 - ε) (1 + ε)` equals
`3`. -/
theorem chromaticNumber_intervalDistGraph_real_eq_three {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / 3) :
    (intervalDistGraph ℝ (1 - ε) (1 + ε)).chromaticNumber = 3 :=
  le_antisymm (colorable_three_intervalDistGraph_real hε1).chromaticNumber_le
    (three_le_chromaticNumber_intervalDistGraph_real_of_pos hε0)

/-- Contrast witness at `ε = 0`: `(intervalDistGraph ℝ 1 1).chromaticNumber = 2`. -/
theorem chromaticNumber_intervalDistGraph_real_one_one :
    (intervalDistGraph ℝ 1 1).chromaticNumber = 2 := by
  rw [intervalDistGraph_one_one_eq_unitDistGraph, chromaticNumber_unitDistGraph_real]

end OneDimensionalInterval

end SimpleGraph

/-! ### Polychromatic points, neighborhood exclusion, and connected-set boundaries -/

namespace Metric

open _root_.Metric (ball mem_ball ball_subset_ball isOpen_ball mem_ball_self)

section Polychromatic

/-- A point `x : E` is `k`-polychromatic on `S : Set E` at radius `ε` under coloring `c : E → α`
if there exists a `k`-element finite subset `T ⊆ Metric.ball x ε ∩ S` on which `c` is
injective. -/
def IsPolychromaticOn {E α : Type*} [MetricSpace E] (S : Set E) (c : E → α)
    (ε : ℝ) (k : ℕ) (x : E) : Prop :=
  ∃ T : Finset E, T.card = k ∧ (T : Set E) ⊆ ball x ε ∩ S ∧ Set.InjOn c (T : Set E)

/-- Unconstrained `k`-polychromaticity of `x : E` at radius `ε` under `c : E → α`, defined as
`PaperLib.Metric.IsPolychromaticOn Set.univ c ε k x`. -/
abbrev IsPolychromatic {E α : Type*} [MetricSpace E] (c : E → α) (ε : ℝ) (k : ℕ) (x : E) :
    Prop :=
  IsPolychromaticOn Set.univ c ε k x

/-- Definitional expansion of `PaperLib.Metric.IsPolychromaticOn`. -/
theorem isPolychromaticOn_def {E α : Type*} [MetricSpace E] (S : Set E) (c : E → α)
    (ε : ℝ) (k : ℕ) (x : E) :
    IsPolychromaticOn S c ε k x =
      ∃ T : Finset E, T.card = k ∧ (T : Set E) ⊆ ball x ε ∩ S ∧ Set.InjOn c (T : Set E) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Metric.IsPolychromaticOn`. -/
@[grind =]
theorem isPolychromaticOn_iff {E α : Type*} [MetricSpace E] {S : Set E} {c : E → α}
    {ε : ℝ} {k : ℕ} {x : E} :
    IsPolychromaticOn S c ε k x ↔
      ∃ T : Finset E, T.card = k ∧ (T : Set E) ⊆ ball x ε ∩ S ∧ Set.InjOn c (T : Set E) :=
  Iff.rfl

/-- Definitional expansion of `PaperLib.Metric.IsPolychromatic`. -/
theorem isPolychromatic_def {E α : Type*} [MetricSpace E] (c : E → α) (ε : ℝ) (k : ℕ) (x : E) :
    IsPolychromatic c ε k x = IsPolychromaticOn Set.univ c ε k x :=
  rfl

/-- Downward monotonicity of `PaperLib.Metric.IsPolychromaticOn` in the color count `k`. -/
theorem IsPolychromaticOn.mono_card {E α : Type*} [MetricSpace E] {S : Set E} {c : E → α}
    {ε : ℝ} {k k' : ℕ} {x : E} (h : IsPolychromaticOn S c ε k x) (hk : k' ≤ k) :
    IsPolychromaticOn S c ε k' x := by
  obtain ⟨T, hcard, hsub, hinj⟩ := h
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (hcard ▸ hk)
  have hT'coe : (T' : Set E) ⊆ (T : Set E) := Finset.coe_subset.mpr hT'sub
  exact ⟨T', hT'card, hT'coe.trans hsub, hinj.mono hT'coe⟩

/-- Upward monotonicity of `PaperLib.Metric.IsPolychromaticOn` in the radius `ε`. -/
theorem IsPolychromaticOn.mono_radius {E α : Type*} [MetricSpace E] {S : Set E} {c : E → α}
    {ε ε' : ℝ} {k : ℕ} {x : E} (h : IsPolychromaticOn S c ε k x) (hε : ε ≤ ε') :
    IsPolychromaticOn S c ε' k x := by
  obtain ⟨T, hcard, hsub, hinj⟩ := h
  exact ⟨T, hcard, hsub.trans (Set.inter_subset_inter_left S (ball_subset_ball hε)), hinj⟩

/-- Upward monotonicity of `PaperLib.Metric.IsPolychromaticOn` in the ambient set `S`. -/
theorem IsPolychromaticOn.mono_set {E α : Type*} [MetricSpace E] {S S' : Set E} {c : E → α}
    {ε : ℝ} {k : ℕ} {x : E} (h : IsPolychromaticOn S c ε k x) (hS : S ⊆ S') :
    IsPolychromaticOn S' c ε k x := by
  obtain ⟨T, hcard, hsub, hinj⟩ := h
  exact ⟨T, hcard, hsub.trans (Set.inter_subset_inter_right (ball x ε) hS), hinj⟩

/-- Extract a `k`-element `Finset α` of colors realized inside `Metric.ball x ε ∩ S` from
`PaperLib.Metric.IsPolychromaticOn S c ε k x`. -/
theorem IsPolychromaticOn.exists_finset_colors {E α : Type*} [MetricSpace E] {S : Set E}
    {c : E → α} {ε : ℝ} {k : ℕ} {x : E} (h : IsPolychromaticOn S c ε k x) :
    ∃ C : Finset α, C.card = k ∧ ∀ col ∈ C, ∃ y ∈ ball x ε ∩ S, c y = col := by
  classical
  obtain ⟨T, hcard, hsub, hinj⟩ := h
  refine ⟨T.image c, (Finset.card_image_of_injOn hinj).trans hcard, fun col hcol ↦ ?_⟩
  obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hcol
  exact ⟨y, hsub hyT, rfl⟩

/-- **Neighborhood exclusion (general adjacency form)**: if `c` is a proper coloring of
`PaperLib.SimpleGraph.intervalDistGraph E a b`, `T : Finset E` is contained in
`Metric.ball x ε ∩ S`, and `y : E` is adjacent in `intervalDistGraph E a b` to every point
of `Metric.ball x ε ∩ S`, then `c y ∉ c '' (T : Set E)`. -/
theorem IsPolychromaticOn.notMem_image_of_forall_adj {E α : Type*} [MetricSpace E]
    {S : Set E} {c : E → α} {a b ε : ℝ} {x y : E} {T : Finset E}
    (hc : ∀ {u v : E}, (SimpleGraph.intervalDistGraph E a b).Adj u v → c u ≠ c v)
    (hT : (T : Set E) ⊆ ball x ε ∩ S)
    (hadj : ∀ z ∈ ball x ε ∩ S, (SimpleGraph.intervalDistGraph E a b).Adj y z) :
    c y ∉ c '' (T : Set E) := by
  rintro ⟨z, hzT, hcz⟩
  exact hc (hadj z (hT hzT)) hcz.symm

/-- **Neighborhood exclusion (metric annulus form)**: if `c` is a proper coloring of
`PaperLib.SimpleGraph.intervalDistGraph E a b`, `T : Finset E` is contained in
`Metric.ball x ε ∩ S`, and `y : E` satisfies `dist y x = r` with `0 < r - ε`, `a ≤ r - ε`,
and `r + ε ≤ b`, then `c y ∉ c '' (T : Set E)`. -/
theorem IsPolychromaticOn.notMem_of_ball_dist_subset_Icc {E α : Type*} [MetricSpace E]
    {S : Set E} {c : E → α} {a b r ε : ℝ} {x y : E} {T : Finset E}
    (hc : ∀ {u v : E}, (SimpleGraph.intervalDistGraph E a b).Adj u v → c u ≠ c v)
    (hT : (T : Set E) ⊆ ball x ε ∩ S)
    (hr : dist y x = r) (hpos : 0 < r - ε) (ha : a ≤ r - ε) (hb : r + ε ≤ b) :
    c y ∉ c '' (T : Set E) := by
  refine IsPolychromaticOn.notMem_image_of_forall_adj hc hT fun z hz ↦ ?_
  have hzx : dist z x < ε := mem_ball.mp hz.1
  have hlow : r - ε < dist y z := by
    have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
    linarith
  have hupp : dist y z < r + ε := by
    have htri : dist y z ≤ dist y x + dist x z := dist_triangle y x z
    rw [dist_comm x z] at htri
    linarith
  exact SimpleGraph.intervalDistGraph_adj.mpr
    ⟨dist_pos.mp (hpos.trans hlow), ha.trans hlow.le, hupp.le.trans hb⟩

/-- **Connected-set bi-chromatic boundary existence**: on any connected set `S : Set E`, any
coloring `c : E → α` attaining at least two distinct colors on `S` admits a `2`-polychromatic
point `x ∈ S` at every positive radius `η > 0`. -/
theorem exists_isPolychromaticOn_two_of_isConnected {E α : Type*} [MetricSpace E]
    {S : Set E} (hS : IsConnected S) {c : E → α}
    (hc : ∃ x₀ ∈ S, ∃ x₁ ∈ S, c x₀ ≠ c x₁) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ S, IsPolychromaticOn S c η 2 x := by
  classical
  by_contra! hno
  have hloc : ∀ x ∈ S, ∀ z ∈ ball x η ∩ S, c z = c x := by
    intro x hx z hz
    by_contra hne
    have hx_ne : x ≠ z := fun h ↦ hne (congrArg c h.symm)
    let T : Finset E := {x, z}
    have hcard : T.card = 2 := Finset.card_pair hx_ne
    have hsub : (T : Set E) ⊆ ball x η ∩ S := by
      intro w hw
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨mem_ball_self hη, hx⟩
      · exact hz
    have hinj : Set.InjOn c (T : Set E) := by
      intro u hu v hv huv
      simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact absurd huv.symm hne
      · exact absurd huv hne
      · rfl
    exact hno x hx ⟨T, hcard, hsub, hinj⟩
  obtain ⟨x₀, hx₀, x₁, hx₁, hne₀₁⟩ := hc
  let U : Set E := ⋃ x ∈ {x ∈ S | c x = c x₀}, ball x η
  let V : Set E := ⋃ x ∈ {x ∈ S | c x ≠ c x₀}, ball x η
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hSUV : S ⊆ U ∪ V := by
    intro z hz
    by_cases hcz : c z = c x₀
    · exact Or.inl (Set.mem_biUnion ⟨hz, hcz⟩ (mem_ball_self hη))
    · exact Or.inr (Set.mem_biUnion ⟨hz, hcz⟩ (mem_ball_self hη))
  have hSU : (S ∩ U).Nonempty := ⟨x₀, hx₀, Set.mem_biUnion ⟨hx₀, rfl⟩ (mem_ball_self hη)⟩
  have hSV : (S ∩ V).Nonempty := ⟨x₁, hx₁, Set.mem_biUnion ⟨hx₁, hne₀₁.symm⟩ (mem_ball_self hη)⟩
  obtain ⟨z, hzS, hzU, hzV⟩ := hS.isPreconnected U V hU_open hV_open hSUV hSU hSV
  obtain ⟨a, ⟨haS, ha0⟩, hza⟩ := Set.mem_iUnion₂.mp hzU
  obtain ⟨b, ⟨hbS, hb0⟩, hzb⟩ := Set.mem_iUnion₂.mp hzV
  have hza_eq : c z = c a := hloc a haS z ⟨hza, hzS⟩
  have hzb_eq : c z = c b := hloc b hbS z ⟨hzb, hzS⟩
  exact hb0 (hzb_eq.symm.trans (hza_eq.trans ha0))

/-- **Connected-space bi-chromatic boundary existence**: on any connected metric space `E`, any
coloring `c : E → α` attaining at least two distinct colors admits a `2`-polychromatic point
`x : E` at every positive radius `η > 0`. -/
theorem exists_isPolychromatic_two_of_connectedSpace {E α : Type*} [MetricSpace E]
    [ConnectedSpace E] {c : E → α} (hc : ∃ x₀ x₁ : E, c x₀ ≠ c x₁) {η : ℝ} (hη : 0 < η) :
    ∃ x : E, IsPolychromatic c η 2 x := by
  obtain ⟨x₀, x₁, hne⟩ := hc
  obtain ⟨x, _, hx⟩ := exists_isPolychromaticOn_two_of_isConnected isConnected_univ
    ⟨x₀, Set.mem_univ _, x₁, Set.mem_univ _, hne⟩ hη
  exact ⟨x, hx⟩

end Polychromatic

end Metric

end PaperLib
