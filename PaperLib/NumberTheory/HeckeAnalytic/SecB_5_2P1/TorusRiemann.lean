module

public import Mathlib.Analysis.BoxIntegral.Basic
public import Mathlib.Analysis.BoxIntegral.Integrability
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Oscillation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Quotient Projection, Haar Pushforward, and Riemann Integrability on the Unit Torus

This module develops the foundational bridge between Lebesgue measure, Haar measure, and
Riemann box integration on the unit torus `UnitAddTorus ι = ι → UnitAddCircle`:

- The canonical continuous additive quotient projection
  `UnitAddTorus.quotientHom : (ι → ℝ) →ₜ+ UnitAddTorus ι`, together with its surjectivity,
  open-map property, and periodicity under integer lattice translations.
- The half-open, closed, and open unit cubes (`unitCubeIco`, `unitCubeIcc`, `unitCubeIoo`) and
  the unit rectangular box `unitBox` with integral vertices, together with nullity of the cube
  boundary `unitCubeIcc ι \ unitCubeIoo ι`.
- The Haar pushforward identity expressing `volume` on `UnitAddTorus ι` as the pushforward of
  Lebesgue measure restricted to `unitCubeIco ι`, the corresponding Bochner integral identity, and
  null-set preservation under `quotientHom` on subsets of `unitCubeIcc ι`.
- Boundary-null preservation for subsets of `unitCubeIco ι` under `quotientHom`, both for the
  ambient frontier in `ι → ℝ` and for the subspace frontier in `unitCubeIco ι`.
- The Lebesgue criterion characterizing Riemann box integrability of `v ∘ quotientHom` on
  `unitBox ι` by boundedness and almost-everywhere continuity on `UnitAddTorus ι` (for both real-
  and complex-valued functions), together with equality of the Riemann box integral and the Haar
  integral on `UnitAddTorus ι`.

## Main declarations

- `UnitAddTorus.quotientHom`, `UnitAddTorus.quotientHom_surjective`,
  `UnitAddTorus.isOpenMap_quotientHom`, `UnitAddTorus.quotientHom_add_intCast`: quotient projection
  from `ι → ℝ` onto `UnitAddTorus ι`.
- `UnitAddTorus.unitCubeIco`, `UnitAddTorus.unitCubeIcc`, `UnitAddTorus.unitCubeIoo`,
  `UnitAddTorus.unitBox`, `UnitAddTorus.unitBox_Icc_eq`, `UnitAddTorus.hasIntegralVertices_unitBox`,
  `UnitAddTorus.volume_unitCubeIcc_diff_unitCubeIoo`: unit cubes, unit box, and null boundary.
- `UnitAddTorus.measurePreserving_quotientHom_restrict_unitCubeIco`,
  `UnitAddTorus.map_quotientHom_volume_restrict_unitCubeIco`,
  `UnitAddTorus.integral_eq_setIntegral_unitCubeIco`,
  `UnitAddTorus.measurableSet_quotientHom_image_of_subset_unitCubeIco`,
  `UnitAddTorus.volume_quotientHom_image_eq_zero`: Haar pushforward, Bochner integral reduction,
  Borel-image measurability, and null-image preservation.
- `UnitAddTorus.volume_frontier_quotientHom_image_eq_zero`,
  `UnitAddTorus.volume_frontier_quotientHom_image_eq_zero_of_subspace`: preservation of
  measure-zero frontiers under `quotientHom`.
- `UnitAddTorus.continuousAt_comp_quotientHom_iff`,
  `UnitAddTorus.ae_continuousAt_comp_quotientHom_iff`,
  `UnitAddTorus.ae_continuousAt_comp_quotientHom_restrict_unitCubeIco_iff`,
  `UnitAddTorus.boxIntegrable_riemann_real_iff`,
  `UnitAddTorus.boxIntegrable_riemann_complex_iff`,
  `UnitAddTorus.boxIntegral_riemann_eq_integral`: continuity transfer, Lebesgue criterion for
  Riemann box integrability, and identification of the Riemann box integral with the Haar integral.
-/

public section

open scoped ENNReal Topology

open MeasureTheory Set Filter

namespace UnitAddTorus

/-! ### Quotient Projection -/

/-- The coordinatewise quotient projection `(ι → ℝ) →ₜ+ UnitAddTorus ι` sending `x` to
`fun i ↦ (x i : UnitAddCircle)`. -/
noncomputable def quotientHom (ι : Type*) : (ι → ℝ) →ₜ+ UnitAddTorus ι where
  toFun x i := (x i : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp
  continuous_toFun := continuous_pi fun i ↦ continuous_quotient_mk'.comp (continuous_apply i)

/-- Evaluation of `UnitAddTorus.quotientHom` at a coordinate `i`. -/
@[simp, grind =]
theorem quotientHom_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    quotientHom ι x i = (x i : UnitAddCircle) := by
  rfl

/-- The quotient projection `UnitAddTorus.quotientHom` is surjective. -/
theorem quotientHom_surjective (ι : Type*) : Function.Surjective (quotientHom ι) := by
  intro z
  refine ⟨fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ), ?_⟩
  ext i
  exact AddCircle.coe_equivIco

/-- The quotient projection `UnitAddTorus.quotientHom` is an open map. -/
theorem isOpenMap_quotientHom (ι : Type*) : IsOpenMap (quotientHom ι) :=
  IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
    (Eventually.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)

/-- The quotient projection `UnitAddTorus.quotientHom` is invariant under translation by any
integer vector `k : ι → ℤ`. -/
theorem quotientHom_add_intCast {ι : Type*} (x : ι → ℝ) (k : ι → ℤ) :
    quotientHom ι (x + fun i ↦ (k i : ℝ)) = quotientHom ι x := by
  ext i
  have hk : ((k i : ℝ) : UnitAddCircle) = 0 := by
    rw [← mul_one (k i : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  simp only [quotientHom_apply, Pi.add_apply, QuotientAddGroup.mk_add, hk, add_zero]

/-! ### Unit Cubes and the Unit Box -/

/-- The half-open unit cube `[0, 1)^ι` in `ι → ℝ`. -/
def unitCubeIco (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1

/-- The closed unit cube `[0, 1]^ι` in `ι → ℝ`. -/
def unitCubeIcc (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

/-- The open unit cube `(0, 1)^ι` in `ι → ℝ`. -/
def unitCubeIoo (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1

/-- The unit rectangular box `(0, 1]^ι` in `ι → ℝ`. -/
def unitBox (ι : Type*) : BoxIntegral.Box ι where
  lower := 0
  upper := 1
  lower_lt_upper := fun _ ↦ zero_lt_one

/-- Membership characterization for `UnitAddTorus.unitCubeIco`. -/
@[simp, grind =]
theorem mem_unitCubeIco {ι : Type*} {x : ι → ℝ} :
    x ∈ unitCubeIco ι ↔ ∀ i, x i ∈ Set.Ico (0 : ℝ) 1 := by
  exact Set.mem_univ_pi

/-- Membership characterization for `UnitAddTorus.unitCubeIcc`. -/
@[simp, grind =]
theorem mem_unitCubeIcc {ι : Type*} {x : ι → ℝ} :
    x ∈ unitCubeIcc ι ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  exact Set.mem_univ_pi

/-- Membership characterization for `UnitAddTorus.unitCubeIoo`. -/
@[simp, grind =]
theorem mem_unitCubeIoo {ι : Type*} {x : ι → ℝ} :
    x ∈ unitCubeIoo ι ↔ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  exact Set.mem_univ_pi

/-- The lower corner of `UnitAddTorus.unitBox` is `0`. -/
@[simp, grind =]
theorem unitBox_lower (ι : Type*) : (unitBox ι).lower = 0 := by
  rfl

/-- The upper corner of `UnitAddTorus.unitBox` is `1`. -/
@[simp, grind =]
theorem unitBox_upper (ι : Type*) : (unitBox ι).upper = 1 := by
  rfl

/-- Membership characterization for `UnitAddTorus.unitBox`. -/
@[simp, grind =]
theorem mem_unitBox {ι : Type*} {x : ι → ℝ} :
    x ∈ unitBox ι ↔ ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1 := by
  rfl

/-- The open unit cube is contained in the half-open unit cube. -/
theorem unitCubeIoo_subset_unitCubeIco (ι : Type*) : unitCubeIoo ι ⊆ unitCubeIco ι :=
  fun _ hx i _ ↦ Set.Ioo_subset_Ico_self (mem_unitCubeIoo.mp hx i)

/-- The half-open unit cube is contained in the closed unit cube. -/
theorem unitCubeIco_subset_unitCubeIcc (ι : Type*) : unitCubeIco ι ⊆ unitCubeIcc ι :=
  fun _ hx i _ ↦ Set.Ico_subset_Icc_self (mem_unitCubeIco.mp hx i)

/-- The closed box associated with `UnitAddTorus.unitBox` equals `UnitAddTorus.unitCubeIcc`. -/
@[simp, grind =]
theorem unitBox_Icc_eq (ι : Type*) : BoxIntegral.Box.Icc (unitBox ι) = unitCubeIcc ι := by
  ext x
  simp only [BoxIntegral.Box.Icc_eq_pi, unitBox_lower, unitBox_upper, Pi.zero_apply, Pi.one_apply,
    Set.mem_univ_pi, mem_unitCubeIcc]

/-- The unit box `UnitAddTorus.unitBox` has integral vertices. -/
theorem hasIntegralVertices_unitBox (ι : Type*) : BoxIntegral.hasIntegralVertices (unitBox ι) :=
  ⟨0, 1, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- The closed unit cube `UnitAddTorus.unitCubeIcc` is compact. -/
theorem isCompact_unitCubeIcc (ι : Type*) : IsCompact (unitCubeIcc ι) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The open unit cube `UnitAddTorus.unitCubeIoo` is open for finite index types. -/
theorem isOpen_unitCubeIoo {ι : Type*} [Finite ι] : IsOpen (unitCubeIoo ι) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- The image of `UnitAddTorus.unitCubeIco` under `UnitAddTorus.quotientHom` is the whole torus. -/
@[simp]
theorem quotientHom_image_unitCubeIco (ι : Type*) :
    quotientHom ι '' unitCubeIco ι = Set.univ := by
  ext z
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  refine ⟨fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ), ?_, ?_⟩
  · rw [mem_unitCubeIco]
    intro i
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (z i)).2
  · ext i
    exact AddCircle.coe_equivIco

/-- The boundary `unitCubeIcc ι \ unitCubeIoo ι` of the unit cube has Lebesgue measure zero. -/
theorem volume_unitCubeIcc_diff_unitCubeIoo {ι : Type*} [Fintype ι] :
    (volume : Measure (ι → ℝ)) (unitCubeIcc ι \ unitCubeIoo ι) = 0 := by
  have hsub : unitCubeIoo ι ⊆ unitCubeIcc ι :=
    (unitCubeIoo_subset_unitCubeIco ι).trans (unitCubeIco_subset_unitCubeIcc ι)
  have hmeas : MeasurableSet (unitCubeIoo ι) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hvol_oo : (volume : Measure (ι → ℝ)) (unitCubeIoo ι) = 1 := by
    rw [unitCubeIoo, volume_pi, Measure.pi_pi]
    simp
  have hvol_cc : (volume : Measure (ι → ℝ)) (unitCubeIcc ι) = 1 := by
    rw [unitCubeIcc, volume_pi, Measure.pi_pi]
    simp
  rw [measure_sdiff hsub hmeas.nullMeasurableSet (by simp [hvol_oo]), hvol_cc, hvol_oo, tsub_self]

private theorem unitCubeIco_ae_eq_unitBox {ι : Type*} [Fintype ι] :
    (unitCubeIco ι : Set (ι → ℝ)) =ᵐ[volume] (unitBox ι : Set (ι → ℝ)) := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null ?_ volume_unitCubeIcc_diff_unitCubeIoo,
    measure_mono_null ?_ volume_unitCubeIcc_diff_unitCubeIoo⟩
  · intro x hx
    refine ⟨unitCubeIco_subset_unitCubeIcc ι hx.1, fun hxoo ↦ hx.2 ?_⟩
    rw [BoxIntegral.Box.mem_coe, mem_unitBox]
    exact fun i ↦ Set.Ioo_subset_Ioc_self (mem_unitCubeIoo.mp hxoo i)
  · intro x hx
    refine ⟨mem_unitCubeIcc.mpr fun i ↦
      Set.Ioc_subset_Icc_self (mem_unitBox.mp hx.1 i), fun hxoo ↦ hx.2 ?_⟩
    exact unitCubeIoo_subset_unitCubeIco ι hxoo

/-! ### Haar Pushforward and Null-Set Preservation -/

/-- The quotient projection `UnitAddTorus.quotientHom` pushes Lebesgue measure restricted to
`UnitAddTorus.unitCubeIco` forward to the normalized Haar measure on `UnitAddTorus ι`. -/
theorem measurePreserving_quotientHom_restrict_unitCubeIco {ι : Type*} [Fintype ι] :
    MeasurePreserving (quotientHom ι) (volume.restrict (unitCubeIco ι))
      (volume : Measure (UnitAddTorus ι)) := by
  rw [Measure.restrict_congr_set unitCubeIco_ae_eq_unitBox]
  have hpi :
      (volume : Measure (ι → ℝ)).restrict (unitBox ι : Set (ι → ℝ)) =
        Measure.pi fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (0 + 1)) := by
    rw [BoxIntegral.Box.coe_eq_pi, volume_pi, ← Measure.restrict_pi_pi]
    simp [unitBox_lower, unitBox_upper]
  rw [hpi, volume_pi]
  exact measurePreserving_pi
    (fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (0 + 1)))
    (fun _ : ι ↦ (volume : Measure UnitAddCircle))
    (fun _ ↦ AddCircle.measurePreserving_mk 1 0)

/-- The pushforward of Lebesgue measure restricted to `UnitAddTorus.unitCubeIco` under
`UnitAddTorus.quotientHom` equals the Haar volume on `UnitAddTorus ι`. -/
theorem map_quotientHom_volume_restrict_unitCubeIco {ι : Type*} [Fintype ι] :
    Measure.map (quotientHom ι) (volume.restrict (unitCubeIco ι)) =
      (volume : Measure (UnitAddTorus ι)) :=
  measurePreserving_quotientHom_restrict_unitCubeIco.map_eq

/-- The Bochner integral of any function `u : UnitAddTorus ι → E` against Haar measure equals the
set integral of `u ∘ quotientHom ι` over `UnitAddTorus.unitCubeIco`. -/
theorem integral_eq_setIntegral_unitCubeIco {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : UnitAddTorus ι → E) :
    ∫ z : UnitAddTorus ι, u z = ∫ x in unitCubeIco ι, u (quotientHom ι x) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hpre := UnitAddTorus.integral_preimage u (0 : ι → ℝ)
  have hset :
      {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =
        (unitBox ι : Set (ι → ℝ)) := by
    ext x
    simp [BoxIntegral.Box.mem_def]
  rw [hset] at hpre
  rw [MeasureTheory.setIntegral_congr_set unitCubeIco_ae_eq_unitBox]
  exact hpre

private theorem volume_unitAddCircle_singleton_zero :
    (volume : Measure UnitAddCircle) ({0} : Set UnitAddCircle) = 0 := by
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 (measurableSet_singleton 0)]
  refine measure_mono_null (t := ({1} : Set ℝ)) ?_ (measure_singleton 1)
  rintro x ⟨hx0, hxIoc⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq_zero_iff] at hx0
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx0
  rw [zsmul_eq_mul, mul_one] at hk
  rw [Set.mem_Ioc, zero_add, ← hk] at hxIoc
  have hk1 : k = 1 := by
    have h1 : (0 : ℤ) < k := Int.cast_pos.mp hxIoc.1
    have h2 : k ≤ 1 := by exact_mod_cast hxIoc.2
    omega
  rw [Set.mem_singleton_iff, ← hk, hk1, Int.cast_one]

/-- The image under `UnitAddTorus.quotientHom` of any Borel measurable subset of
`UnitAddTorus.unitCubeIco` is Borel measurable in `UnitAddTorus ι`. -/
theorem measurableSet_quotientHom_image_of_subset_unitCubeIco {ι : Type*} {S : Set (ι → ℝ)}
    (hS : S ⊆ unitCubeIco ι) (hSm : MeasurableSet S) :
    MeasurableSet (quotientHom ι '' S) := by
  let g : UnitAddTorus ι → (ι → ℝ) := fun z i ↦ (AddCircle.equivIco (1 : ℝ) 0 (z i) : ℝ)
  have hg_meas : Measurable g :=
    Measurable.of_eval (f := g) fun i ↦
      measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))
  have himg : quotientHom ι '' S = g ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hgx : g (quotientHom ι x) = x := by
        ext i
        have hxi : x i ∈ Set.Ico (0 : ℝ) (0 + 1) := by
          simpa only [zero_add] using mem_unitCubeIco.mp (hS hx) i
        exact AddCircle.equivIco_coe_of_mem hxi
      rwa [Set.mem_preimage, hgx]
    · intro hz
      refine ⟨g z, hz, ?_⟩
      ext i
      exact AddCircle.coe_equivIco
  exact himg ▸ hSm.preimage hg_meas

/-- The image under `UnitAddTorus.quotientHom` of any Lebesgue-null subset of
`UnitAddTorus.unitCubeIcc` has Haar measure zero on `UnitAddTorus ι`. -/
theorem volume_quotientHom_image_eq_zero {ι : Type*} [Fintype ι] {E : Set (ι → ℝ)}
    (hE : E ⊆ unitCubeIcc ι) (hvol : volume E = 0) :
    (volume : Measure (UnitAddTorus ι)) (quotientHom ι '' E) = 0 := by
  have hsplit : quotientHom ι '' E ⊆
      quotientHom ι '' (E ∩ unitCubeIco ι) ∪ quotientHom ι '' (unitCubeIcc ι \ unitCubeIco ι) := by
    rintro _ ⟨x, hxE, rfl⟩
    by_cases hx : x ∈ unitCubeIco ι
    · exact Or.inl ⟨x, ⟨hxE, hx⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hE hxE, hx⟩, rfl⟩
  refine measure_mono_null hsplit (measure_union_null ?_ ?_)
  · have hnull : volume (E ∩ unitCubeIco ι) = 0 := measure_mono_null Set.inter_subset_left hvol
    obtain ⟨M, hEM, hMmeas, hMvol⟩ := exists_measurable_superset_of_null hnull
    let M' : Set (ι → ℝ) := M ∩ unitCubeIco ι
    have hM'meas : MeasurableSet M' :=
      hMmeas.inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
    have hpre : quotientHom ι ⁻¹' (quotientHom ι '' M') ∩ unitCubeIco ι = M' := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, hyx⟩, hxIco⟩
        have hxy : y = x := by
          ext i
          have hyi : y i ∈ Set.Ico (0 : ℝ) (0 + 1) := by
            simpa only [zero_add] using mem_unitCubeIco.mp hy.2 i
          have hxi : x i ∈ Set.Ico (0 : ℝ) (0 + 1) := by
            simpa only [zero_add] using mem_unitCubeIco.mp hxIco i
          exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hyi hxi).mp (congrFun hyx i)
        rwa [← hxy]
      · intro hx
        exact ⟨⟨x, hx, rfl⟩, hx.2⟩
    refine measure_mono_null
      (Set.image_mono (Set.subset_inter hEM Set.inter_subset_right)) ?_
    have hmeas_img : MeasurableSet (quotientHom ι '' M') :=
      measurableSet_quotientHom_image_of_subset_unitCubeIco Set.inter_subset_right hM'meas
    have hq_meas : Measurable (quotientHom ι) := (quotientHom ι).continuous.measurable
    rw [← measurePreserving_quotientHom_restrict_unitCubeIco.measure_preimage
      hmeas_img.nullMeasurableSet, Measure.restrict_apply (hmeas_img.preimage hq_meas), hpre]
    exact measure_mono_null Set.inter_subset_left hMvol
  · have hsub : quotientHom ι '' (unitCubeIcc ι \ unitCubeIco ι) ⊆
        ⋃ i : ι, (fun z : UnitAddTorus ι ↦ z i) ⁻¹' {0} := by
      rintro _ ⟨x, ⟨hxcc, hxnco⟩, rfl⟩
      rw [mem_unitCubeIco] at hxnco
      simp only [Set.mem_Ico, not_forall, not_and, not_lt] at hxnco
      obtain ⟨i, hi⟩ := hxnco
      have hxi : x i = 1 := le_antisymm (mem_unitCubeIcc.mp hxcc i).2
        (hi (mem_unitCubeIcc.mp hxcc i).1)
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, quotientHom_apply, hxi,
        AddCircle.coe_period]
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hmp : MeasurePreserving (fun z : UnitAddTorus ι ↦ z i)
        (volume : Measure (UnitAddTorus ι)) (volume : Measure UnitAddCircle) := by
      rw [volume_pi]
      exact MeasureTheory.measurePreserving_eval (fun _ : ι ↦ (volume : Measure UnitAddCircle)) i
    rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    exact volume_unitAddCircle_singleton_zero

/-! ### Boundary-Null Preservation -/

/-- If `U ⊆ unitCubeIco ι` has Lebesgue-null frontier in `ι → ℝ`, then its projection
`quotientHom ι '' U` has Haar-null frontier in `UnitAddTorus ι`. -/
theorem volume_frontier_quotientHom_image_eq_zero {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)}
    (hU : U ⊆ unitCubeIco ι) (hfr : volume (frontier U) = 0) :
    (volume : Measure (UnitAddTorus ι)) (frontier (quotientHom ι '' U)) = 0 := by
  have hcl_sub : closure U ⊆ unitCubeIcc ι :=
    (closure_mono (hU.trans (unitCubeIco_subset_unitCubeIcc ι))).trans
      (isCompact_unitCubeIcc ι).isClosed.closure_eq.subset
  have hcl_compact : IsCompact (closure U) :=
    (isCompact_unitCubeIcc ι).of_isClosed_subset isClosed_closure hcl_sub
  have hcl_img : closure (quotientHom ι '' U) ⊆ quotientHom ι '' closure U :=
    closure_minimal (Set.image_mono subset_closure)
      (hcl_compact.image (quotientHom ι).continuous).isClosed
  have hint_img : quotientHom ι '' interior U ⊆ interior (quotientHom ι '' U) :=
    interior_maximal (Set.image_mono interior_subset)
      ((isOpenMap_quotientHom ι) _ isOpen_interior)
  have hfr_sub : frontier (quotientHom ι '' U) ⊆ quotientHom ι '' frontier U :=
    (Set.sdiff_subset_sdiff hcl_img hint_img).trans (Set.subset_image_sdiff _ _ _)
  exact measure_mono_null hfr_sub
    (volume_quotientHom_image_eq_zero (frontier_subset_closure.trans hcl_sub) hfr)

/-- If `U ⊆ unitCubeIco ι` has Lebesgue-null subspace frontier inside `unitCubeIco ι`, then its
projection `quotientHom ι '' U` has Haar-null frontier in `UnitAddTorus ι`. -/
theorem volume_frontier_quotientHom_image_eq_zero_of_subspace {ι : Type*} [Fintype ι]
    {U : Set (ι → ℝ)} (hU : U ⊆ unitCubeIco ι)
    (hfr : volume (Subtype.val ''
      frontier ((Subtype.val : unitCubeIco ι → ι → ℝ) ⁻¹' U)) = 0) :
    (volume : Measure (UnitAddTorus ι)) (frontier (quotientHom ι '' U)) = 0 := by
  refine volume_frontier_quotientHom_image_eq_zero hU ?_
  have hcl_sub : closure U ⊆ unitCubeIcc ι :=
    (closure_mono (hU.trans (unitCubeIco_subset_unitCubeIcc ι))).trans
      (isCompact_unitCubeIcc ι).isClosed.closure_eq.subset
  have hfr_sub : frontier U ⊆
      (Subtype.val '' frontier ((Subtype.val : unitCubeIco ι → ι → ℝ) ⁻¹' U)) ∪
        (unitCubeIcc ι \ unitCubeIoo ι) := by
    intro x hx
    have hxcc : x ∈ unitCubeIcc ι := hcl_sub hx.1
    by_cases hxoo : x ∈ unitCubeIoo ι
    · left
      let y : unitCubeIco ι := ⟨x, unitCubeIoo_subset_unitCubeIco ι hxoo⟩
      refine ⟨y, ⟨?_, ?_⟩, rfl⟩
      · have hval : Subtype.val '' ((Subtype.val : unitCubeIco ι → ι → ℝ) ⁻¹' U) = U := by
          ext z
          simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hU hz, hz⟩⟩
        rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, hval]
        exact hx.1
      · intro hy_int
        obtain ⟨W, hWopen, hWeq⟩ :=
          isOpen_induced_iff.mp
            (isOpen_interior (s := (Subtype.val : unitCubeIco ι → ι → ℝ) ⁻¹' U))
        have hW_mem : x ∈ W ∩ unitCubeIoo ι := by
          refine ⟨?_, hxoo⟩
          have : y ∈ Subtype.val ⁻¹' W := hWeq.symm ▸ hy_int
          exact this
        have hW_sub : W ∩ unitCubeIoo ι ⊆ U := by
          intro z hz
          have hzy : (⟨z, unitCubeIoo_subset_unitCubeIco ι hz.2⟩ : unitCubeIco ι) ∈
              interior ((Subtype.val : unitCubeIco ι → ι → ℝ) ⁻¹' U) := by
            rw [← hWeq]
            exact hz.1
          exact interior_subset (s := (Subtype.val : unitCubeIco ι → ι → ℝ) ⁻¹' U) hzy
        exact hx.2 (interior_maximal hW_sub (hWopen.inter isOpen_unitCubeIoo) hW_mem)
    · exact Or.inr ⟨hxcc, hxoo⟩
  exact measure_mono_null hfr_sub (measure_union_null hfr volume_unitCubeIcc_diff_unitCubeIoo)

/-! ### Continuity Transfer and Lebesgue Criterion for Box-Riemann Integrability -/

/-- A function `u : UnitAddTorus ι → E` is continuous at `quotientHom ι x` if and only if
`u ∘ quotientHom ι` is continuous at `x`. -/
theorem continuousAt_comp_quotientHom_iff {ι : Type*} {E : Type*} [TopologicalSpace E]
    (u : UnitAddTorus ι → E) (x : ι → ℝ) :
    ContinuousAt (fun y ↦ u (quotientHom ι y)) x ↔ ContinuousAt u (quotientHom ι x) := by
  have hmap : Filter.map (quotientHom ι) (𝓝 x) = 𝓝 (quotientHom ι x) :=
    le_antisymm (quotientHom ι).continuous.continuousAt ((isOpenMap_quotientHom ι).nhds_le x)
  simp only [ContinuousAt, ← hmap, Filter.tendsto_map'_iff, Function.comp_def]

/-- Almost-everywhere continuity of `u ∘ quotientHom ι` with respect to Lebesgue measure on
`ι → ℝ` is equivalent to almost-everywhere continuity of `u` with respect to Haar measure on
`UnitAddTorus ι`. -/
theorem ae_continuousAt_comp_quotientHom_iff {ι : Type*} [Fintype ι] {E : Type*}
    [TopologicalSpace E] (u : UnitAddTorus ι → E) :
    (∀ᵐ x ∂(volume : Measure (ι → ℝ)), ContinuousAt (fun y ↦ u (quotientHom ι y)) x) ↔
      (∀ᵐ z ∂(volume : Measure (UnitAddTorus ι)), ContinuousAt u z) := by
  let D : Set (UnitAddTorus ι) := {z | ¬ ContinuousAt u z}
  have hpreD : {x : ι → ℝ | ¬ ContinuousAt (fun y ↦ u (quotientHom ι y)) x} =
      quotientHom ι ⁻¹' D := by
    ext x
    simp [D, continuousAt_comp_quotientHom_iff]
  rw [MeasureTheory.ae_iff, MeasureTheory.ae_iff, hpreD]
  change volume (quotientHom ι ⁻¹' D) = 0 ↔ (volume : Measure (UnitAddTorus ι)) D = 0
  constructor
  · intro hD
    have hD_eq : D = quotientHom ι '' (quotientHom ι ⁻¹' D ∩ unitCubeIco ι) := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, hxIco, rfl⟩ : z ∈ quotientHom ι '' unitCubeIco ι := by
          rw [quotientHom_image_unitCubeIco]
          trivial
        exact ⟨x, ⟨hz, hxIco⟩, rfl⟩
      · rintro ⟨x, ⟨hxD, _⟩, rfl⟩
        exact hxD
    rw [hD_eq]
    exact volume_quotientHom_image_eq_zero
      (Set.inter_subset_right.trans (unitCubeIco_subset_unitCubeIcc ι))
      (measure_mono_null Set.inter_subset_left hD)
  · intro hD
    obtain ⟨M, hDM, hMmeas, hMvol⟩ := exists_measurable_superset_of_null hD
    have hcover : quotientHom ι ⁻¹' M ⊆
        ⋃ k : ι → ℤ, (fun y : ι → ℝ ↦ y + fun i ↦ (k i : ℝ)) ''
          (quotientHom ι ⁻¹' M ∩ unitCubeIco ι) := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨fun i ↦ ⌊x i⌋, fun i ↦ Int.fract (x i), ⟨?_, ?_⟩, ?_⟩
      · have hsum : (fun i ↦ Int.fract (x i)) + (fun i ↦ (⌊x i⌋ : ℝ)) = x := by
          ext i
          exact Int.fract_add_floor (x i)
        rw [Set.mem_preimage, ← quotientHom_add_intCast _ (fun i ↦ ⌊x i⌋), hsum]
        exact hx
      · rw [mem_unitCubeIco]
        exact fun i ↦ ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
      · ext i
        exact Int.fract_add_floor (x i)
    refine measure_mono_null (Set.preimage_mono hDM)
      (measure_mono_null hcover (measure_iUnion_null fun k ↦ ?_))
    have hshift :
        (fun y : ι → ℝ ↦ y + fun i ↦ (k i : ℝ)) '' (quotientHom ι ⁻¹' M ∩ unitCubeIco ι) =
          (fun y : ι → ℝ ↦ y + -(fun i ↦ (k i : ℝ))) ⁻¹'
            (quotientHom ι ⁻¹' M ∩ unitCubeIco ι) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [add_assoc] using hy
      · intro hx
        exact ⟨x + -(fun i ↦ (k i : ℝ)), hx, by simp [add_assoc]⟩
    rw [hshift, measure_preimage_add_right]
    have hmeas_pre : MeasurableSet (quotientHom ι ⁻¹' M) :=
      hMmeas.preimage (quotientHom ι).continuous.measurable
    rw [← Measure.restrict_apply hmeas_pre,
      measurePreserving_quotientHom_restrict_unitCubeIco.measure_preimage
        hMmeas.nullMeasurableSet, hMvol]

/-- Almost-everywhere continuity of `u ∘ quotientHom ι` with respect to Lebesgue measure
restricted to the half-open unit cube `[0, 1)^ι` is equivalent to almost-everywhere continuity of
`u` with respect to Haar measure on `UnitAddTorus ι`. -/
theorem ae_continuousAt_comp_quotientHom_restrict_unitCubeIco_iff {ι : Type*} [Fintype ι]
    {E : Type*} [PseudoEMetricSpace E] (u : UnitAddTorus ι → E) :
    (∀ᵐ x ∂((volume : Measure (ι → ℝ)).restrict (unitCubeIco ι)),
        ContinuousAt (fun y ↦ u (quotientHom ι y)) x) ↔
      (∀ᵐ z ∂(volume : Measure (UnitAddTorus ι)), ContinuousAt u z) := by
  let D : Set (UnitAddTorus ι) := {z | ¬ ContinuousAt u z}
  have hD_meas : MeasurableSet D := (measurableSet_of_continuousAt u).compl
  have hpreD : {x : ι → ℝ | ¬ ContinuousAt (fun y ↦ u (quotientHom ι y)) x} =
      quotientHom ι ⁻¹' D := by
    ext x
    simp [D, continuousAt_comp_quotientHom_iff]
  rw [MeasureTheory.ae_iff, MeasureTheory.ae_iff, hpreD,
    measurePreserving_quotientHom_restrict_unitCubeIco.measure_preimage hD_meas.nullMeasurableSet]

private noncomputable def retagUnitPartition {ι : Type*} [Fintype ι] (n : ℕ) [NeZero n]
    (t : BoxIntegral.Box ι → (ι → ℝ))
    (ht : ∀ J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes,
      t J ∈ BoxIntegral.Box.Icc J) :
    BoxIntegral.TaggedPrepartition (unitBox ι) where
  toPrepartition := (BoxIntegral.unitPartition.prepartition n (unitBox ι)).toPrepartition
  tag J := by
    classical
    exact if J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes then t J
      else (unitBox ι).upper
  tag_mem_Icc J := by
    classical
    split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp
        ((BoxIntegral.unitPartition.prepartition n (unitBox ι)).le_of_mem hJ) (ht J hJ)
    · exact (unitBox ι).upper_mem_Icc

private theorem retagUnitPartition_tag {ι : Type*} [Fintype ι] (n : ℕ) [NeZero n]
    (t : BoxIntegral.Box ι → (ι → ℝ))
    (ht : ∀ J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes,
      t J ∈ BoxIntegral.Box.Icc J)
    {J : BoxIntegral.Box ι}
    (hJ : J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes) :
    (retagUnitPartition n t ht).tag J = t J := by
  classical
  dsimp only [retagUnitPartition]
  rw [ite_eq_left hJ]

private theorem retagUnitPartition_isPartition {ι : Type*} [Fintype ι] (n : ℕ) [NeZero n]
    (t : BoxIntegral.Box ι → (ι → ℝ))
    (ht : ∀ J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes,
      t J ∈ BoxIntegral.Box.Icc J) :
    (retagUnitPartition n t ht).IsPartition :=
  BoxIntegral.unitPartition.prepartition_isPartition n (hasIntegralVertices_unitBox ι)

private theorem retagUnitPartition_memBaseSet {ι : Type*} [Fintype ι] (n : ℕ) [NeZero n]
    (t : BoxIntegral.Box ι → (ι → ℝ))
    (ht : ∀ J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes,
      t J ∈ BoxIntegral.Box.Icc J)
    {r : (ι → ℝ) → Set.Ioi (0 : ℝ)}
    (hr : BoxIntegral.IntegrationParams.Riemann.RCond r)
    (hn : (1 : ℝ) / n ≤ (r 0 : ℝ)) :
    BoxIntegral.IntegrationParams.Riemann.MemBaseSet (unitBox ι) 0 r
      (retagUnitPartition n t ht) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J hJ x hx
    have hJ' : J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes := hJ
    obtain ⟨ν, _, rfl⟩ := BoxIntegral.unitPartition.mem_prepartition_boxes_iff.mp hJ'
    have htag := retagUnitPartition_tag n t ht hJ'
    have hr_eq : r ((retagUnitPartition n t ht).tag (BoxIntegral.unitPartition.box n ν)) = r 0 :=
      hr rfl _
    rw [Metric.mem_closedBall, hr_eq, htag]
    exact (Metric.dist_le_diam_of_mem (BoxIntegral.Box.isBounded_Icc _) hx (ht _ hJ')).trans
      ((BoxIntegral.unitPartition.diam_boxIcc n ν).trans hn)
  · intro _ J hJ
    have hJ' : J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes := hJ
    rw [retagUnitPartition_tag n t ht hJ']
    exact ht J hJ'
  · intro h
    simp [BoxIntegral.IntegrationParams.Riemann] at h
  · intro h
    simp [BoxIntegral.IntegrationParams.Riemann] at h

private theorem integralSum_sub_retagUnitPartition {ι : Type*} [Fintype ι] (n : ℕ) [NeZero n]
    (f : (ι → ℝ) → ℝ)
    (t₁ t₂ : BoxIntegral.Box ι → (ι → ℝ))
    (ht₁ : ∀ J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes,
      t₁ J ∈ BoxIntegral.Box.Icc J)
    (ht₂ : ∀ J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes,
      t₂ J ∈ BoxIntegral.Box.Icc J) :
    BoxIntegral.integralSum f volume.toBoxAdditive.toSMul (retagUnitPartition n t₁ ht₁) -
      BoxIntegral.integralSum f volume.toBoxAdditive.toSMul (retagUnitPartition n t₂ ht₂) =
      ∑ J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes,
        volume.real (J : Set (ι → ℝ)) * (f (t₁ J) - f (t₂ J)) := by
  rw [BoxIntegral.integralSum, BoxIntegral.integralSum]
  change (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes,
      volume.toBoxAdditive.toSMul J (f ((retagUnitPartition n t₁ ht₁).tag J))) -
    (∑ J ∈ (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes,
      volume.toBoxAdditive.toSMul J (f ((retagUnitPartition n t₂ ht₂).tag J))) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [retagUnitPartition_tag n t₁ ht₁ hJ, retagUnitPartition_tag n t₂ ht₂ hJ]
  simp [BoxIntegral.BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply, smul_eq_mul, mul_sub]

private theorem volume_frontier_box_Icc {ι : Type*} [Fintype ι] (J : BoxIntegral.Box ι) :
    (volume : Measure (ι → ℝ)) (frontier (BoxIntegral.Box.Icc J)) = 0 := by
  rw [frontier, (BoxIntegral.Box.isCompact_Icc J).isClosed.closure_eq,
    BoxIntegral.Box.Icc_eq_pi, interior_pi_set Set.finite_univ]
  have hint_eq : (Set.univ.pi fun i ↦ interior (Set.Icc (J.lower i) (J.upper i))) =
      Set.univ.pi fun i ↦ Set.Ioo (J.lower i) (J.upper i) := by
    ext x
    simp [interior_Icc]
  rw [hint_eq]
  have hsub : (Set.univ.pi fun i ↦ Set.Ioo (J.lower i) (J.upper i)) ⊆
      Set.univ.pi fun i ↦ Set.Icc (J.lower i) (J.upper i) :=
    fun _ hx i hi ↦ Set.Ioo_subset_Icc_self (hx i hi)
  have hmeas : MeasurableSet (Set.univ.pi fun i ↦ Set.Ioo (J.lower i) (J.upper i)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hvol_oo :
      (volume : Measure (ι → ℝ)) (Set.univ.pi fun i ↦ Set.Ioo (J.lower i) (J.upper i)) =
        ∏ i : ι, ENNReal.ofReal (J.upper i - J.lower i) := by
    rw [volume_pi, Measure.pi_pi]
    simp
  have hvol_cc :
      (volume : Measure (ι → ℝ)) (Set.univ.pi fun i ↦ Set.Icc (J.lower i) (J.upper i)) =
        ∏ i : ι, ENNReal.ofReal (J.upper i - J.lower i) := by
    rw [volume_pi, Measure.pi_pi]
    simp
  have hfin : (volume : Measure (ι → ℝ))
      (Set.univ.pi fun i ↦ Set.Ioo (J.lower i) (J.upper i)) ≠ ∞ := by
    rw [hvol_oo]
    exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub hmeas.nullMeasurableSet hfin, hvol_cc, hvol_oo, tsub_self]

private theorem isBounded_range_of_boxIntegrable_riemann {ι : Type*} [Fintype ι]
    (v : UnitAddTorus ι → ℝ)
    (hI : BoxIntegral.Integrable (unitBox ι) BoxIntegral.IntegrationParams.Riemann
      (fun x ↦ v (quotientHom ι x)) volume.toBoxAdditive.toSMul) :
    Bornology.IsBounded (Set.range v) := by
  let f : (ι → ℝ) → ℝ := fun x ↦ v (quotientHom ι x)
  obtain ⟨r, hrCond, hrCauchy⟩ :=
    (BoxIntegral.integrable_iff_cauchy_basis.mp hI) 1 one_pos
  let n : ℕ := max 1 ⌈((r 0 0 : ℝ)⁻¹)⌉₊
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le one_pos (le_max_left _ _)
  have hn_ne : NeZero n := ⟨hn_pos.ne'⟩
  have hn_le : (1 : ℝ) / n ≤ (r 0 0 : ℝ) := by
    rw [one_div, inv_le_comm₀ (Nat.cast_pos.mpr hn_pos) (r 0 0).2]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let P := (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes
  have hrange : Set.range v ⊆ ⋃ J ∈ P, f '' BoxIntegral.Box.Icc J := by
    rintro _ ⟨z, rfl⟩
    let x : ι → ℝ := fun i ↦ (AddCircle.equivIoc (1 : ℝ) 0 (z i) : ℝ)
    have hx_box : x ∈ unitBox ι := by
      rw [mem_unitBox]
      intro i
      simpa only [zero_add] using (AddCircle.equivIoc (1 : ℝ) 0 (z i)).2
    have hx_eq : quotientHom ι x = z := by
      ext i
      exact AddCircle.coe_equivIoc
    obtain ⟨J, hJP, hxJ⟩ :=
      BoxIntegral.unitPartition.prepartition_isPartition n (hasIntegralVertices_unitBox ι) x hx_box
    exact Set.mem_biUnion hJP ⟨x, BoxIntegral.Box.coe_subset_Icc hxJ, by simp [f, hx_eq]⟩
  refine Bornology.IsBounded.subset ?_ hrange
  refine (Bornology.isBounded_biUnion P.finite_toSet).mpr fun J₀ hJ₀ ↦ ?_
  rw [Metric.isBounded_iff_subset_closedBall (f J₀.upper)]
  refine ⟨(n : ℝ) ^ Fintype.card ι, ?_⟩
  rintro _ ⟨x, hxJ₀, rfl⟩
  classical
  let t₁ : BoxIntegral.Box ι → (ι → ℝ) := fun J ↦ if J = J₀ then x else J.upper
  let t₂ : BoxIntegral.Box ι → (ι → ℝ) := fun J ↦ J.upper
  have ht₁ : ∀ J ∈ P, t₁ J ∈ BoxIntegral.Box.Icc J := fun J _ ↦ by
    dsimp only [t₁]
    split_ifs with h
    · exact h ▸ hxJ₀
    · exact J.upper_mem_Icc
  have ht₂ : ∀ J ∈ P, t₂ J ∈ BoxIntegral.Box.Icc J := fun J _ ↦ J.upper_mem_Icc
  have hdist := hrCauchy 0 0 (retagUnitPartition n t₁ ht₁) (retagUnitPartition n t₂ ht₂)
    (retagUnitPartition_memBaseSet n t₁ ht₁ (hrCond 0) hn_le)
    (retagUnitPartition_isPartition n t₁ ht₁)
    (retagUnitPartition_memBaseSet n t₂ ht₂ (hrCond 0) hn_le)
    (retagUnitPartition_isPartition n t₂ ht₂)
  rw [Real.dist_eq, integralSum_sub_retagUnitPartition n f t₁ t₂ ht₁ ht₂] at hdist
  have hsum :
      ∑ J ∈ P, volume.real (J : Set (ι → ℝ)) * (f (t₁ J) - f (t₂ J)) =
        volume.real (J₀ : Set (ι → ℝ)) * (f x - f J₀.upper) := by
    rw [Finset.sum_eq_single J₀]
    · simp [t₁, t₂]
    · intro J _ hne
      simp [t₁, t₂, hne]
    · intro hnot
      exact absurd hJ₀ hnot
  rw [hsum, abs_mul, abs_of_nonneg measureReal_nonneg] at hdist
  obtain ⟨ν, _, rfl⟩ := BoxIntegral.unitPartition.mem_prepartition_boxes_iff.mp hJ₀
  have hvol_real :
      volume.real (BoxIntegral.unitPartition.box n ν : Set (ι → ℝ)) =
        ((n : ℝ) ^ Fintype.card ι)⁻¹ := by
    rw [measureReal_def, BoxIntegral.unitPartition.volume_box, one_div, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_natCast]
  rw [hvol_real] at hdist
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ Fintype.card ι := by positivity
  rw [Metric.mem_closedBall, Real.dist_eq]
  calc |f x - f (BoxIntegral.unitPartition.box n ν).upper|
      = (n : ℝ) ^ Fintype.card ι *
          (((n : ℝ) ^ Fintype.card ι)⁻¹ *
            |f x - f (BoxIntegral.unitPartition.box n ν).upper|) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
    _ ≤ (n : ℝ) ^ Fintype.card ι * 1 := mul_le_mul_of_nonneg_left hdist hpow_pos.le
    _ = (n : ℝ) ^ Fintype.card ι := mul_one _

private theorem volume_oscillation_ge_eq_zero_of_boxIntegrable_riemann {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ)
    (hI : BoxIntegral.Integrable (unitBox ι) BoxIntegral.IntegrationParams.Riemann f
      volume.toBoxAdditive.toSMul)
    {η : ℝ} (hη : 0 < η) :
    (volume : Measure (ι → ℝ))
      {x ∈ unitCubeIoo ι | ENNReal.ofReal η ≤ oscillation f x} = 0 := by
  let Eη : Set (ι → ℝ) := {x ∈ unitCubeIoo ι | ENNReal.ofReal η ≤ oscillation f x}
  suffices hle : ∀ ε : ℝ, 0 < ε → (volume : Measure (ι → ℝ)) Eη ≤ ENNReal.ofReal ε by
    change (volume : Measure (ι → ℝ)) Eη = 0
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [zero_add]
    simpa [ENNReal.ofReal_coe_nnreal] using hle (δ : ℝ) (NNReal.coe_pos.mpr hδ)
  intro ε hε
  obtain ⟨r, hrCond, hrCauchy⟩ :=
    (BoxIntegral.integrable_iff_cauchy_basis.mp hI) (ε * (η / 2)) (mul_pos hε (half_pos hη))
  let n : ℕ := max 1 ⌈((r 0 0 : ℝ)⁻¹)⌉₊
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le one_pos (le_max_left _ _)
  have hn_ne : NeZero n := ⟨hn_pos.ne'⟩
  have hn_le : (1 : ℝ) / n ≤ (r 0 0 : ℝ) := by
    rw [one_div, inv_le_comm₀ (Nat.cast_pos.mpr hn_pos) (r 0 0).2]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let P := (BoxIntegral.unitPartition.prepartition n (unitBox ι)).boxes
  classical
  let Q := P.filter fun J ↦ (interior (BoxIntegral.Box.Icc J) ∩ Eη).Nonempty
  have hcover : Eη ⊆ (⋃ J ∈ Q, (J : Set (ι → ℝ))) ∪ ⋃ J ∈ P, frontier (BoxIntegral.Box.Icc J) := by
    intro x hx
    have hx_box : x ∈ unitBox ι := by
      rw [mem_unitBox]
      exact fun i ↦ Set.Ioo_subset_Ioc_self (mem_unitCubeIoo.mp hx.1 i)
    obtain ⟨J, hJP, hxJ⟩ :=
      BoxIntegral.unitPartition.prepartition_isPartition n (hasIntegralVertices_unitBox ι) x hx_box
    by_cases hxint : x ∈ interior (BoxIntegral.Box.Icc J)
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hJP, ⟨x, hxint, hx⟩⟩) hxJ)
    · exact Or.inr (Set.mem_biUnion hJP
        ⟨subset_closure (BoxIntegral.Box.coe_subset_Icc hxJ), hxint⟩)
  have hfr_zero : (volume : Measure (ι → ℝ)) (⋃ J ∈ P, frontier (BoxIntegral.Box.Icc J)) = 0 :=
    (measure_biUnion_null_iff P.countable_toSet).mpr fun J _ ↦ volume_frontier_box_Icc J
  have hpair : ∀ J ∈ Q, ∃ a ∈ BoxIntegral.Box.Icc J, ∃ b ∈ BoxIntegral.Box.Icc J,
      η / 2 ≤ f a - f b := by
    intro J hJ
    obtain ⟨x, hxint, hxE⟩ := (Finset.mem_filter.mp hJ).2
    have hnhds : f '' BoxIntegral.Box.Icc J ∈ Filter.map f (𝓝 x) :=
      Filter.image_mem_map (mem_interior_iff_mem_nhds.mp hxint)
    have hosc : ENNReal.ofReal η ≤ Metric.ediam (f '' BoxIntegral.Box.Icc J) :=
      hxE.2.trans (biInf_le (f := Metric.ediam) hnhds)
    have hlt : ENNReal.ofReal (η / 2) < Metric.ediam (f '' BoxIntegral.Box.Icc J) :=
      ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)).trans_le hosc
    have hnotle : ¬ Metric.ediam (f '' BoxIntegral.Box.Icc J) ≤ ENNReal.ofReal (η / 2) :=
      not_le_of_gt hlt
    rw [Metric.ediam_le_iff] at hnotle
    push Not at hnotle
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := hnotle
    rw [edist_dist, Real.dist_eq] at hab
    have hab_pos : 0 < |f a - f b| := by
      by_contra h
      push Not at h
      have h0 : |f a - f b| = 0 := le_antisymm h (abs_nonneg _)
      rw [h0, ENNReal.ofReal_zero] at hab
      exact not_lt_zero hab
    rw [ENNReal.ofReal_lt_ofReal_iff hab_pos] at hab
    by_cases hle' : f b ≤ f a
    · exact ⟨a, ha, b, hb, by rw [abs_of_nonneg (sub_nonneg.mpr hle')] at hab; exact hab.le⟩
    · have hlt' : f a < f b := lt_of_not_ge hle'
      refine ⟨b, hb, a, ha, ?_⟩
      rw [abs_of_neg (sub_neg.mpr hlt'), neg_sub] at hab
      exact hab.le
  let t₁ : BoxIntegral.Box ι → (ι → ℝ) := fun J ↦
    if hJ : J ∈ Q then (hpair J hJ).choose else J.upper
  let t₂ : BoxIntegral.Box ι → (ι → ℝ) := fun J ↦
    if hJ : J ∈ Q then (hpair J hJ).choose_spec.2.choose else J.upper
  have ht₁ : ∀ J ∈ P, t₁ J ∈ BoxIntegral.Box.Icc J := fun J _ ↦ by
    dsimp only [t₁]
    split_ifs with hJ
    · exact (hpair J hJ).choose_spec.1
    · exact J.upper_mem_Icc
  have ht₂ : ∀ J ∈ P, t₂ J ∈ BoxIntegral.Box.Icc J := fun J _ ↦ by
    dsimp only [t₂]
    split_ifs with hJ
    · exact (hpair J hJ).choose_spec.2.choose_spec.1
    · exact J.upper_mem_Icc
  have hdist := hrCauchy 0 0 (retagUnitPartition n t₁ ht₁) (retagUnitPartition n t₂ ht₂)
    (retagUnitPartition_memBaseSet n t₁ ht₁ (hrCond 0) hn_le)
    (retagUnitPartition_isPartition n t₁ ht₁)
    (retagUnitPartition_memBaseSet n t₂ ht₂ (hrCond 0) hn_le)
    (retagUnitPartition_isPartition n t₂ ht₂)
  rw [Real.dist_eq, integralSum_sub_retagUnitPartition n f t₁ t₂ ht₁ ht₂] at hdist
  have hsum_eq :
      ∑ J ∈ P, volume.real (J : Set (ι → ℝ)) * (f (t₁ J) - f (t₂ J)) =
        ∑ J ∈ Q, volume.real (J : Set (ι → ℝ)) * (f (t₁ J) - f (t₂ J)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ P) fun J _ hJQ ↦ ?_).symm
    change J ∉ Q at hJQ
    simp [t₁, t₂, hJQ]
  have hsum_ge :
      (∑ J ∈ Q, volume.real (J : Set (ι → ℝ))) * (η / 2) ≤
        ∑ J ∈ Q, volume.real (J : Set (ι → ℝ)) * (f (t₁ J) - f (t₂ J)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    simpa only [t₁, t₂, dite_eq_left hJ] using (hpair J hJ).choose_spec.2.choose_spec.2
  have hsum_real_le : ∑ J ∈ Q, volume.real (J : Set (ι → ℝ)) ≤ ε := by
    have hmul : (∑ J ∈ Q, volume.real (J : Set (ι → ℝ))) * (η / 2) ≤ ε * (η / 2) :=
      hsum_ge.trans (hsum_eq.symm.trans_le ((le_abs_self _).trans hdist))
    exact le_of_mul_le_mul_right hmul (half_pos hη)
  have hvol_E : (volume : Measure (ι → ℝ)) Eη ≤ ∑ J ∈ Q, volume (J : Set (ι → ℝ)) := by
    calc (volume : Measure (ι → ℝ)) Eη
        ≤ volume ((⋃ J ∈ Q, (J : Set (ι → ℝ))) ∪ ⋃ J ∈ P, frontier (BoxIntegral.Box.Icc J)) :=
          measure_mono hcover
      _ ≤ volume (⋃ J ∈ Q, (J : Set (ι → ℝ))) +
            volume (⋃ J ∈ P, frontier (BoxIntegral.Box.Icc J)) := measure_union_le _ _
      _ = volume (⋃ J ∈ Q, (J : Set (ι → ℝ))) := by rw [hfr_zero, add_zero]
      _ ≤ ∑ J ∈ Q, volume (J : Set (ι → ℝ)) := measure_biUnion_finset_le Q _
  refine hvol_E.trans ?_
  have hsum_eq_ofReal :
      ∑ J ∈ Q, (volume : Measure (ι → ℝ)) (J : Set (ι → ℝ)) =
        ENNReal.ofReal (∑ J ∈ Q, volume.real (J : Set (ι → ℝ))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (J.measure_coe_lt_top volume).ne]
  rw [hsum_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal hsum_real_le

/-- Lebesgue criterion on `UnitAddTorus ι`: a real-valued function `v : UnitAddTorus ι → ℝ` pulled
back along `UnitAddTorus.quotientHom` is Riemann box-integrable on `UnitAddTorus.unitBox` if and
only if `v` is bounded and continuous almost everywhere with respect to Haar measure. -/
theorem boxIntegrable_riemann_real_iff {ι : Type*} [Fintype ι] (v : UnitAddTorus ι → ℝ) :
    BoxIntegral.Integrable (unitBox ι) BoxIntegral.IntegrationParams.Riemann
        (fun x ↦ v (quotientHom ι x)) volume.toBoxAdditive.toSMul ↔
      Bornology.IsBounded (Set.range v) ∧
        ∀ᵐ z ∂(volume : Measure (UnitAddTorus ι)), ContinuousAt v z := by
  constructor
  · intro hI
    refine ⟨isBounded_range_of_boxIntegrable_riemann v hI, ?_⟩
    let f : (ι → ℝ) → ℝ := fun x ↦ v (quotientHom ι x)
    have hnull_oo : (volume : Measure (ι → ℝ)) {x ∈ unitCubeIoo ι | ¬ ContinuousAt f x} = 0 := by
      have hsub : {x ∈ unitCubeIoo ι | ¬ ContinuousAt f x} ⊆
          ⋃ k : ℕ, {x ∈ unitCubeIoo ι | ENNReal.ofReal (1 / (k + 1 : ℝ)) ≤ oscillation f x} := by
        intro x ⟨hxoo, hxnc⟩
        have hpos : 0 < oscillation f x :=
          pos_iff_ne_zero.mpr (mt (Oscillation.eq_zero_iff_continuousAt f x).mp hxnc)
        by_cases htop : oscillation f x = ⊤
        · refine Set.mem_iUnion.mpr ⟨0, hxoo, ?_⟩
          rw [htop]
          exact le_top
        · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' htop)
          refine Set.mem_iUnion.mpr ⟨k, hxoo, ?_⟩
          calc ENNReal.ofReal (1 / (k + 1 : ℝ))
              ≤ ENNReal.ofReal (oscillation f x).toReal := ENNReal.ofReal_le_ofReal hk.le
            _ = oscillation f x := ENNReal.ofReal_toReal htop
      refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
      exact volume_oscillation_ge_eq_zero_of_boxIntegrable_riemann f hI (by positivity)
    rw [MeasureTheory.ae_iff]
    let D : Set (UnitAddTorus ι) := {z | ¬ ContinuousAt v z}
    have hD_eq : D = quotientHom ι '' (quotientHom ι ⁻¹' D ∩ unitCubeIco ι) := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, hxIco, rfl⟩ : z ∈ quotientHom ι '' unitCubeIco ι := by
          rw [quotientHom_image_unitCubeIco]
          trivial
        exact ⟨x, ⟨hz, hxIco⟩, rfl⟩
      · rintro ⟨x, ⟨hxD, _⟩, rfl⟩
        exact hxD
    have hpre_null : volume (quotientHom ι ⁻¹' D ∩ unitCubeIco ι) = 0 := by
      have hsub : quotientHom ι ⁻¹' D ∩ unitCubeIco ι ⊆
          {x ∈ unitCubeIoo ι | ¬ ContinuousAt f x} ∪ (unitCubeIcc ι \ unitCubeIoo ι) := by
        intro x ⟨hxD, hxIco⟩
        by_cases hxoo : x ∈ unitCubeIoo ι
        · exact Or.inl ⟨hxoo, mt (continuousAt_comp_quotientHom_iff v x).mp hxD⟩
        · exact Or.inr ⟨unitCubeIco_subset_unitCubeIcc ι hxIco, hxoo⟩
      exact measure_mono_null hsub (measure_union_null hnull_oo volume_unitCubeIcc_diff_unitCubeIoo)
    change (volume : Measure (UnitAddTorus ι)) D = 0
    rw [hD_eq]
    exact volume_quotientHom_image_eq_zero
      (Set.inter_subset_right.trans (unitCubeIco_subset_unitCubeIcc ι)) hpre_null
  · rintro ⟨hb, hc⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    have hb' : ∃ C : ℝ, ∀ x ∈ BoxIntegral.Box.Icc (unitBox ι), ‖v (quotientHom ι x)‖ ≤ C :=
      ⟨C, fun x _ ↦ hC _ ⟨quotientHom ι x, rfl⟩⟩
    exact BoxIntegral.integrable_of_bounded_and_ae_continuous BoxIntegral.IntegrationParams.Riemann
      hb' volume ((ae_continuousAt_comp_quotientHom_iff v).mpr hc)

/-- Lebesgue criterion for complex-valued functions on `UnitAddTorus ι`: the real and imaginary
parts of `u ∘ quotientHom ι` are both Riemann box-integrable on `UnitAddTorus.unitBox` if and only
if `u` is bounded and continuous almost everywhere with respect to Haar measure. -/
theorem boxIntegrable_riemann_complex_iff {ι : Type*} [Fintype ι] (u : UnitAddTorus ι → ℂ) :
    (BoxIntegral.Integrable (unitBox ι) BoxIntegral.IntegrationParams.Riemann
        (fun x ↦ (u (quotientHom ι x)).re) volume.toBoxAdditive.toSMul ∧
      BoxIntegral.Integrable (unitBox ι) BoxIntegral.IntegrationParams.Riemann
        (fun x ↦ (u (quotientHom ι x)).im) volume.toBoxAdditive.toSMul) ↔
      Bornology.IsBounded (Set.range u) ∧
        ∀ᵐ z ∂(volume : Measure (UnitAddTorus ι)), ContinuousAt u z := by
  rw [boxIntegrable_riemann_real_iff (fun z ↦ (u z).re),
    boxIntegrable_riemann_real_iff (fun z ↦ (u z).im)]
  have hbd :
      Bornology.IsBounded (Set.range fun z ↦ (u z).re) ∧
        Bornology.IsBounded (Set.range fun z ↦ (u z).im) ↔
      Bornology.IsBounded (Set.range u) := by
    constructor
    · rintro ⟨hre, him⟩
      obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp hre
      obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp him
      refine isBounded_iff_forall_norm_le.mpr ⟨C₁ + C₂, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact (Complex.norm_le_abs_re_add_abs_im (u z)).trans
        (add_le_add (by simpa [Real.norm_eq_abs] using hC₁ _ ⟨z, rfl⟩)
          (by simpa [Real.norm_eq_abs] using hC₂ _ ⟨z, rfl⟩))
    · intro hu
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu
      refine ⟨isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩,
        isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩⟩
      · rintro _ ⟨z, rfl⟩
        simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm (u z)).trans (hC _ ⟨z, rfl⟩)
      · rintro _ ⟨z, rfl⟩
        simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm (u z)).trans (hC _ ⟨z, rfl⟩)
  have hcont :
      (∀ᵐ z ∂(volume : Measure (UnitAddTorus ι)), ContinuousAt (fun w ↦ (u w).re) z) ∧
        (∀ᵐ z ∂(volume : Measure (UnitAddTorus ι)), ContinuousAt (fun w ↦ (u w).im) z) ↔
      ∀ᵐ z ∂(volume : Measure (UnitAddTorus ι)), ContinuousAt u z := by
    rw [← Filter.eventually_and]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun z ↦ ?_)
    constructor
    · rintro ⟨hre, him⟩
      have heq : u = fun w ↦ ((u w).re : ℂ) + ((u w).im : ℂ) * Complex.I := by
        ext w
        exact (Complex.re_add_im (u w)).symm
      rw [heq]
      exact (Complex.continuous_ofReal.continuousAt.comp hre).add
        ((Complex.continuous_ofReal.continuousAt.comp him).mul continuousAt_const)
    · intro hu
      exact ⟨Complex.continuous_re.continuousAt.comp hu,
        Complex.continuous_im.continuousAt.comp hu⟩
  tauto

/-- For a bounded, almost-everywhere continuous function `u : UnitAddTorus ι → ℂ`, the Riemann
box integral of `u ∘ quotientHom ι` over `UnitAddTorus.unitBox` equals the Haar integral of `u`
over `UnitAddTorus ι`. -/
theorem boxIntegral_riemann_eq_integral {ι : Type*} [Fintype ι] (u : UnitAddTorus ι → ℂ)
    (hb : Bornology.IsBounded (Set.range u))
    (hc : ∀ᵐ z ∂(volume : Measure (UnitAddTorus ι)), ContinuousAt u z) :
    BoxIntegral.integral (unitBox ι) BoxIntegral.IntegrationParams.Riemann
        (fun x ↦ u (quotientHom ι x)) volume.toBoxAdditive.toSMul =
      ∫ z : UnitAddTorus ι, u z := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have hb' : ∃ C : ℝ, ∀ x ∈ BoxIntegral.Box.Icc (unitBox ι), ‖u (quotientHom ι x)‖ ≤ C :=
    ⟨C, fun x _ ↦ hC _ ⟨quotientHom ι x, rfl⟩⟩
  have hbox :=
    (MeasureTheory.AEContinuous.hasBoxIntegral (volume : Measure (ι → ℝ)) hb'
      ((ae_continuousAt_comp_quotientHom_iff u).mpr hc)
      BoxIntegral.IntegrationParams.Riemann).integral_eq
  rw [hbox, ← MeasureTheory.setIntegral_congr_set unitCubeIco_ae_eq_unitBox,
    integral_eq_setIntegral_unitCubeIco]

end UnitAddTorus
