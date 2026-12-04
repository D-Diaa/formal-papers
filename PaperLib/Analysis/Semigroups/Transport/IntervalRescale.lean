module

public import PaperLib.Analysis.Semigroups.Constructions
public import PaperLib.Analysis.Semigroups.Transport.Basic

/-!
# Affine Interval Rescaling and Truncated Advection Semigroups

Unitary affine rescaling between `UnitIntervalL2` ($L^2(0, 1)$) and `IntervalL2 a b` ($L^2(a, b)$
for $a < b$), and construction of the truncated rightward advection contraction $C_0$-semigroup on
`IntervalL2 a b` with positive speed $r > 0$.

By rescaling time by $r / (b - a)$ on `leftTranslationSemigroup` and conjugating by the linear
isometric equivalence `PaperLib.MeasureTheory.intervalRescaleEquiv`, we obtain the contraction
semigroup `PaperLib.MeasureTheory.advectionSemigroup`, establish its pointwise a.e.
shift-and-truncate formula, exact squared $L^2$ norm, positivity preservation, and finite-time
nilpotency at $(b - a) / r$, and verify non-degenerate propagation on the constant-one element
`PaperLib.MeasureTheory.intervalConstOne`.

## Main declarations

* `PaperLib.MeasureTheory.measurePreserving_sub_div_Ioc`,
  `PaperLib.MeasureTheory.measurePreserving_add_mul_Ioc`,
  `PaperLib.MeasureTheory.intervalRescaleEquiv`,
  `PaperLib.MeasureTheory.coeFn_intervalRescaleEquiv`,
  `PaperLib.MeasureTheory.coeFn_intervalRescaleEquiv_symm`,
  `PaperLib.MeasureTheory.intervalRescaleEquiv_nonneg_ae_iff`: affine measure-preserving bijections
  and linear isometric equivalence between `UnitIntervalL2` and `IntervalL2 a b` preserving and
  reflecting pointwise a.e. nonnegativity.
* `PaperLib.MeasureTheory.advectionSemigroup`,
  `PaperLib.MeasureTheory.advectionSemigroup_def`,
  `PaperLib.MeasureTheory.advectionSemigroup_apply_apply`: truncated rightward advection contraction
  $C_0$-semigroup on `IntervalL2 a b` with speed $r > 0$.
* `PaperLib.MeasureTheory.coeFn_advectionSemigroup`,
  `PaperLib.MeasureTheory.norm_sq_advectionSemigroup`,
  `PaperLib.MeasureTheory.norm_advectionSemigroup_le`,
  `PaperLib.MeasureTheory.advectionSemigroup_nonneg_ae`,
  `PaperLib.MeasureTheory.advectionSemigroup_eq_zero_of_le`: pointwise action, exact squared norm,
  contractivity, positivity preservation, and finite-time nilpotency.
* `PaperLib.MeasureTheory.intervalConstOne`,
  `PaperLib.MeasureTheory.coeFn_intervalConstOne`,
  `PaperLib.MeasureTheory.norm_sq_intervalConstOne`,
  `PaperLib.MeasureTheory.norm_sq_advectionSemigroup_half_intervalConstOne`,
  `PaperLib.MeasureTheory.advectionSemigroup_half_intervalConstOne_ne_zero`,
  `PaperLib.MeasureTheory.advectionSemigroup_full_intervalConstOne_eq_zero`: constant-one
  propagation and nilpotency witnesses on `IntervalL2 a b`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer,
  2000, `doi:10.1007/b97696`.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, `doi:10.1007/978-1-4612-5561-1`.
* G. Lumer and R. S. Phillips, "Dissipative operators in a Banach space",
  *Pacific J. Math.* 11(2) (1961), 679–698, `doi:10.2140/pjm.1961.11.679`.
-/

public section

noncomputable section

open _root_.MeasureTheory
open Filter TauCeti.Semigroups PaperLib.Semigroups
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Affine linear isometry between `UnitIntervalL2` and `IntervalL2 a b` -/

section IntervalRescale

private def mkLpLinearMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (F : Lp ℝ 2 μ → β → ℝ) (hmem : ∀ x, MemLp (F x) 2 ν)
    (hadd : ∀ x y, F (x + y) =ᵐ[ν] fun b ↦ F x b + F y b)
    (hsmul : ∀ (c : ℝ) x, F (c • x) =ᵐ[ν] fun b ↦ c * F x b) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν where
  toFun x := (hmem x).toLp (F x)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hmem (x + y)),
      Lp.coeFn_add ((hmem x).toLp (F x)) ((hmem y).toLp (F y)),
      MemLp.coeFn_toLp (hmem x), MemLp.coeFn_toLp (hmem y), hadd x y] with b h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2; rw [h1, h2, h3, h4, h5]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hmem (c • x)), Lp.coeFn_smul c ((hmem x).toLp (F x)),
      MemLp.coeFn_toLp (hmem x), hsmul c x] with b h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢; rw [h1, h2, h3, h4]

private def affineToUnit (a b : ℝ) (m : ℝ) : ℝ := (m - a) / (b - a)

private def affineFromUnit (a b : ℝ) (θ : ℝ) : ℝ := a + (b - a) * θ

private lemma affineToUnit_affineFromUnit {a b : ℝ} (hab : a < b) (θ : ℝ) :
    affineToUnit a b (affineFromUnit a b θ) = θ := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [affineToUnit, affineFromUnit, add_sub_cancel_left]
  exact mul_div_cancel_left₀ θ hba

private lemma affineFromUnit_affineToUnit {a b : ℝ} (hab : a < b) (m : ℝ) :
    affineFromUnit a b (affineToUnit a b m) = m := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [affineToUnit, affineFromUnit]
  rw [mul_div_cancel₀ _ hba, add_sub_cancel]

private lemma affineToUnit_preimage_Ioc {a b : ℝ} (hab : a < b) :
    affineToUnit a b ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ioc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  ext m
  simp only [Set.mem_preimage, Set.mem_Ioc, affineToUnit, div_pos_iff_of_pos_right hba,
    div_le_one hba]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma affineFromUnit_preimage_Ioc {a b : ℝ} (hab : a < b) :
    affineFromUnit a b ⁻¹' Set.Ioc a b = Set.Ioc (0 : ℝ) 1 := by
  ext θ
  simp only [Set.mem_preimage, Set.mem_Ioc, affineFromUnit]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith

private lemma measurableEquiv_affineToUnit {a b : ℝ} (hab : a < b) :
    MeasurableEmbedding (affineToUnit a b) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have heq : affineToUnit a b = (fun x : ℝ ↦ x * (b - a)⁻¹) ∘ (fun m : ℝ ↦ m - a) := by
    ext m; simp [affineToUnit, div_eq_mul_inv]
  rw [heq]
  have hmul : MeasurableEmbedding (fun x : ℝ ↦ x * (b - a)⁻¹) :=
    (Homeomorph.mulRight₀ (b - a)⁻¹ (inv_ne_zero hba)).toMeasurableEquiv.measurableEmbedding
  exact hmul.comp (MeasurableEquiv.subRight a).measurableEmbedding

private lemma measurableEquiv_affineFromUnit {a b : ℝ} (hab : a < b) :
    MeasurableEmbedding (affineFromUnit a b) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have heq : affineFromUnit a b = (fun x : ℝ ↦ a + x) ∘ (fun θ : ℝ ↦ (b - a) * θ) := by
    ext θ; simp [affineFromUnit]
  rw [heq]
  exact (MeasurableEquiv.addLeft a).measurableEmbedding.comp
    (Homeomorph.mulLeft₀ (b - a) hba).toMeasurableEquiv.measurableEmbedding

/-- The affine map `m ↦ (m - a) / (b - a)` pushes forward Lebesgue measure on `Set.Ioc a b`
to `(b - a)` times Lebesgue measure on `Set.Ioc 0 1`. -/
theorem measurePreserving_sub_div_Ioc {a b : ℝ} (hab : a < b) :
    MeasurePreserving (fun m : ℝ ↦ (m - a) / (b - a))
      (volume.restrict (Set.Ioc a b))
      (ENNReal.ofReal (b - a) • volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmap : Measure.map (affineToUnit a b) volume = ENNReal.ofReal (b - a) • volume := by
    have heq : affineToUnit a b = (fun x : ℝ ↦ x * (b - a)⁻¹) ∘ (fun m : ℝ ↦ m - a) := by
      ext m; simp [affineToUnit, div_eq_mul_inv]
    rw [heq, ← Measure.map_map (measurable_mul_const _) (measurable_sub_const _),
      (measurePreserving_sub_right volume a).map_eq,
      Real.map_volume_mul_right (inv_ne_zero hba.ne'), inv_inv, abs_of_pos hba]
  have hmp : MeasurePreserving (affineToUnit a b) volume (ENNReal.ofReal (b - a) • volume) :=
    ⟨(measurableEquiv_affineToUnit hab).measurable, hmap⟩
  have hres := hmp.restrict_preimage_emb (measurableEquiv_affineToUnit hab) (Set.Ioc (0 : ℝ) 1)
  rwa [affineToUnit_preimage_Ioc hab, Measure.restrict_smul] at hres

/-- The affine map `θ ↦ a + (b - a) * θ` pushes forward Lebesgue measure on `Set.Ioc 0 1`
to `(b - a)⁻¹` times Lebesgue measure on `Set.Ioc a b`. -/
theorem measurePreserving_add_mul_Ioc {a b : ℝ} (hab : a < b) :
    MeasurePreserving (fun θ : ℝ ↦ a + (b - a) * θ)
      (volume.restrict (Set.Ioc (0 : ℝ) 1))
      (ENNReal.ofReal (b - a)⁻¹ • volume.restrict (Set.Ioc a b)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmap : Measure.map (affineFromUnit a b) volume = ENNReal.ofReal (b - a)⁻¹ • volume := by
    have heq : affineFromUnit a b = (fun x : ℝ ↦ a + x) ∘ (fun θ : ℝ ↦ (b - a) * θ) := by
      ext θ; simp [affineFromUnit]
    rw [heq, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      Real.map_volume_mul_left hba.ne',
      Measure.map_smul _ (measurable_const_add a).aemeasurable,
      (measurePreserving_add_left volume a).map_eq, abs_of_pos (inv_pos.mpr hba)]
  have hmp : MeasurePreserving (affineFromUnit a b) volume (ENNReal.ofReal (b - a)⁻¹ • volume) :=
    ⟨(measurableEquiv_affineFromUnit hab).measurable, hmap⟩
  have hres := hmp.restrict_preimage_emb (measurableEquiv_affineFromUnit hab) (Set.Ioc a b)
  rwa [affineFromUnit_preimage_Ioc hab, Measure.restrict_smul] at hres

private lemma ae_comp_affineToUnit {a b : ℝ} (hab : a < b) {p : ℝ → Prop}
    (hp : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), p θ) :
    ∀ᵐ m ∂volume.restrict (Set.Ioc a b), p (affineToUnit a b m) :=
  (measurePreserving_sub_div_Ioc hab).quasiMeasurePreserving.ae (Measure.ae_smul_measure hp _)

private lemma ae_comp_affineFromUnit {a b : ℝ} (hab : a < b) {p : ℝ → Prop}
    (hp : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), p m) :
    ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), p (affineFromUnit a b θ) :=
  (measurePreserving_add_mul_Ioc hab).quasiMeasurePreserving.ae (Measure.ae_smul_measure hp _)

private lemma eLpNorm_affineToUnit {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    eLpNorm (fun m ↦ (Real.sqrt (b - a))⁻¹ * f (affineToUnit a b m)) 2
        (volume.restrict (Set.Ioc a b)) =
      eLpNorm f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr hba
  have hcomp_meas : AEStronglyMeasurable f
      (ENNReal.ofReal (b - a) • volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hf.smul_measure _
  calc eLpNorm (fun m ↦ (Real.sqrt (b - a))⁻¹ * f (affineToUnit a b m)) 2
          (volume.restrict (Set.Ioc a b))
      = ‖(Real.sqrt (b - a))⁻¹‖ₑ *
          eLpNorm (f ∘ affineToUnit a b) 2 (volume.restrict (Set.Ioc a b)) :=
        eLpNorm_const_smul (Real.sqrt (b - a))⁻¹ (f ∘ affineToUnit a b) 2 _
    _ = ENNReal.ofReal (Real.sqrt (b - a))⁻¹ *
          eLpNorm f 2 (ENNReal.ofReal (b - a) • volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hsqrt.le)]
        exact congrArg (_ * ·)
          (eLpNorm_comp_measurePreserving hcomp_meas (measurePreserving_sub_div_Ioc hab))
    _ = ENNReal.ofReal (Real.sqrt (b - a))⁻¹ *
          (ENNReal.ofReal (b - a) ^ (1 / (2 : ℝ)) *
            eLpNorm f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hba).ne']
        simp [ENNReal.toReal_ofNat]
    _ = eLpNorm f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hba,
          ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt.le),
          inv_mul_cancel₀ hsqrt.ne', ENNReal.ofReal_one, one_mul]

private lemma memLp_intervalRescale {a b : ℝ} (hab : a < b) (u : UnitIntervalL2) :
    MemLp (fun m ↦ (Real.sqrt (b - a))⁻¹ * u (affineToUnit a b m)) 2
      (volume.restrict (Set.Ioc a b)) := by
  have hcomp : MemLp (u ∘ affineToUnit a b) 2 (volume.restrict (Set.Ioc a b)) :=
    ((Lp.memLp u).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      (measurePreserving_sub_div_Ioc hab)
  exact hcomp.const_mul (Real.sqrt (b - a))⁻¹

private lemma memLp_intervalRescaleSymm {a b : ℝ} (hab : a < b) (v : IntervalL2 a b) :
    MemLp (fun θ ↦ Real.sqrt (b - a) * v (affineFromUnit a b θ)) 2
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hcomp : MemLp (v ∘ affineFromUnit a b) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((Lp.memLp v).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      (measurePreserving_add_mul_Ioc hab)
  exact hcomp.const_mul (Real.sqrt (b - a))

private def intervalRescaleMap {a b : ℝ} (hab : a < b) : UnitIntervalL2 →ₗ[ℝ] IntervalL2 a b :=
  mkLpLinearMap (fun u m ↦ (Real.sqrt (b - a))⁻¹ * u (affineToUnit a b m))
    (memLp_intervalRescale hab)
    (fun u₁ u₂ ↦ by
      filter_upwards [ae_comp_affineToUnit hab (Lp.coeFn_add u₁ u₂)] with m hm
      simp only [Pi.add_apply] at hm; rw [hm, mul_add])
    (fun c u ↦ by
      filter_upwards [ae_comp_affineToUnit hab (Lp.coeFn_smul c u)] with m hm
      simp only [Pi.smul_apply, smul_eq_mul] at hm; rw [hm]; ring)

private def intervalRescaleSymmMap {a b : ℝ} (hab : a < b) :
    IntervalL2 a b →ₗ[ℝ] UnitIntervalL2 :=
  mkLpLinearMap (fun v θ ↦ Real.sqrt (b - a) * v (affineFromUnit a b θ))
    (memLp_intervalRescaleSymm hab)
    (fun v₁ v₂ ↦ by
      filter_upwards [ae_comp_affineFromUnit hab (Lp.coeFn_add v₁ v₂)] with θ hθ
      simp only [Pi.add_apply] at hθ; rw [hθ, mul_add])
    (fun c v ↦ by
      filter_upwards [ae_comp_affineFromUnit hab (Lp.coeFn_smul c v)] with θ hθ
      simp only [Pi.smul_apply, smul_eq_mul] at hθ; rw [hθ]; ring)

private lemma coeFn_intervalRescaleMap {a b : ℝ} (hab : a < b) (u : UnitIntervalL2) :
    (intervalRescaleMap hab u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun m ↦ (Real.sqrt (b - a))⁻¹ * u (affineToUnit a b m) :=
  MemLp.coeFn_toLp (memLp_intervalRescale hab u)

private lemma coeFn_intervalRescaleSymmMap {a b : ℝ} (hab : a < b) (v : IntervalL2 a b) :
    (intervalRescaleSymmMap hab v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      fun θ ↦ Real.sqrt (b - a) * v (affineFromUnit a b θ) :=
  MemLp.coeFn_toLp (memLp_intervalRescaleSymm hab v)

/-- Affine linear isometric equivalence between `UnitIntervalL2` ($L^2(0, 1)$) and
`IntervalL2 a b` ($L^2(a, b)$) for $a < b$, mapping $u$ to
$m \mapsto (\sqrt{b - a})^{-1} u((m - a) / (b - a))$. -/
def intervalRescaleEquiv {a b : ℝ} (hab : a < b) : UnitIntervalL2 ≃ₗᵢ[ℝ] IntervalL2 a b where
  toLinearMap := intervalRescaleMap hab
  invFun := intervalRescaleSymmMap hab
  left_inv u := by
    have hsqrt : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne'
    apply Lp.ext
    filter_upwards [coeFn_intervalRescaleSymmMap hab (intervalRescaleMap hab u),
      ae_comp_affineFromUnit hab (coeFn_intervalRescaleMap hab u)] with θ h1 h2
    change (intervalRescaleSymmMap hab (intervalRescaleMap hab u) : ℝ → ℝ) θ = u θ
    rw [h1, h2, affineToUnit_affineFromUnit hab θ, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  right_inv v := by
    have hsqrt : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hab)).ne'
    apply Lp.ext
    filter_upwards [coeFn_intervalRescaleMap hab (intervalRescaleSymmMap hab v),
      ae_comp_affineToUnit hab (coeFn_intervalRescaleSymmMap hab v)] with m h1 h2
    change (intervalRescaleMap hab (intervalRescaleSymmMap hab v) : ℝ → ℝ) m = v m
    rw [h1, h2, affineFromUnit_affineToUnit hab m, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  norm_map' u := by
    change ‖(memLp_intervalRescale hab u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_affineToUnit hab (u : ℝ → ℝ) (Lp.aestronglyMeasurable u)]

/-- Pointwise a.e. action of `intervalRescaleEquiv`. -/
theorem coeFn_intervalRescaleEquiv {a b : ℝ} (hab : a < b) (u : UnitIntervalL2) :
    (intervalRescaleEquiv hab u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun m ↦ (Real.sqrt (b - a))⁻¹ * u ((m - a) / (b - a)) := by
  rw [intervalRescaleEquiv]
  exact coeFn_intervalRescaleMap hab u

/-- Pointwise a.e. action of `(intervalRescaleEquiv hab).symm`. -/
theorem coeFn_intervalRescaleEquiv_symm {a b : ℝ} (hab : a < b) (v : IntervalL2 a b) :
    ((intervalRescaleEquiv hab).symm v : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun θ ↦ Real.sqrt (b - a) * v (a + (b - a) * θ) := by
  rw [intervalRescaleEquiv]
  exact coeFn_intervalRescaleSymmMap hab v

/-- `intervalRescaleEquiv` preserves and reflects pointwise a.e. nonnegativity. -/
theorem intervalRescaleEquiv_nonneg_ae_iff {a b : ℝ} (hab : a < b) (u : UnitIntervalL2) :
    (∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), 0 ≤ u θ) ↔
      ∀ᵐ m ∂volume.restrict (Set.Ioc a b), 0 ≤ intervalRescaleEquiv hab u m := by
  have hsqrt : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  constructor
  · intro hu
    filter_upwards [coeFn_intervalRescaleEquiv hab u, ae_comp_affineToUnit hab hu] with m hm hpos
    rw [hm]; exact mul_nonneg (inv_nonneg.mpr hsqrt.le) hpos
  · intro hv
    filter_upwards [ae_comp_affineFromUnit hab (coeFn_intervalRescaleEquiv hab u),
      ae_comp_affineFromUnit hab hv] with θ h1 h2
    have hsimp : (affineFromUnit a b θ - a) / (b - a) = θ := affineToUnit_affineFromUnit hab θ
    rw [h1, hsimp] at h2
    exact nonneg_of_mul_nonneg_right h2 (inv_pos.mpr hsqrt)

end IntervalRescale

/-! ### 2. Truncated advection contraction semigroup on `IntervalL2 a b` -/

section AdvectionSemigroup

/-- Truncated rightward advection contraction $C_0$-semigroup on `IntervalL2 a b` with speed
$r > 0$, obtained by time-rescaling `leftTranslationSemigroup` by $r / (b - a)$ and conjugating by
`intervalRescaleEquiv hab`. -/
def advectionSemigroup {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    ContractionSemigroup (IntervalL2 a b) :=
  (leftTranslationSemigroup.rescale
    (⟨r / (b - a), div_nonneg hr.le (sub_pos.mpr hab).le⟩ : ℝ≥0)).similarIsometry
    (intervalRescaleEquiv hab)

private lemma toNNReal_rate_eq {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    (⟨r / (b - a), div_nonneg hr.le (sub_pos.mpr hab).le⟩ : ℝ≥0) = (r / (b - a)).toNNReal := by
  ext; exact (Real.coe_toNNReal _ (div_nonneg hr.le (sub_pos.mpr hab).le)).symm

/-- Unfolding identity for `advectionSemigroup`. -/
theorem advectionSemigroup_def {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    advectionSemigroup hab hr =
      (leftTranslationSemigroup.rescale (r / (b - a)).toNNReal).similarIsometry
        (intervalRescaleEquiv hab) := by
  rw [advectionSemigroup, toNNReal_rate_eq hab hr]

/-- Conjugation formula for `advectionSemigroup` evaluated at time `t` and vector `u`. -/
@[simp]
theorem advectionSemigroup_apply_apply {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (t : ℝ≥0) (u : IntervalL2 a b) :
    advectionSemigroup hab hr t u =
      intervalRescaleEquiv hab
        (leftTranslationSemigroup ((r / (b - a)).toNNReal * t)
          ((intervalRescaleEquiv hab).symm u)) := by
  rw [advectionSemigroup_def, ContractionSemigroup.similarIsometry_apply_apply,
    ContractionSemigroup.rescale_apply]

private lemma measurePreserving_sub_Ioc (s : ℝ) :
    MeasurePreserving (fun θ : ℝ ↦ θ - s)
      (volume.restrict (Set.Ioc s 1)) (volume.restrict (Set.Ioc 0 (1 - s))) := by
  have hpre : (fun θ : ℝ ↦ θ - s) ⁻¹' Set.Ioc (0 : ℝ) (1 - s) = Set.Ioc s 1 := by
    ext θ; simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hpre]
  exact (measurePreserving_sub_right volume s).restrict_preimage_emb
    (MeasurableEquiv.subRight s).measurableEmbedding (Set.Ioc 0 (1 - s))

private lemma ae_leftShift_congr {s : ℝ} (hs : 0 ≤ s) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioc 0 1)] g) :
    (fun θ ↦ if s ≤ θ then f (θ - s) else 0) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun θ ↦ if s ≤ θ then g (θ - s) else 0 := by
  have hsub : (volume.restrict (Set.Ioc (0 : ℝ) (1 - s)) : Measure ℝ) ≤
      volume.restrict (Set.Ioc 0 1) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc le_rfl (by linarith)) le_rfl
  have hcomp := (measurePreserving_sub_Ioc s).quasiMeasurePreserving.ae_eq_comp (ae_mono hsub h)
  have hne : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), θ ≠ s :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton s))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne,
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp hcomp)] with θ hθ hneθ hc
  split_ifs with hle
  · exact hc ⟨lt_of_le_of_ne hle hneθ.symm, hθ.2⟩
  · rfl

/-- Pointwise a.e. action of `advectionSemigroup`:
`(advectionSemigroup hab hr t u) m = u (m - r * t)` for `a + r * t ≤ m`, and `0` otherwise. -/
theorem coeFn_advectionSemigroup {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (t : ℝ≥0) (u : IntervalL2 a b) :
    (advectionSemigroup hab hr t u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun m ↦ if a + r * (t : ℝ) ≤ m then u (m - r * (t : ℝ)) else 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr hba).ne'
  let c : ℝ≥0 := (r / (b - a)).toNNReal
  have hc_coe : (c : ℝ) = r / (b - a) := Real.coe_toNNReal _ (div_nonneg hr.le hba.le)
  rw [advectionSemigroup_apply_apply]
  have hL : (leftTranslationSemigroup (c * t) ((intervalRescaleEquiv hab).symm u) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioc 0 1)]
      fun θ ↦ if ((c * t : ℝ≥0) : ℝ) ≤ θ then
        Real.sqrt (b - a) * u (a + (b - a) * (θ - ((c * t : ℝ≥0) : ℝ))) else 0 :=
    (coeFn_leftTranslation (c * t) ((intervalRescaleEquiv hab).symm u)).trans
      (ae_leftShift_congr (c * t).coe_nonneg (coeFn_intervalRescaleEquiv_symm hab u))
  filter_upwards [coeFn_intervalRescaleEquiv hab
      (leftTranslationSemigroup (c * t) ((intervalRescaleEquiv hab).symm u)),
    ae_comp_affineToUnit hab hL] with m h1 h2
  change ((intervalRescaleEquiv hab)
      (leftTranslationSemigroup (c * t) ((intervalRescaleEquiv hab).symm u)) : ℝ → ℝ) m = _
  rw [h1]
  change (Real.sqrt (b - a))⁻¹ *
      (leftTranslationSemigroup (c * t) ((intervalRescaleEquiv hab).symm u) : ℝ → ℝ)
        (affineToUnit a b m) = _
  rw [h2]
  have hct : ((c * t : ℝ≥0) : ℝ) = r * (t : ℝ) / (b - a) := by
    rw [NNReal.coe_mul, hc_coe, div_mul_eq_mul_div]
  have hcond : ((c * t : ℝ≥0) : ℝ) ≤ affineToUnit a b m ↔ a + r * (t : ℝ) ≤ m := by
    rw [hct, affineToUnit, div_le_div_iff_of_pos_right hba]
    constructor <;> intro h <;> linarith
  split_ifs with hle' hle hle
  · have harg : a + (b - a) * (affineToUnit a b m - ((c * t : ℝ≥0) : ℝ)) = m - r * (t : ℝ) := by
      rw [hct, affineToUnit]; field_simp [hba.ne']; ring
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul, harg]
  · exact absurd (hcond.mp hle') hle
  · exact absurd (hcond.mpr hle) hle'
  · exact mul_zero _

/-- Exact squared $L^2$ norm of `advectionSemigroup hab hr t u`:
`‖advectionSemigroup hab hr t u‖ ^ 2 = ∫ m in Set.Ioc a (max a (b - r * t)), (u m) ^ 2`. -/
theorem norm_sq_advectionSemigroup {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (t : ℝ≥0) (u : IntervalL2 a b) :
    ‖advectionSemigroup hab hr t u‖ ^ 2 =
      ∫ m in Set.Ioc a (max a (b - r * (t : ℝ))), (u m) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let c : ℝ≥0 := (r / (b - a)).toNNReal
  have hc_coe : (c : ℝ) = r / (b - a) := Real.coe_toNNReal _ (div_nonneg hr.le hba.le)
  let s : ℝ := ((c * t : ℝ≥0) : ℝ)
  have hs_eq : s = r * (t : ℝ) / (b - a) := by
    dsimp [s]; rw [hc_coe, div_mul_eq_mul_div]
  let d : ℝ := max 0 (1 - s)
  have hd0 : 0 ≤ d := le_max_left 0 (1 - s)
  have hd1 : d ≤ 1 := max_le zero_le_one (sub_le_self 1 (c * t).coe_nonneg)
  rw [advectionSemigroup_apply_apply, LinearIsometryEquiv.norm_map, norm_leftTranslation_sq]
  have hsub : (volume.restrict (Set.Ioc (0 : ℝ) d) : Measure ℝ) ≤
      volume.restrict (Set.Ioc 0 1) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc le_rfl hd1) le_rfl
  have hint : ∫ θ in Set.Ioc (0 : ℝ) d, ((intervalRescaleEquiv hab).symm u θ) ^ 2 =
      ∫ θ in (0 : ℝ)..d, (b - a) * (u ((b - a) * θ + a)) ^ 2 := by
    rw [intervalIntegral.integral_of_le hd0]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono hsub (coeFn_intervalRescaleEquiv_symm hab u)] with θ hθ
    rw [hθ, mul_pow, Real.sq_sqrt hba.le, add_comm a ((b - a) * θ)]
  rw [hint, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (f := fun m ↦ (u m) ^ 2) hba.ne' a,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hba.ne', one_mul]
  have hlo : (b - a) * 0 + a = a := by ring
  have hhi : (b - a) * d + a = max a (b - r * (t : ℝ)) := by
    rcases le_total 0 (1 - s) with h | h
    · have hs_le : r * (t : ℝ) ≤ b - a := by
        have h1 : s ≤ 1 := by linarith
        rwa [hs_eq, div_le_one hba] at h1
      rw [show d = 1 - s from max_eq_right h, max_eq_right (by linarith), hs_eq]
      field_simp [hba.ne']; ring
    · have hs_ge : b - a ≤ r * (t : ℝ) := by
        have h1 : 1 ≤ s := by linarith
        rwa [hs_eq, one_le_div hba] at h1
      rw [show d = 0 from max_eq_left h, max_eq_left (by linarith)]
      ring
  rw [hlo, hhi, intervalIntegral.integral_of_le (le_max_left a _)]

/-- Contractivity of `advectionSemigroup`: `‖advectionSemigroup hab hr t u‖ ≤ ‖u‖`. -/
theorem norm_advectionSemigroup_le {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (t : ℝ≥0) (u : IntervalL2 a b) :
    ‖advectionSemigroup hab hr t u‖ ≤ ‖u‖ := by
  rw [advectionSemigroup_apply_apply, LinearIsometryEquiv.norm_map]
  exact (norm_leftTranslation_le _ _).trans_eq ((intervalRescaleEquiv hab).symm.norm_map u)

/-- `advectionSemigroup` preserves pointwise a.e. nonnegativity. -/
theorem advectionSemigroup_nonneg_ae {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    (t : ℝ≥0) {u : IntervalL2 a b} (hu : ∀ᵐ m ∂volume.restrict (Set.Ioc a b), 0 ≤ u m) :
    ∀ᵐ m ∂volume.restrict (Set.Ioc a b), 0 ≤ advectionSemigroup hab hr t u m := by
  let c : ℝ≥0 := (r / (b - a)).toNNReal
  rw [advectionSemigroup_apply_apply, ← intervalRescaleEquiv_nonneg_ae_iff hab]
  have hv : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 1), 0 ≤ (intervalRescaleEquiv hab).symm u θ := by
    rw [intervalRescaleEquiv_nonneg_ae_iff hab, LinearIsometryEquiv.apply_symm_apply]
    exact hu
  have hsub : (volume.restrict (Set.Ioc (0 : ℝ) (1 - ((c * t : ℝ≥0) : ℝ))) : Measure ℝ) ≤
      volume.restrict (Set.Ioc 0 1) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc le_rfl (by linarith [(c * t).coe_nonneg])) le_rfl
  have hcomp := (measurePreserving_sub_Ioc ((c * t : ℝ≥0) : ℝ)).quasiMeasurePreserving.ae
    (ae_mono hsub hv)
  have hne : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), θ ≠ ((c * t : ℝ≥0) : ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton _))
  filter_upwards [coeFn_leftTranslation (c * t) ((intervalRescaleEquiv hab).symm u),
    ae_restrict_mem measurableSet_Ioc, hne,
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp hcomp)] with θ hθ hmem hneθ hc
  rw [hθ]
  split_ifs with hle
  · exact hc ⟨lt_of_le_of_ne hle hneθ.symm, hmem.2⟩
  · exact le_rfl

/-- Finite-time nilpotency of `advectionSemigroup`: `S(t) = 0` for all `t ≥ (b - a) / r`. -/
theorem advectionSemigroup_eq_zero_of_le {a b r : ℝ} (hab : a < b) (hr : 0 < r)
    {t : ℝ≥0} (ht : (b - a) / r ≤ (t : ℝ)) :
    advectionSemigroup hab hr t = 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let c : ℝ≥0 := (r / (b - a)).toNNReal
  have h1 : (1 : ℝ≥0) ≤ c * t := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_mul,
      Real.coe_toNNReal _ (div_nonneg hr.le hba.le)]
    have hmul : b - a ≤ r * (t : ℝ) := (div_le_iff₀' hr).mp ht
    rw [div_mul_eq_mul_div, one_le_div hba]; exact hmul
  apply ContinuousLinearMap.ext; intro u
  rw [advectionSemigroup_apply_apply, leftTranslationSemigroup_eq_zero_of_one_le h1,
    zero_apply, map_zero, zero_apply]

/-! ### 3. Constant-one propagation and nilpotency witnesses on `IntervalL2 a b` -/

/-- The constant-`1` element of `IntervalL2 a b`. -/
def intervalConstOne (a b : ℝ) : IntervalL2 a b :=
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

/-- Pointwise a.e. representation of `intervalConstOne`. -/
theorem coeFn_intervalConstOne (a b : ℝ) :
    (intervalConstOne a b : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)] fun _ ↦ 1 := by
  rw [intervalConstOne]
  exact MemLp.coeFn_toLp (memLp_const (1 : ℝ))

/-- Squared $L^2$ norm of `intervalConstOne a b` for `a < b`:
`‖intervalConstOne a b‖ ^ 2 = b - a`. -/
theorem norm_sq_intervalConstOne {a b : ℝ} (hab : a < b) :
    ‖intervalConstOne a b‖ ^ 2 = b - a := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  trans ∫ _ in Set.Ioc a b, (1 : ℝ)
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_intervalConstOne a b] with m hm
    simp [hm]
  · rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]

/-- Squared $L^2$ norm of `intervalConstOne a b` at the half-transit time `(b - a) / (2 * r)`:
`‖advectionSemigroup hab hr ((b - a) / (2 * r)).toNNReal (intervalConstOne a b)‖ ^ 2 =
(b - a) / 2`. -/
theorem norm_sq_advectionSemigroup_half_intervalConstOne {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    ‖advectionSemigroup hab hr ((b - a) / (2 * r)).toNNReal (intervalConstOne a b)‖ ^ 2 =
      (b - a) / 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht_nonneg : 0 ≤ (b - a) / (2 * r) := div_nonneg hba.le (by positivity)
  rw [norm_sq_advectionSemigroup hab hr, Real.coe_toNNReal _ ht_nonneg]
  have hmax : max a (b - r * ((b - a) / (2 * r))) = (a + b) / 2 := by
    have hval : b - r * ((b - a) / (2 * r)) = (a + b) / 2 := by field_simp [hr.ne']; ring
    rw [hval, max_eq_right (by linarith)]
  rw [hmax]
  have hsub : (volume.restrict (Set.Ioc a ((a + b) / 2)) : Measure ℝ) ≤
      volume.restrict (Set.Ioc a b) :=
    Measure.restrict_mono (Set.Ioc_subset_Ioc le_rfl (by linarith)) le_rfl
  trans ∫ _ in Set.Ioc a ((a + b) / 2), (1 : ℝ)
  · refine integral_congr_ae ?_
    filter_upwards [ae_mono hsub (coeFn_intervalConstOne a b)] with m hm
    simp [hm]
  · rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    ring

/-- Non-vanishing witness at the half-transit time `(b - a) / (2 * r)`. -/
theorem advectionSemigroup_half_intervalConstOne_ne_zero {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    advectionSemigroup hab hr ((b - a) / (2 * r)).toNNReal (intervalConstOne a b) ≠ 0 := by
  intro h
  have hsq := norm_sq_advectionSemigroup_half_intervalConstOne hab hr
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [sub_pos.mpr hab]

/-- Vanishing witness at the full transit time `(b - a) / r`. -/
theorem advectionSemigroup_full_intervalConstOne_eq_zero {a b r : ℝ} (hab : a < b) (hr : 0 < r) :
    advectionSemigroup hab hr ((b - a) / r).toNNReal (intervalConstOne a b) = 0 := by
  have ht : (b - a) / r ≤ (((b - a) / r).toNNReal : ℝ) := le_max_left _ 0
  rw [advectionSemigroup_eq_zero_of_le hab hr ht, zero_apply]

end AdvectionSemigroup

end PaperLib.MeasureTheory

end
