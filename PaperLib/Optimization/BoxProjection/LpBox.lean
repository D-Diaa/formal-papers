module

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measure-Space $L^2$ Extended-Real Box Projections and Fiber Minimizers

Hilbert-space projection onto extended-real boxes $\{v \in L^2(\mu) : l(x) \le v(x) \le u(x)\}$
in `Lp ℝ 2 μ` over arbitrary measure spaces `(α, μ)` and exact inverse-projection fiber
minimization $\arg\min \{ \|w - h\|_{L^2}^2 : P_{L^2}(l, u; w) = u_0 \}$:

1. **Scalar extended-box variational inequality and fiber projection**:
   `BoxProjection.max_min_eq_min_max_of_le`, `BoxProjection.extendedScalarBoxProj_vi_le_zero`,
   `BoxProjection.measurable_extendedScalarBoxProj`,
   `BoxProjection.aestronglyMeasurable_extendedScalarBoxProj`, `BoxProjection.scalarBoxFiberL`,
   `BoxProjection.scalarBoxFiberU`, `BoxProjection.scalarBoxFiberProj`, and the exact scalar fiber
   equivalence `BoxProjection.extendedScalarBoxProj_eq_iff_mem_fiber`.
2. **$L^2(\mu)$ extended-real box geometry and projection**: `BoxProjection.lpBoxSet`, convexity,
   closedness, completeness (`BoxProjection.convex_lpBoxSet`, `BoxProjection.isClosed_lpBoxSet`,
   `BoxProjection.isComplete_lpBoxSet`), `BoxProjection.lpBoxProj`, Hilbert projection equivalence
   (`BoxProjection.lpBoxProj_eq_hilbertProjection`), Stampacchia variational inequality,
   strong-convexity optimality gap, firm non-expansiveness, `1`-Lipschitz continuity, and
   constant-box lattice clipping specializations (`max · r`, `min (max · r) s`).
3. **$L^2(\mu)$ fiber minimizer**: `BoxProjection.lpBoxFiberSet`, `BoxProjection.boxFiberMinLp`,
   fiber identification with `lpBoxSet` over `(scalarBoxFiberL, scalarBoxFiberU)`, squared-$L^2$
   strong-convexity gap (`BoxProjection.norm_boxFiberMinLp_sub_sq_add_le`), `IsMinOn` optimality,
   uniqueness, and Hilbert metric projection equivalence.
4. **Infinite-dimensional $L^2((0, 1))$ witnesses and target-shift sharpness**:
   `BoxProjection.not_finiteDimensional_L2_Ioo`, `BoxProjection.lpBox_fiber_witness_Ioo`, and
   `BoxProjection.exists_fiber_omitted_resolvent_not_min_Ioo`.

## Main declarations

- `BoxProjection.max_min_eq_min_max_of_le`, `BoxProjection.extendedScalarBoxProj_vi_le_zero`,
  `BoxProjection.measurable_extendedScalarBoxProj`,
  `BoxProjection.aestronglyMeasurable_extendedScalarBoxProj`.
- `BoxProjection.scalarBoxFiberL`, `BoxProjection.scalarBoxFiberU`,
  `BoxProjection.scalarBoxFiberProj`, `BoxProjection.extendedScalarBoxProj_eq_iff_mem_fiber`,
  `BoxProjection.extendedScalarBoxProj_scalarBoxFiberProj`,
  `BoxProjection.scalarBoxFiberProj_sq_sub_add_le`, `BoxProjection.isMinOn_scalarBoxFiberProj`.
- `BoxProjection.lpBoxSet`, `BoxProjection.convex_lpBoxSet`, `BoxProjection.isClosed_lpBoxSet`,
  `BoxProjection.isComplete_lpBoxSet`, `BoxProjection.lpBoxProj`,
  `BoxProjection.memLp_extendedScalarBoxProj_of_nonempty`, `BoxProjection.lpBoxProj_ae_eq`,
  `BoxProjection.lpBoxProj_mem`, `BoxProjection.lpBoxProj_eq_self`, `BoxProjection.lpBoxProj_idem`,
  `BoxProjection.lpBoxProj_eq_hilbertProjection`,
  `BoxProjection.isVariationalInequalitySol_lpBoxProj`,
  `BoxProjection.norm_lpBoxProj_sub_sq_add_le`, `BoxProjection.isMinOn_norm_sq_lpBoxProj`,
  `BoxProjection.eq_lpBoxProj_of_norm_sub_sq_le`, `BoxProjection.lipschitzWith_one_lpBoxProj`,
  `BoxProjection.lpBoxProj_const_coe_top_eq_sup`, `BoxProjection.lpBoxProj_const_zero_top_eq_sup`,
  `BoxProjection.lpBoxProj_const_coe_coe_eq_sup_inf`.
- `BoxProjection.lpBoxFiberSet`, `BoxProjection.boxFiberMinLp`,
  `BoxProjection.lpBoxFiberSet_eq_lpBoxSet`, `BoxProjection.boxFiberMinLp_ae_eq`,
  `BoxProjection.lpBoxProj_boxFiberMinLp`, `BoxProjection.norm_boxFiberMinLp_sub_sq_add_le`,
  `BoxProjection.isMinOn_boxFiberMinLp`, `BoxProjection.eq_boxFiberMinLp_of_norm_sub_sq_le`,
  `BoxProjection.boxFiberMinLp_eq_hilbertProjection`.
- `BoxProjection.not_finiteDimensional_L2_Ioo`, `BoxProjection.lpBox_fiber_witness_Ioo`,
  `BoxProjection.exists_fiber_omitted_resolvent_not_min_Ioo`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace BoxProjection

/-! ### Scalar Extended-Box Variational Inequality, Measurability, and Fiber Projection -/

section ScalarAndMeasurability

/-- On an ordered interval `r ≤ s`, clipping in order `max (min t s) r` coincides with
`min (max t r) s`. -/
theorem max_min_eq_min_max_of_le {r s : ℝ} (h : r ≤ s) (t : ℝ) :
    max (min t s) r = min (max t r) s := by
  rcases le_total t r with htr | htr
  · rw [min_eq_left (htr.trans h), max_eq_right htr, min_eq_left h]
  · rcases le_total t s with hts | hts
    · rw [min_eq_left hts, max_eq_left htr, min_eq_left hts]
    · rw [min_eq_right hts, max_eq_left h, max_eq_left htr, min_eq_right hts]

/-- Pointwise obtuse-angle variational inequality for `extendedScalarBoxProj a b` on
`extendedScalarInterval a b`. -/
theorem extendedScalarBoxProj_vi_le_zero {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    (t : ℝ) {y : ℝ} (hy : y ∈ extendedScalarInterval a b) :
    (t - extendedScalarBoxProj a b t) * (y - extendedScalarBoxProj a b t) ≤ 0 := by
  cases a with
  | top => exact (ha rfl).elim
  | bot =>
    cases b with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe s =>
      have hys : y ≤ s := EReal.coe_le_coe_iff.mp hy.2
      simp only [extendedScalarBoxProj_bot_coe]
      rcases le_total t s with hts | hts
      · rw [min_eq_left hts, sub_self, zero_mul]
      · rw [min_eq_right hts]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts) (sub_nonpos.mpr hys)
  | coe r =>
    cases b with
    | bot => exact (hb rfl).elim
    | top =>
      have hry : r ≤ y := EReal.coe_le_coe_iff.mp hy.1
      simp only [extendedScalarBoxProj_coe_top]
      rcases le_total t r with htr | htr
      · rw [max_eq_right htr]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htr) (sub_nonneg.mpr hry)
      · rw [max_eq_left htr, sub_self, zero_mul]
    | coe s =>
      have hrs : r ≤ s := EReal.coe_le_coe_iff.mp hab
      have hry : r ≤ y := EReal.coe_le_coe_iff.mp hy.1
      have hys : y ≤ s := EReal.coe_le_coe_iff.mp hy.2
      simp only [extendedScalarBoxProj_coe_coe]
      rcases le_total t r with htr | htr
      · rw [min_eq_left (htr.trans hrs), max_eq_right htr]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htr) (sub_nonneg.mpr hry)
      · rcases le_total t s with hts | hts
        · rw [min_eq_left hts, max_eq_left htr, sub_self, zero_mul]
        · rw [min_eq_right hts, max_eq_left hrs]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hts) (sub_nonpos.mpr hys)

private lemma sq_sub_add_le_sq_sub_of_vi {p w h : ℝ} (hvi : (h - p) * (w - p) ≤ 0) :
    (p - h) ^ 2 + (w - p) ^ 2 ≤ (w - h) ^ 2 := by
  nlinarith

/-- Borel measurability of `x ↦ extendedScalarBoxProj (l x) (u x) (w x)` for measurable bounds
`l, u : α → EReal` and measurable `w : α → ℝ`. -/
theorem measurable_extendedScalarBoxProj {α : Type*} [MeasurableSpace α]
    {l u : α → EReal} (hl : Measurable l) (hu : Measurable u)
    {w : α → ℝ} (hw : Measurable w) :
    Measurable fun x ↦ extendedScalarBoxProj (l x) (u x) (w x) := by
  classical
  have hpt : ∀ a b : EReal, ∀ t : ℝ, extendedScalarBoxProj a b t =
      if a = ⊤ then 0
      else if b = ⊥ then 0
      else if a = ⊥ then (if b = ⊤ then t else min t b.toReal)
      else if b = ⊤ then max t a.toReal
      else max (min t b.toReal) a.toReal := fun a b t ↦ by
    cases a <;> cases b <;> rfl
  have heq : (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x)) =
      fun x ↦ if l x = ⊤ then 0 else if u x = ⊥ then 0
        else if l x = ⊥ then (if u x = ⊤ then w x else min (w x) (u x).toReal)
        else if u x = ⊤ then max (w x) (l x).toReal
        else max (min (w x) (u x).toReal) (l x).toReal :=
    funext fun x ↦ hpt _ _ _
  rw [heq]
  exact .ite (hl (measurableSet_singleton ⊤)) measurable_const
    (.ite (hu (measurableSet_singleton ⊥)) measurable_const
      (.ite (hl (measurableSet_singleton ⊥))
        (.ite (hu (measurableSet_singleton ⊤)) hw (hw.min hu.ereal_toReal))
        (.ite (hu (measurableSet_singleton ⊤)) (hw.max hl.ereal_toReal)
          ((hw.min hu.ereal_toReal).max hl.ereal_toReal))))

/-- Almost-everywhere strong measurability of `x ↦ extendedScalarBoxProj (l x) (u x) (w x)` under
`AEMeasurable` extended bounds `l, u` and `AEStronglyMeasurable w μ`. -/
theorem aestronglyMeasurable_extendedScalarBoxProj {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {l u : α → EReal} (hl : AEMeasurable l μ) (hu : AEMeasurable u μ)
    {w : α → ℝ} (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x)) μ := by
  have hm : Measurable fun x ↦
      extendedScalarBoxProj (hl.mk l x) (hu.mk u x) (hw.aemeasurable.mk w x) :=
    measurable_extendedScalarBoxProj hl.measurable_mk hu.measurable_mk
      hw.aemeasurable.measurable_mk
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hl.ae_eq_mk, hu.ae_eq_mk, hw.aemeasurable.ae_eq_mk] with x hxl hxu hxw
  rw [← hxl, ← hxu, ← hxw]

/-- Lower endpoint of the preimage fiber `{w : ℝ | extendedScalarBoxProj a b w = u₀}` in `EReal`:
`⊥` when `u₀` hits the lower bound `a`, and `(u₀ : EReal)` otherwise. -/
noncomputable def scalarBoxFiberL (a : EReal) (u₀ : ℝ) : EReal :=
  @ite EReal ((u₀ : EReal) = a) (Classical.propDecidable _) ⊥ (u₀ : EReal)

theorem scalarBoxFiberL_def (a : EReal) (u₀ : ℝ) :
    scalarBoxFiberL a u₀ =
      @ite EReal ((u₀ : EReal) = a) (Classical.propDecidable _) ⊥ (u₀ : EReal) := rfl

/-- Upper endpoint of the preimage fiber `{w : ℝ | extendedScalarBoxProj a b w = u₀}` in `EReal`:
`⊤` when `u₀` hits the upper bound `b`, and `(u₀ : EReal)` otherwise. -/
noncomputable def scalarBoxFiberU (b : EReal) (u₀ : ℝ) : EReal :=
  @ite EReal ((u₀ : EReal) = b) (Classical.propDecidable _) ⊤ (u₀ : EReal)

theorem scalarBoxFiberU_def (b : EReal) (u₀ : ℝ) :
    scalarBoxFiberU b u₀ =
      @ite EReal ((u₀ : EReal) = b) (Classical.propDecidable _) ⊤ (u₀ : EReal) := rfl

theorem scalarBoxFiberL_ne_top (a : EReal) (u₀ : ℝ) : scalarBoxFiberL a u₀ ≠ ⊤ := by
  classical
  unfold scalarBoxFiberL; split_ifs <;> simp [EReal.coe_ne_top]

theorem scalarBoxFiberU_ne_bot (b : EReal) (u₀ : ℝ) : scalarBoxFiberU b u₀ ≠ ⊥ := by
  classical
  unfold scalarBoxFiberU; split_ifs <;> simp [EReal.coe_ne_bot]

theorem scalarBoxFiberL_le_scalarBoxFiberU (a b : EReal) (u₀ : ℝ) :
    scalarBoxFiberL a u₀ ≤ scalarBoxFiberU b u₀ := by
  classical
  unfold scalarBoxFiberL scalarBoxFiberU
  split_ifs <;> simp

/-- The reference value `u₀` always lies in the fiber interval
`[scalarBoxFiberL a u₀, scalarBoxFiberU b u₀]`. -/
theorem mem_extendedScalarInterval_scalarBoxFiber (a b : EReal) (u₀ : ℝ) :
    u₀ ∈ extendedScalarInterval (scalarBoxFiberL a u₀) (scalarBoxFiberU b u₀) := by
  classical
  unfold scalarBoxFiberL scalarBoxFiberU
  refine ⟨?_, ?_⟩ <;> split_ifs <;> simp

/-- Closed-form scalar minimizer of `w ↦ (w - h)^2` over the inverse-projection fiber
`{w : ℝ | extendedScalarBoxProj a b w = u₀}`: projects `h` onto the fiber interval
`[scalarBoxFiberL a u₀, scalarBoxFiberU b u₀]`. -/
noncomputable def scalarBoxFiberProj (a b : EReal) (u₀ h : ℝ) : ℝ :=
  extendedScalarBoxProj (scalarBoxFiberL a u₀) (scalarBoxFiberU b u₀) h

theorem scalarBoxFiberProj_def (a b : EReal) (u₀ h : ℝ) :
    scalarBoxFiberProj a b u₀ h =
      extendedScalarBoxProj (scalarBoxFiberL a u₀) (scalarBoxFiberU b u₀) h := rfl

@[simp]
theorem scalarBoxFiberProj_lt_top {r u₀ : ℝ} (hu₀ : r < u₀) (h : ℝ) :
    scalarBoxFiberProj (r : EReal) ⊤ u₀ h = u₀ := by
  classical
  have hne : (u₀ : EReal) ≠ (r : EReal) := by
    intro hEq
    exact hu₀.ne' (EReal.coe_eq_coe_iff.mp hEq)
  have htop : (u₀ : EReal) ≠ ⊤ := EReal.coe_ne_top u₀
  simp [scalarBoxFiberProj_def, scalarBoxFiberL_def, scalarBoxFiberU_def, hne, htop]

@[simp]
theorem scalarBoxFiberProj_eq_top (r h : ℝ) :
    scalarBoxFiberProj (r : EReal) ⊤ r h = min h r := by
  classical
  have htop : (r : EReal) ≠ ⊤ := EReal.coe_ne_top r
  simp [scalarBoxFiberProj_def, scalarBoxFiberL_def, scalarBoxFiberU_def, htop]

theorem scalarBoxFiberProj_coe_top (r u₀ h : ℝ) :
    scalarBoxFiberProj (r : EReal) ⊤ u₀ h = if r = u₀ then min h r else u₀ := by
  classical
  split_ifs with hr
  · subst hr; exact scalarBoxFiberProj_eq_top r h
  · have hne : (u₀ : EReal) ≠ (r : EReal) := fun hEq ↦ hr (EReal.coe_eq_coe_iff.mp hEq).symm
    have htop : (u₀ : EReal) ≠ ⊤ := EReal.coe_ne_top u₀
    simp [scalarBoxFiberProj_def, scalarBoxFiberL_def, scalarBoxFiberU_def, hne, htop]

@[simp]
theorem scalarBoxFiberProj_lt_lt {r s u₀ : ℝ} (hr : r < u₀) (hs : u₀ < s) (h : ℝ) :
    scalarBoxFiberProj (r : EReal) (s : EReal) u₀ h = u₀ := by
  classical
  have hner : (u₀ : EReal) ≠ (r : EReal) := fun hEq ↦ hr.ne' (EReal.coe_eq_coe_iff.mp hEq)
  have hnes : (u₀ : EReal) ≠ (s : EReal) := fun hEq ↦ hs.ne (EReal.coe_eq_coe_iff.mp hEq)
  simp [scalarBoxFiberProj_def, scalarBoxFiberL_def, scalarBoxFiberU_def, hner, hnes]

@[simp]
theorem scalarBoxFiberProj_eq_left {r s : ℝ} (hrs : r < s) (h : ℝ) :
    scalarBoxFiberProj (r : EReal) (s : EReal) r h = min h r := by
  classical
  have hnes : (r : EReal) ≠ (s : EReal) := fun hEq ↦ hrs.ne (EReal.coe_eq_coe_iff.mp hEq)
  simp [scalarBoxFiberProj_def, scalarBoxFiberL_def, scalarBoxFiberU_def, hnes]

@[simp]
theorem scalarBoxFiberProj_eq_right {r s : ℝ} (hrs : r < s) (h : ℝ) :
    scalarBoxFiberProj (r : EReal) (s : EReal) s h = max h s := by
  classical
  have hner : (s : EReal) ≠ (r : EReal) := fun hEq ↦ hrs.ne' (EReal.coe_eq_coe_iff.mp hEq)
  simp [scalarBoxFiberProj_def, scalarBoxFiberL_def, scalarBoxFiberU_def, hner]

@[simp]
theorem scalarBoxFiberProj_coe_eq_coe (r h : ℝ) :
    scalarBoxFiberProj (r : EReal) (r : EReal) r h = h := by
  classical
  simp [scalarBoxFiberProj_def, scalarBoxFiberL_def, scalarBoxFiberU_def]

@[simp]
theorem scalarBoxFiberProj_zero_top (h : ℝ) :
    scalarBoxFiberProj (0 : EReal) ⊤ 0 h = min h 0 := by
  simpa [EReal.coe_zero] using scalarBoxFiberProj_eq_top (0 : ℝ) h

/-- Exact characterization of the scalar fiber `{w : ℝ | extendedScalarBoxProj a b w = u₀}` as the
extended interval `[scalarBoxFiberL a u₀, scalarBoxFiberU b u₀]`. -/
theorem extendedScalarBoxProj_eq_iff_mem_fiber {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤)
    (hb : b ≠ ⊥) {u₀ : ℝ} (hu₀ : u₀ ∈ extendedScalarInterval a b) (w : ℝ) :
    extendedScalarBoxProj a b w = u₀ ↔
      w ∈ extendedScalarInterval (scalarBoxFiberL a u₀) (scalarBoxFiberU b u₀) := by
  classical
  cases a with
  | top => exact (ha rfl).elim
  | bot =>
    cases b with
    | bot => exact (hb rfl).elim
    | top =>
      have hL : scalarBoxFiberL ⊥ u₀ = (u₀ : EReal) := by
        simp [scalarBoxFiberL_def, EReal.coe_ne_bot]
      have hU : scalarBoxFiberU ⊤ u₀ = (u₀ : EReal) := by
        simp [scalarBoxFiberU_def, EReal.coe_ne_top]
      rw [hL, hU, extendedScalarInterval_coe_coe_eq_Icc, mem_Icc]
      simp [le_antisymm_iff, and_comm]
    | coe s =>
      have hus : u₀ ≤ s := EReal.coe_le_coe_iff.mp hu₀.2
      have hL : scalarBoxFiberL ⊥ u₀ = (u₀ : EReal) := by
        simp [scalarBoxFiberL_def, EReal.coe_ne_bot]
      rw [hL]
      rcases lt_or_eq_of_le hus with hlt | hus_eq
      · have hne : (u₀ : EReal) ≠ (s : EReal) := fun h ↦ hlt.ne (EReal.coe_eq_coe_iff.mp h)
        have hU : scalarBoxFiberU (s : EReal) u₀ = (u₀ : EReal) := by
          simp [scalarBoxFiberU_def, hne]
        rw [hU, extendedScalarInterval_coe_coe_eq_Icc, mem_Icc]
        simp only [extendedScalarBoxProj_bot_coe]
        constructor
        · intro hw
          rcases le_total w s with hws | hws
          · rw [min_eq_left hws] at hw; exact ⟨by linarith, by linarith⟩
          · rw [min_eq_right hws] at hw; exfalso; linarith
        · rintro ⟨h1, h2⟩
          rw [le_antisymm h2 h1, min_eq_left hlt.le]
      · have hU : scalarBoxFiberU (s : EReal) u₀ = ⊤ := by simp [scalarBoxFiberU_def, hus_eq]
        rw [hU, extendedScalarInterval_coe_top_eq_Ici, mem_Ici, hus_eq]
        simp
  | coe r =>
    cases b with
    | bot => exact (hb rfl).elim
    | top =>
      have hru : r ≤ u₀ := EReal.coe_le_coe_iff.mp hu₀.1
      have hU : scalarBoxFiberU ⊤ u₀ = (u₀ : EReal) := by
        simp [scalarBoxFiberU_def, EReal.coe_ne_top]
      rw [hU]
      rcases lt_or_eq_of_le hru with hlt | hru_eq
      · have hne : (u₀ : EReal) ≠ (r : EReal) := fun h ↦ hlt.ne' (EReal.coe_eq_coe_iff.mp h)
        have hL : scalarBoxFiberL (r : EReal) u₀ = (u₀ : EReal) := by
          simp [scalarBoxFiberL_def, hne]
        rw [hL, extendedScalarInterval_coe_coe_eq_Icc, mem_Icc]
        simp only [extendedScalarBoxProj_coe_top]
        constructor
        · intro hw
          rcases le_total w r with hwr | hwr
          · rw [max_eq_right hwr] at hw; exfalso; linarith
          · rw [max_eq_left hwr] at hw; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          rw [le_antisymm h2 h1, max_eq_left hlt.le]
      · have hL : scalarBoxFiberL (r : EReal) u₀ = ⊥ := by simp [scalarBoxFiberL_def, hru_eq]
        rw [hL, extendedScalarInterval_bot_coe_eq_Iic, mem_Iic, ← hru_eq]
        simp
    | coe s =>
      have hru : r ≤ u₀ := EReal.coe_le_coe_iff.mp hu₀.1
      have hus : u₀ ≤ s := EReal.coe_le_coe_iff.mp hu₀.2
      simp only [extendedScalarBoxProj_coe_coe]
      rcases lt_or_eq_of_le hru with hrl | hru_eq
      · have hner : (u₀ : EReal) ≠ (r : EReal) := fun h ↦ hrl.ne' (EReal.coe_eq_coe_iff.mp h)
        have hL : scalarBoxFiberL (r : EReal) u₀ = (u₀ : EReal) := by
          simp [scalarBoxFiberL_def, hner]
        rw [hL]
        rcases lt_or_eq_of_le hus with hus_lt | hus_eq
        · have hnes : (u₀ : EReal) ≠ (s : EReal) := fun h ↦ hus_lt.ne (EReal.coe_eq_coe_iff.mp h)
          have hU : scalarBoxFiberU (s : EReal) u₀ = (u₀ : EReal) := by
            simp [scalarBoxFiberU_def, hnes]
          rw [hU, extendedScalarInterval_coe_coe_eq_Icc, mem_Icc]
          constructor
          · intro hw
            rcases le_total w s with hws | hws
            · rw [min_eq_left hws] at hw
              rcases le_total w r with hwr | hwr
              · rw [max_eq_right hwr] at hw; exfalso; linarith
              · rw [max_eq_left hwr] at hw; exact ⟨by linarith, by linarith⟩
            · rw [min_eq_right hws, max_eq_left (hrl.trans hus_lt).le] at hw
              exfalso; linarith
          · rintro ⟨h1, h2⟩
            rw [le_antisymm h2 h1, min_eq_left hus_lt.le, max_eq_left hrl.le]
        · have hU : scalarBoxFiberU (s : EReal) u₀ = ⊤ := by simp [scalarBoxFiberU_def, hus_eq]
          rw [hU, extendedScalarInterval_coe_top_eq_Ici, mem_Ici]
          constructor
          · intro hw
            by_contra hlt
            rw [not_le] at hlt
            rw [min_eq_left (hlt.le.trans hus_eq.le)] at hw
            rcases le_total w r with hwr | hwr
            · rw [max_eq_right hwr] at hw; linarith
            · rw [max_eq_left hwr] at hw; linarith
          · intro huw
            rw [min_eq_right (hus_eq.symm.le.trans huw), max_eq_left (hrl.le.trans hus_eq.le),
              hus_eq]
      · rcases lt_or_eq_of_le hus with hus_lt | hus_eq
        · have hL : scalarBoxFiberL (r : EReal) u₀ = ⊥ := by simp [scalarBoxFiberL_def, hru_eq]
          have hnes : (u₀ : EReal) ≠ (s : EReal) := fun h ↦ hus_lt.ne (EReal.coe_eq_coe_iff.mp h)
          have hU : scalarBoxFiberU (s : EReal) u₀ = (u₀ : EReal) := by
            simp [scalarBoxFiberU_def, hnes]
          rw [hL, hU, extendedScalarInterval_bot_coe_eq_Iic, mem_Iic]
          constructor
          · intro hw
            by_contra hgt
            rw [not_le] at hgt
            rcases le_total w s with hws | hws
            · rw [min_eq_left hws, max_eq_left (hru_eq.le.trans hgt.le)] at hw; linarith
            · rw [min_eq_right hws, max_eq_left (hru_eq.le.trans hus_lt.le)] at hw; linarith
          · intro hwu
            rw [min_eq_left (hwu.trans hus_lt.le), ← hru_eq, max_eq_right (hru_eq ▸ hwu)]
        · have hrs : r = s := hru_eq.trans hus_eq
          have hL : scalarBoxFiberL (r : EReal) u₀ = ⊥ := by simp [scalarBoxFiberL_def, hru_eq]
          have hU : scalarBoxFiberU (s : EReal) u₀ = ⊤ := by simp [scalarBoxFiberU_def, hus_eq]
          rw [hL, hU, extendedScalarInterval_bot_top_eq_univ, ← hrs, ← hru_eq,
            max_eq_right (min_le_right w r)]
          simp

/-- `scalarBoxFiberProj a b u₀ h` always projects back onto `u₀`. -/
theorem extendedScalarBoxProj_scalarBoxFiberProj {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤)
    (hb : b ≠ ⊥) {u₀ : ℝ} (hu₀ : u₀ ∈ extendedScalarInterval a b) (h : ℝ) :
    extendedScalarBoxProj a b (scalarBoxFiberProj a b u₀ h) = u₀ :=
  (extendedScalarBoxProj_eq_iff_mem_fiber hab ha hb hu₀ _).mpr
    (extendedScalarBoxProj_mem (scalarBoxFiberL_le_scalarBoxFiberU a b u₀)
      (scalarBoxFiberL_ne_top a u₀) (scalarBoxFiberU_ne_bot b u₀) h)

/-- Scalar strong-convexity optimality gap for `scalarBoxFiberProj a b u₀ h` on the fiber
`{w | extendedScalarBoxProj a b w = u₀}`. -/
theorem scalarBoxFiberProj_sq_sub_add_le {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    {u₀ : ℝ} (hu₀ : u₀ ∈ extendedScalarInterval a b) (h : ℝ) {w : ℝ}
    (hw : extendedScalarBoxProj a b w = u₀) :
    (scalarBoxFiberProj a b u₀ h - h) ^ 2 + (w - scalarBoxFiberProj a b u₀ h) ^ 2 ≤
      (w - h) ^ 2 := by
  have hwmem := (extendedScalarBoxProj_eq_iff_mem_fiber hab ha hb hu₀ w).mp hw
  have hvi := extendedScalarBoxProj_vi_le_zero (scalarBoxFiberL_le_scalarBoxFiberU a b u₀)
    (scalarBoxFiberL_ne_top a u₀) (scalarBoxFiberU_ne_bot b u₀) h hwmem
  exact sq_sub_add_le_sq_sub_of_vi hvi

/-- `scalarBoxFiberProj a b u₀ h` minimizes `w ↦ (w - h)^2` over
`{w | extendedScalarBoxProj a b w = u₀}`. -/
theorem isMinOn_scalarBoxFiberProj {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    {u₀ : ℝ} (hu₀ : u₀ ∈ extendedScalarInterval a b) (h : ℝ) :
    IsMinOn (fun w ↦ (w - h) ^ 2) {w | extendedScalarBoxProj a b w = u₀}
      (scalarBoxFiberProj a b u₀ h) :=
  isMinOn_iff.mpr fun _ hw ↦
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (scalarBoxFiberProj_sq_sub_add_le hab ha hb hu₀ h hw)

end ScalarAndMeasurability

/-! ### Measure-Space $L^2$ Extended-Real Boxes and Metric Projections -/

section LpBoxProjection

variable {α : Type*} [MeasurableSpace α]

/-- Extended-real box constraint set `{v : Lp ℝ 2 μ | ∀ᵐ x ∂μ, v x ∈ [l x, u x]}` in
`Lp ℝ 2 μ`. -/
def lpBoxSet (l u : α → EReal) (μ : Measure α) : Set (Lp ℝ 2 μ) :=
  {v | ∀ᵐ x ∂μ, v x ∈ extendedScalarInterval (l x) (u x)}

theorem lpBoxSet_def (l u : α → EReal) (μ : Measure α) :
    lpBoxSet l u μ = {v : Lp ℝ 2 μ | ∀ᵐ x ∂μ, v x ∈ extendedScalarInterval (l x) (u x)} := rfl

@[simp, grind =]
theorem mem_lpBoxSet_iff {l u : α → EReal} {μ : Measure α} {v : Lp ℝ 2 μ} :
    v ∈ lpBoxSet l u μ ↔ ∀ᵐ x ∂μ, v x ∈ extendedScalarInterval (l x) (u x) := Iff.rfl

/-- Almost-everywhere validity condition `l x ≤ u x ∧ l x ≠ ⊤ ∧ u x ≠ ⊥` for `(l, u)`. -/
def IsLpBoxAeValid (l u : α → EReal) (μ : Measure α) : Prop :=
  ∀ᵐ x ∂μ, l x ≤ u x ∧ l x ≠ ⊤ ∧ u x ≠ ⊥

theorem isLpBoxAeValid_of_mem {l u : α → EReal} {μ : Measure α} {v : Lp ℝ 2 μ}
    (hv : v ∈ lpBoxSet l u μ) : IsLpBoxAeValid l u μ :=
  (mem_lpBoxSet_iff.mp hv).mono fun _ hx ↦ nonempty_extendedScalarInterval_iff.mp ⟨_, hx⟩

/-- Zero lies in `lpBoxSet l u μ` whenever `l x ≤ 0 ≤ u x` almost everywhere (even on infinite
measure spaces). -/
theorem zero_mem_lpBoxSet {l u : α → EReal} {μ : Measure α}
    (h0 : ∀ᵐ x ∂μ, (0 : ℝ) ∈ extendedScalarInterval (l x) (u x)) :
    (0 : Lp ℝ 2 μ) ∈ lpBoxSet l u μ := by
  filter_upwards [Lp.coeFn_zero ℝ 2 μ, h0] with x hx0 h0x
  rw [hx0, Pi.zero_apply]
  exact h0x

/-- Nonemptiness of constant extended-real boxes `lpBoxSet (fun _ ↦ a) (fun _ ↦ b) μ` on finite
measure spaces whenever `a ≤ b`, `a ≠ ⊤`, `b ≠ ⊥`. -/
theorem nonempty_lpBoxSet_of_const (μ : Measure α) [IsFiniteMeasure μ] {a b : EReal} (hab : a ≤ b)
    (ha : a ≠ ⊤) (hb : b ≠ ⊥) : (lpBoxSet (fun _ : α ↦ a) (fun _ : α ↦ b) μ).Nonempty := by
  obtain ⟨c, hc⟩ := nonempty_extendedScalarInterval_iff.mpr ⟨hab, ha, hb⟩
  refine ⟨Lp.const 2 μ c, ?_⟩
  filter_upwards [Lp.coeFn_const 2 μ c] with x hx
  rw [hx, Function.const_apply]
  exact hc

/-- Convexity of `lpBoxSet l u μ` in `Lp ℝ 2 μ`. -/
theorem convex_lpBoxSet (l u : α → EReal) (μ : Measure α) : Convex ℝ (lpBoxSet l u μ) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [mem_lpBoxSet_iff]
  filter_upwards [Lp.coeFn_add (a • v₁) (b • v₂), Lp.coeFn_smul a v₁, Lp.coeFn_smul b v₂,
    mem_lpBoxSet_iff.mp hv₁, mem_lpBoxSet_iff.mp hv₂] with x hadd hsm₁ hsm₂ hx₁ hx₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm₁ hsm₂
  rw [hadd, hsm₁, hsm₂]
  have hmem : ∀ {s : EReal} {t₁ t₂ : ℝ}, s ≤ (t₁ : EReal) → s ≤ (t₂ : EReal) →
      s ≤ ((a * t₁ + b * t₂ : ℝ) : EReal) := by
    intro s t₁ t₂ h₁ h₂
    cases s with
    | bot => exact bot_le
    | top => exact (EReal.coe_ne_top t₁ (top_le_iff.mp h₁)).elim
    | coe r =>
      have hr₁ : r ≤ t₁ := EReal.coe_le_coe_iff.mp h₁
      have hr₂ : r ≤ t₂ := EReal.coe_le_coe_iff.mp h₂
      refine EReal.coe_le_coe_iff.mpr ?_
      calc r = a * r + b * r := by linear_combination -r * hab
        _ ≤ a * t₁ + b * t₂ := by gcongr
  have hmemU : ∀ {s : EReal} {t₁ t₂ : ℝ}, (t₁ : EReal) ≤ s → (t₂ : EReal) ≤ s →
      ((a * t₁ + b * t₂ : ℝ) : EReal) ≤ s := by
    intro s t₁ t₂ h₁ h₂
    cases s with
    | top => exact le_top
    | bot => exact (EReal.coe_ne_bot t₁ (le_bot_iff.mp h₁)).elim
    | coe r =>
      have hr₁ : t₁ ≤ r := EReal.coe_le_coe_iff.mp h₁
      have hr₂ : t₂ ≤ r := EReal.coe_le_coe_iff.mp h₂
      refine EReal.coe_le_coe_iff.mpr ?_
      calc a * t₁ + b * t₂ ≤ a * r + b * r := by gcongr
        _ = r := by linear_combination r * hab
  exact ⟨hmem hx₁.1 hx₂.1, hmemU hx₁.2 hx₂.2⟩

/-- Closedness of `lpBoxSet l u μ` in `Lp ℝ 2 μ` without requiring finite measure or `L²`
bounds. -/
theorem isClosed_lpBoxSet (l u : α → EReal) (μ : Measure α) : IsClosed (lpBoxSet l u μ) := by
  refine IsSeqClosed.isClosed fun f v hf h_tendsto ↦ ?_
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h_tendsto).exists_seq_tendsto_ae
  have hmem : ∀ n : ℕ, ∀ᵐ x ∂μ, (f (φ n) x : EReal) ∈ Icc (l x) (u x) := fun n ↦
    (mem_lpBoxSet_iff.mp (hf (φ n))).mono fun _ hx ↦ hx
  filter_upwards [ae_all_iff.mpr hmem, hφ] with x hfx hlim
  have ht := continuous_coe_real_ereal.continuousAt.tendsto.comp hlim
  have h1 : l x ≤ (v x : EReal) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun n ↦ (hfx n).1)
  have h2 : (v x : EReal) ≤ u x :=
    le_of_tendsto_of_tendsto ht tendsto_const_nhds (Eventually.of_forall fun n ↦ (hfx n).2)
  exact ⟨h1, h2⟩

/-- Completeness of `lpBoxSet l u μ` in `Lp ℝ 2 μ`. -/
theorem isComplete_lpBoxSet (l u : α → EReal) (μ : Measure α) :
    IsComplete (lpBoxSet l u μ) :=
  (isClosed_lpBoxSet l u μ).isComplete

variable {μ : Measure α}

/-- Square-integrability of `x ↦ extendedScalarBoxProj (l x) (u x) (w x)` whenever `l, u` are
`AEMeasurable` and `lpBoxSet l u μ` is nonempty. -/
theorem memLp_extendedScalarBoxProj_of_nonempty {l u : α → EReal}
    (hl : AEMeasurable l μ) (hu : AEMeasurable u μ) (hne : (lpBoxSet l u μ).Nonempty)
    (w : Lp ℝ 2 μ) :
    MemLp (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x)) 2 μ := by
  obtain ⟨v₀, hv₀⟩ := hne
  have haesm : AEStronglyMeasurable (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x)) μ :=
    aestronglyMeasurable_extendedScalarBoxProj hl hu (Lp.aestronglyMeasurable w)
  have hdiff_asm :
      AEStronglyMeasurable (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x) - v₀ x) μ :=
    haesm.sub (Lp.aestronglyMeasurable v₀)
  have hbound : ∀ᵐ x ∂μ,
      ‖extendedScalarBoxProj (l x) (u x) (w x) - v₀ x‖ ≤ ‖(w - v₀) x‖ := by
    filter_upwards [mem_lpBoxSet_iff.mp hv₀, Lp.coeFn_sub w v₀] with x hvx hsub
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |extendedScalarBoxProj (l x) (u x) (w x) - v₀ x|
        = |extendedScalarBoxProj (l x) (u x) (w x) -
            extendedScalarBoxProj (l x) (u x) (v₀ x)| := by
          rw [extendedScalarBoxProj_eq_self hvx]
      _ ≤ |w x - v₀ x| := abs_extendedScalarBoxProj_sub_le (l x) (u x) (w x) (v₀ x)
  have hdiff_mem : MemLp (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x) - v₀ x) 2 μ :=
    (Lp.memLp (w - v₀)).mono hdiff_asm hbound
  have heq : (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x)) =
      fun x ↦ (extendedScalarBoxProj (l x) (u x) (w x) - v₀ x) + v₀ x := by
    ext x; ring
  rw [heq]
  exact hdiff_mem.add (Lp.memLp v₀)

/-- Canonical `Lp ℝ 2 μ` metric projection onto the extended-real box `lpBoxSet l u μ`
(returning `0` if the pointwise projection fails to lie in `L²(μ)`). -/
noncomputable def lpBoxProj (l u : α → EReal) (w : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  @dite (Lp ℝ 2 μ) (MemLp (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x)) 2 μ)
    (Classical.propDecidable _) (fun h ↦ h.toLp (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x)))
    (fun _ ↦ 0)

theorem lpBoxProj_def (l u : α → EReal) (w : Lp ℝ 2 μ) :
    lpBoxProj l u w =
      @dite (Lp ℝ 2 μ) (MemLp (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x)) 2 μ)
        (Classical.propDecidable _)
        (fun h ↦ h.toLp (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x))) (fun _ ↦ 0) := rfl

/-- Almost-everywhere evaluation of `lpBoxProj l u w` whenever the pointwise projection belongs to
`L²(μ)` (in particular whenever `l, u` are `AEMeasurable` and `lpBoxSet l u μ` is nonempty). -/
theorem lpBoxProj_ae_eq_of_memLp {l u : α → EReal} {w : Lp ℝ 2 μ}
    (hm : MemLp (fun x ↦ extendedScalarBoxProj (l x) (u x) (w x)) 2 μ) :
    lpBoxProj l u w =ᵐ[μ] fun x ↦ extendedScalarBoxProj (l x) (u x) (w x) := by
  classical
  rw [lpBoxProj_def, dite_eq_left_of_eq_true (eq_true hm)]
  exact hm.coeFn_toLp

/-- Almost-everywhere evaluation of `lpBoxProj l u w` when `l, u` are `AEMeasurable` and
`lpBoxSet l u μ` is nonempty. -/
theorem lpBoxProj_ae_eq {l u : α → EReal} (hl : AEMeasurable l μ) (hu : AEMeasurable u μ)
    (hne : (lpBoxSet l u μ).Nonempty) (w : Lp ℝ 2 μ) :
    lpBoxProj l u w =ᵐ[μ] fun x ↦ extendedScalarBoxProj (l x) (u x) (w x) :=
  lpBoxProj_ae_eq_of_memLp (memLp_extendedScalarBoxProj_of_nonempty hl hu hne w)

/-- Feasibility `lpBoxProj l u w ∈ lpBoxSet l u μ` under `AEMeasurable` bounds and
nonemptiness. -/
theorem lpBoxProj_mem {l u : α → EReal} (hl : AEMeasurable l μ) (hu : AEMeasurable u μ)
    (hne : (lpBoxSet l u μ).Nonempty) (w : Lp ℝ 2 μ) :
    lpBoxProj l u w ∈ lpBoxSet l u μ := by
  have hval := isLpBoxAeValid_of_mem hne.some_mem
  filter_upwards [lpBoxProj_ae_eq hl hu hne w, hval] with x hx hvx
  rw [hx]
  exact extendedScalarBoxProj_mem hvx.1 hvx.2.1 hvx.2.2 (w x)

/-- Every element of `lpBoxSet l u μ` is fixed by `lpBoxProj l u`. -/
@[simp]
theorem lpBoxProj_eq_self {l u : α → EReal} {v : Lp ℝ 2 μ} (hv : v ∈ lpBoxSet l u μ) :
    lpBoxProj l u v = v := by
  have hae : (fun x ↦ extendedScalarBoxProj (l x) (u x) (v x)) =ᵐ[μ] v :=
    (mem_lpBoxSet_iff.mp hv).mono fun _ hx ↦ extendedScalarBoxProj_eq_self hx
  have hm : MemLp (fun x ↦ extendedScalarBoxProj (l x) (u x) (v x)) 2 μ :=
    (Lp.memLp v).ae_eq hae.symm
  exact Lp.ext ((lpBoxProj_ae_eq_of_memLp hm).trans hae)

/-- Idempotence of `lpBoxProj l u`. -/
@[simp]
theorem lpBoxProj_idem {l u : α → EReal} (hl : AEMeasurable l μ) (hu : AEMeasurable u μ)
    (hne : (lpBoxSet l u μ).Nonempty) (w : Lp ℝ 2 μ) :
    lpBoxProj l u (lpBoxProj l u w) = lpBoxProj l u w :=
  lpBoxProj_eq_self (lpBoxProj_mem hl hu hne w)

/-- Obtuse-angle variational inequality `inner ℝ (w - lpBoxProj l u w) (v - lpBoxProj l u w) ≤ 0`
for all `v ∈ lpBoxSet l u μ`. -/
theorem inner_lpBoxProj_le_zero {l u : α → EReal} (hl : AEMeasurable l μ) (hu : AEMeasurable u μ)
    (hne : (lpBoxSet l u μ).Nonempty) (w : Lp ℝ 2 μ) {v : Lp ℝ 2 μ} (hv : v ∈ lpBoxSet l u μ) :
    inner ℝ (w - lpBoxProj l u w) (v - lpBoxProj l u w) ≤ 0 := by
  have hval := isLpBoxAeValid_of_mem hne.some_mem
  set p := lpBoxProj l u w
  rw [L2.inner_def]
  refine integral_nonpos_of_ae ?_
  filter_upwards [Lp.coeFn_sub w p, Lp.coeFn_sub v p, lpBoxProj_ae_eq hl hu hne w, hval,
    mem_lpBoxSet_iff.mp hv] with x hwp hvp hp hvx hvv
  simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial] at hwp hvp ⊢
  rw [hwp, hvp, hp, mul_comm]
  exact extendedScalarBoxProj_vi_le_zero hvx.1 hvx.2.1 hvx.2.2 (w x) hvv

/-- Identification of `lpBoxProj l u` with `GameTheory.hilbertProjection` on `lpBoxSet l u μ`. -/
theorem lpBoxProj_eq_hilbertProjection {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) (hne : (lpBoxSet l u μ).Nonempty) (w : Lp ℝ 2 μ) :
    lpBoxProj l u w =
      GameTheory.hilbertProjection (lpBoxSet l u μ) hne (isComplete_lpBoxSet l u μ)
        (convex_lpBoxSet l u μ) w :=
  (GameTheory.eq_hilbertProjection_iff hne (isComplete_lpBoxSet l u μ)
    (convex_lpBoxSet l u μ)).mpr
    ⟨lpBoxProj_mem hl hu hne w, fun _ hv ↦ inner_lpBoxProj_le_zero hl hu hne w hv⟩

/-- `lpBoxProj l u w` solves the Stampacchia variational inequality `VI(lpBoxSet l u μ, · - w)`.
-/
theorem isVariationalInequalitySol_lpBoxProj {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) (hne : (lpBoxSet l u μ).Nonempty) (w : Lp ℝ 2 μ) :
    GameTheory.IsVariationalInequalitySol (lpBoxSet l u μ) (fun v ↦ v - w)
      (lpBoxProj l u w) := by
  refine ⟨lpBoxProj_mem hl hu hne w, fun v hv ↦ ?_⟩
  have hle := inner_lpBoxProj_le_zero hl hu hne w hv
  dsimp only
  rwa [show lpBoxProj l u w - w = -(w - lpBoxProj l u w) by abel, inner_neg_left, neg_nonneg]

/-- Squared-$L^2$ strong-convexity optimality gap:
`‖lpBoxProj l u w - w‖ ^ 2 + ‖v - lpBoxProj l u w‖ ^ 2 ≤ ‖v - w‖ ^ 2` for
`v ∈ lpBoxSet l u μ`. -/
theorem norm_lpBoxProj_sub_sq_add_le {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) (hne : (lpBoxSet l u μ).Nonempty) (w : Lp ℝ 2 μ) {v : Lp ℝ 2 μ}
    (hv : v ∈ lpBoxSet l u μ) :
    ‖lpBoxProj l u w - w‖ ^ 2 + ‖v - lpBoxProj l u w‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
  have hvi := inner_lpBoxProj_le_zero hl hu hne w hv
  set p := lpBoxProj l u w
  have hexp : ‖v - w‖ ^ 2 = ‖v - p‖ ^ 2 - 2 * inner ℝ (w - p) (v - p) + ‖w - p‖ ^ 2 := by
    rw [show v - w = (v - p) - (w - p) by abel, norm_sub_sq_real, real_inner_comm]
  rw [norm_sub_rev p w]
  linarith

/-- Global `IsMinOn` optimality of `lpBoxProj l u w` for `v ↦ ‖v - w‖ ^ 2` on
`lpBoxSet l u μ`. -/
theorem isMinOn_norm_sq_lpBoxProj {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) (hne : (lpBoxSet l u μ).Nonempty) (w : Lp ℝ 2 μ) :
    IsMinOn (fun v : Lp ℝ 2 μ ↦ ‖v - w‖ ^ 2) (lpBoxSet l u μ) (lpBoxProj l u w) :=
  isMinOn_iff.mpr fun _ hv ↦
    (le_add_of_nonneg_right (sq_nonneg _)).trans (norm_lpBoxProj_sub_sq_add_le hl hu hne w hv)

/-- Uniqueness of any squared-$L^2$ distance minimizer in `lpBoxSet l u μ`. -/
theorem eq_lpBoxProj_of_norm_sub_sq_le {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) (hne : (lpBoxSet l u μ).Nonempty) {w v : Lp ℝ 2 μ}
    (hv : v ∈ lpBoxSet l u μ) (hle : ‖v - w‖ ^ 2 ≤ ‖lpBoxProj l u w - w‖ ^ 2) :
    v = lpBoxProj l u w := by
  have hgap : ‖v - lpBoxProj l u w‖ ^ 2 ≤ 0 := by
    linarith [norm_lpBoxProj_sub_sq_add_le hl hu hne w hv]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (v - lpBoxProj l u w)]) (norm_nonneg _)))

/-- Firm non-expansiveness of `lpBoxProj l u` in `Lp ℝ 2 μ`. -/
theorem norm_lpBoxProj_sub_sq_le_inner {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) (hne : (lpBoxSet l u μ).Nonempty) (w₁ w₂ : Lp ℝ 2 μ) :
    ‖lpBoxProj l u w₁ - lpBoxProj l u w₂‖ ^ 2 ≤
      inner ℝ (w₁ - w₂) (lpBoxProj l u w₁ - lpBoxProj l u w₂) := by
  rw [lpBoxProj_eq_hilbertProjection hl hu hne w₁, lpBoxProj_eq_hilbertProjection hl hu hne w₂]
  exact GameTheory.norm_hilbertProjection_sub_sq_le_inner hne (isComplete_lpBoxSet l u μ)
    (convex_lpBoxSet l u μ) w₁ w₂

/-- Global `1`-Lipschitz continuity of `lpBoxProj l u` on `Lp ℝ 2 μ`. -/
theorem lipschitzWith_one_lpBoxProj {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) (hne : (lpBoxSet l u μ).Nonempty) :
    LipschitzWith 1 (fun w : Lp ℝ 2 μ ↦ lpBoxProj l u w) := by
  have heq : (fun w : Lp ℝ 2 μ ↦ lpBoxProj l u w) =
      GameTheory.hilbertProjection (lpBoxSet l u μ) hne (isComplete_lpBoxSet l u μ)
        (convex_lpBoxSet l u μ) :=
    funext (lpBoxProj_eq_hilbertProjection hl hu hne)
  rw [heq]
  exact GameTheory.lipschitzWith_one_hilbertProjection (lpBoxSet l u μ) hne
    (isComplete_lpBoxSet l u μ) (convex_lpBoxSet l u μ)

/-- Constant lower ray `[r, ∞)` projection formula a.e. (`x ↦ max (w x) r`) on finite measure
spaces. -/
theorem lpBoxProj_const_coe_top_ae_eq [IsFiniteMeasure μ] (r : ℝ) (w : Lp ℝ 2 μ) :
    lpBoxProj (fun _ : α ↦ (r : EReal)) (fun _ : α ↦ ⊤) w =ᵐ[μ] fun x ↦ max (w x) r := by
  have hne := nonempty_lpBoxSet_of_const μ (le_top : (r : EReal) ≤ ⊤) (EReal.coe_ne_top r)
    top_ne_bot
  filter_upwards [lpBoxProj_ae_eq aemeasurable_const aemeasurable_const hne w] with x hx
  rw [hx, extendedScalarBoxProj_coe_top]

/-- Constant lower ray `[r, ∞)` projection equals the `Lp` supremum `w ⊔ Lp.const 2 μ r`. -/
theorem lpBoxProj_const_coe_top_eq_sup [IsFiniteMeasure μ] (r : ℝ) (w : Lp ℝ 2 μ) :
    lpBoxProj (fun _ : α ↦ (r : EReal)) (fun _ : α ↦ ⊤) w = w ⊔ Lp.const 2 μ r := by
  refine Lp.ext ?_
  filter_upwards [lpBoxProj_const_coe_top_ae_eq r w, Lp.coeFn_sup w (Lp.const 2 μ r),
    Lp.coeFn_const 2 μ r] with x hx hsup hc
  simp only [Pi.sup_apply, Function.const_apply] at hsup hc
  rw [hx, hsup, hc]

/-- Nonnegative-cone `[0, ∞)` projection formula a.e. (`x ↦ max (w x) 0`) on any measure space.
-/
theorem lpBoxProj_const_zero_top_ae_eq (w : Lp ℝ 2 μ) :
    lpBoxProj (fun _ : α ↦ (0 : EReal)) (fun _ : α ↦ ⊤) w =ᵐ[μ] fun x ↦ max (w x) 0 := by
  have hne : (lpBoxSet (fun _ : α ↦ (0 : EReal)) (fun _ : α ↦ ⊤) μ).Nonempty :=
    ⟨0, zero_mem_lpBoxSet (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_top⟩)⟩
  filter_upwards [lpBoxProj_ae_eq aemeasurable_const aemeasurable_const hne w] with x hx
  rw [hx, extendedScalarBoxProj_zero_top]

/-- Nonnegative-cone `[0, ∞)` projection equals `w ⊔ 0` in `Lp ℝ 2 μ` on any measure space. -/
theorem lpBoxProj_const_zero_top_eq_sup (w : Lp ℝ 2 μ) :
    lpBoxProj (fun _ : α ↦ (0 : EReal)) (fun _ : α ↦ ⊤) w = w ⊔ 0 := by
  refine Lp.ext ?_
  filter_upwards [lpBoxProj_const_zero_top_ae_eq w, Lp.coeFn_sup w 0, Lp.coeFn_zero ℝ 2 μ]
    with x hx hsup h0
  simp only [Pi.sup_apply, Pi.zero_apply] at hsup h0
  rw [hx, hsup, h0]

/-- Constant compact box `[r, s]` (`r ≤ s`) projection formula a.e. (`max (min (w x) s) r`) on
finite measure spaces. -/
theorem lpBoxProj_const_coe_coe_ae_eq [IsFiniteMeasure μ] {r s : ℝ} (hrs : r ≤ s)
    (w : Lp ℝ 2 μ) :
    lpBoxProj (fun _ : α ↦ (r : EReal)) (fun _ : α ↦ (s : EReal)) w =ᵐ[μ]
      fun x ↦ max (min (w x) s) r := by
  have hne := nonempty_lpBoxSet_of_const μ (EReal.coe_le_coe_iff.mpr hrs) (EReal.coe_ne_top r)
    (EReal.coe_ne_bot s)
  filter_upwards [lpBoxProj_ae_eq aemeasurable_const aemeasurable_const hne w] with x hx
  rw [hx, extendedScalarBoxProj_coe_coe]

/-- Constant compact box `[r, s]` (`r ≤ s`) projection in outer-`min` form `min (max (w x) r) s`.
-/
theorem lpBoxProj_const_coe_coe_eq_min_max_ae_eq [IsFiniteMeasure μ] {r s : ℝ} (hrs : r ≤ s)
    (w : Lp ℝ 2 μ) :
    lpBoxProj (fun _ : α ↦ (r : EReal)) (fun _ : α ↦ (s : EReal)) w =ᵐ[μ]
      fun x ↦ min (max (w x) r) s := by
  filter_upwards [lpBoxProj_const_coe_coe_ae_eq hrs w] with x hx
  rw [hx, max_min_eq_min_max_of_le hrs]

/-- Constant compact box `[r, s]` (`r ≤ s`) projection equals
`(w ⊓ Lp.const 2 μ s) ⊔ Lp.const 2 μ r` in `Lp ℝ 2 μ`. -/
theorem lpBoxProj_const_coe_coe_eq_sup_inf [IsFiniteMeasure μ] {r s : ℝ} (hrs : r ≤ s)
    (w : Lp ℝ 2 μ) :
    lpBoxProj (fun _ : α ↦ (r : EReal)) (fun _ : α ↦ (s : EReal)) w =
      (w ⊓ Lp.const 2 μ s) ⊔ Lp.const 2 μ r := by
  refine Lp.ext ?_
  filter_upwards [lpBoxProj_const_coe_coe_ae_eq hrs w,
    Lp.coeFn_sup (w ⊓ Lp.const 2 μ s) (Lp.const 2 μ r), Lp.coeFn_inf w (Lp.const 2 μ s),
    Lp.coeFn_const 2 μ r, Lp.coeFn_const 2 μ s] with x hx hsup hinf hcr hcs
  simp only [Pi.sup_apply, Pi.inf_apply, Function.const_apply] at hsup hinf hcr hcs
  rw [hx, hsup, hinf, hcr, hcs]

end LpBoxProjection

/-! ### Measure-Space $L^2$ Inverse-Projection Fiber Minimizer -/

section LpBoxFiberMinimizer

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Preimage fiber `{w : Lp ℝ 2 μ | lpBoxProj l u w = u₀}` of a target `u₀` under the box
projection `lpBoxProj l u`. -/
def lpBoxFiberSet (l u : α → EReal) (u₀ : Lp ℝ 2 μ) : Set (Lp ℝ 2 μ) :=
  {w | lpBoxProj l u w = u₀}

theorem lpBoxFiberSet_def (l u : α → EReal) (u₀ : Lp ℝ 2 μ) :
    lpBoxFiberSet l u u₀ = {w | lpBoxProj l u w = u₀} := rfl

@[simp, grind =]
theorem mem_lpBoxFiberSet_iff {l u : α → EReal} {u₀ w : Lp ℝ 2 μ} :
    w ∈ lpBoxFiberSet l u u₀ ↔ lpBoxProj l u w = u₀ := Iff.rfl

private lemma aemeasurable_scalarBoxFiberL {l : α → EReal} (hl : AEMeasurable l μ)
    (u₀ : Lp ℝ 2 μ) : AEMeasurable (fun x ↦ scalarBoxFiberL (l x) (u₀ x)) μ := by
  classical
  let u₀f : α → ℝ := ⇑u₀
  have hu₀m : AEMeasurable u₀f μ := (Lp.aestronglyMeasurable u₀).aemeasurable
  let g : α → ℝ := hu₀m.mk u₀f
  have hg : Measurable g := hu₀m.measurable_mk
  have hu₀E : Measurable fun x ↦ (g x : EReal) := hg.coe_real_ereal
  have heq_set : MeasurableSet {x : α | (g x : EReal) = hl.mk l x} :=
    measurableSet_eq_fun hu₀E hl.measurable_mk
  have hm : Measurable fun x ↦ scalarBoxFiberL (hl.mk l x) (g x) := by
    simp only [scalarBoxFiberL_def]
    exact Measurable.ite heq_set measurable_const hu₀E
  refine hm.aemeasurable.congr ?_
  filter_upwards [hl.ae_eq_mk, hu₀m.ae_eq_mk] with x hxl hxu
  rw [← hxl]
  exact congrArg (scalarBoxFiberL (l x)) hxu.symm

private lemma aemeasurable_scalarBoxFiberU {u : α → EReal} (hu : AEMeasurable u μ)
    (u₀ : Lp ℝ 2 μ) : AEMeasurable (fun x ↦ scalarBoxFiberU (u x) (u₀ x)) μ := by
  classical
  let u₀f : α → ℝ := ⇑u₀
  have hu₀m : AEMeasurable u₀f μ := (Lp.aestronglyMeasurable u₀).aemeasurable
  let g : α → ℝ := hu₀m.mk u₀f
  have hg : Measurable g := hu₀m.measurable_mk
  have hu₀E : Measurable fun x ↦ (g x : EReal) := hg.coe_real_ereal
  have heq_set : MeasurableSet {x : α | (g x : EReal) = hu.mk u x} :=
    measurableSet_eq_fun hu₀E hu.measurable_mk
  have hm : Measurable fun x ↦ scalarBoxFiberU (hu.mk u x) (g x) := by
    simp only [scalarBoxFiberU_def]
    exact Measurable.ite heq_set measurable_const hu₀E
  refine hm.aemeasurable.congr ?_
  filter_upwards [hu.ae_eq_mk, hu₀m.ae_eq_mk] with x hxu hxu₀
  rw [← hxu]
  exact congrArg (scalarBoxFiberU (u x)) hxu₀.symm

/-- Exact identification of the inverse-projection fiber `{w : Lp ℝ 2 μ | lpBoxProj l u w = u₀}`
with the extended box `lpBoxSet (scalarBoxFiberL l u₀) (scalarBoxFiberU u u₀) μ` whenever
`u₀ ∈ lpBoxSet l u μ`. -/
theorem lpBoxFiberSet_eq_lpBoxSet {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) {u₀ : Lp ℝ 2 μ} (hu₀ : u₀ ∈ lpBoxSet l u μ) :
    lpBoxFiberSet l u u₀ =
      lpBoxSet (fun x ↦ scalarBoxFiberL (l x) (u₀ x))
        (fun x ↦ scalarBoxFiberU (u x) (u₀ x)) μ := by
  have hne : (lpBoxSet l u μ).Nonempty := ⟨u₀, hu₀⟩
  have hval := isLpBoxAeValid_of_mem hu₀
  ext w
  rw [mem_lpBoxFiberSet_iff, mem_lpBoxSet_iff, Lp.ext_iff]
  have hiff : lpBoxProj l u w =ᵐ[μ] u₀ ↔
      ∀ᵐ x ∂μ, extendedScalarBoxProj (l x) (u x) (w x) = u₀ x := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [h, lpBoxProj_ae_eq hl hu hne w] with x h1 h2; rw [← h2, h1]
    · filter_upwards [h, lpBoxProj_ae_eq hl hu hne w] with x h1 h2; rw [h2, h1]
  rw [hiff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hval, mem_lpBoxSet_iff.mp hu₀] with x hx hvx hu₀x
    exact (extendedScalarBoxProj_eq_iff_mem_fiber hvx.1 hvx.2.1 hvx.2.2 hu₀x (w x)).mp hx
  · filter_upwards [h, hval, mem_lpBoxSet_iff.mp hu₀] with x hx hvx hu₀x
    exact (extendedScalarBoxProj_eq_iff_mem_fiber hvx.1 hvx.2.1 hvx.2.2 hu₀x (w x)).mpr hx

private lemma nonempty_lpBoxSet_scalarBoxFiber (l u : α → EReal) (u₀ : Lp ℝ 2 μ) :
    (lpBoxSet (fun x ↦ scalarBoxFiberL (l x) (u₀ x))
      (fun x ↦ scalarBoxFiberU (u x) (u₀ x)) μ).Nonempty :=
  ⟨u₀, mem_lpBoxSet_iff.mpr <| Eventually.of_forall fun x ↦
    mem_extendedScalarInterval_scalarBoxFiber (l x) (u x) (u₀ x)⟩

/-- Square-integrability of `scalarBoxFiberProj (l x) (u x) (u₀ x) (h x)` whenever
`u₀, h : Lp ℝ 2 μ` and `l, u` are `AEMeasurable`. -/
theorem memLp_scalarBoxFiberProj {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) (u₀ h : Lp ℝ 2 μ) :
    MemLp (fun x ↦ scalarBoxFiberProj (l x) (u x) (u₀ x) (h x)) 2 μ := by
  simpa only [scalarBoxFiberProj_def] using
    memLp_extendedScalarBoxProj_of_nonempty (aemeasurable_scalarBoxFiberL hl u₀)
      (aemeasurable_scalarBoxFiberU hu u₀) (nonempty_lpBoxSet_scalarBoxFiber l u u₀) h

/-- Closed-form $L^2(\mu)$ minimizer of `w ↦ ‖w - h‖ ^ 2` subject to `lpBoxProj l u w = u₀`. -/
noncomputable def boxFiberMinLp (l u : α → EReal) (u₀ h : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  lpBoxProj (fun x ↦ scalarBoxFiberL (l x) (u₀ x)) (fun x ↦ scalarBoxFiberU (u x) (u₀ x)) h

theorem boxFiberMinLp_def (l u : α → EReal) (u₀ h : Lp ℝ 2 μ) :
    boxFiberMinLp l u u₀ h =
      lpBoxProj (fun x ↦ scalarBoxFiberL (l x) (u₀ x)) (fun x ↦ scalarBoxFiberU (u x) (u₀ x)) h :=
  rfl

/-- Almost-everywhere evaluation of `boxFiberMinLp l u u₀ h`. -/
theorem boxFiberMinLp_ae_eq {l u : α → EReal} (hl : AEMeasurable l μ) (hu : AEMeasurable u μ)
    (u₀ h : Lp ℝ 2 μ) :
    boxFiberMinLp l u u₀ h =ᵐ[μ] fun x ↦ scalarBoxFiberProj (l x) (u x) (u₀ x) (h x) := by
  have hm := memLp_scalarBoxFiberProj hl hu u₀ h
  simpa only [boxFiberMinLp_def, scalarBoxFiberProj_def] using lpBoxProj_ae_eq_of_memLp hm

/-- Feasibility of `boxFiberMinLp l u u₀ h` in the fiber `{w | lpBoxProj l u w = u₀}`. -/
theorem lpBoxProj_boxFiberMinLp {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) {u₀ : Lp ℝ 2 μ} (hu₀ : u₀ ∈ lpBoxSet l u μ) (h : Lp ℝ 2 μ) :
    lpBoxProj l u (boxFiberMinLp l u u₀ h) = u₀ := by
  change boxFiberMinLp l u u₀ h ∈ lpBoxFiberSet l u u₀
  rw [lpBoxFiberSet_eq_lpBoxSet hl hu hu₀]
  exact lpBoxProj_mem (aemeasurable_scalarBoxFiberL hl u₀) (aemeasurable_scalarBoxFiberU hu u₀)
    (nonempty_lpBoxSet_scalarBoxFiber l u u₀) h

/-- Strong-convexity quadratic gap for `boxFiberMinLp l u u₀ h` on the fiber `lpBoxFiberSet l u u₀`:
`‖boxFiberMinLp l u u₀ h - h‖ ^ 2 + ‖w - boxFiberMinLp l u u₀ h‖ ^ 2 ≤ ‖w - h‖ ^ 2`. -/
theorem norm_boxFiberMinLp_sub_sq_add_le {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) {u₀ : Lp ℝ 2 μ} (hu₀ : u₀ ∈ lpBoxSet l u μ) (h : Lp ℝ 2 μ)
    {w : Lp ℝ 2 μ} (hw : lpBoxProj l u w = u₀) :
    ‖boxFiberMinLp l u u₀ h - h‖ ^ 2 + ‖w - boxFiberMinLp l u u₀ h‖ ^ 2 ≤ ‖w - h‖ ^ 2 := by
  have hwmem : w ∈ lpBoxSet (fun x ↦ scalarBoxFiberL (l x) (u₀ x))
      (fun x ↦ scalarBoxFiberU (u x) (u₀ x)) μ := by
    rw [← lpBoxFiberSet_eq_lpBoxSet hl hu hu₀]
    exact hw
  exact norm_lpBoxProj_sub_sq_add_le (aemeasurable_scalarBoxFiberL hl u₀)
    (aemeasurable_scalarBoxFiberU hu u₀) (nonempty_lpBoxSet_scalarBoxFiber l u u₀) h hwmem

/-- Global `IsMinOn` optimality of `boxFiberMinLp l u u₀ h` for `w ↦ ‖w - h‖ ^ 2` on
`lpBoxFiberSet l u u₀`. -/
theorem isMinOn_boxFiberMinLp {l u : α → EReal} (hl : AEMeasurable l μ) (hu : AEMeasurable u μ)
    {u₀ : Lp ℝ 2 μ} (hu₀ : u₀ ∈ lpBoxSet l u μ) (h : Lp ℝ 2 μ) :
    IsMinOn (fun w : Lp ℝ 2 μ ↦ ‖w - h‖ ^ 2) (lpBoxFiberSet l u u₀) (boxFiberMinLp l u u₀ h) :=
  isMinOn_iff.mpr fun _ hw ↦
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (norm_boxFiberMinLp_sub_sq_add_le hl hu hu₀ h hw)

/-- Strict uniqueness of any squared-$L^2$ minimizer in the fiber `lpBoxFiberSet l u u₀`. -/
theorem eq_boxFiberMinLp_of_norm_sub_sq_le {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) {u₀ : Lp ℝ 2 μ} (hu₀ : u₀ ∈ lpBoxSet l u μ) {h w : Lp ℝ 2 μ}
    (hw : lpBoxProj l u w = u₀) (hle : ‖w - h‖ ^ 2 ≤ ‖boxFiberMinLp l u u₀ h - h‖ ^ 2) :
    w = boxFiberMinLp l u u₀ h := by
  have hgap : ‖w - boxFiberMinLp l u u₀ h‖ ^ 2 ≤ 0 := by
    linarith [norm_boxFiberMinLp_sub_sq_add_le hl hu hu₀ h hw]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (w - boxFiberMinLp l u u₀ h)]) (norm_nonneg _)))

/-- Convexity of the inverse-projection fiber `lpBoxFiberSet l u u₀` whenever
`u₀ ∈ lpBoxSet l u μ`. -/
theorem convex_lpBoxFiberSet {l u : α → EReal} (hl : AEMeasurable l μ) (hu : AEMeasurable u μ)
    {u₀ : Lp ℝ 2 μ} (hu₀ : u₀ ∈ lpBoxSet l u μ) :
    Convex ℝ (lpBoxFiberSet l u u₀) := by
  rw [lpBoxFiberSet_eq_lpBoxSet hl hu hu₀]
  exact convex_lpBoxSet _ _ μ

/-- Closedness of the inverse-projection fiber `lpBoxFiberSet l u u₀` whenever
`u₀ ∈ lpBoxSet l u μ`. -/
theorem isClosed_lpBoxFiberSet {l u : α → EReal} (hl : AEMeasurable l μ) (hu : AEMeasurable u μ)
    {u₀ : Lp ℝ 2 μ} (hu₀ : u₀ ∈ lpBoxSet l u μ) :
    IsClosed (lpBoxFiberSet l u u₀) := by
  rw [lpBoxFiberSet_eq_lpBoxSet hl hu hu₀]
  exact isClosed_lpBoxSet _ _ μ

/-- Identification of `boxFiberMinLp l u u₀ h` with `GameTheory.hilbertProjection` onto the
inverse-projection fiber `lpBoxFiberSet l u u₀`. -/
theorem boxFiberMinLp_eq_hilbertProjection {l u : α → EReal} (hl : AEMeasurable l μ)
    (hu : AEMeasurable u μ) {u₀ : Lp ℝ 2 μ} (hu₀ : u₀ ∈ lpBoxSet l u μ)
    (hne : (lpBoxFiberSet l u u₀).Nonempty) (hcomp : IsComplete (lpBoxFiberSet l u u₀))
    (hconv : Convex ℝ (lpBoxFiberSet l u u₀)) (h : Lp ℝ 2 μ) :
    boxFiberMinLp l u u₀ h =
      GameTheory.hilbertProjection (lpBoxFiberSet l u u₀) hne hcomp hconv h := by
  refine (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).mpr
    ⟨lpBoxProj_boxFiberMinLp hl hu hu₀ h, fun w hw ↦ ?_⟩
  have hgap := norm_boxFiberMinLp_sub_sq_add_le hl hu hu₀ h hw
  set p := boxFiberMinLp l u u₀ h
  have hexp : ‖w - h‖ ^ 2 = ‖w - p‖ ^ 2 - 2 * inner ℝ (h - p) (w - p) + ‖h - p‖ ^ 2 := by
    rw [show w - h = (w - p) - (h - p) by abel, norm_sub_sq_real, real_inner_comm]
  rw [norm_sub_rev p h] at hgap
  linarith

end LpBoxFiberMinimizer

/-! ### Infinite-Dimensional $L^2((0, 1))$ Witnesses and Target-Shift Sharpness -/

section Witnesses

private lemma memLp_stepIoo (μ : Measure ℝ) [IsFiniteMeasure μ] (c₀ c₁ : ℝ) :
    MemLp (fun x : ℝ ↦ if x < (1 / 2 : ℝ) then c₀ else c₁) 2 μ := by
  refine MemLp.of_bound
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
    (max |c₀| |c₁|) (Eventually.of_forall fun x ↦ ?_)
  split_ifs <;> simp [Real.norm_eq_abs]

private noncomputable def stepIooLp (μ : Measure ℝ) [IsFiniteMeasure μ] (c₀ c₁ : ℝ) :
    Lp ℝ 2 μ :=
  (memLp_stepIoo μ c₀ c₁).toLp (fun x ↦ if x < (1 / 2 : ℝ) then c₀ else c₁)

private lemma stepIooLp_ae_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (c₀ c₁ : ℝ) :
    stepIooLp μ c₀ c₁ =ᵐ[μ] fun x ↦ if x < (1 / 2 : ℝ) then c₀ else c₁ :=
  (memLp_stepIoo μ c₀ c₁).coeFn_toLp

private lemma exists_mem_of_ae_of_measure_ne_zero {μ : Measure ℝ} {S : Set ℝ}
    (hS : μ S ≠ 0) {P : ℝ → Prop} (hae : ∀ᵐ x ∂μ, P x) : ∃ x ∈ S, P x := by
  by_contra hnone
  apply hS
  exact measure_mono_null (t := {x | ¬ P x}) (fun x hxS hpx ↦ hnone ⟨x, hxS, hpx⟩) (ae_iff.mp hae)

/-- The Lebesgue Hilbert space `L²((0, 1)) = Lp ℝ 2 (volume.restrict (Ioo 0 1))` is not
finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_L2_Ioo :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
  intro hfinDim
  let I : ℕ → Set ℝ := fun n ↦ Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  have hI_meas : ∀ n, MeasurableSet (I n) := fun n ↦ measurableSet_Ioo
  have hI_sub : ∀ n, I n ⊆ Set.Ioo (0 : ℝ) 1 := fun n x hx ↦
    ⟨lt_trans (by positivity) hx.1,
      lt_of_lt_of_le hx.2 (div_le_one_of_le₀ (by linarith) (by positivity))⟩
  have hI_pos : ∀ n, μ (I n) ≠ 0 := by
    intro n
    rw [Measure.restrict_apply (hI_meas n), Set.inter_eq_left.mpr (hI_sub n), Real.volume_Ioo]
    have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hlt)
  have hI_disj : Pairwise fun m n ↦ Disjoint (I m) (I n) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
      have hmn_nat : m + 1 ≤ n := hlt
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hmn_nat)
      linarith [hxm.1, hxn.2]
    · refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
      have hnm_nat : n + 1 ≤ m := hgt
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hnm_nat)
      linarith [hxn.1, hxm.2]
  let e : ℕ → Lp ℝ 2 μ := fun n ↦
    ((memLp_const (1 : ℝ)).indicator (hI_meas n).nullMeasurableSet).toLp
      (Set.indicator (I n) fun _ ↦ (1 : ℝ))
  have he_ae : ∀ n, e n =ᵐ[μ] Set.indicator (I n) (fun _ ↦ (1 : ℝ)) := fun n ↦
    ((memLp_const (1 : ℝ)).indicator (hI_meas n).nullMeasurableSet).coeFn_toLp
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hae0 : (∑ j ∈ s, c j • e j : Lp ℝ 2 μ) =ᵐ[μ] (0 : Lp ℝ 2 μ) := by rw [hc]
    have hae_fin : ∀ᵐ x ∂μ, ∀ j ∈ s, ((c j • e j : Lp ℝ 2 μ) x) = c j * (e j x) :=
      ae_ball_iff s.countable_toSet |>.mpr fun j _ ↦
        (Lp.coeFn_smul (c j) (e j)).mono fun _ hx ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hx
    have hae_ej : ∀ᵐ x ∂μ, ∀ j ∈ s, e j x = Set.indicator (I j) (fun _ ↦ (1 : ℝ)) x :=
      ae_ball_iff s.countable_toSet |>.mpr fun j _ ↦ he_ae j
    have hae_sum : ∀ᵐ x ∂μ,
        ((∑ j ∈ s, c j • e j : Lp ℝ 2 μ) x) = ∑ j ∈ s, (c j • e j : Lp ℝ 2 μ) x := by
      clear hi hc hae0 hae_fin hae_ej
      induction s using Finset.induction_on with
      | empty => exact (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by simpa [Pi.zero_apply] using hx
      | @insert a t ha iht =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • e a) (∑ j ∈ t, c j • e j), iht] with x hadd ht
        rw [hadd, Pi.add_apply, ht, Finset.sum_insert ha]
    have hae_pt : ∀ᵐ x ∂μ, ∑ j ∈ s, c j * Set.indicator (I j) (fun _ ↦ (1 : ℝ)) x = 0 := by
      filter_upwards [hae0, Lp.coeFn_zero ℝ 2 μ, hae_sum, hae_fin, hae_ej]
        with x h0 hzero hsum hsm hinds
      rw [hsum, hzero, Pi.zero_apply] at h0
      have heq : ∑ j ∈ s, c j * Set.indicator (I j) (fun _ ↦ (1 : ℝ)) x =
          ∑ j ∈ s, (c j • e j : Lp ℝ 2 μ) x := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hsm j hj, hinds j hj]
      linarith [h0]
    obtain ⟨x, hxI, hxsum⟩ := exists_mem_of_ae_of_measure_ne_zero (hI_pos i) hae_pt
    rw [Finset.sum_eq_single i] at hxsum
    · simpa [Set.indicator_of_mem hxI] using hxsum
    · intro j _ hji
      have hnot : x ∉ I j := Set.disjoint_left.mp (hI_disj hji.symm) hxI
      simp [Set.indicator_of_notMem hnot]
    · intro hi'; exact absurd hi hi'
  let k : ℕ := Module.finrank ℝ (Lp ℝ 2 μ) + 1
  have hli_fin : LinearIndependent ℝ (fun i : Fin k ↦ e i.1) :=
    hli.comp Fin.val Fin.val_injective
  have hcard := hli_fin.fintype_card_le_finrank
  simp only [Fintype.card_fin, k] at hcard
  omega

/-- Infinite-dimensional $L^2((0, 1))$ box-projection and fiber-minimizer witness for the active
lower ray `[-9/10, ∞)`: `u₀ = lpBoxProj (-9/10) ⊤ w₁` has active lower region `(0, 1/2)` and
strict interior region `[1/2, 1)`, and `boxFiberMinLp (-9/10) ⊤ u₀ h` matches the exact piecewise
formula `-5` on `(0, 1/2)` and `1` on `[1/2, 1)`, strictly beating `u₀` in `‖· - h‖²`. -/
theorem lpBox_fiber_witness_Ioo :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
    ∃ (u₀ h p : Lp ℝ 2 μ),
      u₀ ∈ lpBoxSet (fun _ ↦ ((-9 / 10 : ℝ) : EReal)) (fun _ ↦ ⊤) μ ∧
      lpBoxProj (fun _ ↦ ((-9 / 10 : ℝ) : EReal)) (fun _ ↦ ⊤) p = u₀ ∧
      p = boxFiberMinLp (fun _ ↦ ((-9 / 10 : ℝ) : EReal)) (fun _ ↦ ⊤) u₀ h ∧
      p ≠ u₀ ∧
      IsMinOn (fun w : Lp ℝ 2 μ ↦ ‖w - h‖ ^ 2)
        (lpBoxFiberSet (fun _ ↦ ((-9 / 10 : ℝ) : EReal)) (fun _ ↦ ⊤) u₀) p ∧
      ‖p - h‖ ^ 2 < ‖u₀ - h‖ ^ 2 := by
  intro μ hfin
  let w₁ : Lp ℝ 2 μ := stepIooLp μ (-2) 1
  let h : Lp ℝ 2 μ := stepIooLp μ (-5) 2
  let l : ℝ → EReal := fun _ ↦ ((-9 / 10 : ℝ) : EReal)
  let u : ℝ → EReal := fun _ ↦ ⊤
  let u₀ : Lp ℝ 2 μ := lpBoxProj l u w₁
  let p : Lp ℝ 2 μ := boxFiberMinLp l u u₀ h
  have hne : (lpBoxSet l u μ).Nonempty :=
    nonempty_lpBoxSet_of_const μ (le_top : ((-9 / 10 : ℝ) : EReal) ≤ ⊤) (EReal.coe_ne_top _)
      top_ne_bot
  have hu₀_mem : u₀ ∈ lpBoxSet l u μ :=
    lpBoxProj_mem aemeasurable_const aemeasurable_const hne w₁
  have hp_proj : lpBoxProj l u p = u₀ :=
    lpBoxProj_boxFiberMinLp aemeasurable_const aemeasurable_const hu₀_mem h
  have hu₀_ae : u₀ =ᵐ[μ] fun x ↦ if x < (1 / 2 : ℝ) then (-9 / 10 : ℝ) else 1 := by
    filter_upwards [lpBoxProj_const_coe_top_ae_eq (-9 / 10 : ℝ) w₁, stepIooLp_ae_eq μ (-2) 1]
      with x hpx hwx
    rw [hpx, hwx]
    split_ifs <;> norm_num
  have hp_ae : p =ᵐ[μ] fun x ↦ if x < (1 / 2 : ℝ) then (-5 : ℝ) else 1 := by
    filter_upwards [boxFiberMinLp_ae_eq aemeasurable_const aemeasurable_const u₀ h, hu₀_ae,
      stepIooLp_ae_eq μ (-5) 2] with x hpx hu₀x hhx
    rw [hpx, hu₀x, hhx]
    split_ifs
    · rw [scalarBoxFiberProj_eq_top]; norm_num
    · rw [scalarBoxFiberProj_lt_top (by norm_num)]
  have hleft_pos : μ (Set.Ioo (0 : ℝ) (1 / 2)) ≠ 0 := by
    have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo_right (by norm_num)
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  have hp_ne : p ≠ u₀ := by
    intro hEq
    have hae : p =ᵐ[μ] u₀ := by rw [hEq]
    have hcontra : ∀ᵐ x ∂μ, (if x < (1 / 2 : ℝ) then (-5 : ℝ) else 1) =
        (if x < (1 / 2 : ℝ) then (-9 / 10 : ℝ) else 1) := by
      filter_upwards [hae, hp_ae, hu₀_ae] with x h1 h2 h3
      rw [← h2, h1, h3]
    obtain ⟨x, hx, hxEq⟩ := exists_mem_of_ae_of_measure_ne_zero hleft_pos hcontra
    have hxlt : x < (1 / 2 : ℝ) := hx.2
    simp only [hxlt, ↓reduceIte] at hxEq
    norm_num at hxEq
  have hlt : ‖p - h‖ ^ 2 < ‖u₀ - h‖ ^ 2 := by
    have hgap := norm_boxFiberMinLp_sub_sq_add_le aemeasurable_const aemeasurable_const hu₀_mem h
      (lpBoxProj_eq_self hu₀_mem)
    change ‖p - h‖ ^ 2 + ‖u₀ - p‖ ^ 2 ≤ ‖u₀ - h‖ ^ 2 at hgap
    have hpos : 0 < ‖u₀ - p‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hp_ne.symm)
    linarith
  exact ⟨u₀, h, p, hu₀_mem, hp_proj, rfl, hp_ne,
    isMinOn_boxFiberMinLp aemeasurable_const aemeasurable_const hu₀_mem h, hlt⟩

/-- Sharpness witness for the omitted resolvent factor `R` on lines 805–813 of the paper:
on `[0, ∞)` in `L²((0, 1))`, with `u₀ = 0`, `ζ̂ ≡ -1`, and `R = 2 • id` so `h = R ζ̂ ≡ -2`,
evaluating `min(ζ̂, 0) = -1` fails `IsMinOn (w ↦ ‖w - R ζ̂‖ ^ 2) {w | lpBoxProj 0 ⊤ w = 0}` because
`boxFiberMinLp 0 ⊤ 0 (R ζ̂) ≡ -2` gives strictly smaller squared distance (`0 < 1`). -/
theorem exists_fiber_omitted_resolvent_not_min_Ioo :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
    ∃ (ζ_hat h cand : Lp ℝ 2 μ),
      h = (2 : ℝ) • ζ_hat ∧
      cand = boxFiberMinLp (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) (0 : Lp ℝ 2 μ) ζ_hat ∧
      lpBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) cand = 0 ∧
      ¬ IsMinOn (fun w : Lp ℝ 2 μ ↦ ‖w - h‖ ^ 2)
        (lpBoxFiberSet (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) 0) cand ∧
      ‖boxFiberMinLp (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) 0 h - h‖ ^ 2 < ‖cand - h‖ ^ 2 := by
  intro μ hfin
  let ζ_hat : Lp ℝ 2 μ := Lp.const 2 μ (-1 : ℝ)
  let h : Lp ℝ 2 μ := (2 : ℝ) • ζ_hat
  let cand : Lp ℝ 2 μ := boxFiberMinLp (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) 0 ζ_hat
  let opt : Lp ℝ 2 μ := boxFiberMinLp (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) 0 h
  have h0_mem : (0 : Lp ℝ 2 μ) ∈ lpBoxSet (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) μ :=
    zero_mem_lpBoxSet (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_top⟩)
  have hcand_proj : lpBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) cand = 0 :=
    lpBoxProj_boxFiberMinLp aemeasurable_const aemeasurable_const h0_mem ζ_hat
  have hopt_proj : lpBoxProj (fun _ ↦ (0 : EReal)) (fun _ ↦ ⊤) opt = 0 :=
    lpBoxProj_boxFiberMinLp aemeasurable_const aemeasurable_const h0_mem h
  have hcand_ae : cand =ᵐ[μ] fun _ ↦ (-1 : ℝ) := by
    filter_upwards [boxFiberMinLp_ae_eq aemeasurable_const aemeasurable_const 0 ζ_hat,
      Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_const 2 μ (-1 : ℝ)] with x hcx h0 h1
    simp only [Pi.zero_apply, Function.const_apply] at h0 h1
    rw [hcx, h0, h1, scalarBoxFiberProj_zero_top]
    norm_num
  have hopt_ae : opt =ᵐ[μ] fun _ ↦ (-2 : ℝ) := by
    filter_upwards [boxFiberMinLp_ae_eq aemeasurable_const aemeasurable_const 0 h,
      Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_smul (2 : ℝ) ζ_hat, Lp.coeFn_const 2 μ (-1 : ℝ)]
      with x hox h0 h2 hc
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply] at h0 h2 hc
    rw [hox, h0, h2, hc, scalarBoxFiberProj_zero_top]
    norm_num
  have hne : opt ≠ cand := by
    intro hEq
    have hae : opt =ᵐ[μ] cand := by rw [hEq]
    have hcontra : ∀ᵐ x ∂μ, (-2 : ℝ) = (-1 : ℝ) := by
      filter_upwards [hae, hopt_ae, hcand_ae] with x h1 h2 h3
      rw [← h2, h1, h3]
    have hmu : μ (Set.Ioo (0 : ℝ) 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
    obtain ⟨_, _, hbad⟩ := exists_mem_of_ae_of_measure_ne_zero hmu hcontra
    norm_num at hbad
  have hlt : ‖opt - h‖ ^ 2 < ‖cand - h‖ ^ 2 := by
    have hgap := norm_boxFiberMinLp_sub_sq_add_le aemeasurable_const aemeasurable_const h0_mem h
      hcand_proj
    change ‖opt - h‖ ^ 2 + ‖cand - opt‖ ^ 2 ≤ ‖cand - h‖ ^ 2 at hgap
    have hpos : 0 < ‖cand - opt‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)
    linarith
  refine ⟨ζ_hat, h, cand, rfl, rfl, hcand_proj, fun hmin ↦ ?_, hlt⟩
  have hle := isMinOn_iff.mp hmin opt hopt_proj
  linarith

end Witnesses

end BoxProjection
