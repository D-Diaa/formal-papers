/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TorusHeatKernel
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Semigroups.Generator.Basic

import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

/-!
# Periodic Heat `C₀`-Semigroup on Rectangular Box Tori

Constructs the rectangular box torus `BoxTorus L := ∀ i, AddCircle (L i)` with canonical quotient
projection `boxProj L : EuclideanSpace ℝ ι → BoxTorus L`, the periodic heat regularization operator
`torusHeatOp L t : C(BoxTorus L, ℝ) →L[ℝ] C(BoxTorus L, ℝ)`, and the strongly continuous
contraction semigroup `torusHeatSemigroupC0 L : ContractionSemigroup C(BoxTorus L, ℝ)`. Establishes
compatibility with `UnitAddTorus.torusHeatKernel` on the unit torus, positivity and comparison
principles, mass conservation on `BoxTorus L` and zero-mean range of the generator, the positive
maximum principle on the generator domain, identification of the generator with the Euclidean
Laplacian `Δ` on `C²` periodic lifts, and concrete 2D eigenmode and sharpness witnesses on `𝕋²`.

## Main declarations

* `PDE.BoxTorus`, `PDE.boxProj`, `PDE.boxProj_def`,
  `PDE.boxProj_apply`, `PDE.continuous_boxProj`, `PDE.surjective_boxProj`,
  `PDE.boxProj_add_period`, `PDE.connectedSpace_boxTorus`,
  `PDE.measure_univ_boxTorus`: rectangular box torus geometry and Haar measure volume.
* `PDE.torusHeatOp`, `PDE.torusHeatOp_coe`, `PDE.torusHeatOp_zero`,
  `PDE.torusHeatOp_nonneg`, `PDE.torusHeatOp_le_const`,
  `PDE.torusHeatOp_const`, `PDE.norm_torusHeatOp_le`,
  `PDE.torusHeatOp_add`, `PDE.torusHeatOp_tendsto_self_norm`,
  `PDE.torusHeatOp_unit_eq_integral_torusHeatKernel`: periodic heat operator API, uniform
  approximate identity, and link to `UnitAddTorus.torusHeatKernel`.
* `PDE.torusHeatSemigroupC0`, `PDE.torusHeatSemigroupC0_apply`,
  `PDE.torusHeatSemigroupC0_realOperator`, `PDE.torusHeatSemigroupC0_nonneg`,
  `PDE.torusHeatSemigroupC0_le_const`, `PDE.const_le_torusHeatSemigroupC0`,
  `PDE.abs_torusHeatSemigroupC0_le_one`, `PDE.torusHeatSemigroupC0_const`:
  contraction `C₀`-semigroup on `C(BoxTorus L, ℝ)`.
* `PDE.integral_torusHeatOp`, `PDE.integral_torusHeatSemigroupC0`,
  `PDE.integral_torusHeatSemigroupC0_generator_eq_zero`,
  `PDE.torusHeatSemigroupC0_generator_apply_nonpos_of_isMax`: mass conservation and
  positive maximum principle on the generator domain.
* `PDE.mem_domain_torusHeatSemigroupC0_of_contDiff`,
  `PDE.torusHeatSemigroupC0_generator_coe_of_contDiff`: `C²` generator compatibility with
  the Euclidean Laplacian `Δ`.
* `PDE.torusCosProd2D`, `PDE.torusCosProd2D_mem_domain`,
  `PDE.torusHeatSemigroupC0_generator_torusCosProd2D`,
  `PDE.torusHeatSemigroupC0_generator_torusCosProd2D_zero`,
  `PDE.torusHeatSemigroupC0_generator_torusCosProd2D_ne_zero`,
  `PDE.torusHeatSemigroupC0_generator_const_one_2D`: concrete 2D eigenmode and sharpness
  witnesses on `BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ))`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology WithLp
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal NNReal

namespace PDE

/-! ### 1. Rectangular Box Tori and Periodic Quotient Projection -/

section BoxTorusGeom

variable {ι : Type*}

/-- The rectangular box torus `∏ i, ℝ / (L i • ℤ)` with coordinate side-lengths `L : ι → ℝ`. When
`L = fun _ ↦ 1`, `BoxTorus L` is definitionally `UnitAddTorus ι`. -/
abbrev BoxTorus (L : ι → ℝ) : Type _ := ∀ i : ι, AddCircle (L i)

/-- Canonical periodic quotient projection from `EuclideanSpace ℝ ι` onto `BoxTorus L`, reducing
the `i`-th coordinate modulo `L i`. -/
def boxProj (L : ι → ℝ) (x : EuclideanSpace ℝ ι) : BoxTorus L :=
  fun i ↦ (x.ofLp i : AddCircle (L i))

/-- Definitional unfolding of `boxProj`. -/
theorem boxProj_def (L : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    boxProj L x = fun i ↦ (x.ofLp i : AddCircle (L i)) := by rfl

@[simp, grind =]
theorem boxProj_apply (L : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    boxProj L x i = (x.ofLp i : AddCircle (L i)) := by rfl

@[simp]
theorem boxProj_zero (L : ι → ℝ) : boxProj L 0 = 0 := by ext i; simp

theorem boxProj_add (L : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    boxProj L (x + y) = boxProj L x + boxProj L y := by ext i; simp

theorem boxProj_neg (L : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    boxProj L (-x) = -boxProj L x := by ext i; simp

theorem boxProj_sub (L : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    boxProj L (x - y) = boxProj L x - boxProj L y := by ext i; simp

private def boxProjAddHom (L : ι → ℝ) : EuclideanSpace ℝ ι →+ BoxTorus L where
  toFun := boxProj L
  map_zero' := boxProj_zero L
  map_add' := boxProj_add L

/-- The periodic quotient projection `boxProj L` is continuous. -/
theorem continuous_boxProj (L : ι → ℝ) : Continuous (boxProj L) :=
  continuous_pi fun i ↦ continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

private lemma isOpenQuotientMap_boxProj (L : ι → ℝ) : IsOpenQuotientMap (boxProj L) := by
  have hq : IsOpenQuotientMap (fun u : ι → ℝ ↦ (fun i ↦ (u i : AddCircle (L i)) : BoxTorus L)) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  exact hq.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toHomeomorph.isOpenQuotientMap

/-- Every point of `BoxTorus L` lifts to a point of `EuclideanSpace ℝ ι`. -/
theorem surjective_boxProj (L : ι → ℝ) : Function.Surjective (boxProj L) := fun z ↦
  ⟨toLp 2 (fun i ↦ Quotient.out (z i)), by ext i; exact Quotient.out_eq (z i)⟩

/-- Shifting `x` by an integer multiple `(m i : ℝ) * L i` in each coordinate preserves its image
in `BoxTorus L`. -/
@[simp]
theorem boxProj_add_period (L : ι → ℝ) (x : EuclideanSpace ℝ ι) (m : ι → ℤ) :
    boxProj L (x + toLp 2 (fun i ↦ (m i : ℝ) * L i)) = boxProj L x := by
  ext i
  simp only [boxProj_apply, PiLp.add_apply]
  change ((x.ofLp i + (m i : ℝ) * L i : ℝ) : AddCircle (L i)) = (x.ofLp i : AddCircle (L i))
  rw [show (m i : ℝ) * L i = m i • L i by rw [zsmul_eq_mul]]
  exact QuotientAddGroup.mk_add_of_mem (x.ofLp i) (AddSubgroup.zsmul_mem_zmultiples (L i) (m i))

private lemma boxProj_eq_boxProj_iff {L : ι → ℝ} {x y : EuclideanSpace ℝ ι} :
    boxProj L x = boxProj L y ↔ ∃ m : ι → ℤ, y = x + toLp 2 (fun i ↦ (m i : ℝ) * L i) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose m hm using fun i ↦ AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq_iff_sub_mem.1 (congr_fun h i).symm)
    refine ⟨m, PiLp.ext fun i ↦ ?_⟩
    have hi := hm i
    rw [zsmul_eq_mul] at hi
    simp only [PiLp.add_apply]
    change y.ofLp i = x.ofLp i + (m i : ℝ) * L i
    linarith
  · rintro ⟨m, rfl⟩
    exact (boxProj_add_period L x m).symm

private lemma exists_descend_of_periodic (L : ι → ℝ) {E : Type*} [TopologicalSpace E]
    {Φ : EuclideanSpace ℝ ι → E} (hΦ : Continuous Φ)
    (hper : ∀ m : ι → ℤ, Function.Periodic Φ (toLp 2 (fun i ↦ (m i : ℝ) * L i))) :
    ∃ φ : C(BoxTorus L, E), ∀ x : EuclideanSpace ℝ ι, φ (boxProj L x) = Φ x := by
  have hq := (isOpenQuotientMap_boxProj L).isQuotientMap
  have hfac : Function.FactorsThrough Φ (boxProj L) := fun x y hxy ↦ by
    obtain ⟨m, rfl⟩ := boxProj_eq_boxProj_iff.1 hxy
    exact (hper m x).symm
  exact ⟨hq.lift (f := ⟨boxProj L, continuous_boxProj L⟩) ⟨Φ, hΦ⟩ hfac, fun x ↦
    DFunLike.congr_fun (hq.lift_comp (f := ⟨boxProj L, continuous_boxProj L⟩) ⟨Φ, hΦ⟩ hfac) x⟩

private lemma exists_norm_le_of_periodic (L : ι → ℝ) [∀ i, Fact (0 < L i)]
    {E : Type*} [NormedAddCommGroup E] {Φ : EuclideanSpace ℝ ι → E} (hΦ : Continuous Φ)
    (hper : ∀ m : ι → ℤ, Function.Periodic Φ (toLp 2 (fun i ↦ (m i : ℝ) * L i))) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ ι, ‖Φ x‖ ≤ M := by
  obtain ⟨φ, hφ⟩ := exists_descend_of_periodic L hΦ hper
  exact ⟨‖φ‖, fun x ↦ by rw [← hφ x]; exact φ.norm_coe_le_norm (boxProj L x)⟩

private lemma uniformContinuous_boxProj [Finite ι] (L : ι → ℝ) : UniformContinuous (boxProj L) := by
  let _ := Fintype.ofFinite ι
  exact (boxProjAddHom L).uniformContinuous_of_continuousAt_zero (continuous_boxProj L).continuousAt

/-- Every rectangular box torus `BoxTorus L` is a connected topological space. -/
theorem connectedSpace_boxTorus (L : ι → ℝ) : ConnectedSpace (BoxTorus L) := inferInstance

end BoxTorusGeom

section BoxTorusFintype

variable {ι : Type*} [Fintype ι]

private lemma integral_heatKernel_shift_boxProj (L : ι → ℝ) {t : ℝ} (g : C(BoxTorus L, ℝ))
    (x : EuclideanSpace ℝ ι) :
    (∫ w : EuclideanSpace ℝ ι, TauCeti.heatKernel t w * g (boxProj L x - boxProj L w)) =
      (TauCeti.heatKernel t ⋆ fun w : EuclideanSpace ℝ ι ↦ g (boxProj L w)) x := by
  simp_rw [← boxProj_sub L x, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- Total Haar-Lebesgue volume of `BoxTorus L` with positive side-lengths `L i > 0`:
`(volume (Set.univ : Set (BoxTorus L))).toReal = ∏ i, L i`. -/
theorem measure_univ_boxTorus (L : ι → ℝ) [∀ i, Fact (0 < L i)] :
    (volume (Set.univ : Set (BoxTorus L))).toReal = ∏ i, L i := by
  rw [volume_pi, Measure.pi_univ, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AddCircle.measure_univ, ENNReal.toReal_ofReal (Fact.out (p := 0 < L i)).le]

end BoxTorusFintype

/-! ### 2. Periodic Heat Operator `torusHeatOp` and Link to `torusHeatKernel` -/

section TorusHeatOp

variable {ι : Type*} [Fintype ι] (L : ι → ℝ) [∀ i, Fact (0 < L i)]

private lemma integrable_heatKernel_mul_shift {t : ℝ} (ht : 0 < t) (g : C(BoxTorus L, ℝ))
    (z : BoxTorus L) :
    Integrable fun w : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel t w * g (z - boxProj L w) :=
  ((TauCeti.integrable_heatKernel ht).mul_const ‖g‖).mono'
    (((TauCeti.contDiff_heatKernel t (k := 0)).continuous.mul
      (g.continuous.comp (continuous_const.sub (continuous_boxProj L)))).aestronglyMeasurable)
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht w), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (TauCeti.heatKernel_pos ht w).le)

private lemma continuous_torusHeatOp_aux (t : ℝ) (g : C(BoxTorus L, ℝ)) :
    Continuous fun z : BoxTorus L ↦
      if t ≤ 0 then g z
      else ∫ w : EuclideanSpace ℝ ι, TauCeti.heatKernel t w * g (z - boxProj L w) := by
  rcases le_or_gt t 0 with ht | ht
  · simpa only [ite_eq_left ht] using g.continuous
  · simp_rw [ite_eq_right (not_le.2 ht)]
    refine (isOpenQuotientMap_boxProj L).isQuotientMap.continuous_iff.2 ?_
    change Continuous fun x : EuclideanSpace ℝ ι ↦
      ∫ w : EuclideanSpace ℝ ι, TauCeti.heatKernel t w * g (boxProj L x - boxProj L w)
    simp_rw [integral_heatKernel_shift_boxProj]
    exact (TauCeti.contDiff_heatKernel_convolution ht
      (ae_of_all _ fun y ↦ g.norm_coe_le_norm (boxProj L y))).continuous

private lemma abs_torusHeatOp_aux_le (t : ℝ) (g : C(BoxTorus L, ℝ)) (z : BoxTorus L) :
    |if t ≤ 0 then g z
      else ∫ w : EuclideanSpace ℝ ι, TauCeti.heatKernel t w * g (z - boxProj L w)| ≤ ‖g‖ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ite_eq_left ht, ← Real.norm_eq_abs]
    exact g.norm_coe_le_norm z
  · obtain ⟨x, rfl⟩ := surjective_boxProj L z
    rw [ite_eq_right (not_le.2 ht), integral_heatKernel_shift_boxProj, ← Real.norm_eq_abs]
    exact TauCeti.norm_heatKernel_convolution_le ht
      (ae_of_all _ fun y ↦ g.norm_coe_le_norm (boxProj L y)) x

/-- The **periodic heat regularization operator** on `C(BoxTorus L, ℝ)` at real time `t`: acts as
the identity for `t ≤ 0`, and for `t > 0` sends `g` to the unique continuous function on
`BoxTorus L` whose lift along `boxProj L` equals the Euclidean heat convolution
`TauCeti.heatKernel t ⋆ (g ∘ boxProj L)`. -/
def torusHeatOp (t : ℝ) : C(BoxTorus L, ℝ) →L[ℝ] C(BoxTorus L, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun z ↦ if t ≤ 0 then g z
          else ∫ w : EuclideanSpace ℝ ι, TauCeti.heatKernel t w * g (z - boxProj L w),
         continuous_torusHeatOp_aux L t g⟩
      map_add' := fun g h ↦ by
        ext z
        rcases le_or_gt t 0 with ht | ht
        · simp [ht]
        · simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ite_eq_right (not_le.2 ht),
            mul_add]
          exact integral_add (integrable_heatKernel_mul_shift L ht g z)
            (integrable_heatKernel_mul_shift L ht h z)
      map_smul' := fun c g ↦ by
        ext z
        rcases le_or_gt t 0 with ht | ht
        · simp [ht]
        · simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
            ite_eq_right (not_le.2 ht)]
          simp_rw [mul_left_comm (TauCeti.heatKernel t _) c, integral_const_mul] }
    1 fun g ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg g)).2 fun z ↦ by
        simpa [Real.norm_eq_abs] using abs_torusHeatOp_aux_le L t g z

/-- Pointwise evaluation formula for `torusHeatOp`. -/
theorem torusHeatOp_def (t : ℝ) (g : C(BoxTorus L, ℝ)) (z : BoxTorus L) :
    torusHeatOp L t g z =
      if t ≤ 0 then g z
      else ∫ w : EuclideanSpace ℝ ι, TauCeti.heatKernel t w * g (z - boxProj L w) := by rfl

/-- For `t > 0`, `torusHeatOp L t g` evaluates directly as the Gaussian integral against shifted
evaluations on `BoxTorus L`. -/
theorem torusHeatOp_apply_of_pos {t : ℝ} (ht : 0 < t) (g : C(BoxTorus L, ℝ)) (z : BoxTorus L) :
    torusHeatOp L t g z =
      ∫ w : EuclideanSpace ℝ ι, TauCeti.heatKernel t w * g (z - boxProj L w) :=
  ite_eq_right (not_le.2 ht)

/-- For `t ≤ 0`, `torusHeatOp L t` is the identity operator on `C(BoxTorus L, ℝ)`. -/
theorem torusHeatOp_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    torusHeatOp L t = ContinuousLinearMap.id ℝ C(BoxTorus L, ℝ) := by
  ext g z; exact ite_eq_left ht

/-- At time `t = 0`, `torusHeatOp L 0` is the identity operator on `C(BoxTorus L, ℝ)`. -/
@[simp]
theorem torusHeatOp_zero : torusHeatOp L 0 = ContinuousLinearMap.id ℝ C(BoxTorus L, ℝ) :=
  torusHeatOp_of_nonpos L le_rfl

/-- Lift identity: for `t > 0`, composing `torusHeatOp L t g` with `boxProj L` recovers the
Euclidean heat convolution `TauCeti.heatKernel t ⋆ (g ∘ boxProj L)`. -/
theorem torusHeatOp_coe {t : ℝ} (ht : 0 < t) (g : C(BoxTorus L, ℝ)) (x : EuclideanSpace ℝ ι) :
    torusHeatOp L t g (boxProj L x) =
      (TauCeti.heatKernel t ⋆ fun w : EuclideanSpace ℝ ι ↦ g (boxProj L w)) x := by
  rw [torusHeatOp_apply_of_pos L ht, integral_heatKernel_shift_boxProj]

/-- Uniqueness characterization: for `t > 0`, `torusHeatOp L t g` is the unique continuous function
on `BoxTorus L` whose composition with `boxProj L` equals
`TauCeti.heatKernel t ⋆ (g ∘ boxProj L)`. -/
theorem torusHeatOp_eq_of_comp_boxProj {t : ℝ} (ht : 0 < t) {g h : C(BoxTorus L, ℝ)}
    (hh : ∀ x : EuclideanSpace ℝ ι,
      h (boxProj L x) = (TauCeti.heatKernel t ⋆ fun w : EuclideanSpace ℝ ι ↦ g (boxProj L w)) x) :
    h = torusHeatOp L t g := by
  ext z; obtain ⟨x, rfl⟩ := surjective_boxProj L z; rw [hh x, torusHeatOp_coe L ht]

/-- Positivity preservation: if `0 ≤ g z` for all `z`, then `0 ≤ torusHeatOp L t g z` for all
`z`. -/
theorem torusHeatOp_nonneg (t : ℝ) {g : C(BoxTorus L, ℝ)} (hg : ∀ z, 0 ≤ g z) (z : BoxTorus L) :
    0 ≤ torusHeatOp L t g z := by
  rcases le_or_gt t 0 with ht | ht
  · rw [torusHeatOp_of_nonpos L ht, ContinuousLinearMap.id_apply]; exact hg z
  · rw [torusHeatOp_apply_of_pos L ht]
    exact integral_nonneg fun w ↦ mul_nonneg (TauCeti.heatKernel_pos ht w).le (hg _)

/-- Preservation of constant functions: `torusHeatOp L t` fixes every constant map. -/
@[simp]
theorem torusHeatOp_const (t : ℝ) (c : ℝ) :
    torusHeatOp L t (ContinuousMap.const (BoxTorus L) c) = ContinuousMap.const (BoxTorus L) c := by
  ext z
  rcases le_or_gt t 0 with ht | ht
  · simp [torusHeatOp_of_nonpos L ht]
  · rw [torusHeatOp_apply_of_pos L ht]
    simp only [ContinuousMap.const_apply, integral_mul_const, TauCeti.integral_heatKernel ht,
      one_mul]

/-- Upper comparison with constants: if `g ≤ c` everywhere on `BoxTorus L`, then
`torusHeatOp L t g ≤ c` everywhere on `BoxTorus L`. -/
theorem torusHeatOp_le_const (t : ℝ) {g : C(BoxTorus L, ℝ)} {c : ℝ} (hg : ∀ z, g z ≤ c)
    (z : BoxTorus L) : torusHeatOp L t g z ≤ c := by
  have hnn := torusHeatOp_nonneg L t (g := ContinuousMap.const (BoxTorus L) c - g)
    (fun y ↦ sub_nonneg.2 (hg y)) z
  rw [map_sub, torusHeatOp_const, ContinuousMap.sub_apply, ContinuousMap.const_apply] at hnn
  linarith

/-- Lower comparison with constants: if `c ≤ g` everywhere on `BoxTorus L`, then
`c ≤ torusHeatOp L t g` everywhere on `BoxTorus L`. -/
theorem const_le_torusHeatOp (t : ℝ) {g : C(BoxTorus L, ℝ)} {c : ℝ} (hg : ∀ z, c ≤ g z)
    (z : BoxTorus L) : c ≤ torusHeatOp L t g z := by
  simpa only [map_neg, ContinuousMap.neg_apply, neg_le_neg_iff] using
    torusHeatOp_le_const L t (g := -g) (c := -c) (fun y ↦ neg_le_neg (hg y)) z

/-- Supremum-norm contraction of `torusHeatOp L t`: `‖torusHeatOp L t‖ ≤ 1`. -/
theorem norm_torusHeatOp_le (t : ℝ) : ‖torusHeatOp L t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise supremum-norm bound: `‖torusHeatOp L t g‖ ≤ ‖g‖`. -/
theorem norm_torusHeatOp_apply_le (t : ℝ) (g : C(BoxTorus L, ℝ)) :
    ‖torusHeatOp L t g‖ ≤ ‖g‖ := by
  simpa only [one_mul] using (torusHeatOp L t).le_of_opNorm_le (norm_torusHeatOp_le L t) g

/-- Semigroup law for `torusHeatOp` at nonnegative times:
`torusHeatOp L (s + t) = (torusHeatOp L s).comp (torusHeatOp L t)`. -/
theorem torusHeatOp_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    torusHeatOp L (s + t) = (torusHeatOp L s).comp (torusHeatOp L t) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  rcases ht.eq_or_lt with rfl | ht
  · simp
  ext g z
  obtain ⟨x, rfl⟩ := surjective_boxProj L z
  simp only [ContinuousLinearMap.comp_apply]
  rw [torusHeatOp_coe L (add_pos hs ht), torusHeatOp_coe L hs]
  have hinner : (fun w : EuclideanSpace ℝ ι ↦ torusHeatOp L t g (boxProj L w)) =
      TauCeti.heatKernel t ⋆ fun w : EuclideanSpace ℝ ι ↦ g (boxProj L w) :=
    funext fun w ↦ torusHeatOp_coe L ht g w
  rw [hinner, ← TauCeti.heatKernel_convolution_heatKernel hs ht]
  exact congrFun (convolution_assoc_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b c ↦ mul_smul a b c)
    (TauCeti.integrable_heatKernel hs) (TauCeti.integrable_heatKernel ht)
    (g.continuous.comp (continuous_boxProj L)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ g.norm_coe_le_norm (boxProj L w))) x

/-- **Strong continuity in supremum norm**: for every `g : C(BoxTorus L, ℝ)`,
`torusHeatOp L t g → g` in `C(BoxTorus L, ℝ)` as `t → 0⁺`. -/
theorem torusHeatOp_tendsto_self_norm (g : C(BoxTorus L, ℝ)) :
    Tendsto (fun t : ℝ ↦ torusHeatOp L t g) (𝓝[>] 0) (𝓝 g) := by
  set glift : EuclideanSpace ℝ ι →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w ↦ g (boxProj L w)) (g.continuous.comp (continuous_boxProj L)) ‖g‖
      (fun w ↦ g.norm_coe_le_norm (boxProj L w))
  have huc : UniformContinuous glift :=
    (CompactSpace.uniformContinuous_of_continuous g.continuous).comp
      (uniformContinuous_boxProj L)
  have hunif := TauCeti.tendstoUniformly_heatKernel_convolution glift huc
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  rw [Metric.tendstoUniformly_iff] at hunif
  filter_upwards [hunif (ε / 2) (half_pos hε), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun z ↦ ?_)
    (half_lt_self hε)
  obtain ⟨x, rfl⟩ := surjective_boxProj L z
  rw [ContinuousMap.sub_apply, torusHeatOp_coe L ht0, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
  exact (ht x).le

end TorusHeatOp

/-- Compatibility with `UnitAddTorus.torusHeatKernel`: on the `n`-dimensional unit torus
`BoxTorus (fun _ : Fin n ↦ (1 : ℝ)) = UnitAddTorus (Fin n)` at time `t > 0`, `torusHeatOp` is
convolution against the periodized heat kernel `UnitAddTorus.torusHeatKernel n t`. -/
theorem torusHeatOp_unit_eq_integral_torusHeatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (g : C(UnitAddTorus (Fin n), ℝ)) (z : UnitAddTorus (Fin n)) :
    torusHeatOp (fun _ : Fin n ↦ (1 : ℝ)) t g z =
      ∫ y : UnitAddTorus (Fin n), UnitAddTorus.torusHeatKernel n t (z - y) * g y := by
  obtain ⟨x, rfl⟩ := surjective_boxProj (fun _ : Fin n ↦ (1 : ℝ)) z
  rw [torusHeatOp_coe (fun _ : Fin n ↦ (1 : ℝ)) ht g x]
  exact (UnitAddTorus.torusHeatKernel_conv_eq_heatKernel_conv ht g.continuous x).symm

/-! ### 3. Strongly Continuous Contraction Semigroup `torusHeatSemigroupC0` -/

section ContractionSemigroup

variable {ι : Type*} [Fintype ι] (L : ι → ℝ) [∀ i, Fact (0 < L i)]

/-- The **periodic heat semigroup** on `C(BoxTorus L, ℝ)`, bundled as a strongly continuous
contraction semigroup (`TauCeti.Semigroups.ContractionSemigroup`). -/
def torusHeatSemigroupC0 : TauCeti.Semigroups.ContractionSemigroup C(BoxTorus L, ℝ) where
  toFun t := torusHeatOp L t
  map_zero' := by simp
  map_add' s t := by rw [NNReal.coe_add]; exact torusHeatOp_add L s.coe_nonneg t.coe_nonneg
  continuousAt_zero' g := by
    rw [ContinuousAt, NNReal.coe_zero, torusHeatOp_zero, ContinuousLinearMap.id_apply,
      ← nhdsNE_sup_pure]
    refine Tendsto.sup ?_ (tendsto_pure_left.2 fun s hs ↦ by simpa using mem_of_mem_nhds hs)
    have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousWithinAt.tendsto.mono_right
        (by rw [NNReal.coe_zero]),
        eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ mem_Ioi.2 (by positivity)⟩
    exact (torusHeatOp_tendsto_self_norm L g).comp hcoe
  contracting t := norm_torusHeatOp_le L t

@[simp, grind =]
theorem torusHeatSemigroupC0_apply (t : ℝ≥0) :
    torusHeatSemigroupC0 L t = torusHeatOp L t := by rfl

/-- The real-time extension `realOperator` of `torusHeatSemigroupC0 L` agrees with `torusHeatOp L`
at every `t : ℝ`. -/
@[simp]
theorem torusHeatSemigroupC0_realOperator (t : ℝ) :
    (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.realOperator t = torusHeatOp L t := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    torusHeatSemigroupC0_apply]
  rcases le_or_gt t 0 with ht | ht
  · rw [Real.toNNReal_of_nonpos ht, NNReal.coe_zero, torusHeatOp_zero, torusHeatOp_of_nonpos L ht]
  · rw [Real.coe_toNNReal t ht.le]

/-- Positivity preservation for `torusHeatSemigroupC0`. -/
theorem torusHeatSemigroupC0_nonneg (t : ℝ≥0) {g : C(BoxTorus L, ℝ)} (hg : ∀ z, 0 ≤ g z)
    (z : BoxTorus L) : 0 ≤ torusHeatSemigroupC0 L t g z :=
  torusHeatOp_nonneg L t hg z

/-- Upper constant comparison for `torusHeatSemigroupC0`. -/
theorem torusHeatSemigroupC0_le_const (t : ℝ≥0) {g : C(BoxTorus L, ℝ)} {c : ℝ}
    (hg : ∀ z, g z ≤ c) (z : BoxTorus L) : torusHeatSemigroupC0 L t g z ≤ c :=
  torusHeatOp_le_const L t hg z

/-- Lower constant comparison for `torusHeatSemigroupC0`. -/
theorem const_le_torusHeatSemigroupC0 (t : ℝ≥0) {g : C(BoxTorus L, ℝ)} {c : ℝ}
    (hg : ∀ z, c ≤ g z) (z : BoxTorus L) : c ≤ torusHeatSemigroupC0 L t g z :=
  const_le_torusHeatOp L t hg z

/-- Pointwise unit-box bound: if `|g z| ≤ 1` for all `z`, then `|torusHeatSemigroupC0 L t g z| ≤ 1`
for all `t` and `z`. -/
theorem abs_torusHeatSemigroupC0_le_one (t : ℝ≥0) {g : C(BoxTorus L, ℝ)}
    (hg : ∀ z, |g z| ≤ 1) (z : BoxTorus L) : |torusHeatSemigroupC0 L t g z| ≤ 1 :=
  abs_le.2 ⟨const_le_torusHeatSemigroupC0 L t (fun y ↦ (abs_le.1 (hg y)).1) z,
    torusHeatSemigroupC0_le_const L t (fun y ↦ (abs_le.1 (hg y)).2) z⟩

/-- Constant functions are fixed points of `torusHeatSemigroupC0`. -/
theorem torusHeatSemigroupC0_const (t : ℝ≥0) (c : ℝ) :
    torusHeatSemigroupC0 L t (ContinuousMap.const (BoxTorus L) c) =
      ContinuousMap.const (BoxTorus L) c :=
  torusHeatOp_const L t c

/-! ### 4. Mass Conservation and Positive Maximum Principle -/

/-- **Mass conservation for `torusHeatOp`**: `∫ z, torusHeatOp L t g z = ∫ z, g z` for all `t : ℝ`
and `g : C(BoxTorus L, ℝ)`. -/
theorem integral_torusHeatOp (t : ℝ) (g : C(BoxTorus L, ℝ)) :
    (∫ z : BoxTorus L, torusHeatOp L t g z) = ∫ z : BoxTorus L, g z := by
  rcases le_or_gt t 0 with ht | ht
  · simp [torusHeatOp_of_nonpos L ht]
  · simp_rw [torusHeatOp_apply_of_pos L ht]
    have hprod : Integrable
        (Function.uncurry fun (w : EuclideanSpace ℝ ι) (z : BoxTorus L) ↦
          TauCeti.heatKernel t w * g (z - boxProj L w))
        ((volume : Measure (EuclideanSpace ℝ ι)).prod (volume : Measure (BoxTorus L))) := by
      refine ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι) ht).mul_prod
        (integrable_const (μ := (volume : Measure (BoxTorus L))) ‖g‖)).mono' ?_ ?_
      · exact (((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp continuous_fst).mul
          (g.continuous.comp (continuous_snd.sub
            ((continuous_boxProj L).comp continuous_fst)))).aestronglyMeasurable
      · refine ae_of_all _ fun p ↦ ?_
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht p.1),
          ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (TauCeti.heatKernel_pos ht p.1).le
    rw [(integral_integral_swap hprod).symm]
    calc ∫ w : EuclideanSpace ℝ ι, ∫ z : BoxTorus L, TauCeti.heatKernel t w * g (z - boxProj L w)
        = ∫ w : EuclideanSpace ℝ ι, TauCeti.heatKernel t w * ∫ z : BoxTorus L, g z := by
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only
          rw [integral_const_mul, integral_sub_right_eq_self (fun z : BoxTorus L ↦ g z)]
      _ = ∫ z : BoxTorus L, g z := by
          rw [integral_mul_const, TauCeti.integral_heatKernel ht, one_mul]

/-- **Mass conservation for `torusHeatSemigroupC0`**: `∫ z, torusHeatSemigroupC0 L t g z = ∫ z, g z`
for all `t : ℝ≥0` and `g : C(BoxTorus L, ℝ)`. -/
theorem integral_torusHeatSemigroupC0 (t : ℝ≥0) (g : C(BoxTorus L, ℝ)) :
    (∫ z : BoxTorus L, torusHeatSemigroupC0 L t g z) = ∫ z : BoxTorus L, g z :=
  integral_torusHeatOp L t g

private lemma tendsto_integral_of_tendsto_continuousMap {α : Type*} {l : Filter α}
    {F : α → C(BoxTorus L, ℝ)} {h : C(BoxTorus L, ℝ)} (hF : Tendsto F l (𝓝 h)) :
    Tendsto (fun a ↦ ∫ z : BoxTorus L, F a z) l (𝓝 (∫ z : BoxTorus L, h z)) := by
  set V : ℝ := (volume (Set.univ : Set (BoxTorus L))).toReal
  have hzero : Tendsto (fun a ↦ V * ‖F a - h‖) l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 hF).const_mul V
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with a ha
  have hintF : Integrable (F a) :=
    (F a).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hinth : Integrable h :=
    h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub hintF hinth, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt ?_ ha
  calc ‖∫ z : BoxTorus L, (F a z - h z)‖
      ≤ ∫ z : BoxTorus L, ‖(F a - h) z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _z : BoxTorus L, ‖F a - h‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun z ↦ (F a - h).norm_coe_le_norm z)
    _ = V * ‖F a - h‖ := by
        rw [integral_const, smul_eq_mul]
        rfl

private lemma mem_domain_of_mem_generator_domain {f : C(BoxTorus L, ℝ)}
    (hf : f ∈ ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator).domain) :
    f ∈ (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.domain :=
  (congrArg (f ∈ ·) (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator_domain).mp hf

private lemma mem_generator_domain_of_mem_domain {f : C(BoxTorus L, ℝ)}
    (hf : f ∈ (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.domain) :
    f ∈ ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator).domain :=
  (congrArg (f ∈ ·) (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator_domain).mpr hf

private lemma generator_tendsto_apply_domain
    (u : ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator).domain) :
    Tendsto
      (fun t : ℝ ↦ (1 / t) • (torusHeatOp L t (u : C(BoxTorus L, ℝ)) - (u : C(BoxTorus L, ℝ))))
      (𝓝[>] 0)
      (𝓝 ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator u)) := by
  have hu := mem_domain_of_mem_generator_domain L u.2
  have h := (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator_tendsto ⟨u.1, hu⟩
  have hsub : (⟨u.1, mem_generator_domain_of_mem_domain L hu⟩ :
      ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator).domain) = u :=
    Subtype.ext rfl
  rw [hsub] at h
  exact h.congr fun t ↦ by simp only [torusHeatSemigroupC0_realOperator]

/-- **Zero-mean property of the periodic heat generator**: for every `u` in the generator domain of
`torusHeatSemigroupC0 L`, `∫ z, generator u z = 0`. -/
theorem integral_torusHeatSemigroupC0_generator_eq_zero
    (u : ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator).domain) :
    ∫ z : BoxTorus L, (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator u z = 0 := by
  have hlim := tendsto_integral_of_tendsto_continuousMap L (generator_tendsto_apply_domain L u)
  have hzero : ∀ t : ℝ,
      (∫ z : BoxTorus L, ((1 / t) • (torusHeatOp L t (u : C(BoxTorus L, ℝ)) - u)) z) = 0 := by
    intro t
    have hint1 : Integrable (torusHeatOp L t (u : C(BoxTorus L, ℝ))) :=
      (torusHeatOp L t u).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint2 : Integrable (u : C(BoxTorus L, ℝ)) :=
      (u : C(BoxTorus L, ℝ)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
    rw [integral_const_mul, integral_sub hint1 hint2, integral_torusHeatOp L t, sub_self, mul_zero]
  exact tendsto_nhds_unique hlim (by simp_rw [hzero]; exact tendsto_const_nhds)

/-- **Positive maximum principle (PMP) for the periodic heat generator**: if `u` in the generator
domain attains its global maximum on `BoxTorus L` at `z₀`, then `(generator u) z₀ ≤ 0`. -/
theorem torusHeatSemigroupC0_generator_apply_nonpos_of_isMax
    {u : ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator).domain}
    {z₀ : BoxTorus L}
    (hmax : ∀ z : BoxTorus L, (u : C(BoxTorus L, ℝ)) z ≤ (u : C(BoxTorus L, ℝ)) z₀) :
    (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator u z₀ ≤ 0 := by
  have heval := ((ContinuousMap.evalCLM ℝ z₀).continuous.tendsto _).comp
    (generator_tendsto_apply_domain L u)
  refine le_of_tendsto heval
    (eventually_mem_nhdsWithin.mono fun (t : ℝ) (ht : (0 : ℝ) < t) ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.2 (torusHeatOp_le_const L t hmax z₀))

/-- Dual minimum principle for the periodic heat generator: if `u` in the generator domain attains
its global minimum on `BoxTorus L` at `z₀`, then `0 ≤ (generator u) z₀`. -/
theorem torusHeatSemigroupC0_generator_apply_nonneg_of_isMin
    {u : (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator.domain} {z₀ : BoxTorus L}
    (hmin : ∀ z : BoxTorus L, (u : C(BoxTorus L, ℝ)) z₀ ≤ (u : C(BoxTorus L, ℝ)) z) :
    0 ≤ (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator u z₀ := by
  have hmax : ∀ z : BoxTorus L, ((-u :
      (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator.domain) :
      C(BoxTorus L, ℝ)) z ≤ ((-u : _) : C(BoxTorus L, ℝ)) z₀ := fun z ↦
    neg_le_neg (hmin z)
  have h := torusHeatSemigroupC0_generator_apply_nonpos_of_isMax L (u := -u) hmax
  rw [LinearPMap.map_neg, ContinuousMap.neg_apply, Left.neg_nonpos_iff] at h
  exact h

/-! ### 5. `C²` Generator Compatibility with the Euclidean Laplacian -/

private lemma tendsto_quot_const (c : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 / t) •
      ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.realOperator t
        (ContinuousMap.const (BoxTorus L) c) - ContinuousMap.const (BoxTorus L) c))
      (𝓝[>] 0) (𝓝 0) := by
  have hzero : (fun t : ℝ ↦ (1 / t) •
      ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.realOperator t
        (ContinuousMap.const (BoxTorus L) c) - ContinuousMap.const (BoxTorus L) c)) =
      fun _ ↦ 0 := by ext t z; simp
  rw [hzero]; exact tendsto_const_nhds

/-- Every constant function on `BoxTorus L` belongs to the generator domain of
`torusHeatSemigroupC0 L`. -/
theorem const_mem_domain_torusHeatSemigroupC0 (c : ℝ) :
    ContinuousMap.const (BoxTorus L) c ∈
      (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.domain :=
  ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.mem_domain_iff_tendsto _).2
    ⟨0, tendsto_quot_const L c⟩

/-- The generator of `torusHeatSemigroupC0 L` vanishes on every constant function. -/
@[simp]
theorem torusHeatSemigroupC0_generator_const (c : ℝ) :
    (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator
      ⟨ContinuousMap.const (BoxTorus L) c, by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
        exact const_mem_domain_torusHeatSemigroupC0 L c⟩ = 0 :=
  (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator_eq_of_tendsto
    (const_mem_domain_torusHeatSemigroupC0 L c) (tendsto_quot_const L c)

private lemma exists_laplacian_descend_and_bounds {u : C(BoxTorus L, ℝ)}
    (hu : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ u (boxProj L x))) :
    (∃ M₁ : ℝ, ∀ x : EuclideanSpace ℝ ι,
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ u (boxProj L y)) x‖ ≤ M₁) ∧
    (∃ M₂ : ℝ, ∀ x : EuclideanSpace ℝ ι,
      ‖fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ u (boxProj L y))) x‖ ≤ M₂) ∧
    ∃ v : C(BoxTorus L, ℝ), ∀ x : EuclideanSpace ℝ ι,
      v (boxProj L x) = Δ (fun y : EuclideanSpace ℝ ι ↦ u (boxProj L y)) x := by
  set U : EuclideanSpace ℝ ι → ℝ := fun x ↦ u (boxProj L x)
  have hper : ∀ m : ι → ℤ, Function.Periodic U (toLp 2 (fun i ↦ (m i : ℝ) * L i)) :=
    fun m x ↦ by dsimp only [U]; rw [boxProj_add_period]
  have hM₁ := exists_norm_le_of_periodic L (hu.continuous_fderiv (by norm_num))
    fun m ↦ (hper m).fderiv
  have hM₂ := exists_norm_le_of_periodic L
    ((hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
    fun m ↦ (hper m).fderiv.fderiv
  have hv := exists_descend_of_periodic L hu.continuous_laplacian fun m x ↦ by
    simp only [TauCeti.laplacian_eq_traceL, (hper m).fderiv.fderiv x]
  exact ⟨hM₁, hM₂, hv⟩

private lemma continuous_torusHeatOp_eval (f : C(BoxTorus L, ℝ)) (z : BoxTorus L) :
    Continuous fun r : ℝ ↦ torusHeatOp L r f z := by
  have h := (ContinuousMap.evalCLM ℝ z).continuous.comp
    ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.continuous_realOperator_apply f)
  exact h.congr fun r ↦ by
    simp only [Function.comp_apply, ContinuousMap.evalCLM_apply, torusHeatSemigroupC0_realOperator]

/-- **Duhamel formula on `BoxTorus L` for `C²` periodic lifts**: if `u ∘ boxProj L` is `C²` and
`t > 0`, then `(torusHeatOp L t u - u) (boxProj L x) = ∫ r in Ioc 0 t, (K_r ⋆ Δ(u ∘ boxProj L)) x`.
-/
theorem torusHeatOp_sub_eq_integral_of_contDiff {u : C(BoxTorus L, ℝ)}
    (hu : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ u (boxProj L x))) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ ι) :
    (torusHeatOp L t u - u) (boxProj L x) =
      ∫ r in Ioc 0 t,
        (TauCeti.heatKernel r ⋆ Δ (fun y : EuclideanSpace ℝ ι ↦ u (boxProj L y))) x := by
  set U : EuclideanSpace ℝ ι → ℝ := fun y ↦ u (boxProj L y)
  obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩, ⟨v, hv⟩⟩ := exists_laplacian_descend_and_bounds L hu
  have hM₀ : ∀ y : EuclideanSpace ℝ ι, ‖U y‖ ≤ ‖u‖ := fun y ↦ u.norm_coe_le_norm (boxProj L y)
  have hU_cont : Continuous fun r : ℝ ↦ torusHeatOp L r u (boxProj L x) :=
    continuous_torusHeatOp_eval L u (boxProj L x)
  have hv_cont : Continuous fun r : ℝ ↦ torusHeatOp L r v (boxProj L x) :=
    continuous_torusHeatOp_eval L v (boxProj L x)
  have hderiv : ∀ r ∈ Ioo 0 t,
      HasDerivAt (fun s ↦ torusHeatOp L s u (boxProj L x))
        (torusHeatOp L r v (boxProj L x)) r := by
    intro r hr
    have hd := TauCeti.hasDerivAt_heatCauchyPotential hu hM₀ hM₁ hM₂ hr.1 x
    have hv_eq : TauCeti.heatCauchyPotential (Δ U) r x = torusHeatOp L r v (boxProj L x) := by
      rw [TauCeti.heatCauchyPotential_eq_convolution (Δ U) hr.1 x, torusHeatOp_coe L hr.1 v x,
        show Δ U = fun w ↦ v (boxProj L w) from funext fun w ↦ (hv w).symm]
    rw [hv_eq] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr.1] with s hs
    rw [TauCeti.heatCauchyPotential_eq_convolution U hs x, torusHeatOp_coe L hs u x]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hU_cont.continuousOn
    hderiv (hv_cont.intervalIntegrable 0 t)
  rw [torusHeatOp_zero, ContinuousLinearMap.id_apply, ← ContinuousMap.sub_apply,
    intervalIntegral.integral_of_le ht.le] at hftc
  rw [← hftc]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  rw [torusHeatOp_coe L hr.1 v x,
    show (fun w ↦ v (boxProj L w)) = Δ U from funext hv]

private lemma tendsto_torusHeatSemigroupC0_quot_of_contDiff {u v : C(BoxTorus L, ℝ)}
    (hu : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ u (boxProj L x)))
    (hv : ∀ x : EuclideanSpace ℝ ι,
      v (boxProj L x) = Δ (fun y : EuclideanSpace ℝ ι ↦ u (boxProj L y)) x) :
    Tendsto (fun t : ℝ ↦ (1 / t) •
      ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.realOperator t u - u))
      (𝓝[>] 0) (𝓝 v) := by
  refine ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.tendsto_average_orbit_zero
      v).congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  dsimp only; congr 1; ext z
  obtain ⟨x, rfl⟩ := surjective_boxProj L z
  have hint : IntegrableOn
      (fun r : ℝ ↦ (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.realOperator r v)
      (Ioc 0 t) :=
    ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.continuous_realOperator_apply
      v).integrableOn_Ioc
  have heval := (ContinuousMap.evalCLM ℝ (boxProj L x)).integral_comp_comm hint
  simp only [ContinuousMap.evalCLM_apply] at heval
  rw [← heval, torusHeatSemigroupC0_realOperator, torusHeatOp_sub_eq_integral_of_contDiff L hu ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  rw [torusHeatSemigroupC0_realOperator, torusHeatOp_coe L hr.1 v x,
    show (fun w ↦ v (boxProj L w)) = Δ (fun y ↦ u (boxProj L y)) from funext hv]

/-- **`C²` periodic lifts lie in the generator domain**: if `u : C(BoxTorus L, ℝ)` has `C²` lift
`x ↦ u (boxProj L x)` on `EuclideanSpace ℝ ι`, then `u` belongs to
`(torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.domain`. -/
theorem mem_domain_torusHeatSemigroupC0_of_contDiff {u : C(BoxTorus L, ℝ)}
    (hu : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ u (boxProj L x))) :
    u ∈ (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.domain := by
  obtain ⟨_, _, ⟨v, hv⟩⟩ := exists_laplacian_descend_and_bounds L hu
  exact ((torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.mem_domain_iff_tendsto u).2
    ⟨v, tendsto_torusHeatSemigroupC0_quot_of_contDiff L hu hv⟩

/-- **`C²` generator compatibility**: if `u : C(BoxTorus L, ℝ)` has `C²` lift `u ∘ boxProj L`, then
`generator u` lifts via `boxProj L` to the Euclidean Laplacian `Δ (u ∘ boxProj L)`. -/
theorem torusHeatSemigroupC0_generator_coe_of_contDiff {u : C(BoxTorus L, ℝ)}
    (hu : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ u (boxProj L x)))
    (x : EuclideanSpace ℝ ι) :
    (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator
      ⟨u, by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
        exact mem_domain_torusHeatSemigroupC0_of_contDiff L hu⟩ (boxProj L x) =
      Δ (fun y : EuclideanSpace ℝ ι ↦ u (boxProj L y)) x := by
  obtain ⟨_, _, ⟨v, hv⟩⟩ := exists_laplacian_descend_and_bounds L hu
  have hgen : (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator
      ⟨u, by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
        exact mem_domain_torusHeatSemigroupC0_of_contDiff L hu⟩ = v :=
    (torusHeatSemigroupC0 L).toStronglyContinuousSemigroup.generator_eq_of_tendsto
      (mem_domain_torusHeatSemigroupC0_of_contDiff L hu)
      (tendsto_torusHeatSemigroupC0_quot_of_contDiff L hu hv)
  rw [hgen, hv x]

end ContractionSemigroup

/-! ### 6. Concrete 2D Eigenmode and Sharpness Witnesses (`Fin 2`, `L = fun _ ↦ 1`) -/

section Witnesses2D

/-- The two-dimensional cosine-product mode `u(z₀, z₁) = cos(2π z₀) cos(2π z₁)` on the unit square
torus `BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ))`. -/
def torusCosProd2D : C(BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ)), ℝ) where
  toFun z := (fourier 1 (z 0)).re * (fourier 1 (z 1)).re
  continuous_toFun := by fun_prop

/-- Definitional unfolding of `torusCosProd2D`. -/
theorem torusCosProd2D_def (z : BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ))) :
    torusCosProd2D z = (fourier 1 (z 0)).re * (fourier 1 (z 1)).re := by rfl

@[simp, grind =]
theorem torusCosProd2D_apply (z : BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ))) :
    torusCosProd2D z = (fourier 1 (z 0)).re * (fourier 1 (z 1)).re := by rfl

/-- On `EuclideanSpace ℝ (Fin 2)`, `torusCosProd2D` lifts to `cos(2π x₀) * cos(2π x₁)`. -/
theorem torusCosProd2D_coe (x : EuclideanSpace ℝ (Fin 2)) :
    torusCosProd2D (boxProj (fun _ : Fin 2 ↦ (1 : ℝ)) x) =
      Real.cos (2 * π * x.ofLp 0) * Real.cos (2 * π * x.ofLp 1) := by
  have hcos : ∀ r : ℝ, (fourier 1 (r : UnitAddCircle)).re = Real.cos (2 * π * r) := fun r ↦ by
    rw [fourier_coe_apply]
    have hexp : (2 * (π : ℂ) * Complex.I * (1 : ℤ) * (r : ℂ) / (1 : ℝ)) =
        ((2 * π * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  rw [torusCosProd2D_apply, boxProj_apply, boxProj_apply, hcos, hcos]

/-- At the origin `0` of `𝕋²`, `torusCosProd2D 0 = 1`. -/
theorem torusCosProd2D_zero : torusCosProd2D 0 = 1 := by
  rw [← boxProj_zero (fun _ : Fin 2 ↦ (1 : ℝ)), torusCosProd2D_coe]; simp

/-- Pointwise upper bound `torusCosProd2D z ≤ 1` for all `z ∈ 𝕋²`. -/
theorem torusCosProd2D_le_one (z : BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ))) :
    torusCosProd2D z ≤ 1 := by
  obtain ⟨x, rfl⟩ := surjective_boxProj (fun _ : Fin 2 ↦ (1 : ℝ)) z
  rw [torusCosProd2D_coe]; refine (le_abs_self _).trans ?_; rw [abs_mul]
  exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

/-- Global maximum witness: `torusCosProd2D` attains its global maximum on `𝕋²` at `0`. -/
theorem torusCosProd2D_le_zero (z : BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ))) :
    torusCosProd2D z ≤ torusCosProd2D 0 := by
  rw [torusCosProd2D_zero]; exact torusCosProd2D_le_one z

/-- The Euclidean lift of `torusCosProd2D` is `C^∞`. -/
theorem contDiff_torusCosProd2D_coe :
    ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        torusCosProd2D (boxProj (fun _ : Fin 2 ↦ (1 : ℝ)) x)) := by
  simp_rw [torusCosProd2D_coe]
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * π * x.ofLp 0) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * π * x.ofLp 1) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (Real.contDiff_cos.comp h0).mul (Real.contDiff_cos.comp h1)

private lemma hasFDerivAt_cos_two_pi_proj (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i w))
      ((-2 * π * Real.sin (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i y)) •
        EuclideanSpace.proj (𝕜 := ℝ) i) y := by
  set p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  refine ((Real.hasDerivAt_cos (2 * π * p y)).comp_hasFDerivAt y
    (p.hasFDerivAt.const_mul (2 * π))).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_sin_two_pi_proj (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i w))
      ((2 * π * Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i y)) •
        EuclideanSpace.proj (𝕜 := ℝ) i) y := by
  set p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  refine ((Real.hasDerivAt_sin (2 * π * p y)).comp_hasFDerivAt y
    (p.hasFDerivAt.const_mul (2 * π))).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma second_dir_cos_prod (i j : Fin 2) (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ
          (fun w ↦ Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i w) *
            Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) j w)) y
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) x
      (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      -(4 * π ^ 2) * (Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i x) *
        Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) j x)) := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hbi : EuclideanSpace.proj (𝕜 := ℝ) i (b i) = 1 := by simp [b]
  have hbj : EuclideanSpace.proj (𝕜 := ℝ) j (b i) = 0 := by simp [b, hij.symm]
  have hdir : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun w ↦ Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i w) *
          Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) j w)) y (b i)) =
      fun y ↦ (-2 * π * Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) j y)) *
        Real.sin (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i y) := by
    funext y
    have hm := ((hasFDerivAt_cos_two_pi_proj i y).mul (hasFDerivAt_cos_two_pi_proj j y)).fderiv
    change fderiv ℝ (fun w ↦ Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i w) *
      Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) j w)) y = _ at hm
    rw [hm]
    simp only [add_apply, smul_apply, hbi, hbj, smul_eq_mul, mul_one, mul_zero, zero_add]
    ring
  rw [hdir]
  have hm := (((hasFDerivAt_cos_two_pi_proj j x).const_mul (-2 * π)).mul
    (hasFDerivAt_sin_two_pi_proj i x)).fderiv
  change fderiv ℝ (fun y ↦
    (-2 * π * Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) j y)) *
      Real.sin (2 * π * EuclideanSpace.proj (𝕜 := ℝ) i y)) x = _ at hm
  rw [hm]
  simp only [add_apply, smul_apply, hbi, hbj, smul_eq_mul, mul_one, mul_zero, add_zero]
  ring

private lemma laplacian_cos_prod_two (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.cos (2 * π * y.ofLp 0) * Real.cos (2 * π * y.ofLp 1)) x =
      -(8 * π ^ 2) * (Real.cos (2 * π * x.ofLp 0) * Real.cos (2 * π * x.ofLp 1)) := by
  set U : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y) *
      Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y)
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hU_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (2 * π * y.ofLp 0) * Real.cos (2 * π * y.ofLp 1)) = U := by ext y; simp [U]
  have hU_cd : ContDiff ℝ ∞ U := by
    rw [← hU_eq]; simpa only [torusCosProd2D_coe] using contDiff_torusCosProd2D_coe
  have hd0 := second_dir_cos_prod 0 1 Fin.zero_ne_one x
  have hd1 := second_dir_cos_prod 1 0 Fin.zero_ne_one.symm x
  have hswap : (fun w : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w) *
        Real.cos (2 * π * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) w)) = U :=
    funext fun w ↦ mul_comm _ _
  rw [hswap] at hd1
  rw [hU_eq, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hU_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x),
    Fin.sum_univ_two, hd0, hd1]
  simp only [PiLp.proj_apply]
  ring

/-- Non-vacuity witness: `torusCosProd2D` belongs to the generator domain of the 2D unit-torus
heat semigroup. -/
theorem torusCosProd2D_mem_domain :
    torusCosProd2D ∈
      ((torusHeatSemigroupC0
        (fun _ : Fin 2 ↦ (1 : ℝ))).toStronglyContinuousSemigroup.generator).domain := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
  exact mem_domain_torusHeatSemigroupC0_of_contDiff (fun _ : Fin 2 ↦ (1 : ℝ))
    (contDiff_torusCosProd2D_coe.of_le (by simp))

/-- Eigenmode identity in 2D: the periodic heat generator maps `torusCosProd2D` to
`-(8 * π ^ 2) • torusCosProd2D`. -/
theorem torusHeatSemigroupC0_generator_torusCosProd2D :
    (torusHeatSemigroupC0 (fun _ : Fin 2 ↦ (1 : ℝ))).toStronglyContinuousSemigroup.generator
      ⟨torusCosProd2D, torusCosProd2D_mem_domain⟩ = -(8 * π ^ 2) • torusCosProd2D := by
  ext z
  obtain ⟨x, rfl⟩ := surjective_boxProj (fun _ : Fin 2 ↦ (1 : ℝ)) z
  have hcoe := torusHeatSemigroupC0_generator_coe_of_contDiff (fun _ : Fin 2 ↦ (1 : ℝ))
    (contDiff_torusCosProd2D_coe.of_le (by simp)) x
  rw [hcoe, ContinuousMap.smul_apply, smul_eq_mul, torusCosProd2D_coe]
  simp_rw [torusCosProd2D_coe]
  exact laplacian_cos_prod_two x

/-- At the global maximum `0` (where `torusCosProd2D 0 = 1`), the generator evaluates to
`-(8 * π ^ 2)`. -/
theorem torusHeatSemigroupC0_generator_torusCosProd2D_zero :
    (torusHeatSemigroupC0 (fun _ : Fin 2 ↦ (1 : ℝ))).toStronglyContinuousSemigroup.generator
      ⟨torusCosProd2D, torusCosProd2D_mem_domain⟩ 0 = -(8 * π ^ 2) := by
  rw [torusHeatSemigroupC0_generator_torusCosProd2D]; simp

/-- Strict negativity of `generator torusCosProd2D` at its global maximum `0` (strengthening the
PMP conclusion `≤ 0`). -/
theorem torusHeatSemigroupC0_generator_torusCosProd2D_zero_neg :
    (torusHeatSemigroupC0 (fun _ : Fin 2 ↦ (1 : ℝ))).toStronglyContinuousSemigroup.generator
      ⟨torusCosProd2D, torusCosProd2D_mem_domain⟩ 0 < 0 := by
  rw [torusHeatSemigroupC0_generator_torusCosProd2D_zero]; nlinarith [sq_pos_of_pos Real.pi_pos]

/-- Non-positivity of `generator torusCosProd2D` at its global maximum `0`. -/
theorem torusHeatSemigroupC0_generator_torusCosProd2D_zero_nonpos :
    (torusHeatSemigroupC0 (fun _ : Fin 2 ↦ (1 : ℝ))).toStronglyContinuousSemigroup.generator
      ⟨torusCosProd2D, torusCosProd2D_mem_domain⟩ 0 ≤ 0 :=
  torusHeatSemigroupC0_generator_torusCosProd2D_zero_neg.le

/-- Non-constancy witness: `generator torusCosProd2D ≠ 0` in `C(𝕋², ℝ)`. -/
theorem torusHeatSemigroupC0_generator_torusCosProd2D_ne_zero :
    (torusHeatSemigroupC0 (fun _ : Fin 2 ↦ (1 : ℝ))).toStronglyContinuousSemigroup.generator
      ⟨torusCosProd2D, torusCosProd2D_mem_domain⟩ ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : C(BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ)), ℝ) ↦ f 0) h
  linarith [torusHeatSemigroupC0_generator_torusCosProd2D_zero_neg,
    show (0 : C(BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ)), ℝ)) 0 = 0 from rfl]

/-- Contrast witness on `𝕋²`: the constant function `1` lies in the generator domain with
`generator 1 = 0`. -/
theorem torusHeatSemigroupC0_generator_const_one_2D :
    (torusHeatSemigroupC0 (fun _ : Fin 2 ↦ (1 : ℝ))).toStronglyContinuousSemigroup.generator
      ⟨ContinuousMap.const (BoxTorus (fun _ : Fin 2 ↦ (1 : ℝ))) 1, by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
        exact const_mem_domain_torusHeatSemigroupC0 (fun _ : Fin 2 ↦ (1 : ℝ)) 1⟩ = 0 :=
  torusHeatSemigroupC0_generator_const (fun _ : Fin 2 ↦ (1 : ℝ)) 1

/-- Hypothesis-sharpness witness for the positive maximum principle: at the non-maximum point
`boxProj _ (toLp 2 ![1 / 2, 0])` (where `torusCosProd2D` equals `-1`), the generator evaluates to
`8 * π ^ 2 > 0`, showing `hmax` cannot be omitted in
`torusHeatSemigroupC0_generator_apply_nonpos_of_isMax`. -/
theorem torusHeatSemigroupC0_generator_torusCosProd2D_half_pos :
    0 < (torusHeatSemigroupC0 (fun _ : Fin 2 ↦ (1 : ℝ))).toStronglyContinuousSemigroup.generator
      ⟨torusCosProd2D, torusCosProd2D_mem_domain⟩
      (boxProj (fun _ : Fin 2 ↦ (1 : ℝ)) (toLp 2 ![1 / 2, 0])) := by
  rw [torusHeatSemigroupC0_generator_torusCosProd2D, ContinuousMap.smul_apply, smul_eq_mul,
    torusCosProd2D_coe]
  change 0 < -(8 * π ^ 2) *
    (Real.cos (2 * π * (![1 / 2, 0] 0)) * Real.cos (2 * π * (![1 / 2, 0] 1)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi, mul_zero, Real.cos_zero]
  nlinarith [sq_pos_of_pos Real.pi_pos]

end Witnesses2D

end PDE

end
