/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.GraphicalModel.Gaussian
public import PaperLib.Probability.GraphicalModel.HueslerReissMatrix
public import PaperLib.Statistics.HighDimensional.EmpiricalVariogram
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Hüsler–Reiss Multivariate Pareto Distributions and Extremal Graphical Models

Probability-theoretic foundations for log-scale Hüsler–Reiss multivariate Pareto distributions on
`EuclideanSpace ℝ V`:

1. **Multivariate Pareto support**: `ProbabilityTheory.multivariateParetoSupport`, union
   decomposition, openness, and Borel measurability.
2. **Coordinate-shift transformation and density factorization**: the volume-preserving
   equivalence `ProbabilityTheory.hueslerReissShiftEquiv` sending `y` to
   `(y m, (y j - y m)_{j ≠ m})`, factoring `ProbabilityTheory.hueslerReissUnnormDensity` on
   `{y | 0 < y m}` into `exp (-y m)` times a Gaussian density with covariance
   `ProbabilityTheory.hueslerReissCondCov Γ m`, yielding integrability and positivity of
   `ProbabilityTheory.hueslerReissNormConst`.
3. **Normalized law**: `ProbabilityTheory.hueslerReissMeasure`, `IsProbabilityMeasure`,
   `ProbabilityTheory.hueslerReissPDF`, topological support, and `HasPDF`.
4. **Exceedance conditioning and rooted variogram recovery**: `hueslerReissShiftEquiv` pushes
   `(hueslerReissMeasure Γ)[| {y | c < y m}]` to an exponential-Gaussian product for `c ≥ 0`,
   recovering `ProbabilityTheory.rootedExtremalVariogram (hueslerReissMeasure Γ) m = Γ` and
   `PaperLib.Statistics.extremalVariogramRooted` / `extremalVariogram` on `hueslerReissExpMeasure`.
5. **Extremal conditional independence**: `ProbabilityTheory.ExtremalCondIndep`, characterization
   of `{i} ⊥_e {j} | Set.univ \ {i, j}` via `hueslerReissPrecision Γ i j = 0` for `3 ≤ |V|` and
   `i ≠ j`, and `Fin 3` path separation witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory PaperLib.Statistics ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal Matrix ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Multivariate Pareto Support -/

/-- The log-scale multivariate Pareto support `L = {y ∈ ℝ^V | ∃ i : V, 0 < y i}`. -/
def multivariateParetoSupport (V : Type*) : Set (EuclideanSpace ℝ V) := {y | ∃ i : V, 0 < y i}
lemma multivariateParetoSupport_def (V : Type*) :
    multivariateParetoSupport V = {y | ∃ i : V, 0 < y i} := rfl
/-- Membership characterization for `ProbabilityTheory.multivariateParetoSupport`. -/
@[simp, grind =] lemma mem_multivariateParetoSupport {V : Type*} {y : EuclideanSpace ℝ V} :
    y ∈ multivariateParetoSupport V ↔ ∃ i : V, 0 < y i := Iff.rfl
/-- Union decomposition of `multivariateParetoSupport V` into open half-spaces. -/
lemma multivariateParetoSupport_eq_iUnion (V : Type*) :
    multivariateParetoSupport V = ⋃ i : V, {y : EuclideanSpace ℝ V | 0 < y i} := by ext y; simp
/-- `multivariateParetoSupport V` is an open subset of `EuclideanSpace ℝ V`. -/
theorem isOpen_multivariateParetoSupport (V : Type*) : IsOpen (multivariateParetoSupport V) :=
  multivariateParetoSupport_eq_iUnion V ▸
    isOpen_iUnion fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
/-- `multivariateParetoSupport V` is Borel measurable in `EuclideanSpace ℝ V`. -/
theorem measurableSet_multivariateParetoSupport (V : Type*) [Finite V] :
    MeasurableSet (multivariateParetoSupport V) :=
  let _ := Fintype.ofFinite V; (isOpen_multivariateParetoSupport V).measurableSet

/-! ### 2. Coordinate-Shift Equivalence, Conditional Parameters, and Density Factorization -/

section FiniteVertex

variable {V : Type*} [Fintype V] [DecidableEq V]

private def shiftSumEquiv (m : V) : Unit ⊕ {j : V // j ≠ m} ≃ V where
  toFun | Sum.inl () => m | Sum.inr j => j.1
  invFun v := if h : v = m then Sum.inl () else Sum.inr ⟨v, h⟩
  left_inv | Sum.inl () => by simp | Sum.inr j => by simp [j.2]
  right_inv v := by by_cases h : v = m <;> simp [h]
/-- Volume-preserving coordinate-shift measurable equivalence splitting `y : EuclideanSpace ℝ V`
around a root vertex `m : V` into `(y m, (y j - y m)_{j ≠ m})`. -/
def hueslerReissShiftEquiv (m : V) :
    EuclideanSpace ℝ V ≃ᵐ ℝ × EuclideanSpace ℝ {j : V // j ≠ m} where
  toFun y := (y m, WithLp.toLp 2 fun j : {j : V // j ≠ m} ↦ y j.1 - y m)
  invFun p := WithLp.toLp 2 fun v ↦ if h : v = m then p.1 else p.2 ⟨v, h⟩ + p.1
  left_inv y := by ext v; by_cases hv : v = m <;> simp [hv]
  right_inv p := Prod.ext (by simp) (PiLp.ext fun j ↦ by simp [j.2])
  measurable_toFun := (PiLp.continuous_apply 2 _ m).measurable.prodMk
    ((MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun j ↦
      (PiLp.continuous_apply 2 _ j.1).measurable.sub (PiLp.continuous_apply 2 _ m).measurable))
  measurable_invFun := (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun v ↦ by
    by_cases hv : v = m <;> simp only [hv, ↓reduceDIte]
    · exact measurable_fst
    · exact ((PiLp.continuous_apply 2 (fun _ : {j : V // j ≠ m} ↦ ℝ) ⟨v, hv⟩).measurable.comp
        measurable_snd).add measurable_fst)
/-- Forward evaluation of `ProbabilityTheory.hueslerReissShiftEquiv`. -/
@[simp, grind =] lemma hueslerReissShiftEquiv_apply (m : V) (y : EuclideanSpace ℝ V) :
    hueslerReissShiftEquiv m y =
      (y m, WithLp.toLp 2 fun j : {j : V // j ≠ m} ↦ y j.1 - y m) := rfl
/-- Inverse evaluation of `ProbabilityTheory.hueslerReissShiftEquiv`. -/
@[simp, grind =] lemma hueslerReissShiftEquiv_symm_apply (m : V)
    (p : ℝ × EuclideanSpace ℝ {j : V // j ≠ m}) (v : V) :
    ((hueslerReissShiftEquiv m).symm p) v = if h : v = m then p.1 else p.2 ⟨v, h⟩ + p.1 := rfl
/-- `ProbabilityTheory.hueslerReissShiftEquiv m` preserves Lebesgue volume. -/
theorem volume_preserving_hueslerReissShiftEquiv (m : V) :
    MeasurePreserving (hueslerReissShiftEquiv m) volume volume := by
  let eBase := (((MeasurableEquiv.toLp 2 (V → ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (shiftSumEquiv m)).symm)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ {j : V // j ≠ m} ↦ ℝ))).trans
    ((MeasurableEquiv.funUnique Unit ℝ).prodCongr
      (MeasurableEquiv.toLp 2 ({j : V // j ≠ m} → ℝ)))
  have hShear : MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ {j : V // j ≠ m} ↦
      (id p.1, p.2 - WithLp.toLp 2 fun _ ↦ p.1)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun t z ↦ z - WithLp.toLp 2 fun _ ↦ t)
      (continuous_snd.sub ((PiLp.continuous_toLp 2 (fun _ : {j : V // j ≠ m} ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_fst))).measurable
      (Filter.Eventually.of_forall fun t ↦ (measurePreserving_sub_right
        (volume : Measure (EuclideanSpace ℝ {j : V // j ≠ m})) _).map_eq)
  have hbase : MeasurePreserving eBase volume (volume.prod volume) :=
    ((volume_preserving_funUnique Unit ℝ).prod (PiLp.volume_preserving_toLp _)).comp
      ((volume_measurePreserving_sumPiEquivProdPi _).comp
        (((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (shiftSumEquiv m)).symm _).comp
          (PiLp.volume_preserving_ofLp V)))
  rw [show ⇑(hueslerReissShiftEquiv m) = (fun p : ℝ × EuclideanSpace ℝ {j : V // j ≠ m} ↦
      (id p.1, p.2 - WithLp.toLp 2 fun _ ↦ p.1)) ∘ ⇑eBase from
      funext fun _ ↦ Prod.ext rfl (PiLp.ext fun _ ↦ rfl), Measure.volume_eq_prod]
  exact hShear.comp hbase
/-- Conditional covariance matrix `Θ_{-m,-m}⁻¹` of `(Y_j - Y_m)_{j ≠ m}` given `Y_m > 0`. -/
def hueslerReissCondCov (Γ : Matrix V V ℝ) (m : V) :
    Matrix {j : V // j ≠ m} {j : V // j ≠ m} ℝ :=
  ((hueslerReissPrecision Γ).submatrix (Subtype.val : {j : V // j ≠ m} → V) Subtype.val)⁻¹
lemma hueslerReissCondCov_def (Γ : Matrix V V ℝ) (m : V) :
    hueslerReissCondCov Γ m = ((hueslerReissPrecision Γ).submatrix
      (Subtype.val : {j : V // j ≠ m} → V) Subtype.val)⁻¹ := rfl
/-- `hueslerReissCondCov Γ m` is strictly positive definite when `Γ.IsCondNegDef`. -/
theorem posDef_hueslerReissCondCov {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) (m : V) :
    (hueslerReissCondCov Γ m).PosDef :=
  (posDef_submatrix_hueslerReissPrecision hΓ Subtype.val_injective ⟨m, fun ⟨k, hk⟩ ↦ k.2 hk⟩).inv
/-- Conditional Gaussian mean vector `m^{(m)}` of `(Y_j - Y_m)_{j ≠ m}` given `Y_m > 0`. -/
def hueslerReissCondMean (Γ : Matrix V V ℝ) (m : V) : EuclideanSpace ℝ {j : V // j ≠ m} :=
  WithLp.toLp 2 (fun j : {j : V // j ≠ m} ↦ hueslerReissMean Γ j.1 - hueslerReissMean Γ m) -
    (hueslerReissCondCov Γ m).toEuclideanLin
      (WithLp.toLp 2 fun _ : {j : V // j ≠ m} ↦ (Fintype.card V : ℝ)⁻¹)
lemma hueslerReissCondMean_def (Γ : Matrix V V ℝ) (m : V) : hueslerReissCondMean Γ m =
    WithLp.toLp 2 (fun j : {j : V // j ≠ m} ↦ hueslerReissMean Γ j.1 - hueslerReissMean Γ m) -
      (hueslerReissCondCov Γ m).toEuclideanLin
        (WithLp.toLp 2 fun _ : {j : V // j ≠ m} ↦ (Fintype.card V : ℝ)⁻¹) := rfl
/-- Half-space slice constant `C_m` in the exceedance factorization on `{y | 0 < y m}`. -/
def hueslerReissSliceConst (Γ : Matrix V V ℝ) (m : V) : ℝ :=
  let a : EuclideanSpace ℝ {j : V // j ≠ m} := WithLp.toLp 2 fun _ ↦ (Fintype.card V : ℝ)⁻¹
  let μs : EuclideanSpace ℝ {j : V // j ≠ m} :=
    WithLp.toLp 2 fun j ↦ hueslerReissMean Γ j.1 - hueslerReissMean Γ m
  let S := hueslerReissCondCov Γ m
  Real.exp (-⟪a, μs⟫ + (1 / 2 : ℝ) * ⟪a, S.toEuclideanLin a⟫) *
    (2 * π) ^ ((Fintype.card {j : V // j ≠ m} : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)
lemma hueslerReissSliceConst_def (Γ : Matrix V V ℝ) (m : V) : hueslerReissSliceConst Γ m =
    let a : EuclideanSpace ℝ {j : V // j ≠ m} := WithLp.toLp 2 fun _ ↦ (Fintype.card V : ℝ)⁻¹
    let μs : EuclideanSpace ℝ {j : V // j ≠ m} :=
      WithLp.toLp 2 fun j ↦ hueslerReissMean Γ j.1 - hueslerReissMean Γ m
    let S := hueslerReissCondCov Γ m
    Real.exp (-⟪a, μs⟫ + (1 / 2 : ℝ) * ⟪a, S.toEuclideanLin a⟫) *
      (2 * π) ^ ((Fintype.card {j : V // j ≠ m} : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2) := rfl
/-- `ProbabilityTheory.hueslerReissSliceConst Γ m` is strictly positive when `Γ.IsCondNegDef`. -/
theorem hueslerReissSliceConst_pos {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) (m : V) :
    0 < hueslerReissSliceConst Γ m := by
  have hdet : 0 < (hueslerReissCondCov Γ m).det := (posDef_hueslerReissCondCov hΓ m).det_pos
  rw [hueslerReissSliceConst_def]; positivity
/-- Unnormalized log-scale Hüsler–Reiss multivariate Pareto density on `EuclideanSpace ℝ V`. -/
def hueslerReissUnnormDensity (Γ : Matrix V V ℝ) (y : EuclideanSpace ℝ V) : ℝ :=
  (multivariateParetoSupport V).indicator (fun y ↦ Real.exp (-(1 / 2 : ℝ) *
    ⟪y - WithLp.toLp 2 (hueslerReissMean Γ),
      (hueslerReissPrecision Γ).toEuclideanLin (y - WithLp.toLp 2 (hueslerReissMean Γ))⟫ -
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, y i)) y
lemma hueslerReissUnnormDensity_def (Γ : Matrix V V ℝ) (y : EuclideanSpace ℝ V) :
    hueslerReissUnnormDensity Γ y = (multivariateParetoSupport V).indicator (fun y ↦ Real.exp
      (-(1 / 2 : ℝ) * ⟪y - WithLp.toLp 2 (hueslerReissMean Γ),
        (hueslerReissPrecision Γ).toEuclideanLin (y - WithLp.toLp 2 (hueslerReissMean Γ))⟫ -
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, y i)) y := rfl
/-- `ProbabilityTheory.hueslerReissUnnormDensity` is everywhere nonnegative. -/
theorem hueslerReissUnnormDensity_nonneg (Γ : Matrix V V ℝ) (y : EuclideanSpace ℝ V) :
    0 ≤ hueslerReissUnnormDensity Γ y := Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) y
/-- `hueslerReissUnnormDensity` is strictly positive on `multivariateParetoSupport V`. -/
theorem hueslerReissUnnormDensity_pos_of_mem (Γ : Matrix V V ℝ) {y : EuclideanSpace ℝ V}
    (hy : y ∈ multivariateParetoSupport V) : 0 < hueslerReissUnnormDensity Γ y := by
  rw [hueslerReissUnnormDensity_def, Set.indicator_of_mem hy]; exact Real.exp_pos _
/-- `hueslerReissUnnormDensity` vanishes outside `multivariateParetoSupport V`. -/
@[simp] theorem hueslerReissUnnormDensity_of_not_mem (Γ : Matrix V V ℝ) {y : EuclideanSpace ℝ V}
    (hy : y ∉ multivariateParetoSupport V) : hueslerReissUnnormDensity Γ y = 0 :=
  Set.indicator_of_notMem hy _
/-- `ProbabilityTheory.hueslerReissUnnormDensity` is Borel measurable. -/
@[fun_prop] theorem measurable_hueslerReissUnnormDensity (Γ : Matrix V V ℝ) :
    Measurable (hueslerReissUnnormDensity Γ) := by
  have hd : Continuous fun y : EuclideanSpace ℝ V ↦ y - WithLp.toLp 2 (hueslerReissMean Γ) :=
    continuous_id.sub continuous_const
  exact Measurable.indicator (Real.continuous_exp.measurable.comp (Measurable.sub
    (measurable_const.mul (Continuous.inner hd ((hueslerReissPrecision Γ).toEuclideanLin
      |>.continuous_of_finiteDimensional.comp hd)).measurable)
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (PiLp.continuous_apply 2 _ i).measurable)))) (measurableSet_multivariateParetoSupport V)
private lemma toEuclideanLin_ofLp {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (v : EuclideanSpace ℝ W) :
    (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
private lemma inner_toEuclideanLin_eq_sum' {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix W W ℝ) (u v : EuclideanSpace ℝ W) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i : W, ∑ j : W, A i j * u i * v j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A.toEuclideanLin v).ofLp i * u.ofLp i = _
  rw [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma sum_eq_add_subtype_compl (m : V) (f : V → ℝ) :
    ∑ i : V, f i = f m + ∑ j : {j : V // j ≠ m}, f j.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ m)]; congr 1
  exact (Finset.sum_nbij (fun k : {j : V // j ≠ m} ↦ k.1)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm
private lemma hueslerReiss_quad_shift {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) (m : V)
    (t : ℝ) (z : EuclideanSpace ℝ {j : V // j ≠ m}) :
    ⟪(hueslerReissShiftEquiv m).symm (t, z) - WithLp.toLp 2 (hueslerReissMean Γ),
        (hueslerReissPrecision Γ).toEuclideanLin
          ((hueslerReissShiftEquiv m).symm (t, z) - WithLp.toLp 2 (hueslerReissMean Γ))⟫ =
      ⟪z - WithLp.toLp 2 (fun j : {j : V // j ≠ m} ↦
          hueslerReissMean Γ j.1 - hueslerReissMean Γ m),
        ((hueslerReissPrecision Γ).submatrix
          (Subtype.val : {j : V // j ≠ m} → V) Subtype.val).toEuclideanLin
          (z - WithLp.toLp 2 (fun j : {j : V // j ≠ m} ↦
            hueslerReissMean Γ j.1 - hueslerReissMean Γ m))⟫ := by
  let Θ := hueslerReissPrecision Γ; let μ := WithLp.toLp 2 (hueslerReissMean Γ)
  let μs : EuclideanSpace ℝ {j : V // j ≠ m} :=
    WithLp.toLp 2 fun j ↦ hueslerReissMean Γ j.1 - hueslerReissMean Γ m
  let d : EuclideanSpace ℝ V :=
    WithLp.toLp 2 fun v ↦ if h : v = m then 0 else z ⟨v, h⟩ - μs ⟨v, h⟩
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hΘ1 : Θ.toEuclideanLin ones = 0 := by
    ext v; change (Θ.toEuclideanLin ones).ofLp v = 0
    rw [toEuclideanLin_ofLp]; exact congrFun (hueslerReissPrecision_mulVec_ones Γ) v
  have hΘ1_left : ⟪ones, Θ.toEuclideanLin d⟫ = 0 := by
    rw [show ⟪ones, Θ.toEuclideanLin d⟫ = ⟪Θ.toEuclideanLin ones, d⟫ by
      rw [inner_toEuclideanLin_eq_sum', Finset.sum_comm, real_inner_comm,
        inner_toEuclideanLin_eq_sum']
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Θ i j = Θ j i by
        simpa using (isHermitian_hueslerReissPrecision hΓ.symm).apply j i]; ring,
      hΘ1, inner_zero_left]
  rw [show (hueslerReissShiftEquiv m).symm (t, z) - μ = d + (t - μ m) • ones by
      ext v; by_cases hv : v = m <;> simp [hv, d, ones, μ, μs]; ring,
    map_add, map_smul, hΘ1, smul_zero, add_zero, inner_add_left, inner_smul_left, hΘ1_left,
    mul_zero, add_zero]
  change ⟪d, Θ.toEuclideanLin d⟫ =
    ⟪z - μs, (Θ.submatrix Subtype.val Subtype.val).toEuclideanLin (z - μs)⟫
  rw [inner_toEuclideanLin_eq_sum', inner_toEuclideanLin_eq_sum', sum_eq_add_subtype_compl m,
    show ∑ j : V, Θ m j * d m * d j = 0 by simp [d], zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_add_subtype_compl m, show Θ i.1 m * d i.1 * d m = 0 by simp [d], zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [d, i.2, j.2]
private lemma hueslerReissUnnormDensity_shiftEquiv_symm_eq [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ {j : V // j ≠ m}) :
    hueslerReissUnnormDensity Γ ((hueslerReissShiftEquiv m).symm (t, z)) =
      hueslerReissSliceConst Γ m * Real.exp (-t) *
        multivariateGaussianPDFReal (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m) z := by
  have hmem : (hueslerReissShiftEquiv m).symm (t, z) ∈ multivariateParetoSupport V :=
    ⟨m, by simpa using ht⟩
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let ι := {j : V // j ≠ m}; let S := hueslerReissCondCov Γ m
  let Θm : Matrix ι ι ℝ := (hueslerReissPrecision Γ).submatrix Subtype.val Subtype.val
  have hΘm_pos : Θm.PosDef :=
    posDef_submatrix_hueslerReissPrecision hΓ Subtype.val_injective ⟨m, fun ⟨k, hk⟩ ↦ k.2 hk⟩
  have hS_pos : S.PosDef := hΘm_pos.inv
  have hS_inv : S⁻¹ = Θm :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΘm_pos.isUnit)
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (Fintype.card V : ℝ)⁻¹
  let μs : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun j ↦ hueslerReissMean Γ j.1 - hueslerReissMean Γ m
  have hsum : (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, ((hueslerReissShiftEquiv m).symm (t, z)) i = t + ⟪a, z⟫ := by
    have hc : Fintype.card ι = Fintype.card V - 1 := by
      simpa only [ι, Fintype.card_unique] using Fintype.card_subtype_compl (fun v : V ↦ v = m)
    have hcard_sub : (Fintype.card ι : ℝ) + 1 = Fintype.card V := by
      exact_mod_cast (by have := Fintype.card_pos (α := V); omega : Fintype.card ι + 1 = _)
    rw [sum_eq_add_subtype_compl m, hueslerReissShiftEquiv_symm_apply,
      show ∑ j : ι, ((hueslerReissShiftEquiv m).symm (t, z)) j.1 =
          (∑ j : ι, z j) + (Fintype.card ι : ℝ) * t by
        simp_rw [hueslerReissShiftEquiv_symm_apply, show ∀ j : ι,
            (if h : j.1 = m then t else z ⟨j.1, h⟩ + t) = z j + t from fun j ↦ by simp [j.2],
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul],
      show ⟪a, z⟫ = (Fintype.card V : ℝ)⁻¹ * ∑ j : ι, z j by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
    simp only [↓reduceDIte]; field_simp [hcard]; rw [← hcard_sub]; ring
  have hlin : Θm.toEuclideanLin (S.toEuclideanLin a) = a := by
    ext j; change ((Θm.toEuclideanLin (S.toEuclideanLin a)).ofLp) j = a.ofLp j
    rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp, Matrix.mulVec_mulVec]
    change ((Θm * Θm⁻¹) *ᵥ a.ofLp) j = a.ofLp j
    rw [Matrix.mul_nonsing_inv Θm ((Matrix.isUnit_iff_isUnit_det _).mp hΘm_pos.isUnit),
      Matrix.one_mulVec]
  have hcomp : ⟪z - μs, Θm.toEuclideanLin (z - μs)⟫ + 2 * ⟪a, z - μs⟫ =
      ⟪z - hueslerReissCondMean Γ m, S⁻¹.toEuclideanLin (z - hueslerReissCondMean Γ m)⟫ -
        ⟪a, S.toEuclideanLin a⟫ := by
    rw [gaussian_completion_of_square_add hΘm_pos.isHermitian
        (x := z - μs) (b := a) (μ := S.toEuclideanLin a) hlin,
      show (z - μs) + S.toEuclideanLin a = z - hueslerReissCondMean Γ m by
        rw [hueslerReissCondMean_def]; change z - μs + S.toEuclideanLin a = z - (μs - _); abel,
      hS_inv, show ⟪S.toEuclideanLin a, Θm.toEuclideanLin (S.toEuclideanLin a)⟫ =
        ⟪a, S.toEuclideanLin a⟫ by rw [hlin, real_inner_comm]]
  have hexp_eq : -(1 / 2 : ℝ) * ⟪(hueslerReissShiftEquiv m).symm (t, z) -
        WithLp.toLp 2 (hueslerReissMean Γ), (hueslerReissPrecision Γ).toEuclideanLin
          ((hueslerReissShiftEquiv m).symm (t, z) - WithLp.toLp 2 (hueslerReissMean Γ))⟫ -
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ((hueslerReissShiftEquiv m).symm (t, z)) i =
      (-⟪a, μs⟫ + (1 / 2 : ℝ) * ⟪a, S.toEuclideanLin a⟫) + (-t) +
        (-⟪z - hueslerReissCondMean Γ m,
          S⁻¹.toEuclideanLin (z - hueslerReissCondMean Γ m)⟫ / 2) := by
    rw [hueslerReiss_quad_shift hΓ m t z, hsum,
      show ⟪a, z⟫ = ⟪a, z - μs⟫ + ⟪a, μs⟫ by rw [inner_sub_right]; ring]
    change -(1 / 2 : ℝ) * ⟪z - μs, Θm.toEuclideanLin (z - μs)⟫ -
      (t + (⟪a, z - μs⟫ + ⟪a, μs⟫)) = _; linarith [hcomp]
  have hnorm_eq : hueslerReissSliceConst Γ m *
        ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) =
      Real.exp (-⟪a, μs⟫ + (1 / 2 : ℝ) * ⟪a, S.toEuclideanLin a⟫) := by
    rw [hueslerReissSliceConst_def]
    calc _ = Real.exp (-⟪a, μs⟫ + (1 / 2 : ℝ) * ⟪a, S.toEuclideanLin a⟫) *
          ((2 * π) ^ ((Fintype.card ι : ℝ) / 2) * (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (S.det ^ ((1 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add hS_pos.det_pos,
          show (Fintype.card ι : ℝ) / 2 + -(Fintype.card ι : ℝ) / 2 = 0 by ring]
        norm_num
  rw [hueslerReissUnnormDensity_def, Set.indicator_of_mem hmem, hexp_eq, Real.exp_add,
    Real.exp_add, multivariateGaussianPDFReal_def]; dsimp only; rw [← hnorm_eq]; ring
private lemma setLIntegral_hueslerReissUnnormDensity_halfspace [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ y in {y : EuclideanSpace ℝ V | c < y m},
        ENNReal.ofReal (hueslerReissUnnormDensity Γ y) =
      ENNReal.ofReal (hueslerReissSliceConst Γ m * Real.exp (-c)) := by
  let e := hueslerReissShiftEquiv m
  have hs_set : MeasurableSet
      (Set.Ioi c ×ˢ (Set.univ : Set (EuclideanSpace ℝ {j : V // j ≠ m}))) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hpre : {y : EuclideanSpace ℝ V | c < y m} =
      e ⁻¹' (Set.Ioi c ×ˢ (Set.univ : Set (EuclideanSpace ℝ {j : V // j ≠ m}))) := by
    ext y; simp [e]
  have hlhs : ∫⁻ y in e ⁻¹' (Set.Ioi c ×ˢ Set.univ),
        ENNReal.ofReal (hueslerReissUnnormDensity Γ y) =
      ∫⁻ y in e ⁻¹' (Set.Ioi c ×ˢ Set.univ),
        ENNReal.ofReal (hueslerReissUnnormDensity Γ (e.symm (e y))) :=
    setLIntegral_congr_fun (hs_set.preimage e.measurable) fun y _ ↦ by simp
  rw [hpre, hlhs, (volume_preserving_hueslerReissShiftEquiv m).setLIntegral_comp_preimage_emb
    e.measurableEmbedding (fun p ↦ ENNReal.ofReal (hueslerReissUnnormDensity Γ (e.symm p))) _]
  have hcongr : Set.EqOn (fun p : ℝ × EuclideanSpace ℝ {j : V // j ≠ m} ↦
        ENNReal.ofReal (hueslerReissUnnormDensity Γ (e.symm p)))
      (fun p ↦ ENNReal.ofReal (hueslerReissSliceConst Γ m) * (exponentialPDF 1 p.1 *
        multivariateGaussianPDF (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m) p.2))
      (Set.Ioi c ×ˢ Set.univ) := fun ⟨t, z⟩ ⟨ht, _⟩ ↦ by
    have ht0 : 0 < t := lt_of_le_of_lt hc ht; dsimp only [e]
    rw [hueslerReissUnnormDensity_shiftEquiv_symm_eq hΓ m ht0 z, mul_assoc,
      ENNReal.ofReal_mul (hueslerReissSliceConst_pos hΓ m).le,
      ENNReal.ofReal_mul (Real.exp_pos _).le, exponentialPDF_of_nonneg ht0.le,
      multivariateGaussianPDF_def]; simp only [one_mul]
  have hm_exp : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hm_g : Measurable (multivariateGaussianPDF (hueslerReissCondMean Γ m)
      (hueslerReissCondCov Γ m)) := measurable_multivariateGaussianPDF _ _
  have hm_prod : Measurable fun p : ℝ × EuclideanSpace ℝ {j : V // j ≠ m} ↦
      exponentialPDF 1 p.1 *
        multivariateGaussianPDF (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m) p.2 :=
    (hm_exp.comp measurable_fst).mul (hm_g.comp measurable_snd)
  have hgauss_one : ∫⁻ z, multivariateGaussianPDF (hueslerReissCondMean Γ m)
      (hueslerReissCondCov Γ m) z = 1 := by
    have hprob := (inferInstance : IsProbabilityMeasure
      (multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m))).measure_univ
    rwa [multivariateGaussian_eq_withDensity (posDef_hueslerReissCondCov hΓ m) _,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  have hexp_tail : ∫⁻ t in Set.Ioi c, exponentialPDF 1 t = ENNReal.ofReal (Real.exp (-c)) := by
    rw [← withDensity_apply _ measurableSet_Ioi, ← TauCeti.Probability.expMeasure_eq_withDensity]
    simp [TauCeti.Probability.measure_Ioi_expMeasure one_pos c, hc]
  rw [setLIntegral_congr_fun hs_set hcongr,
    lintegral_const_mul (ENNReal.ofReal (hueslerReissSliceConst Γ m)) hm_prod,
    Measure.volume_eq_prod, setLIntegral_prod _ hm_prod.aemeasurable]
  simp_rw [setLIntegral_univ]
  rw [lintegral_lintegral_mul hm_exp.aemeasurable hm_g.aemeasurable, hgauss_one, mul_one,
    hexp_tail, ← ENNReal.ofReal_mul (hueslerReissSliceConst_pos hΓ m).le]
/-- On each positive half-space `{y | 0 < y m}`, `hueslerReissUnnormDensity Γ` is integrable. -/
theorem integrableOn_hueslerReissUnnormDensity_halfspace [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) :
    IntegrableOn (hueslerReissUnnormDensity Γ) {y : EuclideanSpace ℝ V | 0 < y m} := by
  refine ⟨(measurable_hueslerReissUnnormDensity Γ).aestronglyMeasurable.restrict, ?_⟩
  rw [HasFiniteIntegral, show (fun y ↦ (‖hueslerReissUnnormDensity Γ y‖ₑ : ℝ≥0∞)) =
      fun y ↦ ENNReal.ofReal (hueslerReissUnnormDensity Γ y) from
    funext fun y ↦ Real.eNorm_of_nonneg (hueslerReissUnnormDensity_nonneg Γ y),
    setLIntegral_hueslerReissUnnormDensity_halfspace hΓ m le_rfl]
  exact ENNReal.ofReal_lt_top
/-- `hueslerReissUnnormDensity Γ` is globally Lebesgue integrable on `EuclideanSpace ℝ V`. -/
theorem integrable_hueslerReissUnnormDensity [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) : Integrable (hueslerReissUnnormDensity Γ) :=
  (multivariateParetoSupport_eq_iUnion V ▸ integrableOn_finite_iUnion.mpr
    (integrableOn_hueslerReissUnnormDensity_halfspace hΓ)).integrable_of_forall_notMem_eq_zero
      fun _ hy ↦ hueslerReissUnnormDensity_of_not_mem Γ hy
/-- The integral of `ENNReal.ofReal ∘ hueslerReissUnnormDensity Γ` is positive and finite. -/
theorem lintegral_hueslerReissUnnormDensity_pos [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) : 0 < ∫⁻ y, ENNReal.ofReal (hueslerReissUnnormDensity Γ y) ∧
      ∫⁻ y, ENNReal.ofReal (hueslerReissUnnormDensity Γ y) < ⊤ := by
  obtain ⟨m₀⟩ := ‹Nonempty V›
  refine ⟨?_, ?_⟩
  · have hsub := setLIntegral_le_lintegral (μ := (volume : Measure (EuclideanSpace ℝ V)))
      {y | 0 < y m₀} (fun y ↦ ENNReal.ofReal (hueslerReissUnnormDensity Γ y))
    rw [setLIntegral_hueslerReissUnnormDensity_halfspace hΓ m₀ le_rfl] at hsub
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
      (mul_pos (hueslerReissSliceConst_pos hΓ m₀) (Real.exp_pos _))) hsub
  · have hint := (integrable_hueslerReissUnnormDensity hΓ).hasFiniteIntegral
    rw [HasFiniteIntegral] at hint
    simpa only [Real.eNorm_of_nonneg (hueslerReissUnnormDensity_nonneg Γ _)] using hint

/-! ### 3. Normalizing Constant, PDF, and Hüsler–Reiss Probability Measure -/

/-- Normalizing constant `Z(Γ) = ∫ y, hueslerReissUnnormDensity Γ y`. -/
def hueslerReissNormConst (Γ : Matrix V V ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ V, hueslerReissUnnormDensity Γ y
lemma hueslerReissNormConst_def (Γ : Matrix V V ℝ) :
    hueslerReissNormConst Γ = ∫ y : EuclideanSpace ℝ V, hueslerReissUnnormDensity Γ y := rfl
/-- `hueslerReissNormConst Γ` is strictly positive for nonempty `V` and `Γ.IsCondNegDef`. -/
theorem hueslerReissNormConst_pos [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    0 < hueslerReissNormConst Γ := by
  have hlint := lintegral_hueslerReissUnnormDensity_pos hΓ
  rw [hueslerReissNormConst_def, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (hueslerReissUnnormDensity_nonneg Γ))
    (integrable_hueslerReissUnnormDensity hΓ).aestronglyMeasurable]
  exact ENNReal.toReal_pos hlint.1.ne' hlint.2.ne
/-- Real-valued probability density of the log-scale Hüsler–Reiss multivariate Pareto law. -/
def hueslerReissPDFReal (Γ : Matrix V V ℝ) (y : EuclideanSpace ℝ V) : ℝ :=
  (hueslerReissNormConst Γ)⁻¹ * hueslerReissUnnormDensity Γ y
lemma hueslerReissPDFReal_def (Γ : Matrix V V ℝ) (y : EuclideanSpace ℝ V) :
    hueslerReissPDFReal Γ y = (hueslerReissNormConst Γ)⁻¹ * hueslerReissUnnormDensity Γ y := rfl
/-- `ProbabilityTheory.hueslerReissPDFReal` is everywhere nonnegative. -/
theorem hueslerReissPDFReal_nonneg (Γ : Matrix V V ℝ) (y : EuclideanSpace ℝ V) :
    0 ≤ hueslerReissPDFReal Γ y :=
  mul_nonneg (inv_nonneg.mpr (integral_nonneg (hueslerReissUnnormDensity_nonneg Γ)))
    (hueslerReissUnnormDensity_nonneg Γ y)
/-- `ProbabilityTheory.hueslerReissPDFReal Γ y` is positive on `multivariateParetoSupport V`. -/
theorem hueslerReissPDFReal_pos_of_mem [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    {y : EuclideanSpace ℝ V} (hy : y ∈ multivariateParetoSupport V) :
    0 < hueslerReissPDFReal Γ y :=
  mul_pos (inv_pos.mpr (hueslerReissNormConst_pos hΓ)) (hueslerReissUnnormDensity_pos_of_mem Γ hy)
/-- `ProbabilityTheory.hueslerReissPDFReal` vanishes outside `multivariateParetoSupport V`. -/
@[simp] theorem hueslerReissPDFReal_of_not_mem (Γ : Matrix V V ℝ) {y : EuclideanSpace ℝ V}
    (hy : y ∉ multivariateParetoSupport V) : hueslerReissPDFReal Γ y = 0 := by
  rw [hueslerReissPDFReal_def, hueslerReissUnnormDensity_of_not_mem Γ hy, mul_zero]
/-- `ProbabilityTheory.hueslerReissPDFReal` is Borel measurable. -/
@[fun_prop] theorem measurable_hueslerReissPDFReal (Γ : Matrix V V ℝ) :
    Measurable (hueslerReissPDFReal Γ) :=
  measurable_const.mul (measurable_hueslerReissUnnormDensity Γ)
/-- `ℝ≥0∞`-valued density of the log-scale Hüsler–Reiss multivariate Pareto law. -/
def hueslerReissPDF (Γ : Matrix V V ℝ) (y : EuclideanSpace ℝ V) : ℝ≥0∞ :=
  ENNReal.ofReal (hueslerReissPDFReal Γ y)
lemma hueslerReissPDF_def (Γ : Matrix V V ℝ) (y : EuclideanSpace ℝ V) :
    hueslerReissPDF Γ y = ENNReal.ofReal (hueslerReissPDFReal Γ y) := rfl
/-- `ProbabilityTheory.hueslerReissPDF` is Borel measurable. -/
@[fun_prop] theorem measurable_hueslerReissPDF (Γ : Matrix V V ℝ) :
    Measurable (hueslerReissPDF Γ) := (measurable_hueslerReissPDFReal Γ).ennreal_ofReal
/-- Converting `hueslerReissPDF` back to `ℝ` recovers `hueslerReissPDFReal`. -/
@[simp] theorem toReal_hueslerReissPDF (Γ : Matrix V V ℝ) (y : EuclideanSpace ℝ V) :
    (hueslerReissPDF Γ y).toReal = hueslerReissPDFReal Γ y :=
  ENNReal.toReal_ofReal (hueslerReissPDFReal_nonneg Γ y)
/-- The `ℝ≥0∞`-valued density `hueslerReissPDF Γ` integrates to `1` over `EuclideanSpace ℝ V`. -/
theorem lintegral_hueslerReissPDF_eq_one [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) : ∫⁻ y, hueslerReissPDF Γ y = 1 := by
  have hint := integrable_hueslerReissUnnormDensity hΓ; have hZ := hueslerReissNormConst_pos hΓ
  rw [show (fun y ↦ hueslerReissPDF Γ y) = fun y ↦ ENNReal.ofReal (hueslerReissNormConst Γ)⁻¹ *
      ENNReal.ofReal (hueslerReissUnnormDensity Γ y) from funext fun y ↦ by
      rw [hueslerReissPDF_def, hueslerReissPDFReal_def,
        ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)],
    lintegral_const_mul _ (measurable_hueslerReissUnnormDensity Γ).ennreal_ofReal,
    show ∫⁻ y, ENNReal.ofReal (hueslerReissUnnormDensity Γ y) =
      ENNReal.ofReal (hueslerReissNormConst Γ) by
      rw [hueslerReissNormConst_def, ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (hueslerReissUnnormDensity_nonneg Γ))],
    ENNReal.ofReal_inv_of_pos hZ, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne'
      ENNReal.ofReal_ne_top]
/-- The log-scale Hüsler–Reiss multivariate Pareto measure on `EuclideanSpace ℝ V`. -/
def hueslerReissMeasure (Γ : Matrix V V ℝ) : Measure (EuclideanSpace ℝ V) :=
  volume.withDensity (hueslerReissPDF Γ)
lemma hueslerReissMeasure_def (Γ : Matrix V V ℝ) :
    hueslerReissMeasure Γ = volume.withDensity (hueslerReissPDF Γ) := rfl
/-- `hueslerReissMeasure Γ` is a probability measure for nonempty `V` and `Γ.IsCondNegDef`. -/
theorem isProbabilityMeasure_hueslerReissMeasure [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) : IsProbabilityMeasure (hueslerReissMeasure Γ) :=
  ⟨by rw [hueslerReissMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_hueslerReissPDF_eq_one hΓ]⟩
/-- The complement of `multivariateParetoSupport V` has zero `hueslerReissMeasure Γ` mass. -/
theorem hueslerReissMeasure_compl_support_eq_zero (Γ : Matrix V V ℝ) :
    hueslerReissMeasure Γ (multivariateParetoSupport V)ᶜ = 0 := by
  have hmc := (measurableSet_multivariateParetoSupport V).compl
  rw [hueslerReissMeasure_def, withDensity_apply _ hmc,
    setLIntegral_congr_fun hmc (g := fun _ ↦ (0 : ℝ≥0∞)) fun y (hy : y ∉ _) ↦ by
      rw [hueslerReissPDF_def, hueslerReissPDFReal_of_not_mem Γ hy, ENNReal.ofReal_zero],
    lintegral_zero]
/-- Topological support of `hueslerReissMeasure Γ` equals `closure (multivariateParetoSupport V)`.
-/
theorem support_hueslerReissMeasure [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    (hueslerReissMeasure Γ).support = closure (multivariateParetoSupport V) := by
  refine Measure.support_withDensity_eq_closure (measurable_hueslerReissPDF Γ)
    (isOpen_multivariateParetoSupport V) ?_
  ext y; simp only [Function.mem_support, ne_eq, hueslerReissPDF_def, ENNReal.ofReal_eq_zero,
    not_le, mem_multivariateParetoSupport]
  refine ⟨fun hpos ↦ ?_, hueslerReissPDFReal_pos_of_mem hΓ⟩
  by_contra hy; rw [hueslerReissPDFReal_of_not_mem Γ hy] at hpos; exact hpos.false
/-- The identity random vector under `hueslerReissMeasure Γ` admits a Lebesgue density. -/
theorem hasPDF_id_hueslerReissMeasure [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    HasPDF id (hueslerReissMeasure Γ) volume :=
  have := isProbabilityMeasure_hueslerReissMeasure hΓ
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_hueslerReissPDF Γ).aemeasurable ⟨aemeasurable_id, Measure.map_id⟩
/-- The Lebesgue density of `hueslerReissMeasure Γ` is a.e. equal to `hueslerReissPDF Γ`. -/
theorem pdf_id_hueslerReissMeasure [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) :
    pdf id (hueslerReissMeasure Γ) volume =ᵐ[volume] hueslerReissPDF Γ :=
  have := isProbabilityMeasure_hueslerReissMeasure hΓ
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_hueslerReissPDF Γ).aemeasurable ⟨aemeasurable_id, Measure.map_id⟩

end FiniteVertex

/-! ### 4. Exceedance Conditioning, Marginal Factorization, and Rooted Variogram Recovery -/

/-- Conditioning a measure `μ` on `EuclideanSpace ℝ V` on exceeding `0` at root vertex `m`. -/
def exceedanceCondMeasure {V : Type*} (μ : Measure (EuclideanSpace ℝ V)) (m : V) :
    Measure (EuclideanSpace ℝ V) := μ[| {y : EuclideanSpace ℝ V | 0 < y m}]
lemma exceedanceCondMeasure_def {V : Type*} (μ : Measure (EuclideanSpace ℝ V)) (m : V) :
    exceedanceCondMeasure μ m = μ[| {y : EuclideanSpace ℝ V | 0 < y m}] := rfl
/-- `exceedanceCondMeasure μ m` is always a zero or probability measure. -/
instance instIsZeroOrProbabilityMeasureExceedanceCondMeasure {V : Type*}
    (μ : Measure (EuclideanSpace ℝ V)) (m : V) :
    IsZeroOrProbabilityMeasure (exceedanceCondMeasure μ m) := by
  rw [exceedanceCondMeasure_def]; infer_instance
/-- Log-scale rooted extremal variogram matrix `Var[y i - y j; μ[| {y | 1 < y m}]]`. -/
def rootedExtremalVariogram {V : Type*} (μ : Measure (EuclideanSpace ℝ V)) (m : V) :
    Matrix V V ℝ := Matrix.of fun i j ↦
  Var[fun y : EuclideanSpace ℝ V ↦ y i - y j; μ[| {y : EuclideanSpace ℝ V | 1 < y m}]]
lemma rootedExtremalVariogram_def {V : Type*} (μ : Measure (EuclideanSpace ℝ V)) (m : V) :
    rootedExtremalVariogram μ m = Matrix.of fun i j ↦
      Var[fun y : EuclideanSpace ℝ V ↦ y i - y j; μ[| {y : EuclideanSpace ℝ V | 1 < y m}]] := rfl
/-- Entrywise evaluation of `ProbabilityTheory.rootedExtremalVariogram`. -/
@[simp, grind =] lemma rootedExtremalVariogram_apply {V : Type*}
    (μ : Measure (EuclideanSpace ℝ V)) (m i j : V) : rootedExtremalVariogram μ m i j =
      Var[fun y : EuclideanSpace ℝ V ↦ y i - y j; μ[| {y : EuclideanSpace ℝ V | 1 < y m}]] := rfl
/-- Entrywise swap symmetry of `ProbabilityTheory.rootedExtremalVariogram`. -/
theorem rootedExtremalVariogram_comm {V : Type*} (μ : Measure (EuclideanSpace ℝ V)) (m i j : V) :
    rootedExtremalVariogram μ m i j = rootedExtremalVariogram μ m j i := by
  rw [rootedExtremalVariogram_apply, rootedExtremalVariogram_apply,
    show (fun y : EuclideanSpace ℝ V ↦ y i - y j) = fun y ↦ (-1 : ℝ) * (y j - y i) from
      funext fun y ↦ by ring, variance_const_mul]; norm_num
/-- Matrix symmetry of `ProbabilityTheory.rootedExtremalVariogram`. -/
theorem rootedExtremalVariogram_symm {V : Type*} (μ : Measure (EuclideanSpace ℝ V)) (m : V) :
    (rootedExtremalVariogram μ m).IsSymm :=
  Matrix.ext fun i j ↦ rootedExtremalVariogram_comm μ m j i
/-- Every diagonal entry of `ProbabilityTheory.rootedExtremalVariogram` vanishes. -/
theorem rootedExtremalVariogram_diag {V : Type*} (μ : Measure (EuclideanSpace ℝ V)) (m i : V) :
    rootedExtremalVariogram μ m i i = 0 := by
  rw [rootedExtremalVariogram_apply,
    show (fun y : EuclideanSpace ℝ V ↦ y i - y i) = 0 from funext fun _ ↦ by simp, variance_zero]
/-- Every entry of `ProbabilityTheory.rootedExtremalVariogram` is nonnegative. -/
theorem rootedExtremalVariogram_nonneg {V : Type*} (μ : Measure (EuclideanSpace ℝ V))
    (m i j : V) : 0 ≤ rootedExtremalVariogram μ m i j := variance_nonneg _ _

section HueslerReissVariogramRecovery

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cond_withDensity_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} {s : Set α} (hs : MeasurableSet s) (hne0 : μ.withDensity f s ≠ 0) :
    (μ.withDensity f)[| s] = μ.withDensity fun x ↦ (μ.withDensity f s)⁻¹ * s.indicator f x := by
  rw [ProbabilityTheory.cond, restrict_withDensity hs,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hne0), ← withDensity_indicator hs]
  congr 1; funext x; by_cases hx : x ∈ s <;> simp [hx]
/-- Exact probability of `{y | c < y m}` under `hueslerReissMeasure Γ` for `c ≥ 0`. -/
theorem hueslerReissMeasure_halfspace_eq [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    (m : V) {c : ℝ} (hc : 0 ≤ c) : hueslerReissMeasure Γ {y : EuclideanSpace ℝ V | c < y m} =
      ENNReal.ofReal ((hueslerReissNormConst Γ)⁻¹ *
        (hueslerReissSliceConst Γ m * Real.exp (-c))) := by
  have hs : MeasurableSet {y : EuclideanSpace ℝ V | c < y m} :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ m).measurable
  have hZ := hueslerReissNormConst_pos hΓ
  rw [hueslerReissMeasure_def, withDensity_apply _ hs,
    show (fun y ↦ hueslerReissPDF Γ y) = fun y ↦ ENNReal.ofReal (hueslerReissNormConst Γ)⁻¹ *
        ENNReal.ofReal (hueslerReissUnnormDensity Γ y) from funext fun y ↦ by
      rw [hueslerReissPDF_def, hueslerReissPDFReal_def,
        ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)],
    lintegral_const_mul _ (measurable_hueslerReissUnnormDensity Γ).ennreal_ofReal,
    setLIntegral_hueslerReissUnnormDensity_halfspace hΓ m hc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
/-- For `c ≥ 0`, `{y | c < y m}` has strictly positive finite mass under `hueslerReissMeasure Γ`.
-/
theorem hueslerReissMeasure_halfspace_pos [Nonempty V] {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef)
    (m : V) {c : ℝ} (hc : 0 ≤ c) :
    0 < hueslerReissMeasure Γ {y : EuclideanSpace ℝ V | c < y m} ∧
      hueslerReissMeasure Γ {y : EuclideanSpace ℝ V | c < y m} < ⊤ := by
  rw [hueslerReissMeasure_halfspace_eq hΓ m hc]
  have hZ := hueslerReissNormConst_pos hΓ; have hC := hueslerReissSliceConst_pos hΓ m
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩
/-- Conditioning `hueslerReissMeasure Γ` on `{y | 0 < y m}` yields a probability measure. -/
theorem isProbabilityMeasure_exceedanceCondMeasure_hueslerReiss [Nonempty V]
    {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) (m : V) :
    IsProbabilityMeasure (exceedanceCondMeasure (hueslerReissMeasure Γ) m) :=
  have := isProbabilityMeasure_hueslerReissMeasure hΓ
  cond_isProbabilityMeasure (hueslerReissMeasure_halfspace_pos hΓ m le_rfl).1.ne'
/-- **Conditioned factorization theorem**: for `c ≥ 0`, pushing
`(hueslerReissMeasure Γ)[| {y | c < y m}]` forward along `hueslerReissShiftEquiv m` gives
`((expMeasure 1)[| Set.Ioi c]).prod (multivariateGaussian (hueslerReissCondMean Γ m)
(hueslerReissCondCov Γ m))`. -/
theorem map_shiftEquiv_cond_hueslerReissMeasure [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) {c : ℝ} (hc : 0 ≤ c) :
    ((hueslerReissMeasure Γ)[| {y : EuclideanSpace ℝ V | c < y m}]).map
        (hueslerReissShiftEquiv m) =
      ((expMeasure 1)[| Set.Ioi c]).prod
        (multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)) := by
  let e := hueslerReissShiftEquiv m
  have hZ := hueslerReissNormConst_pos hΓ; have hC := hueslerReissSliceConst_pos hΓ m
  have hs_y : MeasurableSet {y : EuclideanSpace ℝ V | c < y m} :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ m).measurable
  have hpre : {y : EuclideanSpace ℝ V | c < y m} =
      e ⁻¹' (Set.Ioi c ×ˢ (Set.univ : Set (EuclideanSpace ℝ {j : V // j ≠ m}))) := by
    ext y; simp [e]
  have hrhs : ((expMeasure 1)[| Set.Ioi c]).prod
      (multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)) =
      (volume : Measure (ℝ × EuclideanSpace ℝ {j : V // j ≠ m})).withDensity
        (fun p ↦ ((expMeasure 1 (Set.Ioi c))⁻¹ * (Set.Ioi c).indicator (exponentialPDF 1) p.1) *
          multivariateGaussianPDF (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m) p.2) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity, cond_withDensity_eq measurableSet_Ioi
        (by rw [← TauCeti.Probability.expMeasure_eq_withDensity]
            simp [TauCeti.Probability.measure_Ioi_expMeasure one_pos c, hc, Real.exp_pos]),
      ← TauCeti.Probability.expMeasure_eq_withDensity,
      multivariateGaussian_eq_withDensity (posDef_hueslerReissCondCov hΓ m) _,
      Measure.volume_eq_prod]
    exact prod_withDensity (measurable_const.mul
      ((measurable_exponentialPDFReal 1).ennreal_ofReal.indicator measurableSet_Ioi))
      (measurable_multivariateGaussianPDF _ _)
  have hlhs_wd : ((hueslerReissMeasure Γ)[| {y : EuclideanSpace ℝ V | c < y m}]).map e =
      volume.withDensity fun p : ℝ × EuclideanSpace ℝ {j : V // j ≠ m} ↦
        (hueslerReissMeasure Γ {y : EuclideanSpace ℝ V | c < y m})⁻¹ *
          ((Set.Ioi c ×ˢ Set.univ).indicator (fun q ↦ hueslerReissPDF Γ (e.symm q)) p) := by
    rw [hueslerReissMeasure_def, cond_withDensity_eq hs_y
        (by simpa [hueslerReissMeasure_def] using
          (hueslerReissMeasure_halfspace_pos hΓ m hc).1.ne'),
      MeasurableEquiv.map_withDensity, (volume_preserving_hueslerReissShiftEquiv m).map_eq,
      ← hueslerReissMeasure_def]
    congr 1; funext p
    by_cases hp : p ∈ Set.Ioi c ×ˢ (Set.univ : Set (EuclideanSpace ℝ {j : V // j ≠ m}))
    · simp [hp, show e.symm p ∈ {y : EuclideanSpace ℝ V | c < y m} by rw [hpre]; simpa using hp]
    · simp [hp, show e.symm p ∉ {y : EuclideanSpace ℝ V | c < y m} by rw [hpre]; simpa using hp]
  rw [hlhs_wd, hrhs]; congr 1; funext ⟨t, z⟩
  by_cases ht : t ∈ Set.Ioi c
  · have htp : (t, z) ∈ Set.Ioi c ×ˢ (Set.univ : Set (EuclideanSpace ℝ {j : V // j ≠ m})) :=
      ⟨ht, trivial⟩
    have ht0 : 0 < t := lt_of_le_of_lt hc ht
    simp only [Set.indicator_of_mem htp, Set.indicator_of_mem ht]; dsimp only [e]
    rw [hueslerReissMeasure_halfspace_eq hΓ m hc,
      TauCeti.Probability.measure_Ioi_expMeasure one_pos c,
      ite_eq_left_iff.mpr fun h ↦ (h hc).elim, hueslerReissPDF_def,
      hueslerReissPDFReal_def, hueslerReissUnnormDensity_shiftEquiv_symm_eq hΓ m ht0 z,
      exponentialPDF_of_nonneg ht0.le, multivariateGaussianPDF_def]; simp only [one_mul]
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hZ.ne', hC.ne']
  · simp [Set.indicator_of_notMem (fun h : (t, z) ∈ Set.Ioi c ×ˢ Set.univ ↦ ht h.1),
      Set.indicator_of_notMem ht]
/-- At `c = 0`, `hueslerReissShiftEquiv m` maps `exceedanceCondMeasure (hueslerReissMeasure Γ) m`
to `expMeasure 1 × multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)`. -/
theorem map_shiftEquiv_exceedanceCondMeasure_hueslerReiss [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) :
    (exceedanceCondMeasure (hueslerReissMeasure Γ) m).map (hueslerReissShiftEquiv m) =
      (expMeasure 1).prod
        (multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hae : Set.Ioi (0 : ℝ) =ᵐ[expMeasure 1] Set.univ := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx; simp [hx]
  rw [exceedanceCondMeasure_def, map_shiftEquiv_cond_hueslerReissMeasure hΓ m le_rfl,
    cond_congr_ae hae, cond_univ]
/-- **Excess-over-threshold factorization**: for `c ≥ 0`, under `(hueslerReissMeasure Γ)[| {y |
c < y m}]`, `(y m - c, (y j - y m)_{j ≠ m})` has product law `expMeasure 1 ×
multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)`. -/
theorem map_shiftSub_cond_hueslerReissMeasure [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) {c : ℝ} (hc : 0 ≤ c) :
    ((hueslerReissMeasure Γ)[| {y : EuclideanSpace ℝ V | c < y m}]).map
        (fun y ↦ (y m - c, WithLp.toLp 2 fun j : {j : V // j ≠ m} ↦ y j.1 - y m)) =
      (expMeasure 1).prod
        (multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)) := by
  rw [show (fun y : EuclideanSpace ℝ V ↦
        (y m - c, WithLp.toLp 2 fun j : {j : V // j ≠ m} ↦ y j.1 - y m)) =
      (Prod.map (fun t : ℝ ↦ t - c) id) ∘ hueslerReissShiftEquiv m from funext fun _ ↦ rfl,
    ← Measure.map_map (by fun_prop) (hueslerReissShiftEquiv m).measurable,
    map_shiftEquiv_cond_hueslerReissMeasure hΓ m hc,
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    TauCeti.Probability.map_sub_cond_expMeasure one_pos hc]
/-- For `c ≥ 0` and `i, j, m : V`, `Var[y i - y j; (hueslerReissMeasure Γ)[| c < y m]] = Γ i j`.
-/
theorem variance_sub_cond_hueslerReissMeasure [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) {c : ℝ} (hc : 0 ≤ c) (i j : V) :
    Var[fun y : EuclideanSpace ℝ V ↦ y i - y j;
      (hueslerReissMeasure Γ)[| {y : EuclideanSpace ℝ V | c < y m}]] = Γ i j := by
  let γ := multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)
  have hS_pos : (hueslerReissCondCov Γ m).PosDef := posDef_hueslerReissCondCov hΓ m
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure ((expMeasure 1)[| Set.Ioi c]) := cond_isProbabilityMeasure (by
    simp [TauCeti.Probability.measure_Ioi_expMeasure one_pos c, hc, Real.exp_pos])
  let φ : EuclideanSpace ℝ {k : V // k ≠ m} → ℝ := fun z ↦
    (if h : i = m then 0 else z ⟨i, h⟩) - (if h : j = m then 0 else z ⟨j, h⟩)
  have hφ_meas : Measurable φ := by refine Measurable.sub ?_ ?_ <;> split_ifs <;> fun_prop
  have hsnd : ((hueslerReissMeasure Γ)[| {y : EuclideanSpace ℝ V | c < y m}]).map
      (Prod.snd ∘ hueslerReissShiftEquiv m) = γ := by
    rw [← Measure.map_map measurable_snd (hueslerReissShiftEquiv m).measurable,
      map_shiftEquiv_cond_hueslerReissMeasure hΓ m hc, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [show (fun y : EuclideanSpace ℝ V ↦ y i - y j) = φ ∘ (Prod.snd ∘ hueslerReissShiftEquiv m)
      from funext fun y ↦ by dsimp [φ]; by_cases hi : i = m <;> by_cases hj : j = m <;>
        simp [hi, hj],
    ← variance_map hφ_meas.aemeasurable
      (measurable_snd.comp (hueslerReissShiftEquiv m).measurable).aemeasurable, hsnd]
  have hmem : ∀ a : {k : V // k ≠ m},
      MemLp (fun z : EuclideanSpace ℝ {k : V // k ≠ m} ↦ z a) 2 γ :=
    fun a ↦ IsGaussian.memLp_dual γ (EuclideanSpace.proj (𝕜 := ℝ) a) 2 (by simp)
  have hcov : ∀ a b : {k : V // k ≠ m},
      cov[fun z ↦ z a, fun z ↦ z b; γ] = (1 / 2 : ℝ) * (Γ a.1 m + Γ b.1 m - Γ a.1 b.1) :=
    fun a b ↦ (covariance_eval_multivariateGaussian hS_pos.posSemidef a b).trans
      (submatrix_compl_inv_apply hΓ m a b)
  have hvar : ∀ a : {k : V // k ≠ m},
      Var[fun z : EuclideanSpace ℝ {k : V // k ≠ m} ↦ z a; γ] = Γ a.1 m := fun a ↦ by
    rw [← covariance_self (hmem a).aemeasurable, hcov a a, hΓ.diag_eq_zero]; ring
  by_cases hi : i = m <;> by_cases hj : j = m
  · subst hi hj; rw [show φ = 0 by funext z; simp [φ], variance_zero, hΓ.diag_eq_zero]
  · subst hi; rw [show φ = fun z ↦ -(z ⟨j, hj⟩) by funext z; simp [φ, hj],
      variance_fun_neg, hvar ⟨j, hj⟩, hΓ.symm.apply i j]
  · subst hj; rw [show φ = fun z ↦ z ⟨i, hi⟩ by funext z; simp [φ, hi], hvar ⟨i, hi⟩]
  · rw [show φ = fun z ↦ z ⟨i, hi⟩ - z ⟨j, hj⟩ by funext z; simp [φ, hi, hj],
      variance_fun_sub (hmem ⟨i, hi⟩) (hmem ⟨j, hj⟩),
      hvar ⟨i, hi⟩, hvar ⟨j, hj⟩, hcov ⟨i, hi⟩ ⟨j, hj⟩]; ring
/-- **Rooted extremal variogram recovery**: `rootedExtremalVariogram (hueslerReissMeasure Γ) m =
Γ`. -/
theorem rootedExtremalVariogram_hueslerReiss [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) : rootedExtremalVariogram (hueslerReissMeasure Γ) m = Γ :=
  Matrix.ext fun i j ↦ variance_sub_cond_hueslerReissMeasure hΓ m zero_le_one i j
/-- Exponential-scale Hüsler–Reiss multivariate Pareto measure on `V → ℝ`. -/
def hueslerReissExpMeasure (Γ : Matrix V V ℝ) : Measure (V → ℝ) :=
  (hueslerReissMeasure Γ).map (fun y : EuclideanSpace ℝ V ↦ fun i : V ↦ Real.exp (y i))
lemma hueslerReissExpMeasure_def (Γ : Matrix V V ℝ) : hueslerReissExpMeasure Γ =
    (hueslerReissMeasure Γ).map (fun y : EuclideanSpace ℝ V ↦ fun i : V ↦ Real.exp (y i)) := rfl
/-- `hueslerReissExpMeasure Γ` is a probability measure for nonempty `V` and `Γ.IsCondNegDef`. -/
theorem isProbabilityMeasure_hueslerReissExpMeasure [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) : IsProbabilityMeasure (hueslerReissExpMeasure Γ) :=
  have := isProbabilityMeasure_hueslerReissMeasure hΓ
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun i ↦
    Real.continuous_exp.measurable.comp
      (PiLp.continuous_apply 2 _ i).measurable).aemeasurable).mpr inferInstance
/-- **Population rooted extremal variogram recovery (exponential scale)**. -/
theorem extremalVariogramRooted_hueslerReissExpMeasure [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) (m : V) :
    extremalVariogramRooted (hueslerReissExpMeasure Γ) m = Γ := by
  let φ : EuclideanSpace ℝ V → (V → ℝ) := fun y i ↦ Real.exp (y i)
  have hφ : Measurable φ := Measurable.of_eval fun i ↦
    Real.continuous_exp.measurable.comp (PiLp.continuous_apply 2 _ i).measurable
  have hpre : φ ⁻¹' {u : V → ℝ | 1 < u m} = {y : EuclideanSpace ℝ V | 0 < y m} := by
    ext y; simp [φ, Real.one_lt_exp_iff]
  have hs : MeasurableSet {u : V → ℝ | 1 < u m} :=
    measurableSet_lt measurable_const (measurable_pi_apply m)
  have hcond : (hueslerReissExpMeasure Γ)[| {u : V → ℝ | 1 < u m}] =
      ((hueslerReissMeasure Γ)[| {y : EuclideanSpace ℝ V | 0 < y m}]).map φ := by
    ext t ht
    rw [hueslerReissExpMeasure_def, ProbabilityTheory.cond_apply hs, Measure.map_apply hφ ht,
      ← hpre, ProbabilityTheory.cond_apply (hφ hs), Measure.map_apply hφ hs,
      Measure.map_apply hφ (hs.inter ht), Set.preimage_inter]
  ext i j; rw [extremalVariogramRooted_apply, hcond]
  have hlog : Measurable fun u : V → ℝ ↦ Real.log (u i) - Real.log (u j) :=
    (Real.measurable_log.comp (measurable_pi_apply i)).sub
      (Real.measurable_log.comp (measurable_pi_apply j))
  rw [variance_map hlog.aemeasurable hφ.aemeasurable,
    show (fun u : V → ℝ ↦ Real.log (u i) - Real.log (u j)) ∘ φ =
      fun y : EuclideanSpace ℝ V ↦ y i - y j from funext fun y ↦ by simp [φ, Real.log_exp]]
  exact variance_sub_cond_hueslerReissMeasure hΓ m le_rfl i j
/-- **Population node-averaged extremal variogram recovery**. -/
theorem extremalVariogram_hueslerReissExpMeasure [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) : extremalVariogram (hueslerReissExpMeasure Γ) = Γ :=
  extremalVariogram_eq_of_forall_rooted (extremalVariogramRooted_hueslerReissExpMeasure hΓ)

end HueslerReissVariogramRecovery

/-! ### 5. Extremal Conditional Independence and Precision-Zero Characterization -/

local instance instStandardBorelSpaceEuclideanSpaceCountable {W : Type*} [Countable W] :
    StandardBorelSpace (EuclideanSpace ℝ W) :=
  let _ : PolishSpace (EuclideanSpace ℝ W) :=
    (PiLp.homeomorph 2 (fun _ : W ↦ ℝ)).isClosedEmbedding.polishSpace
  inferInstance
/-- **Extremal conditional independence**: coordinate blocks `A` and `B` are conditionally
independent given `C` under `exceedanceCondMeasure μ m` for every root `m`. -/
def ExtremalCondIndep {V : Type*} [Countable V] (μ : Measure (EuclideanSpace ℝ V))
    (A B C : Set V) : Prop := ∀ m : V, CondIndepFun
    (MeasurableSpace.comap (fun y : EuclideanSpace ℝ V ↦ fun c : C ↦ y c.1) inferInstance)
    (Measurable.of_eval fun c : C ↦ (measurable_pi_apply c.1).comp
      (MeasurableEquiv.toLp 2 (V → ℝ)).symm.measurable).comap_le
    (fun y : EuclideanSpace ℝ V ↦ fun a : A ↦ y a.1)
    (fun y : EuclideanSpace ℝ V ↦ fun b : B ↦ y b.1) (exceedanceCondMeasure μ m)
lemma extremalCondIndep_def {V : Type*} [Countable V] (μ : Measure (EuclideanSpace ℝ V))
    (A B C : Set V) : ExtremalCondIndep μ A B C = (∀ m : V, CondIndepFun
      (MeasurableSpace.comap (fun y : EuclideanSpace ℝ V ↦ fun c : C ↦ y c.1) inferInstance)
      (Measurable.of_eval fun c : C ↦ (measurable_pi_apply c.1).comp
        (MeasurableEquiv.toLp 2 (V → ℝ)).symm.measurable).comap_le
      (fun y : EuclideanSpace ℝ V ↦ fun a : A ↦ y a.1)
      (fun y : EuclideanSpace ℝ V ↦ fun b : B ↦ y b.1) (exceedanceCondMeasure μ m)) := rfl
/-- Characterization of `ProbabilityTheory.ExtremalCondIndep`. -/
@[simp, grind =] lemma extremalCondIndep_iff {V : Type*} [Countable V]
    {μ : Measure (EuclideanSpace ℝ V)} {A B C : Set V} :
    ExtremalCondIndep μ A B C ↔ (∀ m : V, CondIndepFun
      (MeasurableSpace.comap (fun y : EuclideanSpace ℝ V ↦ fun c : C ↦ y c.1) inferInstance)
      (Measurable.of_eval fun c : C ↦ (measurable_pi_apply c.1).comp
        (MeasurableEquiv.toLp 2 (V → ℝ)).symm.measurable).comap_le
      (fun y : EuclideanSpace ℝ V ↦ fun a : A ↦ y a.1)
      (fun y : EuclideanSpace ℝ V ↦ fun b : B ↦ y b.1) (exceedanceCondMeasure μ m)) := Iff.rfl
/-- **Density-factorization criterion for conditional independence**: if a finite measure `P` on
`E₃ × (E₁ × E₂)` has density `(x₃, (x₁, x₂)) ↦ f x₁ x₃ * g x₂ x₃` against `μ₃.prod (μ₁.prod μ₂)`,
then `x₁` and `x₂` are conditionally independent given `x₃` under `P`. -/
theorem condIndepFun_of_withDensity_prod_mul {E₁ E₂ E₃ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] [MeasurableSpace E₃] [StandardBorelSpace E₁] [StandardBorelSpace E₂]
    [StandardBorelSpace E₃] {μ₁ : Measure E₁} {μ₂ : Measure E₂} {μ₃ : Measure E₃}
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μ₃] {f : E₁ → E₃ → ℝ≥0∞}
    {g : E₂ → E₃ → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (hfin : IsFiniteMeasure ((μ₃.prod (μ₁.prod μ₂)).withDensity
      fun p : E₃ × (E₁ × E₂) ↦ f p.2.1 p.1 * g p.2.2 p.1)) :
    CondIndepFun (MeasurableSpace.comap (Prod.fst : E₃ × (E₁ × E₂) → E₃) inferInstance)
      measurable_fst.comap_le (fun p ↦ p.2.1) (fun p ↦ p.2.2)
      ((μ₃.prod (μ₁.prod μ₂)).withDensity
        fun p : E₃ × (E₁ × E₂) ↦ f p.2.1 p.1 * g p.2.2 p.1) := by classical
  let ρ : E₃ × (E₁ × E₂) → ℝ≥0∞ := fun p ↦ f p.2.1 p.1 * g p.2.2 p.1
  let P : Measure (E₃ × (E₁ × E₂)) := (μ₃.prod (μ₁.prod μ₂)).withDensity ρ
  have : IsFiniteMeasure P := hfin
  have hρ : Measurable ρ := (hf.comp ((measurable_fst.comp measurable_snd).prodMk
    measurable_fst)).mul (hg.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  let If (A : Set E₁) (x₃ : E₃) : ℝ≥0∞ := ∫⁻ x₁ in A, f x₁ x₃ ∂μ₁
  let Ig (B : Set E₂) (x₃ : E₃) : ℝ≥0∞ := ∫⁻ x₂ in B, g x₂ x₃ ∂μ₂
  have hIfm : ∀ {A : Set E₁}, MeasurableSet A → Measurable (If A) := fun hA ↦ by
    simpa only [If, ← lintegral_indicator hA, Set.indicator_apply, Function.uncurry_apply_pair]
      using (Measurable.ite (measurable_fst hA) hf measurable_const).lintegral_prod_left'
  have hIgm : ∀ {B : Set E₂}, MeasurableSet B → Measurable (Ig B) := fun hB ↦ by
    simpa only [Ig, ← lintegral_indicator hB, Set.indicator_apply, Function.uncurry_apply_pair]
      using (Measurable.ite (measurable_fst hB) hg measurable_const).lintegral_prod_left'
  have hslice : ∀ {A : Set E₁} {B : Set E₂} (x₃ : E₃),
      ∫⁻ y in A ×ˢ B, f y.1 x₃ * g y.2 x₃ ∂μ₁.prod μ₂ = If A x₃ * Ig B x₃ := fun {A B} x₃ ↦ by
    have hm12 : Measurable fun y : E₁ × E₂ ↦ f y.1 x₃ * g y.2 x₃ :=
      (hf.comp (measurable_fst.prodMk measurable_const)).mul
        (hg.comp (measurable_snd.prodMk measurable_const))
    have hmul : ∀ x₁ : E₁, ∫⁻ x₂ in B, f x₁ x₃ * g x₂ x₃ ∂μ₂ = f x₁ x₃ * Ig B x₃ := fun x₁ ↦
      lintegral_const_mul _ (hg.comp (measurable_id.prodMk measurable_const))
    rw [setLIntegral_prod _ hm12.aemeasurable]; simp_rw [hmul]
    exact lintegral_mul_const _ (hf.comp (measurable_id.prodMk measurable_const))
  have hmass : ∀ {A : Set E₁} {B : Set E₂} {C : Set E₃}, MeasurableSet A → MeasurableSet B →
      MeasurableSet C → P (C ×ˢ (A ×ˢ B)) = ∫⁻ x₃ in C, If A x₃ * Ig B x₃ ∂μ₃ := fun hA hB hC ↦ by
    rw [withDensity_apply _ (hC.prod (hA.prod hB)), setLIntegral_prod ρ hρ.aemeasurable]
    exact setLIntegral_congr_fun hC fun x₃ _ ↦ hslice x₃
  have hfin_int : ∫⁻ x₃, If Set.univ x₃ * Ig Set.univ x₃ ∂μ₃ < ⊤ := by
    have hu := hmass MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    simp only [Set.univ_prod_univ, setLIntegral_univ] at hu; rw [← hu]; exact measure_lt_top P _
  have hae_fin : ∀ᵐ x₃ ∂μ₃, If Set.univ x₃ * Ig Set.univ x₃ ≠ ⊤ :=
    (ae_lt_top ((hIfm MeasurableSet.univ).mul (hIgm MeasurableSet.univ)) hfin_int.ne).mono
      fun _ h ↦ h.ne
  have hcondExp_rect : ∀ {A : Set E₁} {B : Set E₂}, MeasurableSet A → MeasurableSet B →
      ∀ {φ : E₃ → ℝ}, Measurable φ → (∀ x₃, 0 ≤ φ x₃) → (∀ x₃, φ x₃ ≤ 1) →
      (∀ᵐ x₃ ∂μ₃, ENNReal.ofReal (φ x₃) * (If Set.univ x₃ * Ig Set.univ x₃) = If A x₃ * Ig B x₃) →
      P[(Prod.snd ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[P] fun p ↦ φ p.1 := by
    intro A B hA hB φ hφ hφ0 hφ1 hmul_ae
    have hint : Integrable (fun p : E₃ × (E₁ × E₂) ↦ φ p.1) P :=
      Integrable.of_bound (hφ.comp measurable_fst).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hφ0 p.1)]; exact hφ1 p.1)
    refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le
      ((integrable_const (1 : ℝ)).indicator (measurable_snd (hA.prod hB)))
      (fun _ _ _ ↦ hint.integrableOn) (fun s ⟨C, hC, hs⟩ _ ↦ ?_)
      ((hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable)).symm
    subst hs
    have hLHS : ∫ p in Prod.fst ⁻¹' C, φ p.1 ∂P = (∫⁻ x₃ in C, If A x₃ * Ig B x₃ ∂μ₃).toReal := by
      have hm_phi : Measurable fun p : E₃ × (E₁ × E₂) ↦ ENNReal.ofReal (φ p.1) :=
        hφ.ennreal_ofReal.comp measurable_fst
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p : E₃ × (E₁ × E₂) ↦ hφ0 p.1)
        (hφ.comp measurable_fst).aestronglyMeasurable.restrict]; congr 1
      rw [show (Prod.fst : E₃ × (E₁ × E₂) → E₃) ⁻¹' C = C ×ˢ Set.univ by ext p; simp,
        show P = (μ₃.prod (μ₁.prod μ₂)).withDensity ρ from rfl,
        setLIntegral_withDensity_eq_setLIntegral_mul _ hρ hm_phi (hC.prod MeasurableSet.univ),
        setLIntegral_prod _ (hρ.mul hm_phi).aemeasurable]
      refine (setLIntegral_congr_fun hC fun x₃ _ ↦ ?_).trans
        (lintegral_congr_ae (ae_restrict_of_ae hmul_ae))
      have hm_xy : Measurable fun y : E₁ × E₂ ↦ f y.1 x₃ * g y.2 x₃ :=
        (hf.comp (measurable_fst.prodMk measurable_const)).mul
          (hg.comp (measurable_snd.prodMk measurable_const))
      rw [show (fun y : E₁ × E₂ ↦ (ρ * fun p : E₃ × (E₁ × E₂) ↦ ENNReal.ofReal (φ p.1)) (x₃, y)) =
          fun y ↦ ENNReal.ofReal (φ x₃) * (f y.1 x₃ * g y.2 x₃) from funext fun y ↦ by
            dsimp [ρ]; ring, setLIntegral_univ, lintegral_const_mul _ hm_xy]
      have hu := hslice (A := Set.univ) (B := Set.univ) x₃
      rw [Set.univ_prod_univ, setLIntegral_univ] at hu; rw [hu]
    rw [hLHS, setIntegral_indicator (measurable_snd (hA.prod hB)), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real,
      show (Prod.fst ⁻¹' C) ∩ (Prod.snd ⁻¹' (A ×ˢ B)) = C ×ˢ (A ×ˢ B) by ext p; simp [and_comm],
      hmass hA hB hC]
  have hrat : ∀ (u v : E₃ → ℝ≥0∞), (∀ x, u x ≤ v x) → Measurable u → Measurable v →
      ∃ φ : E₃ → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
        ∀ x, v x ≠ ⊤ → ENNReal.ofReal (φ x) * v x = u x := fun u v huv hu hv ↦ by
    have hle1 : ∀ x, u x / v x ≤ 1 := fun x ↦ by
      rcases eq_or_ne (v x) 0 with h0 | hv0; · simp [h0, le_zero_iff.mp ((huv x).trans_eq h0)]
      · rcases eq_or_ne (v x) ⊤ with ht | _; · simp [ht]
        · exact ENNReal.div_le_of_le_mul (by simpa using huv x)
    refine ⟨fun x ↦ (u x / v x).toReal, (hu.div hv).ennreal_toReal,
      fun _ ↦ ENNReal.toReal_nonneg,
      fun x ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1 x),
      fun x hv_top ↦ ?_⟩
    rw [ENNReal.ofReal_toReal (lt_of_le_of_lt (hle1 x) ENNReal.one_lt_top).ne]
    rcases eq_or_ne (v x) 0 with h0 | hv0
    · simp [h0, le_zero_iff.mp ((huv x).trans_eq h0)]
    · exact ENNReal.div_mul_cancel hv0 hv_top
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul
    (by fun_prop : Measurable fun p : E₃ × E₁ × E₂ ↦ p.2.1)
    (by fun_prop : Measurable fun p : E₃ × E₁ × E₂ ↦ p.2.2)]
  intro A B hA hB
  have hA_le : ∀ x₃, If A x₃ ≤ If Set.univ x₃ := fun x₃ ↦ by
    dsimp only [If]; rw [setLIntegral_univ]; exact setLIntegral_le_lintegral A (fun x₁ ↦ f x₁ x₃)
  have hB_le : ∀ x₃, Ig B x₃ ≤ Ig Set.univ x₃ := fun x₃ ↦ by
    dsimp only [Ig]; rw [setLIntegral_univ]; exact setLIntegral_le_lintegral B (fun x₂ ↦ g x₂ x₃)
  obtain ⟨pF, hp_m, hp_0, hp_1, hp_eq⟩ := hrat _ _ hA_le (hIfm hA) (hIfm MeasurableSet.univ)
  obtain ⟨qF, hq_m, hq_0, hq_1, hq_eq⟩ := hrat _ _ hB_le (hIgm hB) (hIgm MeasurableSet.univ)
  have hceA := hcondExp_rect hA MeasurableSet.univ hp_m hp_0 hp_1 <| hae_fin.mono fun x₃ hx ↦ by
    rcases eq_or_ne (Ig Set.univ x₃) 0 with h0 | hIg0; · simp [h0]
    · rw [← mul_assoc, hp_eq x₃ fun htop ↦ hx (by simp [htop, hIg0])]
  have hceB := hcondExp_rect MeasurableSet.univ hB hq_m hq_0 hq_1 <| hae_fin.mono fun x₃ hx ↦ by
    rcases eq_or_ne (If Set.univ x₃) 0 with h0 | hIf0; · simp [h0]
    · rw [mul_comm (If Set.univ x₃), ← mul_assoc,
        hq_eq x₃ fun htop ↦ hx (by simp [htop, hIf0]), mul_comm]
  have hceAB := hcondExp_rect hA hB (hp_m.mul hq_m) (fun x₃ ↦ mul_nonneg (hp_0 x₃) (hq_0 x₃))
    (fun x₃ ↦ by simpa using mul_le_mul (hp_1 x₃) (hq_1 x₃) (hq_0 x₃) zero_le_one) <|
    hae_fin.mono fun x₃ hx ↦ by
      rcases eq_or_ne (If Set.univ x₃) 0 with h0 | hIf0
      · simp [h0, le_zero_iff.mp ((hA_le x₃).trans_eq h0)]
      · rcases eq_or_ne (Ig Set.univ x₃) 0 with h0 | hIg0
        · simp [h0, le_zero_iff.mp ((hB_le x₃).trans_eq h0)]
        · simp only [Pi.mul_apply, ENNReal.ofReal_mul (hp_0 x₃)]
          rw [show ENNReal.ofReal (pF x₃) * ENNReal.ofReal (qF x₃) *
                (If Set.univ x₃ * Ig Set.univ x₃) = (ENNReal.ofReal (pF x₃) * If Set.univ x₃) *
                (ENNReal.ofReal (qF x₃) * Ig Set.univ x₃) by ring,
            hp_eq x₃ fun htop ↦ hx (by simp [htop, hIg0]),
            hq_eq x₃ fun htop ↦ hx (by simp [htop, hIf0])]
  change P[((fun p ↦ p.2.1) ⁻¹' A ∩ (fun p ↦ p.2.2) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | _] =ᵐ[P]
    fun p ↦ P[((fun p ↦ p.2.1) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | _] p *
      P[((fun p ↦ p.2.2) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | _] p
  rw [show (fun p : E₃ × (E₁ × E₂) ↦ p.2.1) ⁻¹' A ∩ (fun p ↦ p.2.2) ⁻¹' B =
      Prod.snd ⁻¹' (A ×ˢ B) by ext p; simp,
    show (fun p : E₃ × (E₁ × E₂) ↦ p.2.1) ⁻¹' A = Prod.snd ⁻¹' (A ×ˢ Set.univ) by ext p; simp,
    show (fun p : E₃ × (E₁ × E₂) ↦ p.2.2) ⁻¹' B = Prod.snd ⁻¹' (Set.univ ×ˢ B) by ext p; simp]
  filter_upwards [hceAB, hceA, hceB] with p h1 h2 h3; rw [h1, h2, h3]; rfl
private lemma condIndepFun_comap_congr {Ω K L β γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace K] [MeasurableSpace L] [MeasurableSpace β]
    [MeasurableSpace γ] {k : Ω → K} {l : Ω → L} (hk : Measurable k) (hl : Measurable l)
    (heq : MeasurableSpace.comap k inferInstance = MeasurableSpace.comap l inferInstance)
    {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g)
    {μ : Measure Ω} [IsFiniteMeasure μ] :
    CondIndepFun (MeasurableSpace.comap k inferInstance) hk.comap_le f g μ ↔
      CondIndepFun (MeasurableSpace.comap l inferInstance) hl.comap_le f g μ := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hf hg,
    condIndepFun_iff_condExp_inter_preimage_eq_mul hf hg, heq]
private lemma condIndepFun_comp_measurableEquiv {Ω Ω' β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ] [MeasurableSpace δ] {e : Ω ≃ᵐ Ω'} {P : Measure Ω}
    [IsFiniteMeasure P] {k' : Ω' → δ} {f' : Ω' → β} {g' : Ω' → γ} (hk' : Measurable k')
    (hf' : Measurable f') (hg' : Measurable g')
    (h : CondIndepFun (MeasurableSpace.comap k' inferInstance) hk'.comap_le f' g' (P.map e)) :
    CondIndepFun (MeasurableSpace.comap (k' ∘ e) inferInstance)
      (hk'.comp e.measurable).comap_le (f' ∘ e) (g' ∘ e) P := by
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
    (hf'.comp e.measurable) (hg'.comp e.measurable) (hk'.comp e.measurable)]
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hf' hg' hk'] at h
  rw [show P.map (fun ω ↦ ((k' ∘ e) ω, (f' ∘ e) ω, (g' ∘ e) ω)) = (P.map e).map
      (fun ω' ↦ (k' ω', f' ω', g' ω')) by rw [Measure.map_map (by fun_prop) e.measurable]; rfl,
    h, ← Measure.compProd_eq_comp_prod, ← Measure.compProd_eq_comp_prod,
    Measure.map_map hk' e.measurable]
  refine Measure.compProd_congr ?_
  filter_upwards [condDistrib_map hk'.aemeasurable hf'.aemeasurable e.measurable.aemeasurable
    (ν := P), condDistrib_map hk'.aemeasurable hg'.aemeasurable e.measurable.aemeasurable
    (ν := P)] with z hzf hzg
  rw [Kernel.prod_apply, Kernel.prod_apply, hzf, hzg]
private lemma condIndepFun_sub_of_measurable {Ω K : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace K] {P : Measure Ω} [IsFiniteMeasure P] {k : Ω → K}
    (hk : Measurable k) {X Y Z : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable[MeasurableSpace.comap k inferInstance] Z)
    (hXY : CondIndepFun (MeasurableSpace.comap k inferInstance) hk.comap_le X Y P) :
    CondIndepFun (MeasurableSpace.comap k inferInstance) hk.comap_le (X - Z) (Y - Z) P := by
  let m' := MeasurableSpace.comap k inferInstance
  let m₁ := MeasurableSpace.comap X inferInstance; let m₂ := MeasurableSpace.comap Y inferInstance
  have hm₁ : m₁ ≤ mΩ := hX.comap_le; have hm₂ : m₂ ≤ mΩ := hY.comap_le
  have h1_sup : CondIndep m' m₁ (m₂ ⊔ m') hk.comap_le P :=
    ((condIndepFun_iff_condIndep _ _ _ _ _).mp hXY).sup_right hk.comap_le hm₁ hm₂ hk.comap_le
      ((subsigmaCondIndep_iff_condIndep (sup_le hm₂ hk.comap_le) hm₁ hk.comap_le).mp
        (subsigmaCondIndep_of_le_right (sup_le hm₂ hk.comap_le) hm₁ le_sup_right))
  have h_sup := (h1_sup.symm.sup_right hk.comap_le (sup_le hm₂ hk.comap_le) hm₁ hk.comap_le
    ((subsigmaCondIndep_iff_condIndep (sup_le hm₁ hk.comap_le) (sup_le hm₂ hk.comap_le)
      hk.comap_le).mp (subsigmaCondIndep_of_le_right (sup_le hm₁ hk.comap_le)
        (sup_le hm₂ hk.comap_le) le_sup_right))).symm
  exact (condIndepFun_iff_condIndep _ _ _ _ _).mpr
    (condIndep_of_condIndep_of_le_right (condIndep_of_condIndep_of_le_left h_sup
      (((comap_measurable X).mono le_sup_left le_rfl).sub (hZ.mono le_sup_right le_rfl)).comap_le)
      (((comap_measurable Y).mono le_sup_left le_rfl).sub (hZ.mono le_sup_right le_rfl)).comap_le)
private lemma condIndepFun_snd_of_prod {E₁ E₂ K : Type*} [MeasurableSpace E₁]
    [StandardBorelSpace E₁] [MeasurableSpace E₂] [StandardBorelSpace E₂] [mK : MeasurableSpace K]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {k : E₂ → K} {f g : E₂ → ℝ} (hk : Measurable k) (hf : Measurable f) (hg : Measurable g)
    (hprod : CondIndepFun
      (MeasurableSpace.comap (fun p : E₁ × E₂ ↦ (p.1, k p.2)) inferInstance)
      (by fun_prop : Measurable fun p : E₁ × E₂ ↦ (p.1, k p.2)).comap_le
      (fun p ↦ f p.2) (fun p ↦ g p.2) (μ₁.prod μ₂)) :
    CondIndepFun (MeasurableSpace.comap k mK) hk.comap_le f g μ₂ := by
  have hm₁' : MeasurableSpace.comap (fun p : E₁ × E₂ ↦ (p.1, k p.2)) inferInstance ≤
      (inferInstance : MeasurableSpace (E₁ × E₂)) :=
    (by fun_prop : Measurable fun p : E₁ × E₂ ↦ (p.1, k p.2)).comap_le
  have hce_proj : ∀ {A : Set E₂}, MeasurableSet A →
      (μ₁.prod μ₂)[(Prod.snd ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun p : E₁ × E₂ ↦ (p.1, k p.2)) inferInstance] =ᵐ[μ₁.prod μ₂]
        fun p ↦ μ₂[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap k mK] p.2 :=
    fun {A} hA ↦ by
      have hint1 : Integrable ((Prod.snd ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) (μ₁.prod μ₂) :=
        (integrable_const (1 : ℝ)).indicator (measurable_snd hA)
      have hint2 : Integrable (fun p : E₁ × E₂ ↦
          μ₂[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap k mK] p.2) (μ₁.prod μ₂) :=
        measurePreserving_snd.integrable_comp_of_integrable integrable_condExp
      have hm2 : Measurable[MeasurableSpace.comap (fun p : E₁ × E₂ ↦ (p.1, k p.2)) inferInstance]
          (fun p : E₁ × E₂ ↦
            μ₂[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap k mK] p.2) :=
        stronglyMeasurable_condExp.measurable.comp (show Measurable[MeasurableSpace.comap
            (fun p : E₁ × E₂ ↦ (p.1, k p.2)) inferInstance, MeasurableSpace.comap k mK] Prod.snd
          from fun _ ⟨t, ht, hs⟩ ↦
            hs ▸ ⟨Set.univ ×ˢ t, MeasurableSet.univ.prod ht, by ext p; simp⟩)
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm₁' hint1 (fun _ _ _ ↦ hint2.integrableOn)
        (fun S ⟨U, hU, hSU⟩ _ ↦ ?_) hm2.stronglyMeasurable.aestronglyMeasurable).symm
      subst hSU
      have he1 : ((fun p : E₁ × E₂ ↦ (p.1, k p.2)) ⁻¹' U).indicator
          ((Prod.snd ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) = fun p : E₁ × E₂ ↦
          (k ⁻¹' (Prod.mk p.1 ⁻¹' U)).indicator (A.indicator (fun _ ↦ (1 : ℝ))) p.2 := by
        funext p; by_cases hp1 : (p.1, k p.2) ∈ U <;> by_cases hp2 : p.2 ∈ A <;> simp [hp1, hp2]
      have he2 : ((fun p : E₁ × E₂ ↦ (p.1, k p.2)) ⁻¹' U).indicator (fun p : E₁ × E₂ ↦
          μ₂[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap k mK] p.2) =
          fun p : E₁ × E₂ ↦ (k ⁻¹' (Prod.mk p.1 ⁻¹' U)).indicator
            (μ₂[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap k mK]) p.2 := by
        funext p; by_cases hp1 : (p.1, k p.2) ∈ U <;> simp [hp1]
      have hU' : MeasurableSet ((fun p : E₁ × E₂ ↦ (p.1, k p.2)) ⁻¹' U) :=
        (measurable_fst.prodMk (hk.comp measurable_snd)) hU
      rw [← integral_indicator hU', ← integral_indicator hU', he1, he2,
        integral_prod _ (by rw [← he2]; exact hint2.indicator hU'),
        integral_prod _ (by rw [← he1]; exact hint1.indicator hU')]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
      have hx1U : MeasurableSet[MeasurableSpace.comap k mK] (k ⁻¹' (Prod.mk x₁ ⁻¹' U)) :=
        ⟨Prod.mk x₁ ⁻¹' U, hU.preimage measurable_prodMk_left, rfl⟩
      dsimp only
      rw [integral_indicator (hk.comap_le _ hx1U), integral_indicator (hk.comap_le _ hx1U)]
      exact setIntegral_condExp (μ := μ₂) hk.comap_le
        ((integrable_const (1 : ℝ)).indicator hA) hx1U
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul (μ := μ₂) hf hg]
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul
    (show Measurable fun p : E₁ × E₂ ↦ f p.2 from hf.comp measurable_snd)
    (show Measurable fun p : E₁ × E₂ ↦ g p.2 from hg.comp measurable_snd)] at hprod
  intro s t hs ht
  have hae : (fun p : E₁ × E₂ ↦ μ₂[(f ⁻¹' s ∩ g ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap k mK] p.2) =ᵐ[μ₁.prod μ₂] fun p : E₁ × E₂ ↦
      μ₂[(f ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap k mK] p.2 *
        μ₂[(g ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap k mK] p.2 := by
    filter_upwards [hce_proj ((hf hs).inter (hg ht)), hce_proj (hf hs), hce_proj (hg ht),
      hprod s t hs ht] with p hp1 hp2 hp3 hp
    change (μ₁.prod μ₂)[(Prod.snd ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t)).indicator (fun _ ↦ (1 : ℝ)) | _] p =
      (μ₁.prod μ₂)[(Prod.snd ⁻¹' (f ⁻¹' s)).indicator (fun _ ↦ (1 : ℝ)) | _] p *
        (μ₁.prod μ₂)[(Prod.snd ⁻¹' (g ⁻¹' t)).indicator (fun _ ↦ (1 : ℝ)) | _] p at hp
    rw [← hp1, ← hp2, ← hp3]; exact hp
  have hc_m : ∀ (U : Set E₂), Measurable fun ω : E₂ ↦
      μ₂[U.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap k mK] ω := fun U ↦
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap k mK) (μ := μ₂)
      (f := U.indicator (fun _ ↦ (1 : ℝ)))).measurable.mono hk.comap_le le_rfl
  have hae_map := (ae_map_iff measurable_snd.aemeasurable
    (measurableSet_eq_fun (hc_m _) ((hc_m _).mul (hc_m _)))).mpr hae
  rwa [(measurePreserving_snd (μ := μ₁) (ν := μ₂)).map_eq] at hae_map
private lemma condIndepFun_block_pair_iff_scalar {V : Type*} [Countable V]
    {μ : Measure (EuclideanSpace ℝ V)} [IsFiniteMeasure μ] {i j : V} (hij : i ≠ j) :
    CondIndepFun
      (MeasurableSpace.comap (fun y : EuclideanSpace ℝ V ↦
        fun c : ↥(Set.univ \ ({i, j} : Set V)) ↦ y c.1) inferInstance)
      (by fun_prop : Measurable (fun y : EuclideanSpace ℝ V ↦
        fun c : ↥(Set.univ \ ({i, j} : Set V)) ↦ y c.1)).comap_le
      (fun y : EuclideanSpace ℝ V ↦ fun a : ({i} : Set V) ↦ y a.1)
      (fun y : EuclideanSpace ℝ V ↦ fun b : ({j} : Set V) ↦ y b.1) μ ↔
    CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
      (measurable_restCoords i j).comap_le (fun y : EuclideanSpace ℝ V ↦ y i)
      (fun y : EuclideanSpace ℝ V ↦ y j) μ := by classical
  have hm_eq : MeasurableSpace.comap (fun y : EuclideanSpace ℝ V ↦
      fun c : ↥(Set.univ \ ({i, j} : Set V)) ↦ y c.1) inferInstance =
      MeasurableSpace.comap (restCoords i j) inferInstance := by
    rw [← blockSigma_eq_comap_restrict (fun v (y : EuclideanSpace ℝ V) ↦ y v),
      blockSigma_univ_sdiff_pair_eq_comap_restCoords]
  let ei := MeasurableEquiv.funUnique ({i} : Set V) ℝ
  let ej := MeasurableEquiv.funUnique ({j} : Set V) ℝ
  have hci : (fun y : EuclideanSpace ℝ V ↦ y i) = ei ∘ fun y (a : ({i} : Set V)) ↦ y a.1 := rfl
  have hcj : (fun y : EuclideanSpace ℝ V ↦ y j) = ej ∘ fun y (b : ({j} : Set V)) ↦ y b.1 := rfl
  have hci' : (fun y : EuclideanSpace ℝ V ↦ fun a : ({i} : Set V) ↦ y a.1) =
      ei.symm ∘ fun y : EuclideanSpace ℝ V ↦ y i := funext fun y ↦ funext fun ⟨a, ha⟩ ↦ by
    obtain rfl : a = i := Set.mem_singleton_iff.mp ha; simp [ei]
  have hcj' : (fun y : EuclideanSpace ℝ V ↦ fun b : ({j} : Set V) ↦ y b.1) =
      ej.symm ∘ fun y : EuclideanSpace ℝ V ↦ y j := funext fun y ↦ funext fun ⟨b, hb⟩ ↦ by
    obtain rfl : b = j := Set.mem_singleton_iff.mp hb; simp [ej]
  rw [condIndepFun_comap_congr (by fun_prop) (measurable_restCoords i j) hm_eq
    (by fun_prop) (by fun_prop)]
  exact ⟨fun h ↦ by simpa [hci, hcj] using h.comp ei.measurable ej.measurable,
    fun h ↦ by simpa [hci', hcj'] using h.comp ei.symm.measurable ej.symm.measurable⟩
private def pairRestSumEquiv {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    {v : V // v ≠ i ∧ v ≠ j} ⊕ Fin 2 ≃ V where
  toFun | Sum.inl v => v.1 | Sum.inr ⟨0, _⟩ => i | Sum.inr ⟨_ + 1, _⟩ => j
  invFun v := if hvi : v = i then Sum.inr 0 else if hvj : v = j then Sum.inr 1
    else Sum.inl ⟨v, hvi, hvj⟩
  left_inv | Sum.inl v => by simp [v.2.1, v.2.2] | Sum.inr k => by fin_cases k <;> simp [hij.symm]
  right_inv v := by
    by_cases hvi : v = i; · simp [hvi]
    · by_cases hvj : v = j; · subst hvj; simp [hvi]
      · simp [hvi, hvj]
private def pairRestSplitEquiv {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    EuclideanSpace ℝ V ≃ᵐ EuclideanSpace ℝ {v : V // v ≠ i ∧ v ≠ j} × (ℝ × ℝ) where
  toFun y := (restCoords i j y, (y i, y j))
  invFun p := WithLp.toLp 2 fun v ↦
    if hvi : v = i then p.2.1 else if hvj : v = j then p.2.2 else p.1 ⟨v, hvi, hvj⟩
  left_inv y := by
    ext v; by_cases hvi : v = i; · simp [hvi]
    · by_cases hvj : v = j; · subst hvj; simp [hvi]
      · simp [hvi, hvj, restCoords_apply]
  right_inv p := Prod.ext (PiLp.ext fun v ↦ by simp [restCoords_apply, v.2.1, v.2.2])
    (Prod.ext (by simp) (by simp [hij.symm]))
  measurable_toFun := (measurable_restCoords i j).prodMk
    (((measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 _).symm.measurable).prodMk
      ((measurable_pi_apply j).comp (MeasurableEquiv.toLp 2 _).symm.measurable))
  measurable_invFun := (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun v ↦ by
    by_cases hvi : v = i; · simp only [hvi, ↓reduceDIte]; exact measurable_fst.comp measurable_snd
    · by_cases hvj : v = j
      · subst hvj; simp only [hvi, ↓reduceDIte]; exact measurable_snd.comp measurable_snd
      · simp only [hvi, hvj, ↓reduceDIte]
        exact ((measurable_pi_apply (⟨v, hvi, hvj⟩ : {w : V // w ≠ i ∧ w ≠ j})).comp
          (MeasurableEquiv.toLp 2 _).symm.measurable).comp measurable_fst)

@[simp] private lemma pairRestSplitEquiv_apply {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j)
    (y : EuclideanSpace ℝ V) : pairRestSplitEquiv hij y = (restCoords i j y, (y i, y j)) := rfl
private lemma pairRestSplitEquiv_symm_apply {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j)
    (p : EuclideanSpace ℝ {v : V // v ≠ i ∧ v ≠ j} × (ℝ × ℝ)) (v : V) :
    ((pairRestSplitEquiv hij).symm p) v =
      if hvi : v = i then p.2.1 else if hvj : v = j then p.2.2 else p.1 ⟨v, hvi, hvj⟩ := rfl

section PairwiseCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma volume_preserving_pairRestSplitEquiv {i j : V} (hij : i ≠ j) :
    MeasurePreserving (pairRestSplitEquiv hij) volume volume := by
  let e₅ := ((MeasurableEquiv.toLp 2 (V → ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (pairRestSumEquiv hij)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)))).trans
    ((MeasurableEquiv.toLp 2 _).prodCongr MeasurableEquiv.finTwoArrow)
  rw [show ⇑(pairRestSplitEquiv hij) = ⇑e₅ from
    funext fun _ ↦ Prod.ext (PiLp.ext fun _ ↦ rfl) (Prod.ext rfl rfl)]
  exact ((PiLp.volume_preserving_toLp {v : V // v ≠ i ∧ v ≠ j}).prod
      (volume_preserving_finTwoArrow ℝ)).comp ((volume_measurePreserving_sumPiEquivProdPi _).comp
    (((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (pairRestSumEquiv hij)).symm _).comp
      (PiLp.volume_preserving_ofLp V)))
private lemma condIndepFun_exceedanceCondMeasure_of_prec_eq_zero [Nonempty V] {Γ : Matrix V V ℝ}
    (hΓ : Γ.IsCondNegDef) {i j : V} (hij : i ≠ j) (h0 : hueslerReissPrecision Γ i j = 0)
    (m : V) : CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
      (measurable_restCoords i j).comap_le (fun y : EuclideanSpace ℝ V ↦ y i)
      (fun y : EuclideanSpace ℝ V ↦ y j) (exceedanceCondMeasure (hueslerReissMeasure Γ) m) := by
  let Rest := {v : V // v ≠ i ∧ v ≠ j}; let e := pairRestSplitEquiv hij
  let s : Set (EuclideanSpace ℝ V) := {y | 0 < y m}
  let P := exceedanceCondMeasure (hueslerReissMeasure Γ) m
  have : IsProbabilityMeasure P := isProbabilityMeasure_exceedanceCondMeasure_hueslerReiss hΓ m
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 _ m).measurable
  have hmap_P : P.map e = volume.withDensity fun p : EuclideanSpace ℝ Rest × (ℝ × ℝ) ↦
      (hueslerReissMeasure Γ s)⁻¹ * s.indicator (hueslerReissPDF Γ) (e.symm p) := by
    rw [show P = exceedanceCondMeasure (hueslerReissMeasure Γ) m from rfl,
      exceedanceCondMeasure_def, hueslerReissMeasure_def,
      cond_withDensity_eq hs (by simpa [hueslerReissMeasure_def] using
        (hueslerReissMeasure_halfspace_pos hΓ m le_rfl).1.ne'), MeasurableEquiv.map_withDensity,
      (volume_preserving_pairRestSplitEquiv hij).map_eq, ← hueslerReissMeasure_def]
  let Θ := hueslerReissPrecision Γ; let μΓ := hueslerReissMean Γ
  have h0ij : Θ i j = 0 := h0
  have h0ji : Θ j i = 0 := by
    simpa [Θ, h0] using (isHermitian_hueslerReissPrecision hΓ.symm).apply i j
  let q (u v : V) (y : EuclideanSpace ℝ V) : ℝ := Θ u v * (y u - μΓ u) * (y v - μΓ v)
  let Qf (xi : ℝ) (z : EuclideanSpace ℝ Rest) : ℝ :=
    ∑ u : V, ∑ v : V, if u ≠ j ∧ v ≠ j then q u v (e.symm (z, (xi, 0))) else 0
  let Qg (xj : ℝ) (z : EuclideanSpace ℝ Rest) : ℝ :=
    ∑ u : V, ∑ v : V, if (u = j ∨ v = j) ∧ u ≠ i ∧ v ≠ i then q u v (e.symm (z, (0, xj))) else 0
  have hquad_split : ∀ (z : EuclideanSpace ℝ Rest) (xi xj : ℝ),
      ⟪e.symm (z, (xi, xj)) - WithLp.toLp 2 μΓ,
        Θ.toEuclideanLin (e.symm (z, (xi, xj)) - WithLp.toLp 2 μΓ)⟫ = Qf xi z + Qg xj z := by
    intro z xi xj; rw [inner_toEuclideanLin_eq_sum']; simp only [Qf, Qg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    change q u v (e.symm (z, (xi, xj))) = _; dsimp only [e, q]
    by_cases huj : u = j <;> by_cases hvj : v = j
    · subst huj hvj; simp [pairRestSplitEquiv_symm_apply hij, hij.symm]
    · subst huj; by_cases hvi : v = i
      · subst hvi; simp [h0ji, hij.symm]
      · simp [pairRestSplitEquiv_symm_apply hij, hij.symm, hvi]
    · by_cases hui : u = i
      · subst hui hvj; simp [h0ij, hij]
      · subst hvj; simp [pairRestSplitEquiv_symm_apply hij, hij.symm, hui]
    · simp [pairRestSplitEquiv_symm_apply hij, huj, hvj]
  have hsum_split : ∀ (z : EuclideanSpace ℝ Rest) (xi xj : ℝ),
      ∑ v : V, (e.symm (z, (xi, xj))) v = (xi + ∑ v : Rest, z v) + xj := fun z xi xj ↦ by
    rw [(Fintype.sum_equiv (pairRestSumEquiv hij) _ (fun v ↦ (e.symm (z, (xi, xj))) v)
        fun _ ↦ rfl).symm, Fintype.sum_sum_type, Fin.sum_univ_two]
    dsimp only [e, pairRestSumEquiv, Equiv.coe_fn_mk]
    simp only [pairRestSplitEquiv_symm_apply hij, hij.symm, ↓reduceDIte]
    have hl : ∀ w : Rest, (if h : w.1 = i then xi else if h' : w.1 = j then xj
        else z ⟨w.1, h, h'⟩) = z w := fun w ↦ by simp [w.2.1, w.2.2]
    simp only [hl]; ring
  let ind₁ : ℝ → EuclideanSpace ℝ Rest → ℝ≥0∞ := fun xi z ↦ if hm : m = i then
    (if 0 < xi then 1 else 0) else if hm' : m = j then 1 else
      (if 0 < z ⟨m, hm, hm'⟩ then 1 else 0)
  let ind₂ : ℝ → EuclideanSpace ℝ Rest → ℝ≥0∞ := fun xj _ ↦
    if m = j then (if 0 < xj then 1 else 0) else 1
  have hind_eq : ∀ z xi xj, ind₁ xi z * ind₂ xj z =
      if e.symm (z, (xi, xj)) ∈ s then 1 else 0 := fun z xi xj ↦ by
    change ind₁ xi z * ind₂ xj z = if 0 < (e.symm (z, (xi, xj))) m then 1 else 0
    dsimp only [e]; simp only [pairRestSplitEquiv_symm_apply hij, ind₁, ind₂]
    by_cases hmi : m = i; · subst hmi; simp [hij]
    · by_cases hmj : m = j; · subst hmj; simp [hmi]
      · simp [hmi, hmj]
  let C0 : ℝ≥0∞ := (hueslerReissMeasure Γ s)⁻¹ * ENNReal.ofReal (hueslerReissNormConst Γ)⁻¹
  let f : ℝ → EuclideanSpace ℝ Rest → ℝ≥0∞ := fun xi z ↦ C0 * ind₁ xi z * ENNReal.ofReal (Real.exp
    (-(1 / 2 : ℝ) * Qf xi z - (Fintype.card V : ℝ)⁻¹ * (xi + ∑ v : Rest, z v)))
  let g : ℝ → EuclideanSpace ℝ Rest → ℝ≥0∞ := fun xj z ↦
    ind₂ xj z * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * Qg xj z - (Fintype.card V : ℝ)⁻¹ * xj))
  have hfg : ∀ z xi xj, f xi z * g xj z = (C0 * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * Qf xi z -
      (Fintype.card V : ℝ)⁻¹ * (xi + ∑ v : Rest, z v))) * ENNReal.ofReal (Real.exp
      (-(1 / 2 : ℝ) * Qg xj z - (Fintype.card V : ℝ)⁻¹ * xj))) * (ind₁ xi z * ind₂ xj z) :=
    fun _ _ _ ↦ by dsimp only [f, g]; ring
  have hfac : ∀ p : EuclideanSpace ℝ Rest × (ℝ × ℝ),
      (hueslerReissMeasure Γ s)⁻¹ * s.indicator (hueslerReissPDF Γ) (e.symm p) =
        f p.2.1 p.1 * g p.2.2 p.1 := by
    rintro ⟨z, ⟨xi, xj⟩⟩; by_cases hmem : e.symm (z, (xi, xj)) ∈ s
    · have hsupp : e.symm (z, (xi, xj)) ∈ multivariateParetoSupport V := ⟨m, hmem⟩
      rw [Set.indicator_of_mem hmem, hueslerReissPDF_def, hueslerReissPDFReal_def,
        hueslerReissUnnormDensity_def, Set.indicator_of_mem hsupp,
        show -(1 / 2 : ℝ) * ⟪e.symm (z, (xi, xj)) - WithLp.toLp 2 μΓ,
              Θ.toEuclideanLin (e.symm (z, (xi, xj)) - WithLp.toLp 2 μΓ)⟫ -
            (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (e.symm (z, (xi, xj))) v =
            (-(1 / 2 : ℝ) * Qf xi z - (Fintype.card V : ℝ)⁻¹ * (xi + ∑ v : Rest, z v)) +
              (-(1 / 2 : ℝ) * Qg xj z - (Fintype.card V : ℝ)⁻¹ * xj) by
          rw [hquad_split, hsum_split]; ring,
        Real.exp_add, ENNReal.ofReal_mul (inv_nonneg.mpr (hueslerReissNormConst_pos hΓ).le),
        ENNReal.ofReal_mul (Real.exp_pos _).le, hfg, hind_eq]
      simp only [hmem, ↓reduceIte, mul_one]; dsimp only [C0]; ring
    · rw [Set.indicator_of_notMem hmem, mul_zero, hfg, hind_eq]
      simp only [hmem, ↓reduceIte, mul_zero]
  have hm_ite : ∀ {φ : ℝ × EuclideanSpace ℝ Rest → ℝ}, Measurable φ →
      Measurable fun a ↦ (if 0 < φ a then (1 : ℝ≥0∞) else 0) := fun hφ ↦
    Measurable.ite (measurableSet_lt measurable_const hφ) measurable_const measurable_const
  have hq_m : ∀ (u v : V) {φ : ℝ × EuclideanSpace ℝ Rest → EuclideanSpace ℝ V},
      Measurable φ → Measurable fun p ↦ q u v (φ p) := fun u v _ hφ ↦
    (measurable_const.mul (((PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) u).measurable.comp hφ).sub
      measurable_const)).mul (((PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) v).measurable.comp
        hφ).sub measurable_const)
  have hQf_m : Measurable (Function.uncurry Qf) :=
    Finset.measurable_sum Finset.univ fun u _ ↦ Finset.measurable_sum Finset.univ fun v _ ↦ by
      split_ifs
      · exact hq_m u v (e.symm.measurable.comp (measurable_snd.prodMk (measurable_fst.prodMk
          (measurable_const : Measurable fun _ : ℝ × EuclideanSpace ℝ Rest ↦ (0 : ℝ)))))
      · exact measurable_const
  have hQg_m : Measurable (Function.uncurry Qg) :=
    Finset.measurable_sum Finset.univ fun u _ ↦ Finset.measurable_sum Finset.univ fun v _ ↦ by
      split_ifs
      · exact hq_m u v (e.symm.measurable.comp (measurable_snd.prodMk
          ((measurable_const : Measurable fun _ : ℝ × EuclideanSpace ℝ Rest ↦ (0 : ℝ)).prodMk
            measurable_fst)))
      · exact measurable_const
  have hf_meas : Measurable (Function.uncurry f) := by
    have hind1_m : Measurable (Function.uncurry ind₁) := by
      dsimp only [Function.uncurry, ind₁]; split_ifs
      · exact hm_ite measurable_fst
      · exact measurable_const
      · exact hm_ite ((PiLp.continuous_apply 2 (fun _ : Rest ↦ ℝ) _).measurable.comp
          measurable_snd)
    exact (measurable_const.mul hind1_m).mul (Real.continuous_exp.measurable.comp (Measurable.sub
      (measurable_const.mul hQf_m)
      (measurable_const.mul (measurable_fst.add (Finset.measurable_sum Finset.univ fun v _ ↦
        (PiLp.continuous_apply 2 (fun _ : Rest ↦ ℝ) v).measurable.comp
          measurable_snd))))).ennreal_ofReal
  have hg_meas : Measurable (Function.uncurry g) := by
    have hind2_m : Measurable (Function.uncurry ind₂) := by
      dsimp only [Function.uncurry, ind₂]; split_ifs
      · exact hm_ite measurable_fst
      · exact measurable_const
    exact hind2_m.mul (Real.continuous_exp.measurable.comp (Measurable.sub
      (measurable_const.mul hQg_m) (measurable_const.mul measurable_fst))).ennreal_ofReal
  have hfin : IsFiniteMeasure (((volume : Measure (EuclideanSpace ℝ Rest)).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))).withDensity
      fun p : EuclideanSpace ℝ Rest × (ℝ × ℝ) ↦ f p.2.1 p.1 * g p.2.2 p.1) := by
    rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod, ← funext hfac, ← hmap_P]
    exact Measure.isFiniteMeasure_map P e
  have hci_map : CondIndepFun
      (MeasurableSpace.comap (Prod.fst : EuclideanSpace ℝ Rest × (ℝ × ℝ) → _) inferInstance)
      measurable_fst.comap_le (fun p ↦ p.2.1) (fun p ↦ p.2.2) (P.map e) := by
    convert condIndepFun_of_withDensity_prod_mul hf_meas hg_meas hfin
    rw [hmap_P, funext hfac, Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact condIndepFun_comp_measurableEquiv (e := e) measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hci_map
/-- **Precision-zero characterization of extremal conditional independence**: for
`3 ≤ Fintype.card V`, conditionally negative definite `Γ`, and `i ≠ j`, `{i}` and `{j}` are
extremally conditionally independent given `Set.univ \ {i, j}` under `hueslerReissMeasure Γ` iff
`hueslerReissPrecision Γ i j = 0`. -/
theorem extremalCondIndep_pair_hueslerReiss_iff_prec_eq_zero (hcard : 3 ≤ Fintype.card V)
    {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) {i j : V} (hij : i ≠ j) :
    ExtremalCondIndep (hueslerReissMeasure Γ) {i} {j} (Set.univ \ ({i, j} : Set V)) ↔
      hueslerReissPrecision Γ i j = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hECI; rw [extremalCondIndep_iff] at hECI
    obtain ⟨m, hm⟩ : (Finset.univ \ ({i, j} : Finset V)).Nonempty := by
      rw [← Finset.card_pos]; have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V)
        {i, j}; rw [Finset.card_univ, Finset.univ_inter] at hs
      have hle : ({i, j} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hm
    rcases hm with ⟨hmi, hmj⟩
    have : IsProbabilityMeasure (exceedanceCondMeasure (hueslerReissMeasure Γ) m) :=
      isProbabilityMeasure_exceedanceCondMeasure_hueslerReiss hΓ m
    let Rest2 := {v : V // v ≠ i ∧ v ≠ j}
    have hsub : CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
        (measurable_restCoords i j).comap_le (fun y : EuclideanSpace ℝ V ↦ y i - y m)
        (fun y : EuclideanSpace ℝ V ↦ y j - y m)
        (exceedanceCondMeasure (hueslerReissMeasure Γ) m) := by
      refine condIndepFun_sub_of_measurable (measurable_restCoords i j) (by fun_prop)
        (by fun_prop) ?_ ((condIndepFun_block_pair_iff_scalar hij).mp (hECI m))
      change Measurable[MeasurableSpace.comap (restCoords i j) inferInstance]
        ((fun z : EuclideanSpace ℝ Rest2 ↦ z ⟨m, hmi, hmj⟩) ∘ restCoords i j)
      exact (PiLp.continuous_apply 2 (fun _ : Rest2 ↦ ℝ) ⟨m, hmi, hmj⟩).measurable.comp
        (comap_measurable _)
    let mi : {k : V // k ≠ m} := ⟨i, Ne.symm hmi⟩; let mj : {k : V // k ≠ m} := ⟨j, Ne.symm hmj⟩
    have hmij : mi ≠ mj := fun h ↦ hij (congrArg Subtype.val h)
    let Rest3 := {v : {k : V // k ≠ m} // v ≠ mi ∧ v ≠ mj}
    let φ : EuclideanSpace ℝ Rest2 → ℝ × EuclideanSpace ℝ Rest3 := fun z ↦
      (z ⟨m, hmi, hmj⟩, WithLp.toLp 2 fun w : Rest3 ↦ z ⟨w.1.1, fun h ↦ w.2.1 (Subtype.ext h),
        fun h ↦ w.2.2 (Subtype.ext h)⟩ - z ⟨m, hmi, hmj⟩)
    let φ_inv : ℝ × EuclideanSpace ℝ Rest3 → EuclideanSpace ℝ Rest2 := fun p ↦
      WithLp.toLp 2 fun v ↦ if hv : v.1 = m then p.1 else p.2 ⟨⟨v.1, hv⟩,
        fun h ↦ v.2.1 (congrArg Subtype.val h), fun h ↦ v.2.2 (congrArg Subtype.val h)⟩ + p.1
    have hφ_m : Measurable φ :=
      ((PiLp.continuous_apply 2 (fun _ : Rest2 ↦ ℝ) ⟨m, hmi, hmj⟩).measurable).prodMk
        ((MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun w : Rest3 ↦
          ((PiLp.continuous_apply 2 (fun _ : Rest2 ↦ ℝ) ⟨w.1.1, fun h ↦ w.2.1 (Subtype.ext h),
              fun h ↦ w.2.2 (Subtype.ext h)⟩).measurable).sub
            (PiLp.continuous_apply 2 (fun _ : Rest2 ↦ ℝ) ⟨m, hmi, hmj⟩).measurable))
    have hφ_inv_m : Measurable φ_inv :=
      (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun v ↦ by
        by_cases hv : v.1 = m <;> simp only [hv, ↓reduceDIte]
        · exact measurable_fst
        · exact ((PiLp.continuous_apply 2 (fun _ : Rest3 ↦ ℝ) _).measurable.comp
            measurable_snd).add measurable_fst)
    have hφ_comp : ∀ y : EuclideanSpace ℝ V,
        φ (restCoords i j y) = (y m, restCoords mi mj ((hueslerReissShiftEquiv m y).2)) :=
      fun y ↦ by ext <;> simp [φ, restCoords_apply, hueslerReissShiftEquiv_apply]
    have hm_comap : MeasurableSpace.comap (restCoords i j) inferInstance =
        MeasurableSpace.comap (fun p : EuclideanSpace ℝ V ↦
          (p m, restCoords mi mj (hueslerReissShiftEquiv m p).2)) inferInstance := le_antisymm
      (by
        rw [show restCoords i j = φ_inv ∘ fun p ↦ (p m, restCoords mi mj
              (hueslerReissShiftEquiv m p).2) by
              funext y; ext v; rw [Function.comp_apply, ← hφ_comp y]
              by_cases hv : v.1 = m <;> simp [φ, φ_inv, hv], ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hφ_inv_m.comap_le)
      (by
        rw [show (fun p : EuclideanSpace ℝ V ↦ (p m, restCoords mi mj
              (hueslerReissShiftEquiv m p).2)) = φ ∘ restCoords i j from
              funext fun y ↦ (hφ_comp y).symm, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hφ_m.comap_le)
    let e := hueslerReissShiftEquiv m
    let γ := multivariateGaussian (hueslerReissCondMean Γ m) (hueslerReissCondCov Γ m)
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hmap_shift : (exceedanceCondMeasure (hueslerReissMeasure Γ) m).map e =
        (expMeasure 1).prod γ := map_shiftEquiv_exceedanceCondMeasure_hueslerReiss hΓ m
    have hprod_ci : CondIndepFun
        (MeasurableSpace.comap (fun p : ℝ × EuclideanSpace ℝ {k : V // k ≠ m} ↦
          (p.1, restCoords mi mj p.2)) inferInstance)
        (measurable_fst.prodMk ((measurable_restCoords mi mj).comp measurable_snd)).comap_le
        (fun p ↦ p.2 mi) (fun p ↦ p.2 mj) ((expMeasure 1).prod γ) := by
      have : IsProbabilityMeasure ((exceedanceCondMeasure (hueslerReissMeasure Γ) m).map e) :=
        (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
      have hsub_shift := (condIndepFun_comap_congr (measurable_restCoords i j)
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ V ↦ (y m, restCoords mi mj (e y).2))
        hm_comap (by fun_prop) (by fun_prop)).mp hsub
      have hcd_in : CondIndepFun
          (MeasurableSpace.comap (fun y : EuclideanSpace ℝ V ↦
            (y m, restCoords mi mj (e y).2)) inferInstance)
          (by fun_prop : Measurable fun y : EuclideanSpace ℝ V ↦
            (y m, restCoords mi mj (e y).2)).comap_le
          (fun y : EuclideanSpace ℝ V ↦ y i - y m)
          (fun y : EuclideanSpace ℝ V ↦ y j - y m)
          (((exceedanceCondMeasure (hueslerReissMeasure Γ) m).map e).map e.symm) := by
        convert hsub_shift using 1; rw [Measure.map_map e.symm.measurable e.measurable]; simp [e]
      have hcd := condIndepFun_comp_measurableEquiv (e := e.symm)
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ V ↦ (y m, restCoords mi mj (e y).2))
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ V ↦ y i - y m)
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ V ↦ y j - y m) hcd_in
      simpa only [show (fun y : EuclideanSpace ℝ V ↦ (y m, restCoords mi mj (e y).2)) ∘ e.symm =
          fun p : ℝ × EuclideanSpace ℝ {k : V // k ≠ m} ↦ (p.1, restCoords mi mj p.2) from
            funext fun ⟨t, z⟩ ↦ Prod.ext (by simp [e]) (PiLp.ext fun w ↦ by simp [e, w.1.2]),
        show (fun y : EuclideanSpace ℝ V ↦ y i - y m) ∘ e.symm =
          fun p : ℝ × EuclideanSpace ℝ {k : V // k ≠ m} ↦ p.2 mi from
            funext fun ⟨t, z⟩ ↦ by simp [e, mi, Ne.symm hmi],
        show (fun y : EuclideanSpace ℝ V ↦ y j - y m) ∘ e.symm =
          fun p : ℝ × EuclideanSpace ℝ {k : V // k ≠ m} ↦ p.2 mj from
            funext fun ⟨t, z⟩ ↦ by simp [e, mj, Ne.symm hmj], hmap_shift] using hcd
    have hgauss_ci := condIndepFun_snd_of_prod (measurable_restCoords mi mj)
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ {k : V // k ≠ m} ↦ z mi)
      (by fun_prop : Measurable fun z : EuclideanSpace ℝ {k : V // k ≠ m} ↦ z mj) hprod_ci
    rw [condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero _
      (posDef_hueslerReissCondCov hΓ m) hmij, hueslerReissCondCov_def,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (posDef_submatrix_hueslerReissPrecision hΓ Subtype.val_injective
          ⟨m, fun ⟨k, hk⟩ ↦ k.2 hk⟩).isUnit), Matrix.submatrix_apply] at hgauss_ci
    exact hgauss_ci
  · rw [extremalCondIndep_iff]; intro h0 m
    have := isProbabilityMeasure_exceedanceCondMeasure_hueslerReiss hΓ m
    exact (condIndepFun_block_pair_iff_scalar hij).mpr
      (condIndepFun_exceedanceCondMeasure_of_prec_eq_zero hΓ hij h0 m)
/-- Scalar-coordinate characterization of extremal conditional independence for Hüsler–Reiss
Pareto laws. -/
theorem condIndepFun_exceedanceCondMeasure_hueslerReiss_iff_prec_eq_zero
    (hcard : 3 ≤ Fintype.card V) {Γ : Matrix V V ℝ} (hΓ : Γ.IsCondNegDef) {i j : V}
    (hij : i ≠ j) :
    (∀ m : V, CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
      (measurable_restCoords i j).comap_le (fun y : EuclideanSpace ℝ V ↦ y i)
      (fun y : EuclideanSpace ℝ V ↦ y j) (exceedanceCondMeasure (hueslerReissMeasure Γ) m)) ↔
      hueslerReissPrecision Γ i j = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [← extremalCondIndep_pair_hueslerReiss_iff_prec_eq_zero hcard hΓ hij, extremalCondIndep_iff]
  refine forall_congr' fun m ↦ ?_
  have := isProbabilityMeasure_exceedanceCondMeasure_hueslerReiss hΓ m
  exact (condIndepFun_block_pair_iff_scalar hij).symm

end PairwiseCharacterization
/-- Endpoints `{0}` and `{2}` are extremally conditionally independent given `{1}` under
`hueslerReissMeasure finThreePathVariogram`. -/
theorem extremalCondIndep_finThreePathVariogram_zero_two :
    ExtremalCondIndep (hueslerReissMeasure finThreePathVariogram) {0} {2} {1} := by
  have hs : ({(1 : Fin 3)} : Set (Fin 3)) = Set.univ \ ({0, 2} : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp
  rw [hs, extremalCondIndep_pair_hueslerReiss_iff_prec_eq_zero (by decide)
    isCondNegDef_finThreePathVariogram (by decide), hueslerReissPrecision_finThreePathVariogram]
  simp
/-- Adjacent vertices `{0}` and `{1}` are **not** extremally conditionally independent given `{2}`
under `hueslerReissMeasure finThreePathVariogram`. -/
theorem not_extremalCondIndep_finThreePathVariogram_zero_one :
    ¬ ExtremalCondIndep (hueslerReissMeasure finThreePathVariogram) {0} {1} {2} := by
  have hs : ({(2 : Fin 3)} : Set (Fin 3)) = Set.univ \ ({0, 1} : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp
  rw [hs, extremalCondIndep_pair_hueslerReiss_iff_prec_eq_zero (by decide)
    isCondNegDef_finThreePathVariogram (by decide), hueslerReissPrecision_finThreePathVariogram]
  norm_num
/-- Non-vacuity and separation witness on `Fin 3` for Hüsler–Reiss Pareto graphical models. -/
theorem exists_hueslerReissPareto_witnesses : ∃ Γ : Matrix (Fin 3) (Fin 3) ℝ,
    Γ.IsCondNegDef ∧ IsProbabilityMeasure (hueslerReissMeasure Γ) ∧
      (∀ m : Fin 3, rootedExtremalVariogram (hueslerReissMeasure Γ) m = Γ) ∧
      ExtremalCondIndep (hueslerReissMeasure Γ) {0} {2} {1} ∧
      ¬ ExtremalCondIndep (hueslerReissMeasure Γ) {0} {1} {2} :=
  ⟨finThreePathVariogram, isCondNegDef_finThreePathVariogram,
    isProbabilityMeasure_hueslerReissMeasure isCondNegDef_finThreePathVariogram,
    rootedExtremalVariogram_hueslerReiss isCondNegDef_finThreePathVariogram,
    extremalCondIndep_finThreePathVariogram_zero_two,
    not_extremalCondIndep_finThreePathVariogram_zero_one⟩

end ProbabilityTheory
