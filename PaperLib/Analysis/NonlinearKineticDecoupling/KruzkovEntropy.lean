module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kružkov Scalar Entropy Solution Definitions and Test-Function Integration

Core definitions and test-function integration-by-parts lemmas for multidimensional scalar
conservation laws $\partial_t u + \mathrm{div}_x F(u) = 0$ on $[0, \infty) \times \mathbb{R}^d$
in Kružkov's entropy framework.

## Main declarations

- Space-time test functions and shifts: `IsSmoothCompactTestOn`, `IsNonnegSmoothCompactTestOn`,
  `isNonnegSmoothCompactTestOn_mul`, `spatialShift`, `locallyIntegrableOn_comp_homeomorph`,
  `isNonnegSmoothCompactTestOn_comp_symm`.
- Compact-support differentiation and integration by parts: `eq_zero_of_notMem_tsupport`,
  `fderiv_eq_zero_of_notMem_tsupport`, `deriv_eq_zero_of_notMem_tsupport`, `deriv_fst_eq_fderiv`,
  `integral_fderiv_eq_zero_of_hasCompactSupport`, `integral_deriv_eq_zero_of_hasCompactSupport`,
  `integrable_deriv_t_smoothCompactTest`, `integral_deriv_t_smoothCompactTest_eq_zero`,
  `isSmoothCompactTestOn_swap`, `integrable_deriv_x_smoothCompactTest`,
  `integral_deriv_x_smoothCompactTest_eq_zero`, `integral_mul_deriv_eq_neg_integral`.
- Kružkov scalar entropy solution predicates: `kruzkovVectorFlux`, `SatisfiesKruzkovEntropyOn`,
  `IsKruzkovEntropySolution`, `kruzkovScalarMaxSpeed`, `kruzkovScalarMaxSpeed_nonneg`,
  `KruzkovScalarKatoConeContraction`, `isKruzkovEntropySolution_const`.
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace MeasureTheory

/-! ### Section 1: Space-Time Test Functions, Spatial Shifts, and Integration by Parts -/

section TestFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth compactly supported test function $\varphi \in C_c^\infty(D; \mathbb{R})$ on a
space-time domain $D \subseteq \mathbb{R} \times E$. -/
def IsSmoothCompactTestOn (D : Set (ℝ × E)) (φ : ℝ × E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- Characterization of `IsSmoothCompactTestOn` by smoothness, compact support, and support
containment in $D$. -/
@[simp, grind =]
lemma isSmoothCompactTestOn_iff {D : Set (ℝ × E)} {φ : ℝ × E → ℝ} :
    IsSmoothCompactTestOn D φ ↔ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D :=
  Iff.rfl

/-- A smooth compactly supported test function on $D$ is $C^\infty$. -/
lemma IsSmoothCompactTestOn.contDiff {D : Set (ℝ × E)} {φ : ℝ × E → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) : ContDiff ℝ ∞ φ := hφ.1

/-- A smooth compactly supported test function on $D$ has compact support. -/
lemma IsSmoothCompactTestOn.hasCompactSupport {D : Set (ℝ × E)} {φ : ℝ × E → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) : HasCompactSupport φ := hφ.2.1

/-- The topological support of a smooth compactly supported test function on $D$ lies in $D$. -/
lemma IsSmoothCompactTestOn.tsupport_subset {D : Set (ℝ × E)} {φ : ℝ × E → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) : tsupport φ ⊆ D := hφ.2.2

/-- Non-negative smooth compactly supported test function
$\varphi \in C_c^\infty(D; [0, \infty))$ on $D \subseteq \mathbb{R} \times E$. -/
def IsNonnegSmoothCompactTestOn (D : Set (ℝ × E)) (φ : ℝ × E → ℝ) : Prop :=
  IsSmoothCompactTestOn D φ ∧ ∀ p : ℝ × E, 0 ≤ φ p

/-- Characterization of `IsNonnegSmoothCompactTestOn` as a smooth compactly supported test function
on $D$ that is pointwise non-negative. -/
@[grind =]
lemma isNonnegSmoothCompactTestOn_iff {D : Set (ℝ × E)} {φ : ℝ × E → ℝ} :
    IsNonnegSmoothCompactTestOn D φ ↔ IsSmoothCompactTestOn D φ ∧ ∀ p : ℝ × E, 0 ≤ φ p := Iff.rfl

/-- Forget non-negativity of a test function in `IsNonnegSmoothCompactTestOn`. -/
lemma IsNonnegSmoothCompactTestOn.isSmoothCompactTestOn {D : Set (ℝ × E)} {φ : ℝ × E → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn D φ) : IsSmoothCompactTestOn D φ := hφ.1

/-- Pointwise non-negativity of a test function in `IsNonnegSmoothCompactTestOn`. -/
lemma IsNonnegSmoothCompactTestOn.nonneg {D : Set (ℝ × E)} {φ : ℝ × E → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn D φ) (p : ℝ × E) : 0 ≤ φ p := hφ.2 p

/-- Tensor product $(t, x) \mapsto b_t(t) b_x(x)$ of non-negative smooth compactly supported
profiles with $\mathrm{supp}(b_t) \subseteq (0, \infty)$ is a non-negative test function on
$(0, \infty) \times E$. -/
lemma isNonnegSmoothCompactTestOn_mul {bt : ℝ → ℝ} {bx : E → ℝ} (hbt_cd : ContDiff ℝ ∞ bt)
    (hbt_cs : HasCompactSupport bt) (hbt_nn : ∀ t, 0 ≤ bt t) (hbt_ts : tsupport bt ⊆ Set.Ioi 0)
    (hbx_cd : ContDiff ℝ ∞ bx) (hbx_cs : HasCompactSupport bx) (hbx_nn : ∀ x, 0 ≤ bx x) :
    IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun p : ℝ × E ↦ bt p.1 * bx p.2) := by
  refine ⟨⟨(hbt_cd.comp contDiff_fst).mul (hbx_cd.comp contDiff_snd),
    HasCompactSupport.of_support_subset_isCompact (hbt_cs.isCompact.prod hbx_cs.isCompact)
      fun p hp ↦ ⟨subset_tsupport bt fun h0 ↦ hp (by simp [h0]),
        subset_tsupport bx fun h0 ↦ hp (by simp [h0])⟩, fun p hp ↦ ?_⟩,
    fun p ↦ mul_nonneg (hbt_nn p.1) (hbx_nn p.2)⟩
  have hsub : tsupport (fun q : ℝ × E ↦ bt q.1 * bx q.2) ⊆ (tsupport bt) ×ˢ Set.univ :=
    closure_minimal (fun q hq ↦ ⟨subset_tsupport bt fun h0 ↦ hq (by simp [h0]), trivial⟩)
      ((isClosed_tsupport bt).prod isClosed_univ)
  exact ⟨hbt_ts (hsub hp).1, trivial⟩

end TestFunctions

section ShiftsAndIntegration

/-- Spatial translation operator $(\tau_h v)(x) = v(x - h)$ on a type with subtraction. -/
def spatialShift {E α : Type*} [Sub E] (h : E) (v : E → α) (x : E) : α := v (x - h)

/-- Definitional equality for `spatialShift`. -/
lemma spatialShift_def {E α : Type*} [Sub E] (h : E) (v : E → α) :
    spatialShift h v = fun x ↦ v (x - h) := rfl

/-- Pointwise evaluation of the spatial shift operator: `spatialShift h v x = v (x - h)`. -/
@[simp, grind =]
lemma spatialShift_apply {E α : Type*} [Sub E] (h : E) (v : E → α) (x : E) :
    spatialShift h v x = v (x - h) := rfl

/-- Shifting by zero is the identity on functions. -/
@[simp]
lemma spatialShift_zero {E α : Type*} [AddGroup E] (v : E → α) : spatialShift (0 : E) v = v := by
  ext x; simp [spatialShift]

/-- Composition of spatial shifts adds the translation vectors. -/
lemma spatialShift_spatialShift {E α : Type*} [AddCommGroup E] (a b : E) (v : E → α) :
    spatialShift a (spatialShift b v) = spatialShift (a + b) v := by
  ext x; simp [spatialShift, sub_sub]

/-- Pullback of local integrability along a measure-preserving homeomorphism between open sets. -/
lemma locallyIntegrableOn_comp_homeomorph {X Y E : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [NormedAddCommGroup E]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ₜ Y) (hmp : MeasurePreserving e μ ν)
    {D₁ : Set X} {D₂ : Set Y} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hmaps : Set.MapsTo e D₁ D₂)
    {g : Y → E} (hg : LocallyIntegrableOn g D₂ ν) :
    LocallyIntegrableOn (g ∘ e) D₁ μ := fun p hp ↦ by
  obtain ⟨U, hU, hi⟩ := hg (e p) (hmaps hp)
  rw [hD₂.nhdsWithin_eq (hmaps hp)] at hU
  exact ⟨e ⁻¹' U, (hD₁.nhdsWithin_eq hp).symm ▸ e.continuous.continuousAt hU,
    (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hi⟩

/-- Precomposition with the smooth inverse of a space-time homeomorphism preserves non-negative
smooth compactly supported test functions. -/
lemma isNonnegSmoothCompactTestOn_comp_symm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : (ℝ × X) ≃ₜ (ℝ × Y))
    (hcd : ContDiff ℝ ∞ (e.symm : ℝ × Y → ℝ × X)) {D₁ : Set (ℝ × X)} {D₂ : Set (ℝ × Y)}
    (hmaps : Set.MapsTo e.symm D₂ᶜ D₁ᶜ) {φ : ℝ × X → ℝ} (hφ : IsNonnegSmoothCompactTestOn D₁ φ) :
    IsNonnegSmoothCompactTestOn D₂ (φ ∘ e.symm) :=
  ⟨⟨hφ.isSmoothCompactTestOn.contDiff.comp hcd,
    hφ.isSmoothCompactTestOn.hasCompactSupport.comp_homeomorph e.symm, fun _ hp ↦
      Classical.byContradiction fun hnp ↦
        hmaps hnp (hφ.isSmoothCompactTestOn.tsupport_subset
          ((tsupport_comp_subset_preimage φ e.symm.continuous) hp))⟩,
    fun p ↦ hφ.nonneg (e.symm p)⟩

/-- A function vanishes outside its topological support. -/
lemma eq_zero_of_notMem_tsupport {X α : Type*} [TopologicalSpace X] [Zero α]
    {g : X → α} {x : X} (hx : x ∉ tsupport g) : g x = 0 :=
  Classical.byContradiction fun hne ↦ hx (subset_tsupport g hne)

private lemma eventuallyEq_zero_of_notMem_tsupport {X α : Type*} [TopologicalSpace X] [Zero α]
    {g : X → α} {x : X} (hx : x ∉ tsupport g) : g =ᶠ[nhds x] 0 :=
  Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hx)
    fun _ hy ↦ eq_zero_of_notMem_tsupport hy

/-- The Fréchet derivative vanishes outside the topological support. -/
lemma fderiv_eq_zero_of_notMem_tsupport {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x : E}
    (hx : x ∉ tsupport g) : fderiv ℝ g x = 0 := by
  simpa using (eventuallyEq_zero_of_notMem_tsupport hx).fderiv_eq

/-- The one-dimensional derivative vanishes outside the topological support. -/
lemma deriv_eq_zero_of_notMem_tsupport {g : ℝ → ℝ} {t : ℝ} (ht : t ∉ tsupport g) :
    deriv g t = 0 := by
  simpa using (eventuallyEq_zero_of_notMem_tsupport ht).deriv_eq

/-- Partial time derivative expressed via the space-time Fréchet derivative. -/
lemma deriv_fst_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × E) :
    deriv (fun t ↦ φ (t, p.2)) p.1 = fderiv ℝ φ p (1, 0) :=
  ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

/-- The integral over $E$ of any directional Fréchet derivative $x \mapsto Dg(x)(v)$ of a $C^1$
compactly supported function $g : E \to \mathbb{R}$ vanishes. -/
theorem integral_fderiv_eq_zero_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) (v : E) :
    ∫ x : E, fderiv ℝ g x v = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall (0 : E) (max R 1 + ‖v‖))
    |>.exists_bound_of_continuousOn (hg.continuous_fderiv one_ne_zero).continuousOn
  have hbound : ∀ k : ℕ, ∀ x : E,
      ‖((k : ℝ) + 1) * (g (x + ((k : ℝ) + 1)⁻¹ • v) - g x)‖ ≤
        Set.indicator (Metric.closedBall (0 : E) (max R 1 + ‖v‖)) (fun _ ↦ C * ‖v‖) x := by
    intro k x
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    by_cases hx : x ∈ Metric.closedBall (0 : E) (max R 1 + ‖v‖)
    · rw [Set.indicator_of_mem hx, norm_mul, Real.norm_of_nonneg hk.le]
      have hseg : ∀ y ∈ convexHull ℝ {x, x + ((k : ℝ) + 1)⁻¹ • v}, ‖fderiv ℝ g y‖ ≤ C := by
        intro y _
        by_cases hyR : y ∈ Metric.closedBall (0 : E) (max R 1 + ‖v‖)
        · exact hC y hyR
        · have hy_ts : y ∉ tsupport g := fun hm ↦ hyR (Metric.closedBall_subset_closedBall
            (by linarith [le_max_left R 1, norm_nonneg v]) (hR hm))
          rw [fderiv_eq_zero_of_notMem_tsupport hy_ts, norm_zero]
          exact (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self (by positivity)))
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y _ ↦ hg.differentiable one_ne_zero y) hseg (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ rfl))
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)] at hmvt
      calc ((k : ℝ) + 1) * ‖g (x + ((k : ℝ) + 1)⁻¹ • v) - g x‖ ≤
          ((k : ℝ) + 1) * (C * (((k : ℝ) + 1)⁻¹ * ‖v‖)) := mul_le_mul_of_nonneg_left hmvt hk.le
        _ = C * ‖v‖ := by field_simp
    · rw [Set.indicator_of_notMem hx]
      have hx0 : g x = 0 := eq_zero_of_notMem_tsupport fun hm ↦ hx
        (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 1, norm_nonneg v])
          (hR hm))
      have hxv0 : g (x + ((k : ℝ) + 1)⁻¹ • v) = 0 := eq_zero_of_notMem_tsupport fun hm ↦ hx (by
        have hmr := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hmr ⊢
        have hnv : ‖((k : ℝ) + 1)⁻¹ • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (norm_nonneg v) hinv
        have htri := norm_sub_le (x + ((k : ℝ) + 1)⁻¹ • v) (((k : ℝ) + 1)⁻¹ • v)
        rw [add_sub_cancel_right] at htri; linarith [le_max_left R 1])
      simp [hx0, hxv0]
  have hint_g : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hsupp
  have hzero : ∀ k : ℕ, ∫ x : E, ((k : ℝ) + 1) * (g (x + ((k : ℝ) + 1)⁻¹ • v) - g x) = 0 :=
    fun k ↦ by
      rw [integral_const_mul, integral_sub (hint_g.comp_add_right _) hint_g,
        integral_add_right_eq_self g (((k : ℝ) + 1)⁻¹ • v), sub_self, mul_zero]
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ ∫ x : E, ((k : ℝ) + 1) * (g (x + ((k : ℝ) + 1)⁻¹ • v) - g x))
      Filter.atTop (nhds (∫ x : E, fderiv ℝ g x v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall fun k ↦ (continuous_const.mul
        ((hg.continuous.comp (continuous_id.add continuous_const)).sub
          hg.continuous)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall (hbound k))
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hd : HasDerivAt (fun s : ℝ ↦ g (x + s • v)) (fderiv ℝ g x v) 0 := by
      have hf : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
        simpa using (hg.differentiable one_ne_zero x).hasFDerivAt
      have hcomp := hf.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v))
      rw [zero_add, one_smul] at hcomp
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hseq : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
        (Filter.Eventually.of_forall fun k ↦ Set.mem_compl_singleton_iff.mpr (by positivity))
    exact (hd.tendsto_slope_zero.comp hseq).congr fun k ↦ by
      dsimp only [Function.comp_apply]; simp [smul_eq_mul]
  exact tendsto_nhds_unique htend (by simp_rw [hzero]; exact tendsto_const_nhds)

/-- The integral over $\mathbb{R}$ of the derivative of a $C^1$ compactly supported function
vanishes. -/
theorem integral_deriv_eq_zero_of_hasCompactSupport {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 :=
  integral_fderiv_eq_zero_of_hasCompactSupport hg hsupp 1

/-- Integrability on $\mathbb{R} \times E$ of the partial time derivative $\partial_t \varphi$
of a smooth compactly supported test function $\varphi$. -/
lemma integrable_deriv_t_smoothCompactTest {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {D : Set (ℝ × E)} {φ : ℝ × E → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    Integrable (fun p : ℝ × E ↦ deriv (fun t ↦ φ (t, p.2)) p.1) volume := by
  have : IsFiniteMeasureOnCompacts (volume : Measure (ℝ × E)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hfn : (fun p : ℝ × E ↦ deriv (fun t ↦ φ (t, p.2)) p.1) =
      fun p ↦ fderiv ℝ φ p (1, 0) := funext (deriv_fst_eq_fderiv h1)
  refine Continuous.integrable_of_hasCompactSupport (by rw [hfn]; fun_prop)
    (HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport.isCompact fun p hp ↦ ?_)
  by_contra hnp
  exact hp (by simp [deriv_fst_eq_fderiv h1 p, fderiv_eq_zero_of_notMem_tsupport hnp])

/-- The integral over $D$ of the partial time derivative $\partial_t \varphi$ of a smooth compactly
supported test function on $D$ vanishes. -/
theorem integral_deriv_t_smoothCompactTest_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {D : Set (ℝ × E)} {φ : ℝ × E → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    ∫ p in D, deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := by
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hout : ∀ p ∉ D, deriv (fun t ↦ φ (t, p.2)) p.1 = 0 := fun p hp ↦ by
    simp [deriv_fst_eq_fderiv h1 p,
      fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ.tsupport_subset hm)]
  have hint := integrable_deriv_t_smoothCompactTest hφ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout, Measure.volume_eq_prod,
    integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  have hslice : ∀ x : E, ∫ t : ℝ, deriv (fun s ↦ φ (s, x)) t = 0 := fun x ↦
    integral_deriv_eq_zero_of_hasCompactSupport (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact
        (hφ.hasCompactSupport.isCompact.image continuous_fst)
        fun s hs ↦ ⟨(s, x), subset_tsupport φ hs, rfl⟩)
  simp [hslice]

/-- Coordinate swap preserves smooth compactly supported test functions on $\mathbb{R}^2$. -/
lemma isSmoothCompactTestOn_swap {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) : IsSmoothCompactTestOn (Prod.swap ⁻¹' D) (φ ∘ Prod.swap) :=
  ⟨hφ.contDiff.comp (contDiff_snd.prodMk contDiff_fst),
    hφ.hasCompactSupport.comp_homeomorph (Homeomorph.prodComm ℝ ℝ), fun _ hp ↦
      hφ.tsupport_subset (closure_minimal (s := Function.support (φ ∘ Prod.swap))
        (t := Prod.swap ⁻¹' tsupport φ) (fun _ hq ↦ subset_tsupport φ hq)
        ((isClosed_tsupport φ).preimage continuous_swap) hp)⟩

/-- Integrability on $\mathbb{R} \times \mathbb{R}$ of the partial spatial derivative
$\partial_x \varphi$ of a smooth compactly supported test function $\varphi$. -/
lemma integrable_deriv_x_smoothCompactTest {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) :
    Integrable (fun p : ℝ × ℝ ↦ deriv (fun x ↦ φ (p.1, x)) p.2) volume := by
  have hi := integrable_deriv_t_smoothCompactTest (isSmoothCompactTestOn_swap hφ)
  rw [Measure.volume_eq_prod] at hi ⊢
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).integrable_comp_emb
    (Homeomorph.prodComm ℝ ℝ).measurableEmbedding |>.mpr hi

/-- The integral over $D \subseteq \mathbb{R}^2$ of the partial spatial derivative
$\partial_x \varphi$ of a smooth compactly supported test function on $D$ vanishes. -/
theorem integral_deriv_x_smoothCompactTest_eq_zero {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn D φ) :
    ∫ p in D, deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
  have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have h := integral_deriv_t_smoothCompactTest_eq_zero (isSmoothCompactTestOn_swap hφ)
  rw [Measure.volume_eq_prod] at h ⊢
  rwa [← hmp.setIntegral_preimage_emb (Homeomorph.prodComm ℝ ℝ).measurableEmbedding] at h

/-- Integration-by-parts identity $\int_{\mathbb{R}} t \, g'(t) \, dt = -\int_{\mathbb{R}} g(t) \,
dt$ for $C^1$ compactly supported functions $g : \mathbb{R} \to \mathbb{R}$. -/
theorem integral_mul_deriv_eq_neg_integral {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) : ∫ t : ℝ, t * deriv g t = -∫ t : ℝ, g t := by
  have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ s * g s) t = g t + t * deriv g t := fun t ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ s * g s) (1 * g t + t * deriv g t) t :=
      (hasDerivAt_id t).mul (hg.differentiable one_ne_zero t).hasDerivAt
    rw [one_mul] at hmul; exact hmul.deriv
  have h0 : ∫ t : ℝ, deriv (fun s : ℝ ↦ s * g s) t = 0 :=
    integral_deriv_eq_zero_of_hasCompactSupport (contDiff_id.mul hg) hsupp.mul_left
  have hi1 : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hsupp
  have hi2 : Integrable (fun t : ℝ ↦ t * deriv g t) volume :=
    (continuous_id.mul (hg.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hsupp.deriv.mul_left
  simp_rw [hd] at h0; rw [integral_add hi1 hi2] at h0; linarith

end ShiftsAndIntegration

/-! ### Section 2: Kružkov Flux, Entropy Solutions, and Kato Cone Contraction -/

section KruzkovDefs

variable {d : ℕ}

/-- Multidimensional Kružkov scalar entropy flux vector
$\mathrm{sgn}(u - k) (F(u) - F(k)) \in \mathbb{R}^d$ associated with $F : \mathbb{R} \to
\mathbb{R}^d$ and parameter $k \in \mathbb{R}$. -/
noncomputable def kruzkovVectorFlux (F : ℝ → EuclideanSpace ℝ (Fin d))
    (k u : ℝ) : EuclideanSpace ℝ (Fin d) :=
  Real.sign (u - k) • (F u - F k)

/-- Explicit formula for the Kružkov scalar entropy flux vector `kruzkovVectorFlux`. -/
@[simp, grind =]
lemma kruzkovVectorFlux_apply (F : ℝ → EuclideanSpace ℝ (Fin d)) (k u : ℝ) :
    kruzkovVectorFlux F k u = Real.sign (u - k) • (F u - F k) := rfl

/-- The Kružkov scalar entropy flux vector vanishes on the diagonal $u = k$. -/
lemma kruzkovVectorFlux_self (F : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℝ) :
    kruzkovVectorFlux F k k = 0 := by
  simp [kruzkovVectorFlux]

/-- Symmetry of the Kružkov scalar entropy flux vector in $(k, u)$. -/
lemma kruzkovVectorFlux_comm (F : ℝ → EuclideanSpace ℝ (Fin d)) (k u : ℝ) :
    kruzkovVectorFlux F k u = kruzkovVectorFlux F u k := by
  simp only [kruzkovVectorFlux_apply]
  rw [show k - u = -(u - k) by ring, Real.sign_neg, neg_smul, ← smul_neg, neg_sub]

/-- Distributional Kružkov scalar entropy inequalities on a space-time domain
$D \subseteq \mathbb{R} \times \mathbb{R}^d$ for $\partial_t u + \mathrm{div}_x F(u) = 0$. -/
def SatisfiesKruzkovEntropyOn (D : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrableOn u D volume ∧
    LocallyIntegrableOn (F ∘ u) D volume ∧
    ∀ (k : ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsNonnegSmoothCompactTestOn D φ →
      0 ≤ ∫ p in D,
        (|u p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
          fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovVectorFlux F k (u p)))

/-- Unfolding characterization of `SatisfiesKruzkovEntropyOn`. -/
@[grind =]
lemma satisfiesKruzkovEntropyOn_iff {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesKruzkovEntropyOn D F u ↔
      LocallyIntegrableOn u D volume ∧
        LocallyIntegrableOn (F ∘ u) D volume ∧
        ∀ (k : ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
          IsNonnegSmoothCompactTestOn D φ →
          0 ≤ ∫ p in D,
            (|u p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
              fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovVectorFlux F k (u p))) :=
  Iff.rfl

/-- Local integrability of $u$ on $D$ extracted from `SatisfiesKruzkovEntropyOn`. -/
lemma SatisfiesKruzkovEntropyOn.locallyIntegrableOn {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : SatisfiesKruzkovEntropyOn D F u) : LocallyIntegrableOn u D volume := hu.1

/-- Local integrability of the composed flux $F \circ u$ on $D$ extracted from
`SatisfiesKruzkovEntropyOn`. -/
lemma SatisfiesKruzkovEntropyOn.locallyIntegrableOn_flux {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : SatisfiesKruzkovEntropyOn D F u) : LocallyIntegrableOn (F ∘ u) D volume := hu.2.1

/-- Distributional Kružkov entropy inequality for a constant $k \in \mathbb{R}$ and a non-negative
smooth compactly supported test function $\varphi$ on $D$. -/
lemma SatisfiesKruzkovEntropyOn.entropy_ineq {D : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : SatisfiesKruzkovEntropyOn D F u) (k : ℝ) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn D φ) :
    0 ≤ ∫ p in D, (|u p - k| * deriv (fun t ↦ φ (t, p.2)) p.1 +
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 (kruzkovVectorFlux F k (u p))) := hu.2.2 k φ hφ

/-- Full Cauchy-problem Kružkov entropy solution predicate on $[0, \infty) \times \mathbb{R}^d$
for $\partial_t u + \mathrm{div}_x F(u) = 0$ with initial datum $u_0$ and $C([0, \infty);
L^1_{\mathrm{loc}}(\mathbb{R}^d))$ trace continuity. -/
def IsKruzkovEntropySolution (F : ℝ → EuclideanSpace ℝ (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemLp (Function.uncurry u) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∧
    (∀ t ≥ 0, LocallyIntegrable (u t) volume) ∧
    u 0 =ᵐ[volume] u₀ ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ≥ 0,
      Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
        (nhdsWithin t₀ (Set.Ici 0)) (nhds 0)) ∧
    SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F (Function.uncurry u)

section EntropySolutionAPI

variable {F : ℝ → EuclideanSpace ℝ (Fin d)}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Unfolding characterization of `IsKruzkovEntropySolution`. -/
@[grind =]
lemma isKruzkovEntropySolution_iff :
    IsKruzkovEntropySolution F u₀ u ↔
      MemLp (Function.uncurry u) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∧
        (∀ t ≥ 0, LocallyIntegrable (u t) volume) ∧ u 0 =ᵐ[volume] u₀ ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ≥ 0,
          Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
            (nhdsWithin t₀ (Set.Ici 0)) (nhds 0)) ∧
        SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F (Function.uncurry u) := Iff.rfl

/-- Space-time $L^\infty$ membership on $(0, \infty) \times \mathbb{R}^d$ for a Kružkov entropy
solution. -/
lemma IsKruzkovEntropySolution.memLp_top (hu : IsKruzkovEntropySolution F u₀ u) :
    MemLp (Function.uncurry u) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := hu.1

/-- Spatial local integrability of $u(t, \cdot)$ for every time $t \ge 0$. -/
lemma IsKruzkovEntropySolution.locallyIntegrable (hu : IsKruzkovEntropySolution F u₀ u)
    {t : ℝ} (ht : 0 ≤ t) : LocallyIntegrable (u t) volume := hu.2.1 t ht

/-- Almost-everywhere agreement of the time-$0$ trace $u(0, \cdot)$ with the initial datum
$u_0$. -/
lemma IsKruzkovEntropySolution.ae_eq_zero (hu : IsKruzkovEntropySolution F u₀ u) :
    u 0 =ᵐ[volume] u₀ := hu.2.2.1

/-- Strong $L^1$ continuity of $t \mapsto u(t, \cdot)$ on compact subsets $K \subseteq \mathbb{R}^d$
at every time $t_0 \ge 0$. -/
lemma IsKruzkovEntropySolution.tendsto_l1 (hu : IsKruzkovEntropySolution F u₀ u)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := hu.2.2.2.1 K hK t₀ ht₀

/-- Distributional Kružkov entropy condition on $(0, \infty) \times \mathbb{R}^d$ for a Kružkov
entropy solution. -/
lemma IsKruzkovEntropySolution.satisfiesKruzkovEntropyOn (hu : IsKruzkovEntropySolution F u₀ u) :
    SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F (Function.uncurry u) := hu.2.2.2.2

end EntropySolutionAPI

/-- Maximum scalar characteristic speed $M = \sup \{\|F'(s)\| : |s| \le
\max(\|u_0\|_{L^\infty}, \|v_0\|_{L^\infty})\}$ governing Kato cone contraction. -/
noncomputable def kruzkovScalarMaxSpeed (F : ℝ → EuclideanSpace ℝ (Fin d))
    (u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  let bound := max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal
  sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-bound) bound)

/-- Explicit supremum formula for `kruzkovScalarMaxSpeed`. -/
@[grind =]
lemma kruzkovScalarMaxSpeed_apply (F : ℝ → EuclideanSpace ℝ (Fin d))
    (u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    kruzkovScalarMaxSpeed F u₀ v₀ =
      sSup ((fun s : ℝ ↦ ‖deriv F s‖) ''
        Set.Icc (-max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal)
          (max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal)) := rfl

/-- Symmetry of `kruzkovScalarMaxSpeed` in the two initial data $u_0$ and $v_0$. -/
lemma kruzkovScalarMaxSpeed_comm (F : ℝ → EuclideanSpace ℝ (Fin d))
    (u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    kruzkovScalarMaxSpeed F u₀ v₀ = kruzkovScalarMaxSpeed F v₀ u₀ := by
  simp [kruzkovScalarMaxSpeed, max_comm]

/-- Non-negativity of `kruzkovScalarMaxSpeed` for any $C^1$ flux $F$. -/
theorem kruzkovScalarMaxSpeed_nonneg {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ kruzkovScalarMaxSpeed F u₀ v₀ := by
  let bound := max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal
  have hb : 0 ≤ bound := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  have hbdd := (isCompact_Icc (a := -bound) (b := bound)).bddAbove_image
    ((hF.continuous_deriv le_rfl).norm.continuousOn)
  exact (norm_nonneg (deriv F 0)).trans (le_csSup hbdd ⟨0, ⟨by linarith, hb⟩, rfl⟩)

/-- Finite-speed Kato cone contraction inequality for $[u(t, x) - v(t, x)]_+ =
\max(u(t, x) - v(t, x), 0)$ on Euclidean balls expanding at speed `kruzkovScalarMaxSpeed`. -/
def KruzkovScalarKatoConeContraction (F : ℝ → EuclideanSpace ℝ (Fin d))
    (u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R t : ℝ), 0 < R → 0 ≤ t →
    ∫ x in Metric.ball x₀ R, max (u t x - v t x) 0 ≤
      ∫ x in Metric.ball x₀ (R + kruzkovScalarMaxSpeed F u₀ v₀ * t), max (u₀ x - v₀ x) 0

/-- Unfolding characterization of `KruzkovScalarKatoConeContraction`. -/
@[grind =]
lemma kruzkovScalarKatoConeContraction_iff {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    KruzkovScalarKatoConeContraction F u₀ v₀ u v ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R t : ℝ), 0 < R → 0 ≤ t →
        ∫ x in Metric.ball x₀ R, max (u t x - v t x) 0 ≤
          ∫ x in Metric.ball x₀ (R + kruzkovScalarMaxSpeed F u₀ v₀ * t), max (u₀ x - v₀ x) 0 :=
  Iff.rfl

/-- **Base case (under standard Lean axioms)**: every constant state $c \in \mathbb{R}$ defines an
unconditional
global Kružkov scalar entropy solution on $[0, \infty) \times \mathbb{R}^d$ for any flux $F$. -/
theorem isKruzkovEntropySolution_const {d : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsKruzkovEntropySolution F (fun _ ↦ c) (fun _ _ ↦ c) := by
  let D := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
  refine ⟨memLp_top_const c, fun _ _ ↦ locallyIntegrable_const c, Filter.EventuallyEq.rfl,
    fun K _ _ _ ↦ by simpa [sub_self] using tendsto_const_nhds,
    (locallyIntegrable_const c).locallyIntegrableOn D,
    (locallyIntegrable_const (F c)).locallyIntegrableOn D, fun k φ hφ ↦ ?_⟩
  have hφs := hφ.isSmoothCompactTestOn
  have h1 : ContDiff ℝ 1 φ := hφs.contDiff.of_le (by simp)
  let v := kruzkovVectorFlux F k c
  have hfnx : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 v) =
      fun p ↦ fderiv ℝ φ p (0, v) := funext fun p ↦ by
    have hx := ((h1.differentiable one_ne_zero p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))).fderiv
    simpa [Function.comp_def] using DFunLike.congr_fun hx v
  have h0_out : ∀ p ∉ tsupport φ, fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 v = 0 := fun p hnp ↦ by
    rw [congrFun hfnx p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp
  have hix : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 v) volume :=
    Continuous.integrable_of_hasCompactSupport (by rw [hfnx]; fun_prop)
      (HasCompactSupport.of_support_subset_isCompact hφs.hasCompactSupport.isCompact
        fun p hp ↦ Classical.byContradiction fun hnp ↦ hp (h0_out p hnp))
  dsimp only [Function.uncurry]
  rw [integral_add ((integrable_deriv_t_smoothCompactTest hφs).const_mul |c - k|).integrableOn
      hix.integrableOn, integral_const_mul, integral_deriv_t_smoothCompactTest_eq_zero hφs,
    mul_zero, zero_add, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp ↦ h0_out p fun hm ↦ hp (hφs.tsupport_subset hm)),
    Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hslice : ∀ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ (fun y ↦ φ (t, y)) x v = 0 :=
    fun t ↦ integral_fderiv_eq_zero_of_hasCompactSupport (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact
        (hφs.hasCompactSupport.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩) v
  simp [hslice]

end KruzkovDefs

end MeasureTheory
